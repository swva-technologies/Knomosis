// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! A client for an Ethereum node's JSON-RPC over plain HTTP.  The blobs of its
//! beacon part are read with it too ([`crate::blobs`]).
//!
//! A request is one HTTP/1.0 exchange: the server then sends its answer in
//! one piece and closes.  There is no TLS; a node that is not on this
//! machine or a private network needs a tunnel.

use std::io::{Read, Write};
use std::net::{TcpStream, ToSocketAddrs};
use std::ops::RangeInclusive;
use std::time::Duration;

use serde_json::{json, Value};

/// The longest answer read, head included.  A turn's inbox has at most 200
/// slots of 124 bytes, whatever the callers paid, and a blob is asked for on
/// its own.
pub const MAX_RESPONSE_BYTES: u64 = 10 * 1024 * 1024;

/// How many blocks' logs are asked for at once: a day's, or fewer where an
/// answer would be longer than that.
const LOG_BLOCKS: u64 = 7_200;

/// How long a connection, or one read or write on it, may take.
const TIMEOUT: Duration = Duration::from_secs(10);

/// Why L1 gave no answer that can be used.
#[derive(Debug, thiserror::Error)]
pub enum L1Error {
    /// It has nothing of the kind.
    #[error("the L1 node has no answer to {0}")]
    Nothing(&'static str),
    /// The URL is not `http://host[:port][/path]`.
    #[error("not an http:// URL: {0}")]
    Url(String),
    /// The node could not be reached, or stopped answering.
    #[error("no answer from the L1 node: {0}")]
    Io(#[from] std::io::Error),
    /// The node answered with an HTTP error, or with no HTTP at all.
    #[error("the L1 node answered {0:?}")]
    Http(String),
    /// The node refused the call.
    #[error("the L1 node refused {method}: {error}")]
    Refused {
        /// The call.
        method: &'static str,
        /// The node's error object.
        error: Value,
    },
    /// The answer is not what the call returns.
    #[error("the L1 node's answer is not {0}")]
    Answer(&'static str),
}

impl L1Error {
    /// Whether a smaller request may be answered.  One that came too soon after
    /// others is not, and more of them would only make it worse.
    fn may_be_too_much(&self) -> bool {
        match self {
            Self::Answer(_) | Self::Refused { .. } => true,
            Self::Http(status) => status.split(' ').nth(1) != Some("429"),
            Self::Nothing(_) | Self::Url(_) | Self::Io(_) => false,
        }
    }
}

/// Where a server is.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Endpoint {
    /// Host and port.
    address: String,
    path: String,
}

impl Endpoint {
    /// The endpoint at `http://host[:port][/path]`.
    pub(crate) fn new(url: &str) -> Result<Self, L1Error> {
        let bad = || L1Error::Url(url.to_owned());
        // The URL goes into the request's head.
        if url.contains(|c: char| c.is_whitespace() || c.is_control()) {
            return Err(bad());
        }
        let rest = url.strip_prefix("http://").ok_or_else(bad)?;
        let (host, path) = rest.split_at(rest.find('/').unwrap_or(rest.len()));
        if host.is_empty() || host.starts_with(':') {
            return Err(bad());
        }
        let has_port = host
            .rsplit_once(':')
            .is_some_and(|(_, port)| port.parse::<u16>().is_ok());
        Ok(Self {
            address: if has_port {
                host.to_owned()
            } else {
                format!("{host}:80")
            },
            path: path.to_owned(),
        })
    }

    /// Send a request to the endpoint's path with `rest` behind it, and
    /// return the answer's body.
    pub(crate) fn send(&self, method: &str, rest: &str, body: &str) -> Result<Vec<u8>, L1Error> {
        let mut stream = self.connect()?;
        stream.set_read_timeout(Some(TIMEOUT))?;
        stream.set_write_timeout(Some(TIMEOUT))?;
        let Self { address, path } = self;
        let target = match (path.as_str(), rest) {
            ("", "") => "/".to_owned(),
            _ => format!("{path}{rest}"),
        };
        let length = body.len();
        write!(
            stream,
            "{method} {target} HTTP/1.0\r\nHost: {address}\r\nAccept: application/json\r\n\
             Content-Type: application/json\r\nContent-Length: {length}\r\n\r\n{body}"
        )?;
        let mut answer = Vec::new();
        stream.take(MAX_RESPONSE_BYTES).read_to_end(&mut answer)?;
        let head = answer
            .windows(4)
            .position(|end| end == b"\r\n\r\n")
            .ok_or_else(|| L1Error::Http(String::from_utf8_lossy(&answer).into_owned()))?;
        let status = String::from_utf8_lossy(&answer[..head]);
        let status = status.lines().next().unwrap_or_default();
        if status.split(' ').nth(1) != Some("200") {
            return Err(L1Error::Http(status.to_owned()));
        }
        Ok(answer.split_off(head + 4))
    }

    /// Connect to the first of the host's addresses that takes it.
    fn connect(&self) -> std::io::Result<TcpStream> {
        let mut last = std::io::ErrorKind::AddrNotAvailable.into();
        for address in self.address.to_socket_addrs()? {
            match TcpStream::connect_timeout(&address, TIMEOUT) {
                Ok(stream) => return Ok(stream),
                Err(e) => last = e,
            }
        }
        Err(last)
    }
}

/// A node's JSON-RPC endpoint.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Rpc(Endpoint);

impl Rpc {
    /// The endpoint at `http://host[:port][/path]`.
    ///
    /// # Errors
    ///
    /// [`L1Error::Url`].
    pub fn new(url: &str) -> Result<Self, L1Error> {
        Endpoint::new(url).map(Self)
    }

    /// Call `method`.
    ///
    /// # Errors
    ///
    /// See [`L1Error`].
    pub fn call(&self, method: &'static str, params: &Value) -> Result<Value, L1Error> {
        let request = json!({"jsonrpc": "2.0", "id": 1, "method": method, "params": params});
        let mut answer: Value =
            serde_json::from_slice(&self.0.send("POST", "", &request.to_string())?)
                .map_err(|_| L1Error::Answer("JSON"))?;
        match (answer["error"].take(), answer["result"].take()) {
            (Value::Null, Value::Null) => Err(L1Error::Nothing(method)),
            (Value::Null, result) => Ok(result),
            (error, _) => Err(L1Error::Refused { method, error }),
        }
    }

    /// What the logs of a contract in some blocks say.  A log has one of the
    /// `topics` in each place, or any where there are none.
    pub(crate) fn logs<T>(
        &self,
        address: &[u8; 20],
        topics: &[&[[u8; 32]]],
        blocks: RangeInclusive<u64>,
        read: impl Fn(&Value, &[[u8; 32]], &[u8]) -> Option<T>,
    ) -> Result<Vec<T>, L1Error> {
        let address = shown(address);
        let topic = |any: &&[[u8; 32]]| match any {
            [] => Value::Null,
            any => any.iter().map(|topic| shown(topic)).collect(),
        };
        let topics: Value = topics.iter().map(topic).collect();
        let one = |log: &Value| {
            // A node that ignores the filter is not one to follow.
            if !log["address"].as_str()?.eq_ignore_ascii_case(&address) {
                return None;
            }
            let topics: Option<Vec<[u8; 32]>> = log["topics"]
                .as_array()?
                .iter()
                .map(|topic| bytes(topic)?.try_into().ok())
                .collect();
            read(log, &topics?, &bytes(&log["data"])?)
        };
        let mut found = Vec::new();
        let (mut first, end) = blocks.into_inner();
        let mut count = LOG_BLOCKS;
        while first <= end {
            let last = (first + count - 1).min(end);
            let filter = json!([{
                "address": address,
                "fromBlock": format!("{first:#x}"),
                "toBlock": format!("{last:#x}"),
                "topics": topics,
            }]);
            let logs = match self.call("eth_getLogs", &filter) {
                // A long answer is cut off, and some nodes refuse to give one,
                // in the answer or by HTTP.
                Err(error) if first < last && error.may_be_too_much() => {
                    count = (last - first).div_ceil(2);
                    continue;
                }
                logs => logs?,
            };
            first = last + 1;
            count = (2 * count).min(LOG_BLOCKS);
            let logs = logs
                .as_array()
                .ok_or(L1Error::Answer("a contract's logs"))?;
            for log in logs {
                found.push(one(log).ok_or(L1Error::Answer("a contract's log"))?);
            }
        }
        Ok(found)
    }

    /// What a contract answers to a call.
    pub(crate) fn eth_call(&self, to: &[u8; 20], data: &[u8]) -> Result<Vec<u8>, L1Error> {
        self.eth_call_at(to, data, "latest")
    }

    /// What it answered in the newest block that L1 has finalised.
    pub(crate) fn final_call(&self, to: &[u8; 20], data: &[u8]) -> Result<Vec<u8>, L1Error> {
        self.eth_call_at(to, data, "finalized")
    }

    fn eth_call_at(&self, to: &[u8; 20], data: &[u8], block: &str) -> Result<Vec<u8>, L1Error> {
        let call = json!({"to": shown(to), "data": shown(data)});
        bytes(&self.call("eth_call", &json!([call, block]))?).ok_or(L1Error::Answer("a contract's"))
    }

    /// How much gas a call by `from` takes that brings `value` wei, or nothing
    /// if it would fail.
    pub(crate) fn gas_of(
        &self,
        from: &[u8; 20],
        to: &[u8; 20],
        value: u128,
        data: &[u8],
    ) -> Result<Option<u64>, L1Error> {
        let call = json!({
            "from": shown(from),
            "to": shown(to),
            "value": format!("{value:#x}"),
            "data": shown(data),
        });
        match self.call("eth_estimateGas", &json!([call])) {
            Ok(gas) => quantity(&gas).map(Some).ok_or(L1Error::Answer("a number")),
            Err(L1Error::Refused { .. }) => Ok(None),
            Err(error) => Err(error),
        }
    }

    /// Call a `method` without parameters that returns a number.
    ///
    /// # Errors
    ///
    /// See [`L1Error`].
    pub fn number(&self, method: &'static str) -> Result<u64, L1Error> {
        quantity(&self.call(method, &json!([]))?).ok_or(L1Error::Answer("a number"))
    }
}

/// Read the hex string `"0x…"`.
pub(crate) fn bytes(value: &Value) -> Option<Vec<u8>> {
    hex::decode(value.as_str()?.strip_prefix("0x")?).ok()
}

/// A number as the node writes it.
pub(crate) fn quantity(value: &Value) -> Option<u64> {
    u64::from_str_radix(value.as_str()?.strip_prefix("0x")?, 16).ok()
}

/// Bytes as the node reads them.
pub(crate) fn shown(bytes: &[u8]) -> String {
    format!("0x{}", hex::encode(bytes))
}

#[cfg(test)]
mod tests {
    use super::{Endpoint, L1Error, Rpc};
    use serde_json::json;
    use std::io::{Read, Write};
    use std::net::TcpListener;
    use std::thread::JoinHandle;

    /// A URL's host, port and path, and what is no such URL.
    #[test]
    fn urls() {
        for (url, address, path) in [
            ("http://node", "node:80", ""),
            ("http://node:8545", "node:8545", ""),
            ("http://node:8545/v3/key?a=b", "node:8545", "/v3/key?a=b"),
            ("http://[::1]", "[::1]:80", ""),
            ("http://[::1]:8545/", "[::1]:8545", "/"),
        ] {
            let endpoint = Endpoint::new(url).unwrap();
            assert_eq!(
                (endpoint.address.as_str(), endpoint.path.as_str()),
                (address, path)
            );
        }
        for url in [
            "https://node",
            "node:8545",
            "http://",
            "http://:80",
            "http://a b",
            "http://a/\r\nX: 1",
        ] {
            let refused = Endpoint::new(url);
            assert!(matches!(refused, Err(L1Error::Url(_))), "{url}");
        }
    }

    /// A server that gives one call after another these answers, and what it was
    /// asked.
    fn server(answers: Vec<&'static str>) -> (Rpc, JoinHandle<Vec<String>>) {
        let server = TcpListener::bind("127.0.0.1:0").unwrap();
        let rpc = Rpc::new(&format!("http://{}", server.local_addr().unwrap())).unwrap();
        let answered = move |answer: &str| {
            let (mut client, _) = server.accept().unwrap();
            let mut request = Vec::new();
            let whole = |request: &[u8]| {
                let head = request.windows(4).position(|end| end == b"\r\n\r\n");
                head.is_some_and(|head| {
                    serde_json::from_slice::<serde_json::Value>(&request[head + 4..]).is_ok()
                })
            };
            while !whole(&request) {
                let mut byte = [0];
                client.read_exact(&mut byte).unwrap();
                request.push(byte[0]);
            }
            client.write_all(answer.as_bytes()).unwrap();
            String::from_utf8(request).unwrap()
        };
        let serving = std::thread::spawn(move || answers.into_iter().map(answered).collect());
        (rpc, serving)
    }

    /// Call a server that answers with these bytes.
    fn answered(answer: &'static str) -> Result<serde_json::Value, L1Error> {
        let (rpc, serving) = server(vec![answer]);
        let result = rpc.call("eth_test", &json!([]));
        let request = serving.join().unwrap().remove(0);
        assert!(request.starts_with("POST / HTTP/1.0\r\n"), "{request}");
        assert!(request.contains(r#""method":"eth_test""#), "{request}");
        result
    }

    /// The result comes through, and every other answer is an error that
    /// says what it was.
    #[test]
    fn answers() {
        let ok = answered("HTTP/1.1 200 OK\r\nA: b\r\n\r\n{\"result\":\"0x1\"}").unwrap();
        assert_eq!(ok, json!("0x1"));
        let refused = answered("HTTP/1.1 200 OK\r\n\r\n{\"error\":{\"code\":-32005}}");
        assert!(matches!(
            refused,
            Err(L1Error::Refused {
                method: "eth_test",
                ..
            })
        ));
        for answer in [
            "HTTP/1.1 200 OK\r\n\r\n{\"id\":1}",
            "HTTP/1.1 200 OK\r\n\r\n{\"result\":",
        ] {
            assert!(matches!(
                answered(answer),
                Err(L1Error::Nothing("eth_test") | L1Error::Answer(_))
            ));
        }
        for answer in ["HTTP/1.1 429 Too Many Requests\r\n\r\n", "", "junk"] {
            assert!(matches!(answered(answer), Err(L1Error::Http(_))));
        }
    }

    /// A long history is asked for a day at a time, or less if the node does not
    /// give that much, and each block is read once.
    #[test]
    fn logs_of_many_blocks() {
        let log = "HTTP/1.1 200 OK\r\n\r\n{\"result\":[{\"address\":\
                   \"0x0707070707070707070707070707070707070707\",\"topics\":[],\"data\":\"0x05\"}]}";
        let cut = &log[..log.len() - 9];
        let refused = "HTTP/1.1 200 OK\r\n\r\n{\"error\":{\"code\":-32005}}";
        let too_long = "HTTP/1.1 413 Payload Too Large\r\n\r\n";
        let read = |_: &_, _: &[_], data: &[u8]| data.first().copied();
        let day = (100, 7_299);
        for (answers, blocks) in [
            (vec![log; 3], vec![day, (7_300, 14_499), (14_500, 14_500)]),
            (
                vec![cut, too_long, refused, log, log, log, log, log],
                vec![
                    day,
                    (100, 3_699),
                    (100, 1_899),
                    (100, 999),
                    (1_000, 2_799),
                    (2_800, 6_399),
                    (6_400, 13_599),
                    (13_600, 14_500),
                ],
            ),
        ] {
            let read_once = answers.iter().filter(|answer| **answer == log).count();
            let (rpc, serving) = server(answers);
            let found = rpc.logs(&[7; 20], &[], 100..=14_500, read).unwrap();
            assert_eq!(found, vec![5; read_once]);
            let asked = serving.join().unwrap();
            assert_eq!(asked.len(), blocks.len());
            for (request, (first, last)) in asked.iter().zip(blocks) {
                let first = format!(r#""fromBlock":"{first:#x}""#);
                let last = format!(r#""toBlock":"{last:#x}""#);
                assert!(
                    request.contains(&first) && request.contains(&last),
                    "{request}"
                );
            }
        }
        // A node that has had too many requests gets no more of them.
        let (rpc, serving) = server(vec!["HTTP/1.1 429 Too Many Requests\r\n\r\n"]);
        let busy = rpc.logs(&[7; 20], &[], 100..=14_500, read);
        assert!(matches!(busy, Err(L1Error::Http(_))));
        assert_eq!(serving.join().unwrap().len(), 1);
        // One block's logs cannot be asked for in parts.
        let (rpc, _serving) = server(vec![refused]);
        let one = rpc.logs(&[7; 20], &[], 5..=5, read);
        assert!(matches!(one, Err(L1Error::Refused { .. })));
    }
}
