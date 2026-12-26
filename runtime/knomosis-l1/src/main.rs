// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The `knomosis-l1` program; the library has the rest.

use std::collections::BTreeMap;
use std::net::SocketAddr;
use std::path::{Path, PathBuf};

#[cfg(unix)]
use knomosis_action::key::ActionKey;
use knomosis_cli_common::exit::OperatorExitCode;
use knomosis_l1::inbox::read_address;
use knomosis_l1::terms::{Owner, Purse, Terms};

const USAGE: &str = "\
knomosis-l1: tells the ledger what L1 has of each turn

Usage:
  knomosis-l1 --l1-rpc <URL> --l1-beacon <URL>... --inbox <ADDRESS>
              --host-socket <PATH> --promises <DIR>
              [--blobs <DIR> [--blobs-listen <ADDR>]]
              [--key-file <PATH> [--relay]] [--allow-local-nodes]
  knomosis-l1 --watch --l1-rpc <URL> --l1-beacon <URL>... --inbox <ADDRESS>
              --host-socket <PATH> [--blobs <DIR> [--blobs-listen <ADDR>]]
              [--key-file <PATH> [--claim] [--private-rpc <URL>]]
  knomosis-l1 --buy <TERMS> [--buy <TERMS>]... --max-base-fee <WEI>
              --l1-rpc <URL> --inbox <ADDRESS> --host-socket <PATH>
              --key-file <PATH>
  knomosis-l1 --check --l1-rpc <URL> --inbox <ADDRESS> --host-socket <PATH>
              [--promises <DIR>] [--purse <ADDRESS:WEI>]...
  knomosis-l1 --exit <OWNER> --l1-rpc <URL> --inbox <ADDRESS>
              --host-socket <PATH>

  --l1-rpc <URL>         the Ethereum node's JSON-RPC, http://host[:port][/path]
  --l1-beacon <URL>      a beacon node's API, http://host[:port][/path], for the
                         blobs of posted turns.  With several, one that lacks
                         a blob is followed by the next.  A beacon node drops
                         blobs after some 18 days; a node with --blobs-listen
                         can stand in for one
  --blobs <DIR>          keep every blob that is read, for good.  Turns that are
                         all full take some 120 MB a day
  --blobs-listen <ADDR>  give the kept blobs to whoever asks here
  --inbox <ADDRESS>      the KnomosisInbox contract
  --host-socket <PATH>   knomosis-host's --l1-socket
  --promises <DIR>       where to keep what the holders of turns promise.  A
                         holder that loses its own promises can lose its bond
  --key-file <PATH>      the L1 key, in hex, of an address with a sequencer's
                         seat.  The ledger then takes signed actions in the
                         turns of that seat, and they are posted to L1.
                         Nobody but the owner may read the file.
  --relay                bring signed actions to L1 that no sequencer has run
                         within a turn, and those that ask for it.  The key
                         pays for that and its account is paid back with a
                         tenth more by the actions that run.  It needs no seat
  --allow-local-nodes    let another sequencer's node be at an address that is
                         not public, for tests on one machine
  --watch                in a process of its own, beside the one above: compare
                         every claim about the ledger's roots with what this
                         node has, and have L1 burn the bond of a false one.
                         The key, which no other program may use, pays for
                         that.  Without one false claims are only logged
  --claim                claim every period too, under the bond that the key's
                         address has locked, and settle what can be
  --private-rpc <URL>    send transactions here first, http://host[:port][/path],
                         and to --l1-rpc after three blocks, so that one that
                         comes too late costs nothing
  --buy <TERMS>          in a process of its own: buy withdrawals of a resource
                         from their owners, for a fee, and collect them when
                         the bridge pays them a week later.  The terms are
                         RESOURCE:MOST:LEAST:MILLIONTHS.  At most MOST is tied
                         up at once, and the fee is at least LEAST and so many
                         millionths of the amount.  MOST and LEAST are in the
                         resource's smallest unit, wei for resource 0.  Of a
                         token, the key's address has to approve the bridge for
                         MOST.  No other program may use the key
  --max-base-fee <WEI>   buy and collect nothing while a block's base fee is
                         higher: LEAST should cover some 400,000 gas at it
  --check                look once at L1, the ledger, the claims and the bridge,
                         print a line for whatever somebody has to look at, and
                         end with status 2 if there is any
  --purse <ADDRESS:WEI>  report if the address has less, and, with --promises, if
                         what it promised in a turn was not posted
  --exit <OWNER>         once nothing can settle any more and the claim chain is
                         closed: print what the bridge still pays an owner, an
                         address or room:NUMBER, and the call for each payment.
                         Anybody can send the calls, with any wallet, and the
                         money goes to the owner, or to the address in the
                         room's charter
  --help / -h            print this text
  --version / -v         print the version
";

/// What the command line asks for.
#[derive(Debug, Eq, PartialEq)]
enum Command {
    Help,
    Version,
    Run(Box<Options>),
}

/// What to follow, and how.
#[derive(Debug, Eq, PartialEq)]
struct Options {
    l1_rpc: String,
    /// Empty for a task that reads no blobs.
    l1_beacons: Vec<String>,
    blobs: Option<PathBuf>,
    blobs_listen: Option<SocketAddr>,
    inbox: [u8; 20],
    host_socket: PathBuf,
    key_file: Option<PathBuf>,
    task: Task,
}

/// What to do.
#[derive(Debug, Eq, PartialEq)]
enum Task {
    /// Keep the ledger's list a copy of L1's.
    Follow {
        promises: PathBuf,
        relay: bool,
        local_nodes: bool,
    },
    /// Judge the claims about its roots.
    Watch {
        claim: bool,
        private_rpc: Option<String>,
    },
    /// Buy withdrawals.
    Buy {
        terms: Vec<Terms>,
        max_base_fee: u64,
    },
    /// Say what somebody has to look at.
    Check {
        promises: Option<PathBuf>,
        purses: Vec<Purse>,
    },
    /// Print what a closed chain pays an owner.
    Exit { owner: Owner },
}

/// The flags that have no value.
const SWITCHES: [&str; 5] = [
    "--allow-local-nodes",
    "--check",
    "--claim",
    "--relay",
    "--watch",
];

/// The flags that have one.
const VALUES: [&str; 13] = [
    "--blobs",
    "--blobs-listen",
    "--buy",
    "--exit",
    "--host-socket",
    "--inbox",
    "--key-file",
    "--l1-beacon",
    "--l1-rpc",
    "--max-base-fee",
    "--private-rpc",
    "--promises",
    "--purse",
];

/// The flags that were given and not read yet, each with its values.
struct Flags(BTreeMap<String, Vec<String>>);

impl Flags {
    /// All values of a flag.
    fn all(&mut self, flag: &str) -> Vec<String> {
        self.0.remove(flag).unwrap_or_default()
    }

    /// The last value of a flag.
    fn last(&mut self, flag: &str) -> Option<String> {
        self.all(flag).pop()
    }

    /// The value of a flag that is needed.
    fn need(&mut self, flag: &str) -> Result<String, String> {
        self.last(flag).ok_or(format!("{flag} is needed"))
    }

    /// Whether a flag without a value was given.
    fn switch(&mut self, flag: &str) -> bool {
        self.0.remove(flag).is_some()
    }
}

/// The terms of every `--buy`.
fn read_terms(buy: &[String]) -> Result<Vec<Terms>, String> {
    let mut terms: Vec<Terms> = Vec::new();
    for text in buy {
        let more = Terms::parse(text).ok_or(format!("no terms: {text:?}"))?;
        if terms.iter().any(|other| other.resource == more.resource) {
            return Err(format!("two terms for resource {}", more.resource));
        }
        terms.push(more);
    }
    Ok(terms)
}

/// Read the task and the flags that go with it alone.
fn read_task(flags: &mut Flags) -> Result<Task, String> {
    if flags.switch("--watch") {
        return Ok(Task::Watch {
            claim: flags.switch("--claim"),
            private_rpc: flags.last("--private-rpc"),
        });
    }
    if flags.switch("--check") {
        let purse = |text: &String| Purse::parse(text).ok_or(format!("no purse: {text:?}"));
        return Ok(Task::Check {
            promises: flags.last("--promises").map(PathBuf::from),
            purses: flags
                .all("--purse")
                .iter()
                .map(purse)
                .collect::<Result<_, _>>()?,
        });
    }
    if let Some(owner) = flags.last("--exit") {
        let read = Owner::parse(&owner).ok_or(format!("no owner: {owner:?}"))?;
        return Ok(Task::Exit { owner: read });
    }
    let terms = read_terms(&flags.all("--buy"))?;
    if !terms.is_empty() {
        let fee = flags.need("--max-base-fee")?;
        return Ok(Task::Buy {
            terms,
            max_base_fee: fee.parse().map_err(|_| format!("no fee in wei: {fee}"))?,
        });
    }
    Ok(Task::Follow {
        promises: flags.need("--promises")?.into(),
        relay: flags.switch("--relay"),
        local_nodes: flags.switch("--allow-local-nodes"),
    })
}

/// Read the command line, without the program's name.
fn parse(mut args: impl Iterator<Item = String>) -> Result<Command, String> {
    let mut flags = Flags(BTreeMap::new());
    while let Some(flag) = args.next() {
        if ["--help", "-h"].contains(&&*flag) {
            return Ok(Command::Help);
        }
        if ["--version", "-v"].contains(&&*flag) {
            return Ok(Command::Version);
        }
        let value = if VALUES.contains(&&*flag) {
            Some(args.next().ok_or(format!("{flag} needs a value"))?)
        } else if SWITCHES.contains(&&*flag) {
            None
        } else {
            return Err(format!("unknown flag {flag}"));
        };
        flags.0.entry(flag).or_default().extend(value);
    }

    let task = read_task(&mut flags)?;
    let key_file = match &task {
        Task::Check { .. } | Task::Exit { .. } => None,
        Task::Buy { .. }
        | Task::Follow { relay: true, .. }
        | Task::Watch { claim: true, .. }
        | Task::Watch {
            private_rpc: Some(_),
            ..
        } => Some(flags.need("--key-file")?),
        _ => flags.last("--key-file"),
    };
    let reads_blobs = matches!(task, Task::Follow { .. } | Task::Watch { .. });
    let (mut l1_beacons, mut blobs, mut blobs_listen) = (Vec::new(), None, None);
    if reads_blobs {
        l1_beacons = flags.all("--l1-beacon");
        if l1_beacons.is_empty() {
            return Err("--l1-beacon is needed".to_owned());
        }
        blobs = flags.last("--blobs").map(PathBuf::from);
        if blobs.is_some() {
            blobs_listen = flags.last("--blobs-listen");
        }
    }
    let inbox = flags.need("--inbox")?;
    let options = Options {
        l1_rpc: flags.need("--l1-rpc")?,
        l1_beacons,
        blobs,
        blobs_listen: blobs_listen
            .map(|at| at.parse().map_err(|_| format!("not an address: {at}")))
            .transpose()?,
        inbox: read_address(&inbox).ok_or(format!("not an address: {inbox}"))?,
        host_socket: flags.need("--host-socket")?.into(),
        key_file: key_file.map(PathBuf::from),
        task,
    };
    match flags.0.keys().next() {
        Some(other) => Err(format!("{other} does not go with the other flags")),
        None => Ok(Command::Run(Box::new(options))),
    }
}

/// The key in a file that only its owner can read.
#[cfg(unix)]
fn read_key(path: &Path) -> Result<ActionKey, String> {
    use std::io::Read;
    use std::os::unix::fs::PermissionsExt;

    let shown = path.display();
    let mut file = std::fs::File::open(path).map_err(|e| format!("{shown}: {e}"))?;
    let mode = file
        .metadata()
        .map_err(|e| format!("{shown}: {e}"))?
        .permissions()
        .mode();
    if mode & 0o077 != 0 {
        return Err(format!("{shown} can be read by others: chmod 600 it"));
    }
    let mut text = String::new();
    file.read_to_string(&mut text)
        .map_err(|e| format!("{shown}: {e}"))?;
    let text = text.trim();
    hex::decode(text.strip_prefix("0x").unwrap_or(text))
        .ok()
        .and_then(|bytes| bytes.try_into().ok())
        .and_then(|bytes| ActionKey::from_private_bytes(&bytes).ok())
        .ok_or(format!("{shown} does not hold a private key in hex"))
}

fn main() {
    let command = match parse(std::env::args().skip(1)) {
        Ok(command) => command,
        Err(e) => {
            eprintln!("knomosis-l1: {e}\n\n{USAGE}");
            OperatorExitCode::GeneralFailure.terminate()
        }
    };
    match command {
        Command::Help => print!("{USAGE}"),
        Command::Version => println!("knomosis-l1 v{}", env!("CARGO_PKG_VERSION")),
        Command::Run(options) => {
            if let Err(e) = knomosis_cli_common::logging::init(tracing::Level::INFO) {
                eprintln!("knomosis-l1: no logging: {e}");
                OperatorExitCode::GeneralFailure.terminate()
            }
            run(*options).terminate()
        }
    }
}

/// Do what is asked for; return only if that cannot start.
#[cfg(unix)]
fn run(options: Options) -> OperatorExitCode {
    use knomosis_l1::buyer::Buyer;
    use knomosis_l1::follower::POLL;
    use knomosis_l1::inbox::Inbox;
    use knomosis_l1::rpc::Rpc;

    let key = match options.key_file.as_deref().map(read_key).transpose() {
        Ok(key) => key,
        Err(e) => {
            tracing::error!(error = %e, "cannot read the key");
            return OperatorExitCode::OperatorAction;
        }
    };
    let inbox = Rpc::new(&options.l1_rpc).and_then(|rpc| Inbox::open(rpc, options.inbox));
    let inbox = match inbox {
        Ok(inbox) => inbox,
        Err(e) => return refused(&e),
    };
    let socket = &options.host_socket;
    let blobs = match open_blobs(&options) {
        Ok(blobs) => blobs,
        Err(code) => return code,
    };
    match options.task {
        Task::Exit { owner } => run_exit(inbox, socket, owner),
        Task::Check { promises, purses } => run_check(inbox, options.host_socket, promises, purses),
        Task::Follow {
            promises,
            relay,
            local_nodes,
        } => run_follower(inbox, blobs, socket, key, promises, relay, local_nodes),
        Task::Watch { claim, private_rpc } => {
            run_watcher(inbox, blobs, socket, key, claim, private_rpc.as_deref())
        }
        Task::Buy {
            terms,
            max_base_fee,
        } => match key.map(|key| Buyer::new(inbox, key, terms, max_base_fee)) {
            Some(Ok(buyer)) => buyer.buy(socket, POLL),
            Some(Err(e)) => refused(&e),
            None => OperatorExitCode::OperatorAction,
        },
    }
}

/// L1 does not answer, or not as it should.
#[cfg(unix)]
fn refused(e: &knomosis_l1::rpc::L1Error) -> OperatorExitCode {
    use knomosis_l1::rpc::L1Error;

    tracing::error!(error = %e, "cannot open the inbox");
    match e {
        L1Error::Io(_) | L1Error::Http(_) => OperatorExitCode::Transient,
        _ => OperatorExitCode::OperatorAction,
    }
}

/// Where blobs are read, kept and given away.
#[cfg(unix)]
fn open_blobs(options: &Options) -> Result<knomosis_l1::blobs::Blobs, OperatorExitCode> {
    use knomosis_l1::blobs::{Archive, Blobs};

    let failed = |e: std::io::Error| {
        tracing::error!(error = %e, "cannot keep or serve blobs");
        OperatorExitCode::OperatorAction
    };
    let archive = options.blobs.clone().map(Archive::open);
    let archive = archive.transpose().map_err(failed)?;
    if let (Some(archive), Some(at)) = (&archive, options.blobs_listen) {
        archive
            .clone()
            .serve(std::net::TcpListener::bind(at).map_err(failed)?);
    }
    Blobs::new(&options.l1_beacons, archive).map_err(|e| refused(&e))
}

/// Print what a closed chain pays an owner.
#[cfg(unix)]
fn run_exit(inbox: knomosis_l1::inbox::Inbox, socket: &Path, owner: Owner) -> OperatorExitCode {
    use knomosis_l1::exit::Exit;

    let exit = match Exit::new(inbox) {
        Ok(exit) => exit,
        Err(e) => return refused(&e),
    };
    let payments = match exit.payments(socket, owner) {
        Ok(payments) => payments,
        Err(e) => {
            eprintln!("knomosis-l1: {e}");
            return OperatorExitCode::OperatorAction;
        }
    };
    if payments.is_empty() {
        println!("The bridge owes this owner nothing, or has paid it.");
    } else {
        let bridge = hex::encode(exit.bridge);
        println!("Send each of these calls to the bridge, 0x{bridge}, in any order.");
    }
    for payment in payments {
        let call = hex::encode(&payment.call);
        println!(
            "\n{}: {} of resource {}\n0x{call}",
            payment.what, payment.amount, payment.resource
        );
    }
    OperatorExitCode::Success
}

/// Print what somebody has to look at.
#[cfg(unix)]
fn run_check(
    inbox: knomosis_l1::inbox::Inbox,
    host_socket: PathBuf,
    promises: Option<PathBuf>,
    purses: Vec<Purse>,
) -> OperatorExitCode {
    use knomosis_l1::check::Check;
    use knomosis_l1::promises::Store;

    let promises = match promises.map(Store::open).transpose() {
        Ok(promises) => promises,
        Err(e) => {
            tracing::error!(error = %e, "cannot read the promises");
            return OperatorExitCode::OperatorAction;
        }
    };
    let problems = match Check::new(inbox, host_socket, promises, purses) {
        Ok(check) => check.problems(),
        Err(e) => return refused(&e),
    };
    for problem in &problems {
        println!("{problem}");
    }
    if problems.is_empty() {
        OperatorExitCode::Success
    } else {
        OperatorExitCode::OperatorAction
    }
}

/// Follow L1.
#[cfg(unix)]
fn run_follower(
    inbox: knomosis_l1::inbox::Inbox,
    blobs: knomosis_l1::blobs::Blobs,
    socket: &Path,
    key: Option<ActionKey>,
    promises: PathBuf,
    relay: bool,
    local_nodes: bool,
) -> OperatorExitCode {
    use knomosis_l1::follower::{follow, Source, POLL};
    use knomosis_l1::poster::Poster;
    use knomosis_l1::promises::Store;

    let promises = match Store::open(promises) {
        Ok(promises) => promises,
        Err(e) => {
            tracing::error!(error = %e, "cannot keep promises");
            return OperatorExitCode::OperatorAction;
        }
    };
    if let Some(owner) = key.as_ref().map(ActionKey::address) {
        match inbox.account(&owner) {
            Ok(0) => {
                tracing::error!(
                    owner = %format!("0x{}", hex::encode(owner)),
                    "the key's address has no account to be paid into: queue an action \
                     or make a deposit with it first"
                );
                return OperatorExitCode::OperatorAction;
            }
            Ok(_) => {}
            Err(e) => return refused(&e),
        }
    }
    let source = Source {
        inbox,
        blobs,
        promises,
        local_nodes,
    };
    let poster = key.map(Poster::new);
    let poster = poster.map(|poster| if relay { poster.relaying() } else { poster });
    follow(&source, socket, POLL, poster)
}

/// Watch the claims.
#[cfg(unix)]
fn run_watcher(
    inbox: knomosis_l1::inbox::Inbox,
    blobs: knomosis_l1::blobs::Blobs,
    socket: &Path,
    key: Option<ActionKey>,
    claim: bool,
    private_rpc: Option<&str>,
) -> OperatorExitCode {
    use knomosis_l1::follower::POLL;
    use knomosis_l1::rpc::Rpc;
    use knomosis_l1::watcher::Watcher;

    let private = match private_rpc.map(Rpc::new).transpose() {
        Ok(private) => private,
        Err(e) => return refused(&e),
    };
    let mut watcher = match Watcher::new(inbox, blobs) {
        Ok(watcher) => watcher,
        Err(e) => return refused(&e),
    };
    if let Some(key) = key {
        watcher = watcher.acting(key, private, claim);
    }
    watcher.watch(socket, POLL)
}

/// The host's socket is a Unix one.
#[cfg(not(unix))]
fn run(_: Options) -> OperatorExitCode {
    eprintln!("knomosis-l1 needs a Unix system");
    OperatorExitCode::GeneralFailure
}

#[cfg(test)]
mod tests {
    use super::{parse, Command, Options, Owner, Purse, Task, Terms};

    fn parsed(line: &str) -> Result<Command, String> {
        parse(line.split_whitespace().map(str::to_owned))
    }

    /// What all tasks share, and a line for each task.
    fn lines() -> [String; 6] {
        let address = "0x".to_owned() + &"ab".repeat(20);
        let shared =
            format!("--l1-rpc http://a --l1-beacon http://b --inbox {address} --host-socket /s");
        let follow = format!("{shared} --promises /p");
        let watch = format!("{shared} --watch");
        let buy = format!(
            "{} --buy 0:{}:5:1000 --buy 1:9:0:0 --max-base-fee 7 --key-file /k",
            shared.replace(" --l1-beacon http://b", ""),
            1_u128 << 70
        );
        let check = format!(
            "{} --check --purse {address}:9",
            shared.replace(" --l1-beacon http://b", "")
        );
        let exit = format!(
            "{} --exit room:7",
            shared.replace(" --l1-beacon http://b", "")
        );
        [shared, follow, watch, buy, check, exit]
    }

    /// Each task has its own flags, and the address has 20 bytes.
    #[test]
    fn command_lines() {
        let [_, follow, watch, buy, check, exit] = lines();
        let following = |relay, local_nodes| Task::Follow {
            promises: "/p".into(),
            relay,
            local_nodes,
        };
        let watching = |claim, private: Option<&str>| Task::Watch {
            claim,
            private_rpc: private.map(str::to_owned),
        };
        let buying = Task::Buy {
            terms: [(0, 1 << 70, 5, 1000), (1, 9, 0, 0)]
                .map(|(resource, most, least, millionths)| Terms {
                    resource,
                    most,
                    least,
                    millionths,
                })
                .to_vec(),
            max_base_fee: 7,
        };
        let checking = |promises: Option<&str>| Task::Check {
            promises: promises.map(Into::into),
            purses: vec![Purse {
                owner: [0xab; 20],
                least: 9,
            }],
        };
        let exiting = |owner| Task::Exit { owner };
        let to_address = format!("--exit 0x{}", "ab".repeat(20));
        for (line, more, key_file, task) in [
            (&follow, "", None, following(false, false)),
            (
                &follow,
                "--relay --key-file /k",
                Some("/k"),
                following(true, false),
            ),
            (
                &follow,
                "--allow-local-nodes --key-file /k",
                Some("/k"),
                following(false, true),
            ),
            (&watch, "", None, watching(false, None)),
            (&watch, "--key-file /k", Some("/k"), watching(false, None)),
            (
                &watch,
                "--claim --private-rpc http://c --key-file /k",
                Some("/k"),
                watching(true, Some("http://c")),
            ),
            (&buy, "", Some("/k"), buying),
            (&check, "", None, checking(None)),
            (&check, "--promises /p", None, checking(Some("/p"))),
            (&exit, "", None, exiting(Owner::Room(7))),
            (
                &exit,
                &to_address,
                None,
                exiting(Owner::Address([0xab; 20])),
            ),
        ] {
            assert_eq!(
                parsed(&format!("{line} {more}")).unwrap(),
                Command::Run(Box::new(Options {
                    l1_rpc: "http://a".to_owned(),
                    l1_beacons: if [&buy, &check, &exit].contains(&line) {
                        Vec::new()
                    } else {
                        vec!["http://b".to_owned()]
                    },
                    blobs: None,
                    blobs_listen: None,
                    inbox: [0xab; 20],
                    host_socket: "/s".into(),
                    key_file: key_file.map(Into::into),
                    task,
                })),
                "{more}"
            );
        }
        assert_eq!(parsed("-h"), Ok(Command::Help));
        assert_eq!(parsed("--version"), Ok(Command::Version));
    }

    /// Flags that do not go together, lack a value or have a bad one.
    #[test]
    fn bad_command_lines() {
        let [shared, follow, watch, buy, check, exit] = lines();
        for bad in [
            "",
            &shared,
            &follow.replace(&"ab".repeat(20), "ab"),
            &follow.replace("--l1-beacon http://b", ""),
            &format!("{follow} --host-socket"),
            &format!("{follow} --relay"),
            &format!("{follow} --claim --key-file /k"),
            &format!("{follow} --watch"),
            &format!("{follow} --state-file /x"),
            &format!("{watch} --claim"),
            &format!("{watch} --private-rpc http://c"),
            &format!("{watch} --relay --key-file /k"),
            &format!("{watch} --max-base-fee 7"),
            &buy.replace(" --key-file /k", ""),
            &buy.replace(" --max-base-fee 7", ""),
            &buy.replace("fee 7", "fee x"),
            &buy.replace("1:9:0:0", "0:9:0:0"),
            &buy.replace("1:9:0:0", "1:9:0"),
            &buy.replace("1:9:0:0", "1:9:0:0:0"),
            &buy.replace("1:9:0:0", "1:9:0:-1"),
            &format!("{buy} --l1-beacon http://b"),
            &format!("{buy} --blobs /b"),
            &format!("{follow} --l1-beacon"),
            &format!("{follow} --blobs-listen 127.0.0.1:9"),
            &format!("{follow} --blobs /b --blobs-listen here"),
            &format!("{buy} --watch"),
            &format!("{buy} --claim"),
            &format!("{buy} --promises /p"),
            &format!("{buy} --buy"),
            &format!("{buy} --check"),
            &format!("{check} --watch"),
            &format!("{check} --key-file /k"),
            &format!("{check} --purse 9"),
            &format!("{check} --l1-beacon http://b"),
            &check.replace(" --check", ""),
            &format!("{exit} --check"),
            &format!("{exit} --key-file /k"),
            &format!("{exit} --l1-beacon http://b"),
            &exit.replace("room:7", "7"),
            &exit.replace("room:7", "room:"),
            &exit.replace("room:7", "room:9223372036854775808"),
        ] {
            assert!(parsed(bad).is_err(), "{bad}");
        }
    }

    /// Blobs come from one server or more, and are kept and served if asked.
    #[test]
    fn where_blobs_come_from() {
        let [_, _, watch, _, _, _] = lines();
        let archive = Some("/b".into());
        for (more, servers, blobs, blobs_listen) in [
            (
                "--l1-beacon http://d",
                &["http://b", "http://d"][..],
                None,
                None,
            ),
            ("--blobs /b", &["http://b"], archive.clone(), None),
            (
                "--blobs /b --blobs-listen 127.0.0.1:9",
                &["http://b"],
                archive,
                Some("127.0.0.1:9".parse().unwrap()),
            ),
        ] {
            let Command::Run(options) = parsed(&format!("{watch} {more}")).unwrap() else {
                panic!("{more}");
            };
            assert_eq!(options.l1_beacons, servers);
            assert_eq!((options.blobs, options.blobs_listen), (blobs, blobs_listen));
        }
    }

    /// A key file is refused if others can read it or it holds no key.
    #[cfg(unix)]
    #[test]
    fn key_files() {
        use std::os::unix::fs::PermissionsExt;

        let read = |text: &str, mode| {
            let file = tempfile::NamedTempFile::new().unwrap();
            std::fs::write(file.path(), text).unwrap();
            std::fs::set_permissions(file.path(), std::fs::Permissions::from_mode(mode)).unwrap();
            super::read_key(file.path()).map(|key| key.address())
        };
        let key = "42".repeat(32);
        assert_eq!(read(&key, 0o600), read(&format!("0x{key}\n"), 0o400));
        assert!(read(&key, 0o600).is_ok());
        assert!(read(&key, 0o640).is_err());
        for text in ["", "42", &"00".repeat(32), &"zz".repeat(32)] {
            assert!(read(text, 0o600).is_err(), "{text}");
        }
    }
}
