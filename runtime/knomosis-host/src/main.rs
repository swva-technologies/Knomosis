// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! `knomosis-host` — RH-C entry-point binary.
//!
//! See [`knomosis_host::lib`] for the architectural overview.

use std::process::ExitCode;
use std::sync::atomic::AtomicBool;
use std::sync::Arc;

use knomosis_cli_common::exit::OperatorExitCode;
use knomosis_host::config::{help_text, parse_args, Config, ConfigError, ParseError};
use knomosis_host::events::EventListener;
use knomosis_host::kernel::mock::MockKernel;
use knomosis_host::kernel::persistent::{KernelSettings, PersistentKernel, PersistentKernelError};
use knomosis_host::kernel::Kernel;
use knomosis_host::listener::tcp::TcpListener;
use knomosis_host::listener::tls::TlsListener;
use knomosis_host::listener::HandlerConfig;
use knomosis_host::peers::{PeerListener, Peers};
use knomosis_host::server::{Server, ServerConfigBuilder};
use knomosis_host::tls::TlsConfigBuilder;
use knomosis_host::{HOST_IDENTIFIER, PROTOCOL_VERSION};
use knomosis_kernel_process::{KernelCommand, KernelProcess};
use tracing::{error, info, warn, Level};

#[cfg(unix)]
use knomosis_host::l1_socket::L1Socket;
#[cfg(unix)]
use knomosis_host::listener::unix::UnixListener;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().collect();
    let program_name = args
        .first()
        .cloned()
        .unwrap_or_else(|| "knomosis-host".into());

    // 1. Parse args.  Help / version cases short-circuit with a
    //    clean exit.
    let cfg = match parse_args(&args) {
        Ok(c) => c,
        Err(ParseError::HelpRequested) => {
            println!("{}", help_text(&program_name));
            return ExitCode::from(OperatorExitCode::Success.as_i32() as u8);
        }
        Err(ParseError::VersionRequested) => {
            println!(
                "{HOST_IDENTIFIER} v{} (protocol v{PROTOCOL_VERSION})",
                env!("CARGO_PKG_VERSION")
            );
            return ExitCode::from(OperatorExitCode::Success.as_i32() as u8);
        }
        Err(e) => {
            eprintln!("knomosis-host: {e}");
            eprintln!("Use --help for usage.");
            return ExitCode::from(OperatorExitCode::GeneralFailure.as_i32() as u8);
        }
    };

    // 2. Validate.  Surface ConfigError as a clear operator
    //    message; refuse to start up.
    if let Err(e) = cfg.validate() {
        eprintln!("knomosis-host: invalid configuration: {e}");
        return ExitCode::from(OperatorExitCode::OperatorAction.as_i32() as u8);
    }

    // 3. Initialise tracing.  All logging downstream uses
    //    `tracing::*` macros; the subscriber here decides what
    //    reaches the operator console.
    if let Err(e) = knomosis_cli_common::logging::init(Level::INFO) {
        eprintln!("knomosis-host: failed to initialise tracing: {e}");
        return ExitCode::from(OperatorExitCode::GeneralFailure.as_i32() as u8);
    }

    info!(
        identifier = HOST_IDENTIFIER,
        version = env!("CARGO_PKG_VERSION"),
        protocol = PROTOCOL_VERSION,
        "knomosis-host starting"
    );

    // 4. Construct kernel.
    let peers = Arc::new(Peers::default());
    let (kernel, process) = match build_kernel(&cfg, &peers) {
        Ok(built) => built,
        Err(e) => {
            error!(error = ?e, "kernel construction failed");
            return ExitCode::from(OperatorExitCode::OperatorAction.as_i32() as u8);
        }
    };

    // 5. Construct listeners.  Plumb the FQ Rung-0 scheduler choice +
    //    DRR caps (no-ops on the default FIFO path).
    let mut builder = ServerConfigBuilder::new()
        .max_queue_depth(cfg.max_queue_depth)
        .scheduler(cfg.scheduler)
        .fair_caps(cfg.caps())
        .handler(HandlerConfig {
            max_concurrent_connections: cfg.max_concurrent_connections,
            connection_timeout: cfg.connection_timeout,
            persistent_connections: cfg.persistent_connections,
            peers: Arc::clone(&peers),
            ..HandlerConfig::default()
        });

    if let Some(addr) = cfg.tcp_listen {
        match TcpListener::bind(addr) {
            Ok(l) => builder = builder.tcp(l),
            Err(e) => {
                error!(addr = %addr, error = ?e, "TCP bind failed");
                return ExitCode::from(OperatorExitCode::OperatorAction.as_i32() as u8);
            }
        }
    }

    if let Some(addr) = cfg.tls_listen {
        let tls_config = match (cfg.tls_cert.as_deref(), cfg.tls_key.as_deref()) {
            (Some(cert), Some(key)) => match TlsConfigBuilder::new().load_pem_files(cert, key) {
                Ok(c) => c,
                Err(e) => {
                    error!(error = ?e, "TLS config load failed");
                    return ExitCode::from(OperatorExitCode::OperatorAction.as_i32() as u8);
                }
            },
            _ => {
                // Validation should have caught this.
                error!("--tls-listen without --tls-cert / --tls-key (validation bug)");
                return ExitCode::from(OperatorExitCode::OperatorAction.as_i32() as u8);
            }
        };
        match TlsListener::bind(addr, tls_config) {
            Ok(l) => builder = builder.tls(l),
            Err(e) => {
                error!(addr = %addr, error = ?e, "TLS bind failed");
                return ExitCode::from(OperatorExitCode::OperatorAction.as_i32() as u8);
            }
        }
    }

    #[cfg(unix)]
    if let Some(ref path) = cfg.unix_socket {
        match UnixListener::bind(path) {
            Ok(l) => builder = builder.unix(l),
            Err(e) => {
                error!(path = ?path, error = ?e, "Unix bind failed");
                return ExitCode::from(OperatorExitCode::OperatorAction.as_i32() as u8);
            }
        }
    }

    if let Some(addr) = cfg.peer_listen {
        match PeerListener::bind(addr) {
            Ok(l) => builder = builder.peers(l),
            Err(e) => {
                error!(addr = %addr, error = ?e, "peer listener bind failed");
                return ExitCode::from(OperatorExitCode::OperatorAction.as_i32() as u8);
            }
        }
    }

    if let (Some(addr), Some(process)) = (cfg.events_listen, &process) {
        match EventListener::bind(addr) {
            Ok(events) => {
                let (process, peers) = (Arc::clone(process), Arc::clone(&peers));
                drop(std::thread::spawn(move || events.serve(&process, &peers)));
            }
            Err(e) => {
                error!(addr = %addr, error = ?e, "event listener bind failed");
                return ExitCode::from(OperatorExitCode::OperatorAction.as_i32() as u8);
            }
        }
    }

    #[cfg(unix)]
    if let (Some(path), Some(process)) = (&cfg.l1_socket, process) {
        match L1Socket::bind(path) {
            // It serves until the process ends, like the server.
            Ok(socket) => drop(std::thread::spawn(move || socket.serve(&process, &peers))),
            Err(e) => {
                error!(path = ?path, error = ?e, "L1 socket bind failed");
                return ExitCode::from(OperatorExitCode::OperatorAction.as_i32() as u8);
            }
        }
    }

    let server_config = match builder.build(kernel) {
        Ok(c) => c,
        Err(e) => {
            error!(error = ?e, "server config build failed");
            return ExitCode::from(OperatorExitCode::OperatorAction.as_i32() as u8);
        }
    };

    // 6. Run.  No custom signal handlers — Ctrl-C delivers the
    //    default libc behaviour (immediate process termination).
    //    The canonical operator pattern
    //    is to wrap with a supervisor (systemd / runit / etc.)
    //    that handles signals and restart policy.  The internal
    //    `stop` flag is plumbed throughout so a future
    //    `signal-hook`-backed handler can flip it for cooperative
    //    shutdown.
    let stop = Arc::new(AtomicBool::new(false));
    Server::new(server_config).run(stop);

    ExitCode::from(OperatorExitCode::Success.as_i32() as u8)
}

/// The kernel, and the Lean one's process for `--l1-socket`.
type BuiltKernel = (Box<dyn Kernel>, Option<Arc<KernelProcess>>);

/// Build the kernel implementation from the validated config.
///
/// Per the validation rules: either `use_mock_kernel = true`
/// (MockKernel) or `knomosis_binary` + `knomosis_log` are both set
/// (PersistentKernel).  The validation step has already gated out
/// the inconsistent cases.
fn build_kernel(cfg: &Config, peers: &Arc<Peers>) -> Result<BuiltKernel, KernelBuildError> {
    if cfg.use_mock_kernel {
        info!("constructing MockKernel (test / dev mode)");
        Ok((Box::new(MockKernel::new()), None))
    } else {
        let binary = cfg
            .knomosis_binary
            .clone()
            .ok_or(KernelBuildError::MissingKnomosisBinary)?;
        let log = cfg
            .knomosis_log
            .clone()
            .ok_or(KernelBuildError::MissingKnomosisLog)?;
        if cfg.allow_fallback_crypto {
            warn!(
                "--insecure-allow-fallback-crypto: driving a kernel that may be built on the \
                 FALLBACK hash or verifier; never use this for a deployment"
            );
        }
        let settings = KernelSettings {
            deployment_id: cfg.deployment_id.clone(),
            genesis_keys: cfg.genesis_keys.clone(),
            allow_fallback_crypto: cfg.allow_fallback_crypto,
        };
        info!(?binary, ?log, ?settings, "starting the kernel");
        let kernel = PersistentKernel::start(
            KernelCommand::new(binary, log),
            &settings,
            Arc::clone(peers),
        )?;
        let process = kernel.process();
        Ok((Box::new(kernel), Some(process)))
    }
}

/// Errors during kernel construction.
#[derive(Debug, thiserror::Error)]
enum KernelBuildError {
    #[error("--knomosis-binary missing (validation bug)")]
    MissingKnomosisBinary,
    #[error("--knomosis-log missing (validation bug)")]
    MissingKnomosisLog,
    #[error("the kernel cannot serve: {0}")]
    Kernel(#[from] PersistentKernelError),
}

// Silence: validation should ensure ConfigError isn't reached.
#[allow(dead_code)]
fn _silence(_: ConfigError) {}

#[cfg(test)]
mod tests {
    use knomosis_host::config::Config;
    use knomosis_host::peers::Peers;
    use knomosis_host::verdict::Verdict;
    #[cfg(unix)]
    use std::path::PathBuf;

    /// The kernel of a host that has heard from no other node.
    fn build_kernel(cfg: &Config) -> Result<super::BuiltKernel, super::KernelBuildError> {
        super::build_kernel(cfg, &Peers::default().into())
    }

    /// A CBE uint head (`[0x00] ++ LE`).
    fn cbe_uint(n: u64) -> Vec<u8> {
        let mut v = vec![0x00u8];
        v.extend_from_slice(&n.to_le_bytes());
        v
    }

    /// A CBE amount head: `[0x06] ++ LE32(n)`.  Value-carrying
    /// fields ride this head; identifiers and nonces do not.
    fn cbe_amount(n: u128) -> Vec<u8> {
        let mut v = vec![0x06u8];
        v.extend_from_slice(&n.to_le_bytes());
        v.extend_from_slice(&[0u8; 16]);
        v
    }

    /// A CBE byte-string field.
    fn cbe_bytes(payload: &[u8]) -> Vec<u8> {
        let mut v = vec![0x02u8];
        v.extend_from_slice(&(payload.len() as u64).to_le_bytes());
        v.extend_from_slice(payload);
        v
    }

    /// A `transfer` `SignedAction` (tag 0) signed by `signer`.
    fn transfer_signed_action(signer: u64) -> Vec<u8> {
        let mut v = Vec::new();
        v.extend_from_slice(&cbe_uint(0)); // tag
        v.extend_from_slice(&cbe_uint(1)); // r
        v.extend_from_slice(&cbe_uint(signer)); // sender
        v.extend_from_slice(&cbe_uint(99)); // receiver
        v.extend_from_slice(&cbe_amount(10)); // amount
        v.extend_from_slice(&cbe_uint(signer)); // SignedAction.signer
        v.extend_from_slice(&cbe_uint(0)); // nonce
        v.extend_from_slice(&cbe_bytes(&[0xAB; 4])); // sig
        v
    }

    /// Budget admission is the Lean kernel's alone: the mock keeps no
    /// budgets and admits every action.
    #[test]
    fn mock_kernel_charges_nothing() {
        let mut cfg = Config::defaults();
        cfg.tcp_listen = Some("127.0.0.1:0".parse().unwrap());
        cfg.use_mock_kernel = true;
        cfg.validate().unwrap();
        let kernel = build_kernel(&cfg).unwrap().0;
        let sa = transfer_signed_action(10);
        for _ in 0..3 {
            assert_eq!(kernel.submit(&sa).verdict, Verdict::Ok);
        }
    }

    /// A stand-in `knomosis` binary: a shell script that exits with
    /// `hash_status` on `hash-check`, `verify_status` on `verify-check`,
    /// and otherwise says it is ready, with an empty log, and waits.
    ///
    /// A child process writes the file.  Were this process to write it,
    /// a child another test forks meanwhile would hold the descriptor
    /// until its own `exec`, and running the file would fail with "text
    /// file busy".
    #[cfg(unix)]
    fn fake_binary(dir: &std::path::Path, hash_status: i32, verify_status: i32) -> PathBuf {
        let path = dir.join("knomosis");
        let script = format!(
            "#!/bin/sh\ncase \"$1\" in\n  hash-check) exit {hash_status} ;;\n  \
             verify-check) exit {verify_status} ;;\nesac\n\
             printf '\\000\\000\\000\\021\\000\\000\\000\\000\\000\\000\\000\\000\\000\\000\\000\\000\\000\\000\\000\\000\\000'\n\
             cat > /dev/null\n"
        );
        let status = std::process::Command::new("/bin/sh")
            .args(["-c", "printf '%s' \"$1\" > \"$0\" && chmod 755 \"$0\""])
            .arg(&path)
            .arg(script)
            .status()
            .unwrap();
        assert!(status.success());
        path
    }

    #[cfg(unix)]
    fn command_config(binary: PathBuf, dir: &std::path::Path) -> Config {
        let mut cfg = Config::defaults();
        cfg.tcp_listen = Some("127.0.0.1:0".parse().unwrap());
        cfg.knomosis_binary = Some(binary);
        cfg.knomosis_log = Some(dir.join("k.log"));
        cfg.l1_socket = Some(dir.join("l1.sock"));
        cfg
    }

    /// CK.3: a binary on the fallback hash (`hash-check` exits 1) is
    /// refused at start, naming the failed gate.
    #[cfg(unix)]
    #[test]
    fn build_kernel_refuses_fallback_hash() {
        let dir = tempfile::tempdir().unwrap();
        let cfg = command_config(fake_binary(dir.path(), 1, 0), dir.path());
        cfg.validate().unwrap();
        let err = build_kernel(&cfg)
            .err()
            .expect("fallback hash must be refused");
        assert!(err.to_string().contains("hash-check"), "{err}");
    }

    /// CK.3: a binary on the reject-all fallback verifier
    /// (`verify-check` exits 1) is refused at start.
    #[cfg(unix)]
    #[test]
    fn build_kernel_refuses_fallback_verifier() {
        let dir = tempfile::tempdir().unwrap();
        let cfg = command_config(fake_binary(dir.path(), 0, 1), dir.path());
        let err = build_kernel(&cfg)
            .err()
            .expect("fallback verifier must be refused");
        assert!(err.to_string().contains("verify-check"), "{err}");
    }

    /// CK.3: a binary that passes both gates is accepted.
    #[cfg(unix)]
    #[test]
    fn build_kernel_accepts_production_crypto() {
        let dir = tempfile::tempdir().unwrap();
        let cfg = command_config(fake_binary(dir.path(), 0, 0), dir.path());
        assert!(build_kernel(&cfg).is_ok());
    }

    /// CK.3: the test-only flag lets a fallback binary through.
    #[cfg(unix)]
    #[test]
    fn build_kernel_fallback_allowed_by_insecure_flag() {
        let dir = tempfile::tempdir().unwrap();
        let mut cfg = command_config(fake_binary(dir.path(), 1, 1), dir.path());
        cfg.allow_fallback_crypto = true;
        assert!(build_kernel(&cfg).is_ok());
    }
}
