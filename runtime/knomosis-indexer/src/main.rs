// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! `knomosis-indexer` binary entry point.
//!
//! See `runtime/knomosis-indexer/src/lib.rs` for the library
//! architecture and `runtime/knomosis-indexer/src/config.rs` for the
//! CLI surface.  The event-consumption loop lives in
//! `runtime/knomosis-indexer/src/daemon.rs` (extracted into the
//! library so it can be unit-tested).
//!
//! ## Exit codes
//!
//!   * `0` — clean exit.
//!   * `1` — CLI parse error.
//!   * `2` — operator-actionable failure (DB open, subscribe
//!     connect, identifier mismatch).
//!   * `75` — transient (the host was down beyond
//!     `--max-reconnects`).

use std::path::Path;
use std::process::ExitCode;
use std::time::Duration;

use knomosis_amount::Amount;
use knomosis_cli_common::exit::OperatorExitCode;
use knomosis_cli_common::logging;
use knomosis_event_stream::{EventStream, Scope, Subscribe};
use knomosis_indexer::cells::{balance_key, budget_key, decode_amount, decode_count, CellKey};
use knomosis_indexer::config::{
    parse_args, ConfigError, DaemonConfig, QueryBudgetConfig, QueryConfig, Subcommand, HELP_TEXT,
};
use knomosis_indexer::daemon::{follow, FollowError};
use knomosis_indexer::indexer::{Indexer, IndexerError};
use knomosis_indexer::{INDEXER_IDENTIFIER, VERSION};
use knomosis_storage::sqlite::SqliteStorage;
use knomosis_storage::storage::Storage;
use tracing::Level;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().collect();
    let cmd = match parse_args(&args) {
        Ok(c) => c,
        Err(ConfigError::HelpRequested) => {
            print!("{HELP_TEXT}");
            return ExitCode::from(OperatorExitCode::Success.as_i32() as u8);
        }
        Err(ConfigError::VersionRequested) => {
            println!("{INDEXER_IDENTIFIER} (version {VERSION})");
            return ExitCode::from(OperatorExitCode::Success.as_i32() as u8);
        }
        Err(e) => {
            eprintln!("knomosis-indexer: error parsing arguments: {e}");
            eprintln!("Run with --help for usage.");
            return ExitCode::from(OperatorExitCode::GeneralFailure.as_i32() as u8);
        }
    };
    if let Err(e) = logging::init(Level::INFO) {
        eprintln!("knomosis-indexer: logging init failed: {e}");
        return ExitCode::from(OperatorExitCode::GeneralFailure.as_i32() as u8);
    }
    let exit_code = match cmd {
        Subcommand::Daemon(cfg) => run_daemon(cfg),
        Subcommand::Query(cfg) => run_query(cfg),
        Subcommand::QueryBudget(cfg) => run_query_budget(cfg),
    };
    ExitCode::from(exit_code.as_i32() as u8)
}

fn run_daemon(cfg: DaemonConfig) -> OperatorExitCode {
    tracing::info!(
        identifier = INDEXER_IDENTIFIER,
        version = VERSION,
        storage = %cfg.storage_path.display(),
        subscribe = %cfg.subscribe_endpoint,
        "knomosis-indexer daemon starting"
    );

    let storage = match SqliteStorage::open(&cfg.storage_path) {
        Ok(s) => s,
        Err(e) => {
            tracing::error!(error = %e, "failed to open storage");
            return OperatorExitCode::OperatorAction;
        }
    };

    let mut indexer = match Indexer::open(&storage) {
        Ok(i) => i,
        Err(e) => {
            tracing::error!(error = %e, "failed to open indexer");
            return OperatorExitCode::OperatorAction;
        }
    };
    if let Err(e) = indexer.register_genesis(&cfg.genesis_keys) {
        tracing::error!(error = %e, "failed to register the genesis keys");
        return OperatorExitCode::OperatorAction;
    }

    let mut reconnects: u32 = 0;
    loop {
        if cfg.max_reconnects != 0 && reconnects >= cfg.max_reconnects {
            tracing::error!(
                attempts = reconnects,
                "exceeded --max-reconnects; surfacing transient failure"
            );
            return OperatorExitCode::Transient;
        }
        tracing::info!(
            cursor = indexer.cursor(),
            endpoint = %cfg.subscribe_endpoint,
            "connecting to the host's event stream"
        );
        let subscribe = Subscribe {
            scope: Scope::Final,
            from: indexer.cursor(),
        };
        let mut stream = match EventStream::connect(cfg.subscribe_endpoint, subscribe) {
            Ok(stream) => stream,
            Err(e) => {
                tracing::warn!(error = %e, "connect failed; sleeping before retry");
                std::thread::sleep(Duration::from_millis(cfg.reconnect_backoff_ms));
                reconnects = reconnects.saturating_add(1);
                continue;
            }
        };
        reconnects = 0; // reset on successful connect
        match follow(&mut indexer, &mut stream) {
            FollowError::Stream(e) => {
                tracing::warn!(error = %e, "the event stream ended; sleeping then retry");
                reconnects = reconnects.saturating_add(1);
            }
            // The commit may have succeeded, and the cursor says so: the
            // next stream goes on from there.
            FollowError::Indexer(e @ IndexerError::CommitAmbiguous { .. }) => {
                tracing::warn!(error = %e, "cursor read again from disk, continuing");
            }
            FollowError::Indexer(e) => {
                tracing::error!(error = %e, "indexer error; surfacing operator action");
                return OperatorExitCode::OperatorAction;
            }
        }
        std::thread::sleep(Duration::from_millis(cfg.reconnect_backoff_ms));
    }
}

/// `query <actor> <resource>` prints `<actor> <resource> <amount>`.
fn run_query(cfg: QueryConfig) -> OperatorExitCode {
    let QueryConfig {
        storage_path,
        actor,
        resource,
    } = cfg;
    let key = balance_key(actor, resource);
    query(&storage_path, &key, |value| {
        let amount = value.map_or(Some(Amount::ZERO), decode_amount)?;
        Some(format!("{actor} {resource} {amount}"))
    })
}

/// `query-budget <actor>` prints `<actor> <units>`.
fn run_query_budget(cfg: QueryBudgetConfig) -> OperatorExitCode {
    let QueryBudgetConfig {
        storage_path,
        actor,
    } = cfg;
    query(&storage_path, &budget_key(actor), |value| {
        let units = value.map_or(Some(0), decode_count)?;
        Some(format!("{actor} {units}"))
    })
}

/// Print what `read` says about the cell at `key`.
fn query(
    storage: &Path,
    key: &CellKey,
    read: impl FnOnce(Option<&[u8]>) -> Option<String>,
) -> OperatorExitCode {
    let storage = match SqliteStorage::open(storage) {
        Ok(s) => s,
        Err(e) => {
            tracing::error!(error = %e, "failed to open storage");
            return OperatorExitCode::OperatorAction;
        }
    };
    let answer = storage.get(key).map(|value| read(value.as_deref()));
    match answer {
        Ok(Some(answer)) => {
            println!("{answer}");
            OperatorExitCode::Success
        }
        Ok(None) => {
            tracing::error!("the cell is corrupt");
            OperatorExitCode::OperatorAction
        }
        Err(e) => {
            tracing::error!(error = %e, "the lookup failed");
            OperatorExitCode::OperatorAction
        }
    }
}
