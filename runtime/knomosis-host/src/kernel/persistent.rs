// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The Lean kernel behind the host: one long-lived `knomosis serve`
//! process (`docs/abi.md` §8.2), which [`KernelProcess`] keeps running.

use std::process::{Command, Stdio};

use knomosis_kernel_process::{KernelCommand, KernelProcess, KernelProcessError, Status};

use super::{Kernel, KernelResponse};
use crate::budget::{BudgetPolicy, BudgetPricing};
use crate::verdict::Verdict;

/// The deployment's settings, each a flag of the `knomosis` binary.  The
/// binary records them next to the log at its first start and refuses a
/// later one that differs; a setting left out is read back from there.
#[derive(Clone, Debug, Default)]
pub struct KernelSettings {
    /// The deployment id, in hex.
    pub deployment_id: Option<String>,
    /// The budget policy of the genesis state (GP.6.2).
    pub budget_policy: Option<BudgetPolicy>,
    /// The gas pool's per-action drain caps in ETH and BOLD (GP.7.4);
    /// `None` is a deployment without the pool.
    pub gas_pool: Option<(u64, u64)>,
    /// What budget costs and refunds pay (GP.9.1, CB.6).
    pub budget_pricing: Option<BudgetPricing>,
    /// The genesis key registry, as canonical `actor:hex` entries
    /// ([`crate::config::parse_genesis_key`]).
    pub genesis_keys: Vec<String>,
    /// Run a binary built on the fallback hash or verifier.  For tests and
    /// local development only.
    pub allow_fallback_crypto: bool,
}

impl KernelSettings {
    /// The flags the binary takes for these settings.
    #[must_use]
    pub fn flags(&self) -> Vec<String> {
        let mut flags = Vec::new();
        let mut set = |flag: &str, value: String| flags.extend([flag.to_owned(), value]);
        if let Some(hex) = &self.deployment_id {
            set("--deployment-id", hex.clone());
        }
        if let Some(BudgetPolicy::Bounded {
            free_tier,
            action_cost,
            current_epoch,
            epoch_length,
        }) = self.budget_policy
        {
            set("--budget-policy", "bounded".to_owned());
            set("--free-tier", free_tier.to_string());
            set("--action-cost", action_cost.to_string());
            set("--current-epoch", current_epoch.to_string());
            set("--epoch-length", epoch_length.to_string());
        }
        if let Some((eth, bold)) = self.gas_pool {
            set("--gas-pool-eth-cap", eth.to_string());
            set("--gas-pool-bold-cap", bold.to_string());
        }
        if let Some(pricing) = self.budget_pricing {
            for (flag, value) in pricing.flags() {
                set(flag, value.to_string());
            }
        }
        for key in &self.genesis_keys {
            set("--genesis-key", key.clone());
        }
        if self.allow_fallback_crypto {
            flags.push("--allow-fallback-hash".to_owned());
        }
        flags
    }
}

/// Why the kernel cannot serve.
#[derive(Debug, thiserror::Error)]
pub enum PersistentKernelError {
    /// The binary's `hash-check` or `verify-check` failed: it was built on
    /// the fallback hash or the reject-all fallback verifier, so it must
    /// not serve a deployment.
    #[error(
        "the knomosis binary failed `{gate}` ({detail}); it was built against a fallback crypto \
         adaptor and must not serve a deployment (link the production adaptors, see \
         scripts/verify_release_crypto.sh, or pass --insecure-allow-fallback-crypto for tests \
         and local development)"
    )]
    FallbackCrypto {
        /// `"hash-check"` or `"verify-check"`.
        gate: &'static str,
        /// The exit status, or the spawn error.
        detail: String,
    },
    /// The process did not start, or refused the log or its settings.
    #[error(transparent)]
    Process(#[from] KernelProcessError),
}

/// The Lean kernel, as a process that lives as long as the host.
#[derive(Debug)]
pub struct PersistentKernel {
    process: KernelProcess,
}

impl PersistentKernel {
    /// Start the kernel: check that the binary has production crypto
    /// (CK.3), and wait until it has replayed the log.
    ///
    /// # Errors
    ///
    /// See [`PersistentKernelError`].
    pub fn start(
        mut command: KernelCommand,
        settings: &KernelSettings,
    ) -> Result<Self, PersistentKernelError> {
        if !settings.allow_fallback_crypto {
            check_production_crypto(&command)?;
        }
        command.flag(settings.flags());
        let process = KernelProcess::new(command);
        process.start()?;
        Ok(Self { process })
    }
}

/// Run the binary's two deploy gates and fail on the first that does not
/// pass.
fn check_production_crypto(command: &KernelCommand) -> Result<(), PersistentKernelError> {
    for gate in ["hash-check", "verify-check"] {
        let detail = match Command::new(&command.binary)
            .arg(gate)
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()
        {
            Ok(status) if status.success() => continue,
            Ok(status) => status.to_string(),
            Err(e) => format!("spawn failed: {e}"),
        };
        return Err(PersistentKernelError::FallbackCrypto { gate, detail });
    }
    Ok(())
}

impl Kernel for PersistentKernel {
    fn submit(&self, signed_action_bytes: &[u8]) -> KernelResponse {
        match self.process.submit(signed_action_bytes) {
            Ok(reply) => {
                let verdict = match reply.status {
                    Status::Ok => Verdict::Ok,
                    Status::Refused => Verdict::NotAdmissible,
                    Status::Malformed => Verdict::ParseError,
                };
                KernelResponse::with_reason(verdict, reply.text)
            }
            // Nothing is known about the action, so the client is told to
            // try again: an action is accepted once.
            Err(e) => {
                tracing::error!(error = %e, "the kernel gave no verdict");
                KernelResponse::with_reason(Verdict::Busy, "KernelUnavailable")
            }
        }
    }

    fn identifier(&self) -> &'static str {
        "knomosis-host-persistent/v1"
    }
}

#[cfg(test)]
mod tests {
    use super::{KernelSettings, PersistentKernel};
    use crate::budget::{BudgetPolicy, BudgetPricing};
    use crate::kernel::Kernel;
    use crate::verdict::Verdict;
    use knomosis_kernel_process::{KernelCommand, KernelProcess};

    /// Every setting reaches the binary under its own flag, and one that is
    /// left out is not mentioned.
    #[test]
    fn settings_become_flags() {
        assert!(KernelSettings::default().flags().is_empty());
        let pricing = BudgetPricing::default();
        let settings = KernelSettings {
            deployment_id: Some("ab12".to_owned()),
            budget_policy: Some(BudgetPolicy::mk_bounded(5, 2, 1, 100)),
            gas_pool: Some((1000, 3000)),
            budget_pricing: Some(pricing),
            genesis_keys: vec!["0:02aa".to_owned(), "7:03bb".to_owned()],
            allow_fallback_crypto: true,
        };
        let mut expected = "--deployment-id ab12 --budget-policy bounded --free-tier 5 \
             --action-cost 2 --current-epoch 1 --epoch-length 100 \
             --gas-pool-eth-cap 1000 --gas-pool-bold-cap 3000"
            .split_whitespace()
            .map(str::to_owned)
            .collect::<Vec<_>>();
        for (flag, value) in pricing.flags() {
            expected.extend([flag.to_owned(), value.to_string()]);
        }
        expected.extend(
            "--genesis-key 0:02aa --genesis-key 7:03bb --allow-fallback-hash"
                .split_whitespace()
                .map(str::to_owned),
        );
        assert_eq!(settings.flags(), expected);
    }

    /// Each reply becomes its verdict, and a kernel that is gone for good
    /// asks the client to try again.
    #[cfg(unix)]
    #[test]
    fn replies_become_verdicts() {
        let dir = tempfile::tempdir().unwrap();
        let script = dir.path().join("kernel.sh");
        // Four requests of a one-byte action, then the end; a restart finds
        // the marker and gives up.
        std::fs::write(
            &script,
            r#"log=$2; [ -e "$log.done" ] && exit 1; : > "$log.done"
printf '\000\000\000\011\000\000\000\000\000\000\000\000\000'
request() { dd bs=1 count=6 of=/dev/null 2>/dev/null; }
request; printf '\000\000\000\001\000'
request; printf '\000\000\000\004\001why'
request; printf '\000\000\000\004\002how'
request
"#,
        )
        .unwrap();
        let mut command = KernelCommand::new("/bin/sh", dir.path().join("log"));
        command.flag([script]);
        let kernel = PersistentKernel {
            process: KernelProcess::new(command),
        };
        for (verdict, reason) in [
            (Verdict::Ok, ""),
            (Verdict::NotAdmissible, "why"),
            (Verdict::ParseError, "how"),
            (Verdict::Busy, "KernelUnavailable"),
        ] {
            let response = kernel.submit(b"x");
            assert_eq!(
                (response.verdict, response.reason.as_str()),
                (verdict, reason)
            );
        }
    }
}
