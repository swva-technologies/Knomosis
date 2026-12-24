// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The keys a deployment registers at genesis, as every daemon that needs
//! them takes them: `--genesis-key ACTOR:PUBKEYHEX`, repeatable.
//!
//! They are part of the state the log starts from, so no event announces
//! them.

use std::fmt;
use std::str::FromStr;

/// One entry of the genesis key registry.  Displays as `actor:hex`, the
/// form it parses from, in lowercase.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct GenesisKey {
    /// The account.
    pub actor: u64,
    /// Its SEC1-compressed secp256k1 key, the only form the production
    /// verifier accepts.
    pub key: [u8; 33],
}

impl FromStr for GenesisKey {
    type Err = String;

    fn from_str(value: &str) -> Result<Self, String> {
        let (actor, hex) = value
            .split_once(':')
            .ok_or_else(|| "expected ACTOR:PUBKEYHEX".to_string())?;
        let actor = actor
            .parse()
            .map_err(|e| format!("actor '{actor}' is not a u64: {e}"))?;
        if actor == 0 {
            return Err("actor 0 is the bridge, which has no key".into());
        }
        if hex.len() != 66 || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err("the key must be 66 hex digits (33 bytes)".into());
        }
        let mut key = [0u8; 33];
        for (byte, digits) in key.iter_mut().zip(0..) {
            *byte = u8::from_str_radix(&hex[2 * digits..2 * digits + 2], 16)
                .map_err(|e| e.to_string())?;
        }
        if !matches!(key[0], 2 | 3) {
            return Err("the key must be SEC1-compressed (prefix 02 or 03)".into());
        }
        Ok(Self { actor, key })
    }
}

impl fmt::Display for GenesisKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:", self.actor)?;
        self.key.iter().try_for_each(|byte| write!(f, "{byte:02x}"))
    }
}

/// Add the entry a flag's `value` names to `keys`.
///
/// # Errors
///
/// A human-readable reason when the entry is malformed or its account
/// already has one.
pub fn add_genesis_key(keys: &mut Vec<GenesisKey>, value: &str) -> Result<(), String> {
    let entry: GenesisKey = value.parse()?;
    if keys.iter().any(|k| k.actor == entry.actor) {
        return Err(format!("actor {} is given more than once", entry.actor));
    }
    keys.push(entry);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::add_genesis_key;

    #[test]
    fn entries_parse_in_one_form() {
        let mut keys = Vec::new();
        let hex = format!("02{}", "AB".repeat(32));
        add_genesis_key(&mut keys, &format!("7:{hex}")).unwrap();
        add_genesis_key(&mut keys, &format!("10:{hex}")).unwrap();
        assert_eq!(keys[0].key[..2], [0x02, 0xab]);
        assert_eq!(
            keys[1].to_string(),
            format!("10:{}", hex.to_ascii_lowercase())
        );
        assert!(add_genesis_key(&mut keys, &format!("10:{hex}"))
            .unwrap_err()
            .contains("more than once"));
        for bad in [
            "11".to_string(),
            format!("x:{hex}"),
            format!("0:{hex}"),
            "11:02ab".to_string(),
            format!("11:04{}", "11".repeat(32)),
            format!("11:02{}", "zz".repeat(32)),
            format!("11:{}", "é".repeat(33)),
        ] {
            assert!(add_genesis_key(&mut keys, &bad).is_err(), "{bad}");
        }
        assert_eq!(keys.len(), 2);
    }
}
