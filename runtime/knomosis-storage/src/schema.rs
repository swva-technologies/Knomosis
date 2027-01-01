// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The tables of a database, and their version.
//!
//! A database holds nothing that the log cannot give again, so none is ever
//! converted: a program refuses one with another version, and the operator
//! deletes it and lets the program fill a new one.

use crate::storage::StorageError;
use rusqlite::{Connection, OptionalExtension, TransactionBehavior};

/// The version of the tables below.  Whoever changes them, or what the
/// programs keep in them, counts it up.
pub const SCHEMA_VERSION: u32 = 5;

fn backend(what: &str) -> impl Fn(rusqlite::Error) -> StorageError + '_ {
    move |e| StorageError::Backend(format!("{what} failed: {e}"))
}

/// The version that a database records, or `None` in an empty one.
///
/// # Errors
///
/// [`StorageError::Backend`] if it cannot be read.
pub fn recorded_version(conn: &Connection) -> Result<Option<u32>, StorageError> {
    conn.query_row(
        "SELECT 1 FROM sqlite_master WHERE type = 'table' AND name = '_meta'",
        [],
        |_| Ok(()),
    )
    .optional()
    .map_err(backend("looking for the schema version"))?
    .map(|()| {
        let text: String = conn
            .query_row(
                "SELECT value FROM _meta WHERE key = 'schema_version'",
                [],
                |row| row.get(0),
            )
            .map_err(backend("reading the schema version"))?;
        text.parse()
            .map_err(|e| StorageError::Backend(format!("schema version {text:?}: {e}")))
    })
    .transpose()
}

/// Refuse a database whose tables are not ours.
pub(crate) fn check_version(found: u32) -> Result<(), StorageError> {
    if found == SCHEMA_VERSION {
        Ok(())
    } else {
        Err(StorageError::SchemaVersionUnsupported {
            found,
            supported: SCHEMA_VERSION,
        })
    }
}

/// Create the tables in an empty database, and refuse one of another version.
///
/// # Errors
///
/// * [`StorageError::SchemaVersionUnsupported`] for a database of another
///   version.
/// * [`StorageError::Backend`] if `SQLite` fails; the database is as it was.
pub fn ensure_schema(conn: &mut Connection) -> Result<(), StorageError> {
    // `Immediate` takes the write lock before the read, so that of two
    // programs one creates the tables and the other finds them.
    let tx = conn
        .transaction_with_behavior(TransactionBehavior::Immediate)
        .map_err(backend("locking the database"))?;
    if let Some(found) = recorded_version(&tx)? {
        return check_version(found);
    }
    tx.execute_batch(&format!(
        "CREATE TABLE kv(key BLOB PRIMARY KEY NOT NULL, value BLOB NOT NULL) WITHOUT ROWID;\
         CREATE TABLE _meta(key TEXT PRIMARY KEY NOT NULL, value TEXT NOT NULL);\
         INSERT INTO _meta VALUES ('schema_version', '{SCHEMA_VERSION}');"
    ))
    .and_then(|()| tx.commit())
    .map_err(backend("creating the tables"))
}

#[cfg(test)]
mod tests {
    use super::{ensure_schema, recorded_version, SCHEMA_VERSION};
    use crate::storage::StorageError;
    use rusqlite::Connection;

    #[test]
    fn an_empty_database_gets_the_tables_once() {
        let mut conn = Connection::open_in_memory().unwrap();
        assert_eq!(recorded_version(&conn).unwrap(), None);
        for _ in 0..2 {
            ensure_schema(&mut conn).unwrap();
            assert_eq!(recorded_version(&conn).unwrap(), Some(SCHEMA_VERSION));
            conn.execute("INSERT OR IGNORE INTO kv VALUES (x'01', x'02')", [])
                .unwrap();
        }
        let rows: u32 = conn
            .query_row("SELECT count(*) FROM kv", [], |row| row.get(0))
            .unwrap();
        assert_eq!(rows, 1);
    }

    #[test]
    fn a_database_of_another_version_is_refused() {
        for version in ["4", "6", "five"] {
            let mut conn = Connection::open_in_memory().unwrap();
            ensure_schema(&mut conn).unwrap();
            conn.execute("UPDATE _meta SET value = ?1", [version])
                .unwrap();
            let refused = ensure_schema(&mut conn).unwrap_err();
            match refused {
                StorageError::SchemaVersionUnsupported { found, supported } => {
                    assert_eq!(found.to_string(), version);
                    assert_eq!(supported, SCHEMA_VERSION);
                }
                other => assert_eq!(version, "five", "{other}"),
            }
        }
    }
}
