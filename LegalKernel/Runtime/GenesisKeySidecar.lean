-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Authority.Nonce

/-!
# LegalKernel.Runtime.GenesisKeySidecar — the genesis key registry

Genesis Plan §8.2 (the `KeyRegistry` in `ExtendedState`) and §12 WU 5.1
(the runtime CLI).

Admission condition 1 (`AdmissibleWith`) requires the signer to be
registered, so a deployment whose genesis registry is empty admits no
signed action at all: not the bridge actor's ingress, not a user's
transfer.  The `knomosis` binary therefore takes the genesis registry
as configuration, one `--genesis-key ACTOR:PUBKEYHEX` flag per actor,
each key a 33-byte SEC1-compressed secp256k1 point (the only form the
production verifier, `knomosis-verify-secp256k1`, accepts).

The registry is part of the encoded `ExtendedState`, so it participates
in every log entry's post-state hash.  Restarting a log under a
different genesis registry would surface as an opaque hash mismatch
deep in replay; as for the budget and gas-pool configs, the binary
persists the registry in a sidecar next to the log and cross-checks it
on every log-touching command, and the `knomosis-replay` auditor
rebuilds the genesis registry from it.

  * **Sidecar path**: `<logPath>.genesiskeys`.
  * **Format** (one line, ASCII):
    `knomosis-genesiskeys/v1 <actor>:<hex> <actor>:<hex> ...`, in
    ascending actor order (the canonical order of the registry map).
  * **Check** (`checkConsistent`): a present sidecar must equal the
    current flags' registry; an absent one constrains nothing.  A
    command given no `--genesis-key` flag reads the registry back from
    the sidecar (`load`), so the readers of a log (event extraction,
    the exporters) need no copy of the keys.
  * **Write** (`writeSidecarIfAbsent`): after a successful bootstrap,
    and only when the registry is non-empty, so a deployment with no
    genesis keys keeps its on-disk footprint unchanged.
-/


namespace LegalKernel.Runtime.GenesisKeySidecar

open LegalKernel
open LegalKernel.Authority

/-- A genesis registry entry: an actor and its public key. -/
abbrev GenesisKey : Type := ActorId × PublicKey

/-- The length of a SEC1-compressed secp256k1 public key. -/
def compressedKeyLength : Nat := 33

/-- The magic prefix identifying a v1 genesis-key sidecar line. -/
def magic : String := "knomosis-genesiskeys/v1"

/-- The sidecar file path for a given log path:
    `<logPath>.genesiskeys`. -/
def sidecarPath (logPath : System.FilePath) : System.FilePath :=
  System.FilePath.mk (logPath.toString ++ ".genesiskeys")

/-- One hex digit's value, or `none` for a non-hex character. -/
def nibbleOf (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

/-- Decode a list of hex digits, two per byte; `none` on an odd count
    or a non-hex character. -/
def decodeHexChars : List Char → Option (List UInt8)
  | [] => some []
  | [_] => none
  | hi :: lo :: rest =>
    match nibbleOf hi, nibbleOf lo, decodeHexChars rest with
    | some h, some l, some bs => some ((h * 16 + l).toUInt8 :: bs)
    | _, _, _ => none

/-- Decode a hex string (no `0x` prefix) into bytes. -/
def decodeHex (s : String) : Option ByteArray :=
  (decodeHexChars s.toList).map (fun bs => ByteArray.mk bs.toArray)

/-- The lowercase hex digit for a value below 16. -/
def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + n - 10)

/-- Encode bytes as lowercase hex. -/
def encodeHex (b : ByteArray) : String :=
  String.ofList (b.toList.flatMap (fun x => [hexDigit (x.toNat / 16), hexDigit (x.toNat % 16)]))

/-- `true` iff `pk` is shaped like a SEC1-compressed secp256k1 point:
    33 bytes with a `0x02` or `0x03` prefix.  The production verifier
    rejects every other shape, so a registry entry of another shape
    could never verify a signature. -/
def isCompressedKey (pk : PublicKey) : Bool :=
  pk.size == compressedKeyLength && (pk.get! 0 == 0x02 || pk.get! 0 == 0x03)

/-- Parse one `ACTOR:PUBKEYHEX` entry.  The error names what is wrong. -/
def parseEntry (s : String) : Except String GenesisKey :=
  match s.splitOn ":" with
  | [actorStr, hex] =>
    match actorStr.toNat? with
    | none => .error s!"genesis key '{s}': actor '{actorStr}' is not a non-negative integer"
    | some a =>
      if a ≥ UInt64.size then
        .error s!"genesis key '{s}': actor {a} does not fit in 64 bits"
      else
        match decodeHex hex with
        | none => .error s!"genesis key '{s}': '{hex}' is not even-length hex"
        | some pk =>
          if isCompressedKey pk then .ok (a.toUInt64, pk)
          else .error s!"genesis key '{s}': the key must be a 33-byte SEC1-compressed secp256k1 point (02.. or 03..)"
  | _ => .error s!"genesis key '{s}': expected ACTOR:PUBKEYHEX"

/-- Parse every entry and reject a repeated actor (a registry maps each
    actor to ONE key; a silent last-wins would hide an operator error). -/
def parseEntries (specs : List String) : Except String (List GenesisKey) := do
  let keys ← specs.mapM parseEntry
  let actors := keys.map (·.1)
  if actors.eraseDups.length = actors.length then pure keys
  else throw "a --genesis-key actor is given more than once"

/-- The genesis registry of a key list. -/
def registryOf (keys : List GenesisKey) : KeyRegistry :=
  keys.foldl (fun r k => r.register k.1 k.2) KeyRegistry.empty

/-- Stamp the genesis keys into a genesis state's registry.  The
    identity on an empty key list, so a deployment without genesis
    keys keeps its genesis byte-for-byte. -/
def withGenesisKeys (genesis : ExtendedState) (keys : List GenesisKey) : ExtendedState :=
  if keys.isEmpty then genesis
  else { genesis with registry := keys.foldl (fun r k => r.register k.1 k.2) genesis.registry }

/-- The canonical one-line sidecar form (newline-terminated): the
    entries in ascending actor order. -/
def encode (keys : List GenesisKey) : String :=
  let entries := (registryOf keys).toList.map (fun (a, pk) => s!"{a.toNat}:{encodeHex pk}")
  s!"{" ".intercalate (magic :: entries)}\n"

/-- Decode a sidecar line.  `none` on a wrong magic prefix or any
    malformed entry.  Tolerant of a trailing newline / CRLF. -/
def decode (s : String) : Option (List GenesisKey) :=
  let cleaned := (s.replace "\n" " ").replace "\r" " "
  match cleaned.splitOn " " |>.filter (· ≠ "") with
  | m :: entries =>
    if m ≠ magic then none
    else match parseEntries entries with
      | .ok keys => some keys
      | .error _ => none
  | [] => none

/-- The flags that reproduce a key list, for error messages. -/
def describeFlags (keys : List GenesisKey) : String :=
  if keys.isEmpty then "no --genesis-key flag"
  else " ".intercalate
    ((registryOf keys).toList.map (fun (a, pk) => s!"--genesis-key {a.toNat}:{encodeHex pk}"))

/-- IO: cross-check the current genesis keys against any existing
    sidecar.  Absent sidecar: no constraint.  Present: its registry must
    equal the current one (compared as registries, so flag order does
    not matter); a corrupt sidecar is an error. -/
def checkConsistent (logPath : System.FilePath) (current : List GenesisKey) :
    IO (Except String Unit) := do
  let path := sidecarPath logPath
  if ← path.pathExists then
    match decode (← IO.FS.readFile path) with
    | none =>
      pure (.error s!"genesis-key sidecar {path} is corrupt or unrecognised; \
        expected `{magic} <actor>:<hex> ...`")
    | some persisted =>
      if (registryOf persisted).toList = (registryOf current).toList then pure (.ok ())
      else
        pure (.error s!"genesis-key mismatch: this log was created with \
          `{describeFlags persisted}`, but the current invocation uses \
          `{describeFlags current}`.  The genesis registry participates in the \
          log's post-state hashes and cannot change for an existing log.")
  else
    pure (.ok ())

/-- IO: load the persisted genesis keys (for the `knomosis-replay`
    auditor, which has no flags).  `ok []` when no sidecar exists;
    an error when it is present but corrupt. -/
def load (logPath : System.FilePath) : IO (Except String (List GenesisKey)) := do
  let path := sidecarPath logPath
  if ← path.pathExists then
    match decode (← IO.FS.readFile path) with
    | none => pure (.error s!"genesis-key sidecar {path} is corrupt or unrecognised")
    | some keys => pure (.ok keys)
  else
    pure (.ok [])

/-- IO: write the sidecar iff it does not exist and the key list is
    non-empty.  Called by `process` after a successful bootstrap. -/
def writeSidecarIfAbsent (logPath : System.FilePath) (keys : List GenesisKey) : IO Unit := do
  unless keys.isEmpty do
    let path := sidecarPath logPath
    unless ← path.pathExists do
      IO.FS.writeFile path (encode keys)

end LegalKernel.Runtime.GenesisKeySidecar
