-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-!
# LegalKernel.Runtime.HexFormat — hex text

Hex text to bytes and back, for the binaries, their configuration files and
Lex deployments.  Genesis Plan §8.7.

This module is not part of the trusted computing base.
-/

namespace LegalKernel.Runtime.HexFormat

/-- Bytes as lowercase hex with no `0x` prefix, two digits a byte. -/
def bytesHex (bs : ByteArray) : String :=
  let digit (n : Nat) : Char :=
    if n < 10 then Char.ofNat (n + 48) else Char.ofNat (n - 10 + 97)
  bs.toList.foldl
    (fun acc b => acc ++ String.ofList [digit (b.toNat / 16), digit (b.toNat % 16)])
    ""

/-- One hex digit's value, in either case. -/
def nibble? (c : Char) : Option UInt8 :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48).toUInt8
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87).toUInt8
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55).toUInt8
  else none

/-- `decodeHex` from a digit on, with the bytes read so far. -/
def decodeDigits (acc : ByteArray) : List Char → Option ByteArray
  | [] => some acc
  | [_] => none
  | hi :: lo :: rest =>
    match nibble? hi, nibble? lo with
    | some h, some l => decodeDigits (acc.push (h * 16 + l)) rest
    | _, _ => none

/-- The bytes of a hex string with no `0x` prefix, in either case; `none` when
    it has an odd length or another character.  Takes time linear in the
    string: a blob's elements are a quarter of a megabyte of it. -/
def decodeHex (s : String) : Option ByteArray := decodeDigits ByteArray.empty s.toList

/-- The bytes of a hex command-line value, with or without a `0x` prefix: a
    deployment manifest writes one and a key file does not. -/
def decodeHexArg (s : String) : Option ByteArray :=
  match s.toList with
  | '0' :: 'x' :: digits => decodeDigits ByteArray.empty digits
  | digits => decodeDigits ByteArray.empty digits

end LegalKernel.Runtime.HexFormat
