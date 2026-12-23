-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Encoding.Event
import LegalKernel.Runtime.Serve

/-!
# The Lean event decoder as a process

Remediation plan unit MX.7 (Genesis Plan §8.9.2).  Reads frames from
stdin, decodes each as one `Event`, and answers on stdout in the frames
of `knomosis serve` (docs/abi.md §8.2): `ok` and the event encoded
again, or `malformed` and the reason.  The Rust indexer's decoder is
compared with it on random bytes.  It is a program of its own so that
the production kernel process answers nothing only a test asks.
-/

namespace LegalKernel.Tools.EventDecodeOracle

open LegalKernel.Encoding
open LegalKernel.Runtime

/-- Decode `frame` as one whole event. -/
def answer (frame : ByteArray) : Serve.Reply :=
  match Event.decode frame.toList with
  | .ok (event, []) => ⟨.ok, ⟨(Event.encode event).toArray⟩⟩
  | .ok (_, rest) => .text .malformed (toString (repr (DecodeError.trailingBytes rest.length)))
  | .error e => .text .malformed (toString (repr e))

/-- Answer frames until the input ends. -/
partial def loop (input output : IO.FS.Stream) : IO Unit := do
  let some head ← Serve.readExactOrEof input 4 | return
  let size := beToNat head 0 4
  let frame ← if size = 0 then pure .empty else
    match ← Serve.readExactOrEof input size with
    | some bytes => pure bytes
    | none => throw <| IO.userError "input ended after a frame's length"
  output.write (answer frame).frame
  output.flush
  loop input output

end LegalKernel.Tools.EventDecodeOracle

/-- The program. -/
def main : IO Unit := do
  LegalKernel.Tools.EventDecodeOracle.loop (← IO.getStdin) (← IO.getStdout)
