-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Deals
import Knomosis.StepVMRoot.Swaps

/-!
Knomosis.StepVMRoot.Agents: the cells that an action under a room's votes writes, as
`_agentWrites` derives them (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot
open LegalKernel.Encoding

variable {ctx : Env} {Q : Res → Prop} {m m' m₀ : Memory} {s : List U256}
  {f f₀ p : Nat} {cs : List (Option Raw)} {d nextWd : U256} {xs : List UInt8}
  {signer poster : Nat}

/-- What the code does first for every one of them: it reads the room. -/
local macro "agent_first" h:term "," h0:term "," b0:term : tactic => `(tactic|
  steps_lit [code 28, code 29, code 33, code 180, code 182, readFirst_enter ($h).fields $h0 $b0, pick_enter])

/-- `pause`. -/
theorem agentPause_writes {room : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) room)) (b0 : room < 2 ^ 64) :
    Writes ctx m f d xs.length signer poster nextWd 45
      [none, some (raw 27 room 0), some (raw 1 signer 0), some (raw 13 signer 0)] := fun hQ => by
  have hf := h.free
  have hlo := hf.low
  have hroom := h.room
  agent_first h, h0, b0
  refine newArray (n := 4) hf (by omega) fun m1 g1 c1 => ?_
  have k0 := Making.new g1 c1
  steps_lit [code 34, code 35, code 36, code 37]
  cell_into k0, 1, Making.item, (raw 27 room 0), [low64 b0, low64' b0, low8 (show 27 < 256 by decide), code 35] => k1
  steps_lit [code 36]
  uniform_last k1, 2, hf, h.signer => k2
  exact hQ _ _ _ k2 (by omega)

/-- `pay`. -/
theorem agentPay_writes {room n r acc : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) room)) (b0 : room < 2 ^ 64)
    (h1 : Has xs 9 (Encodable.encode (T := Nat) n)) (b1 : n < 2 ^ 64)
    (h2 : Has xs 18 (Encodable.encode (T := Nat) r)) (b2 : r < 2 ^ 64)
    (h3 : Has xs 27 (Encodable.encode (T := Nat) acc)) (b3 : acc < 2 ^ 64) :
    Writes ctx m f d xs.length signer poster nextWd 43
      [none, some (raw 0 r (0x8000000000000000 ||| room)), some (raw 0 r acc), some (raw 28 (room <<< 64 ||| n) 0),
        some (raw 1 signer 0), some (raw 13 signer 0)] := fun hQ => by
  have hf := h.free
  have hlo := hf.low
  have hroom := h.room
  have bt : 0x8000000000000000 ||| room < 2 ^ 64 := Nat.or_lt_two_pow (by omega) b0
  agent_first h, h0, b0
  refine newArray (n := 6) hf (by omega) fun m1 g1 c1 => ?_
  have k0 := Making.new g1 c1
  steps_lit [pay_enter h.fields h0 b0 h2 b2 h3 b3]
  pays_into k0, hf, b2, bt, b3, (raw 0 r (0x8000000000000000 ||| room)), (raw 0 r acc) => k2
  steps_lit [code 34, readUint9 h.fields h1 b1]
  cell_into k2, 3, Making.item, (raw 28 (room <<< 64 ||| n) 0),
    [low64 b1, low64' b1, low8 (show 28 < 256 by decide), pair_word b0 b1, code 35] => k3
  steps_lit [code 36]
  uniform_last k3, 4, hf, h.signer => k4
  exact hQ _ _ _ k4 (by omega)

/-- `trade`. -/
theorem agentTrade_writes {room n r : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) room)) (b0 : room < 2 ^ 64)
    (h1 : Has xs 9 (Encodable.encode (T := Nat) n)) (b1 : n < 2 ^ 64)
    (h2 : Has xs 18 (Encodable.encode (T := Nat) r)) (b2 : r < 2 ^ 64) :
    Writes ctx m f d xs.length signer poster nextWd 44
      [none, some (raw 0 r (0x8000000000000000 ||| room)), some (raw 0 r 3), some (raw 19 0 0), some (raw 20 n 0),
        some (raw 21 (n <<< 64 ||| r) (0x8000000000000000 ||| room)), some (raw 27 room 0),
        some (raw 1 signer 0), some (raw 13 signer 0)] := fun hQ => by
  have hf := h.free
  have hlo := hf.low
  have hroom := h.room
  have bt : 0x8000000000000000 ||| room < 2 ^ 64 := Nat.or_lt_two_pow (by omega) b0
  agent_first h, h0, b0
  refine newArray (n := 9) hf (by omega) fun m1 g1 c1 => ?_
  have k0 := Making.new g1 c1
  steps_lit [trade_enter h.fields h0 b0 h2 b2]
  pays_into k0, hf, b2, bt, (show 3 < 2 ^ 64 by decide), (raw 0 r (0x8000000000000000 ||| room)), (raw 0 r 3) => k2
  steps_lit [readUint9 h.fields h1 b1, low64 b1, low64' b1]
  refine records_enter hf k2 (by simp) b1 b2 bt (by omega) fun _ k5 => ?_
  steps_lit [code 38, code 34]
  cell_into k5, 6, Making.item, (raw 27 room 0), [low64 b0, low64' b0, low8 (show 27 < 256 by decide), code 35] => k6
  steps_lit [code 36]
  uniform_last k6, 7, hf, h.signer => k7
  exact hQ _ _ _ k7 (by omega)

/-- `claimShare`. -/
theorem claimShare_writes {room acc r : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) room)) (b0 : room < 2 ^ 64)
    (h1 : Has xs 9 (Encodable.encode (T := Nat) acc)) (b1 : acc < 2 ^ 64)
    (h2 : Has xs 18 (Encodable.encode (T := Nat) r)) (b2 : r < 2 ^ 64) :
    Writes ctx m f d xs.length signer poster nextWd 46
      [none, some (raw 0 r (0xC000000000000000 ||| room)), some (raw 0 r acc), some (raw 29 room 0),
        some (raw 30 room acc), some (raw 1 signer 0), some (raw 13 signer 0)] := fun hQ => by
  have hf := h.free
  have hlo := hf.low
  have hroom := h.room
  have ba : 0xC000000000000000 ||| room < 2 ^ 64 := Nat.or_lt_two_pow (by omega) b0
  agent_first h, h0, b0
  refine newArray (n := 7) hf (by omega) fun m1 g1 c1 => ?_
  have k0 := Making.new g1 c1
  steps_lit [claim_enter h.fields h0 b0 h2 b2 h1 b1]
  pays_into k0, hf, b2, ba, b1, (raw 0 r (0xC000000000000000 ||| room)), (raw 0 r acc) => k2
  steps_lit [code 34, code 37]
  cell_into k2, 3, Making.item, (raw 29 room 0), [low64 b0, low64' b0, low8 (show 29 < 256 by decide), code 35] => k3
  steps_lit [readUint9 h.fields h1 b1]
  cell_into k3, 4, index4, (raw 30 room acc), [low64 b1, low64' b1, low64 b0, low64' b0] => k4
  steps_lit [code 36]
  uniform_last k4, 5, hf, h.signer => k5
  exact hQ _ _ _ k5 (by omega)

/-- `returnShares`. -/
theorem returnShares_writes {room r : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) room)) (b0 : room < 2 ^ 64)
    (h1 : Has xs 9 (Encodable.encode (T := Nat) r)) (b1 : r < 2 ^ 64) :
    Writes ctx m f d xs.length signer poster nextWd 47
      [none, some (raw 0 r (0xC000000000000000 ||| room)), some (raw 0 r (0x8000000000000000 ||| room)),
        some (raw 29 room 0), some (raw 1 signer 0), some (raw 13 signer 0)] := fun hQ => by
  have hf := h.free
  have hlo := hf.low
  have hroom := h.room
  have bt : 0x8000000000000000 ||| room < 2 ^ 64 := Nat.or_lt_two_pow (by omega) b0
  have ba : 0xC000000000000000 ||| room < 2 ^ 64 := Nat.or_lt_two_pow (by omega) b0
  agent_first h, h0, b0
  refine newArray (n := 6) hf (by omega) fun m1 g1 c1 => ?_
  have k0 := Making.new g1 c1
  steps_lit [return_enter h.fields h0 b0 h1 b1]
  pays_into k0, hf, b1, ba, bt, (raw 0 r (0xC000000000000000 ||| room)), (raw 0 r (0x8000000000000000 ||| room)) => k2
  steps_lit [code 34, code 37]
  cell_into k2, 3, Making.item, (raw 29 room 0), [low64 b0, low64' b0, low8 (show 29 < 256 by decide), code 35] => k3
  steps_lit [code 36]
  uniform_last k3, 4, hf, h.signer => k4
  exact hQ _ _ _ k4 (by omega)

end Knomosis.StepVMRoot
