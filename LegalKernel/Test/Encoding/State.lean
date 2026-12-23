-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Encoding.State — Phase-4 WU 4.5 / WU 4.6 / WU 4.7
tests for the `State` and `ExtendedState` encoders.
-/

import LegalKernel.Test.Framework
import LegalKernel.Encoding.State

namespace LegalKernel.Test.Encoding
namespace StateTests

open LegalKernel.Encoding
open LegalKernel.Authority

/-- Encoding the empty state produces a known fixed byte sequence
    (one CBE map head with count 0 = 9 bytes). -/
def emptyStateBytes : TestCase := {
  name := "encode empty state has 9-byte head"
  body := do
    let s : LegalKernel.State := { balances := ∅ }
    let bytes := Encodable.encode (T := LegalKernel.State) s
    -- One outer map head with count 0 = 9 bytes.
    assertEq (9 : Nat) bytes.length "empty state encoding length"
}

/-- Determinism: encoding a state twice produces the same bytes. -/
def stateEncodeDeterministic : TestCase := {
  name := "state encode is deterministic"
  body := do
    let s : LegalKernel.State :=
      LegalKernel.setBalance ({ balances := ∅ }) 1 2 100
    let bytes1 := Encodable.encode (T := LegalKernel.State) s
    let bytes2 := Encodable.encode (T := LegalKernel.State) s
    assertEq bytes1.length bytes2.length "encoded lengths"
    if bytes1 == bytes2 then pure () else throw <| IO.userError "non-deterministic"
}

/-- Determinism across insertion order: two states built from
    different insert sequences but with the same final extensional
    content should produce the same bytes (because TreeMap maintains
    canonical RB shape under TransCmp).  Note: this property holds
    structurally for TreeMap, not just extensionally. -/
def stateEncodeOrderInvariant : TestCase := {
  name := "state encoding is order-invariant"
  body := do
    let s1 : LegalKernel.State :=
      LegalKernel.setBalance
        (LegalKernel.setBalance ({ balances := ∅ }) 1 2 100)
        1 3 200
    let s2 : LegalKernel.State :=
      LegalKernel.setBalance
        (LegalKernel.setBalance ({ balances := ∅ }) 1 3 200)
        1 2 100
    let bytes1 := Encodable.encode (T := LegalKernel.State) s1
    let bytes2 := Encodable.encode (T := LegalKernel.State) s2
    if bytes1 == bytes2 then pure ()
    else throw <| IO.userError "different insertion orders produced different bytes"
}

/-- Term-level API check: `balanceMap_encode_deterministic_of_equiv`. -/
def balanceMapEquivAPI : TestCase := {
  name := "balanceMap_encode_deterministic_of_equiv API stability"
  body := do
    let _proof : ∀ (bm₁ bm₂ : LegalKernel.BalanceMap), bm₁.Equiv bm₂ →
      BalanceMap.encode bm₁ = BalanceMap.encode bm₂ :=
      balanceMap_encode_deterministic_of_equiv
    pure ()
}

/-- Real round-trip: encode then decode a non-empty state, verify
    the decoded state agrees with the original at every probed
    `(resource, actor)` cell. -/
def stateRoundtripGetBalance : TestCase := {
  name := "state encode-then-decode preserves getBalance"
  body := do
    let s : LegalKernel.State :=
      LegalKernel.setBalance
        (LegalKernel.setBalance ({ balances := ∅ }) 1 2 100)
        2 3 200
    let bytes := Encodable.encode (T := LegalKernel.State) s
    match Encodable.decode (T := LegalKernel.State) bytes with
    | .ok (s', rest) =>
      assertEq (0 : Nat) rest.length "no residual"
      assertEq (LegalKernel.getBalance s 1 2) (LegalKernel.getBalance s' 1 2) "(1,2)"
      assertEq (LegalKernel.getBalance s 2 3) (LegalKernel.getBalance s' 2 3) "(2,3)"
      assertEq (LegalKernel.getBalance s 1 3) (LegalKernel.getBalance s' 1 3) "(1,3)"
      assertEq (LegalKernel.getBalance s 5 5) (LegalKernel.getBalance s' 5 5) "(5,5)"
    | .error e => throw <| IO.userError s!"State round-trip decode failed: {repr e}"
}

/-- Empty-state round-trip: ensures the trivial path also works. -/
def emptyStateRoundtrip : TestCase := {
  name := "empty state encode-then-decode is empty state"
  body := do
    let s : LegalKernel.State := { balances := ∅ }
    let bytes := Encodable.encode (T := LegalKernel.State) s
    match Encodable.decode (T := LegalKernel.State) bytes with
    | .ok (s', rest) =>
      assertEq (0 : Nat) rest.length "no residual"
      assertEq (0 : Amount) (LegalKernel.getBalance s' 0 0) "default balance"
    | .error e => throw <| IO.userError s!"Empty State round-trip failed: {repr e}"
}

/-- ExtendedState round-trip: verify base, nonces, and registry all
    survive an encode-then-decode pass. -/
def extendedStateRoundtrip : TestCase := {
  name := "ExtendedState encode-then-decode preserves fields"
  body := do
    let pk : PublicKey := ⟨#[0x11, 0x22, 0x33]⟩
    let es : ExtendedState :=
      { base    := LegalKernel.setBalance ({ balances := ∅ }) 1 2 100
      , nonces  := { next := (∅ : Std.TreeMap _ _ _).insert 5 7 }
      , registry := KeyRegistry.empty.register 5 pk }
    let bytes := Encodable.encode (T := ExtendedState) es
    match Encodable.decode (T := ExtendedState) bytes with
    | .ok (es', rest) =>
      assertEq (0 : Nat) rest.length "no residual"
      assertEq (LegalKernel.getBalance es.base 1 2) (LegalKernel.getBalance es'.base 1 2)
        "base balance"
      assertEq (expectsNonce es 5) (expectsNonce es' 5) "nonce for actor 5"
      assertEq (es.registry.lookup 5).isSome (es'.registry.lookup 5).isSome
        "registry lookup for actor 5"
    | .error e => throw <| IO.userError s!"ExtendedState round-trip failed: {repr e}"
}

/-! ## Canonicality enforcement (§8.8.6)

The decoder must reject *non-canonical* CBE map encodings — those
with unsorted or duplicate keys.  Without these rejections an
attacker could forge an alternative-but-equally-valid encoding of
the same logical state with a different signature input. -/

/-- Decoder rejects unsorted-key map. -/
def decoderRejectsUnsortedKeys : TestCase := {
  name := "decoder rejects unsorted-key map (canonicality)"
  body := do
    -- Build a CBE map manually with keys 5, 3 (unsorted).  Keys ride
    -- the 9-byte uint head, balances the 33-byte amount head.
    let mapHead := cborHeadEncode cbeTagMap 2
    let key5 := cborHeadEncode cbeTagUint 5
    let val100 := encodeAmount 100
    let key3 := cborHeadEncode cbeTagUint 3
    let val200 := encodeAmount 200
    let unsorted := mapHead ++ key5 ++ val100 ++ key3 ++ val200
    match BalanceMap.decode unsorted with
    | .ok _ =>
      throw <| IO.userError "BUG: decoder accepted unsorted-key map"
    | .error _ => pure ()
}

/-- Decoder rejects duplicate-key map. -/
def decoderRejectsDuplicateKeys : TestCase := {
  name := "decoder rejects duplicate-key map (canonicality)"
  body := do
    let mapHead := cborHeadEncode cbeTagMap 2
    let key5 := cborHeadEncode cbeTagUint 5
    let val100 := encodeAmount 100
    let val200 := encodeAmount 200
    let dup := mapHead ++ key5 ++ val100 ++ key5 ++ val200
    match BalanceMap.decode dup with
    | .ok _ =>
      throw <| IO.userError "BUG: decoder accepted duplicate-key map"
    | .error _ => pure ()
}

/-- Decoder accepts a canonical (sorted, distinct) map.  Sanity
    check that the canonicality enforcement doesn't reject valid
    inputs. -/
def decoderAcceptsCanonicalMap : TestCase := {
  name := "decoder accepts canonical (sorted, distinct) map"
  body := do
    let mapHead := cborHeadEncode cbeTagMap 2
    let key3 := cborHeadEncode cbeTagUint 3
    let val200 := encodeAmount 200
    let key5 := cborHeadEncode cbeTagUint 5
    let val100 := encodeAmount 100
    let canonical := mapHead ++ key3 ++ val200 ++ key5 ++ val100
    match BalanceMap.decode canonical with
    | .ok (bm, rest) =>
      assertEq (0 : Nat) rest.length "no residual"
      assertEq (200 : Amount) (bm[(3 : ActorId)]?.getD 0) "actor 3 balance"
      assertEq (100 : Amount) (bm[(5 : ActorId)]?.getD 0) "actor 5 balance"
    | .error e => throw <| IO.userError s!"Canonical map rejected: {repr e}"
}

/-- Decoder rejects a balance written on the narrow 9-byte uint head.

    The head byte is what separates a balance from an identifier, and
    the separation is load-bearing: the narrow head truncates modulo
    `2^64`, which a wei-denominated balance crosses at ~18.45 ETH.  A
    decoder that accepted either width would let a peer re-encode the
    same logical balance two ways, and a balance cell commits to
    exactly these bytes — so the state root would stop binding the ledger.
    Fail closed on the tag instead. -/
def decoderRejectsNarrowHeadBalance : TestCase := {
  name := "decoder rejects a balance on the narrow uint head"
  body := do
    let mapHead := cborHeadEncode cbeTagMap 1
    let key3 := cborHeadEncode cbeTagUint 3
    -- Deliberately the WRONG head for a value slot.
    let narrowVal := cborHeadEncode cbeTagUint 200
    match BalanceMap.decode (mapHead ++ key3 ++ narrowVal) with
    | .ok _ =>
      throw <| IO.userError "BUG: decoder accepted a narrow-head balance"
    | .error _ => pure ()
}

/-- A balance at `2^64` round-trips.  The exact value the narrow head
    truncated to zero, and the reason the wide head exists: two states
    whose balances differ by `2^64` used to encode to identical bytes
    and therefore to one L1 state root. -/
def decoderRoundtripsBalanceAtNarrowOverflow : TestCase := {
  name := "balance at 2^64 round-trips through the amount head"
  body := do
    let big : Amount := 2 ^ 64
    let bm : BalanceMap := (∅ : BalanceMap).insert (3 : ActorId) big
    match BalanceMap.decode (BalanceMap.encode bm) with
    | .ok (bm', rest) =>
      assertEq (0 : Nat) rest.length "no residual"
      assertEq big (bm'[(3 : ActorId)]?.getD 0) "actor 3 balance at 2^64"
    | .error e => throw <| IO.userError s!"2^64 balance rejected: {repr e}"
}

/-- Two balances differing by exactly `2^64` must encode to distinct
    bytes.  This is the direct inversion of the defect: under the
    narrow head these two states produced byte-identical encodings,
    so one commitment stood for both. -/
def encoderSeparatesBalancesDifferingByNarrowModulus : TestCase := {
  name := "balances differing by 2^64 encode distinctly"
  body := do
    let bmLo : BalanceMap := (∅ : BalanceMap).insert (7 : ActorId) (100 : Amount)
    let bmHi : BalanceMap := (∅ : BalanceMap).insert (7 : ActorId) (100 + 2 ^ 64 : Amount)
    let eLo := BalanceMap.encode bmLo
    let eHi := BalanceMap.encode bmHi
    assertEq eLo.length eHi.length "same width"
    assert (eLo != eHi) "BUG: balances differing by 2^64 collided on the encoder"
}

/-- Encode-decode-encode idempotence: encoding a state, decoding it,
    and re-encoding the result must produce the original bytes.
    This is the operational form of the §8.8.3 canonicality
    requirement: the canonical bytes are a *fixed point* of the
    encode-after-decode operation. -/
def stateEncodeDecodeEncodeIdempotent : TestCase := {
  name := "encode-decode-encode is idempotent"
  body := do
    let s : LegalKernel.State :=
      LegalKernel.setBalance
        (LegalKernel.setBalance
          (LegalKernel.setBalance ({ balances := ∅ }) 1 2 100)
          2 3 200)
        1 7 999
    let bytes1 := Encodable.encode (T := LegalKernel.State) s
    match Encodable.decode (T := LegalKernel.State) bytes1 with
    | .ok (s', _) =>
      let bytes2 := Encodable.encode (T := LegalKernel.State) s'
      if bytes1 == bytes2 then pure ()
      else throw <| IO.userError "encode-decode-encode produced different bytes"
    | .error e => throw <| IO.userError s!"intermediate decode failed: {repr e}"
}

/-! ## Workstream LP / LP.3 — ExtendedState with non-empty localPolicies -/

/-- `ExtendedState` round-trip with non-empty `localPolicies`: a
    declared policy survives encode-then-decode at the
    `LocalPolicies.lookup` level. -/
def extendedStateLocalPoliciesRoundtrip : TestCase := {
  name := "ExtendedState round-trip preserves declared policy"
  body := do
    let p : Authority.LocalPolicy :=
      { clauses := [.denyTags [0], .capAmount 1 100] }
    let lp := Authority.LocalPolicies.empty.declare 1 p
    let es : Authority.ExtendedState :=
      { base := emptyState
      , nonces := Authority.NonceState.empty
      , registry := Authority.KeyRegistry.empty
      , localPolicies := lp }
    let bytes := Encodable.encode (T := Authority.ExtendedState) es
    match Encodable.decode (T := Authority.ExtendedState) bytes with
    | .ok (es', _) =>
      assertEq p (es'.localPolicies.lookup 1) "policy survives encode/decode"
    | .error e =>
      throw <| IO.userError s!"ExtendedState decode failed: {repr e}"
}

/-- `ExtendedState` with multiple declared policies (different
    actors) round-trips correctly. -/
def extendedStateMultiActorPoliciesRoundtrip : TestCase := {
  name := "ExtendedState round-trip preserves multi-actor policies"
  body := do
    let p₁ : Authority.LocalPolicy := { clauses := [.denyTags [0]] }
    let p₂ : Authority.LocalPolicy := { clauses := [.denyTags [1]] }
    let p₃ : Authority.LocalPolicy := { clauses := [.capAmount 1 50] }
    let lp := ((Authority.LocalPolicies.empty.declare 1 p₁).declare 2 p₂).declare 3 p₃
    let es : Authority.ExtendedState :=
      { base := emptyState
      , nonces := Authority.NonceState.empty
      , registry := Authority.KeyRegistry.empty
      , localPolicies := lp }
    let bytes := Encodable.encode (T := Authority.ExtendedState) es
    match Encodable.decode (T := Authority.ExtendedState) bytes with
    | .ok (es', _) =>
      assertEq p₁ (es'.localPolicies.lookup 1) "actor 1 policy"
      assertEq p₂ (es'.localPolicies.lookup 2) "actor 2 policy"
      assertEq p₃ (es'.localPolicies.lookup 3) "actor 3 policy"
      assertEq Authority.LocalPolicy.empty (es'.localPolicies.lookup 4)
        "unmapped actor returns empty"
    | .error e =>
      throw <| IO.userError s!"ExtendedState decode failed: {repr e}"
}

/-- `ExtendedState.encode` is deterministic: equal states produce
    equal bytes (regression for LP.3's 5-segment encoding). -/
def extendedStateLPDeterministic : TestCase := {
  name := "ExtendedState encode is deterministic with localPolicies"
  body := do
    let p : Authority.LocalPolicy := { clauses := [.denyTags [0]] }
    let lp := Authority.LocalPolicies.empty.declare 1 p
    let es : Authority.ExtendedState :=
      { base := emptyState
      , nonces := Authority.NonceState.empty
      , registry := Authority.KeyRegistry.empty
      , localPolicies := lp }
    let b1 := Encodable.encode (T := Authority.ExtendedState) es
    let b2 := Encodable.encode (T := Authority.ExtendedState) es
    if b1 == b2 then pure ()
    else throw <| IO.userError "encoding non-deterministic"
}

/-! ## Budgets and the action cost -/

/-- `ExtendedState` round-trip preserves the budgets and the action
    cost. -/
def extendedStateBudgetFieldsRoundtrip : TestCase := {
  name := "ExtendedState round-trip preserves budgets and actionCost"
  body := do
    let es : Authority.ExtendedState :=
      { ExtendedState.empty with budgets := BudgetState.empty.credit 7 42, actionCost := 3 }
    match Encodable.decode (T := Authority.ExtendedState) (Encodable.encode es) with
    | .ok (es', _) =>
      assertEq (expected := 42) (actual := es'.budgets.balance 7) "budget survives"
      assertEq (expected := 3) (actual := es'.actionCost) "actionCost survives"
    | .error e => throw <| IO.userError s!"decode failed: {repr e}"
}

/-- States differing only in one budget or only in the action cost
    encode differently. -/
def extendedStateEncodeSensitiveToBudgetFields : TestCase := {
  name := "ExtendedState.encode is sensitive to budgets and actionCost"
  body := do
    let base := ExtendedState.empty
    let bytes := Encodable.encode (T := Authority.ExtendedState)
    assert (bytes base ≠ bytes { base with actionCost := 2 }) "actionCost must be encoded"
    assert (bytes base ≠ bytes { base with budgets := BudgetState.empty.credit 42 3 })
      "budgets must be encoded"
}

/-- `BudgetState` orders its keys unsigned, which the canonical map
    encoding relies on.  The `2^63` boundary is where a signed
    comparison would differ. -/
def budgetsLargeKeyOrdering : TestCase := {
  name := "BudgetState orders UInt64 keys unsigned-ascending"
  body := do
    let budgets := (BudgetState.empty.credit 9223372036854775808 1).credit 1 1
    assertEq [(1 : ActorId), (9223372036854775808 : ActorId)] (budgets.toList.map (·.1))
      "BudgetState.toList must order UInt64 keys unsigned-ascending"
}

/-- A snapshot of a deployment with 300,000 accounts loads: the map
    decoder's stack does not grow with the map. -/
def decoderReadsLargeMap : TestCase := {
  name := "map decoder reads 300,000 pairs"
  body := do
    let pairs := (List.range 300000).map fun i => (i, i)
    match decodeMap (K := Nat) (V := Nat) (encodeSortedPairs pairs) with
    | .ok (decoded, rest) =>
      assert (decoded == pairs) "the pairs read back"
      assert rest.isEmpty "nothing is left"
    | .error e => throw <| IO.userError s!"{repr e}"
}

/-- All tests. -/
def tests : List TestCase :=
  [decoderReadsLargeMap, emptyStateBytes, emptyStateRoundtrip, stateEncodeDeterministic,
   stateEncodeOrderInvariant, stateRoundtripGetBalance, extendedStateRoundtrip,
   decoderRejectsUnsortedKeys, decoderRejectsDuplicateKeys, decoderAcceptsCanonicalMap,
   decoderRejectsNarrowHeadBalance, decoderRoundtripsBalanceAtNarrowOverflow,
   encoderSeparatesBalancesDifferingByNarrowModulus,
   stateEncodeDecodeEncodeIdempotent,
   balanceMapEquivAPI,
   -- LP.3:
   extendedStateLocalPoliciesRoundtrip,
   extendedStateMultiActorPoliciesRoundtrip,
   extendedStateLPDeterministic,
   extendedStateBudgetFieldsRoundtrip,
   extendedStateEncodeSensitiveToBudgetFields,
   budgetsLargeKeyOrdering]

end StateTests
end LegalKernel.Test.Encoding
