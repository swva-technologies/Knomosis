-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Encoding.BlobSlots: rows of slots and the short form of
an action.  Sizes against the design note's table, generated round trips,
and every way a slot can be malformed.
-/

import LegalKernel.Test.Framework
import LegalKernel.Test.Gen.Wire
import LegalKernel.Test.RetiredTags
import LegalKernel.Encoding.PostedAction
import LegalKernel.Encoding.BlobOpening

namespace LegalKernel.Test.Encoding
namespace BlobSlotsTests

open LegalKernel.Encoding
open LegalKernel.Authority
open LegalKernel.Governance (segmentSlots)
open LegalKernel.Test.Gen

/-- A signature of the right length. -/
def someSig : Signature := ⟨Array.replicate wireSignatureSize 0xAA⟩

/-- A posted action with a three-byte signer, whose limits are the ones a
    wallet would sign: a price of six digits and a turn some
    time ahead. -/
def posted (a : Action) : PostedAction :=
  { action := a, signer := 2000000, sig := someSig, limits := { maxCharge := 115200, lastTurn := 90000 } }

/-- Every kind, `n` rounds of each, keeping what can be posted. -/
def generated (n seed : Nat) : List PostedAction :=
  let gen : Gen (List PostedAction) := do
    let lists ← liveActionTags.mapM fun kind => do
      pure ((← replicateGen n (wireSignedAction kind)).map projectSigned)
    pure lists.flatten
  (gen.run' seed).filter fun p =>
    decide (Action.fieldsBounded p.action) && registeredKeyFits p.action

/-- The table of `blob_da_design.md` §4.1. -/
def sizes : TestCase := {
  name := "short forms have the sizes the design note lists"
  body := do
    let eth : Nat := 10 ^ 18
    let user : ActorId := 2000000
    let rows : List (String × Action × Nat × Nat) := [
      ("transfer", .transfer 1 user 1999999 (17 * eth), 98, 1),
      ("withdraw", .withdraw 1 user (17 * eth) ⟨5, by decide⟩ 2, 116, 1),
      ("replaceKey", .replaceKey user ⟨Array.replicate 33 7⟩, 117, 1),
      ("replaceKey, disabling", .replaceKey user .empty, 84, 1),
      ("topUpActionBudget", .topUpActionBudget user 1000000, 87, 1),
      ("revokeLocalPolicy", .revokeLocalPolicy, 79, 1)]
    for (name, a, bytes, slots) in rows do
      let bs := (posted a).encode
      assertEq bytes bs.length s!"{name}: bytes"
      assertEq slots (toSlots bs).length s!"{name}: slots"
}

/-- Generated actions of every kind, posted together, come back in order. -/
def generatedRoundTrip : TestCase := {
  name := "a blob gives back generated actions of every kind"
  body := do
    let ps := generated 12 7
    assertThat (liveActionTags.all fun k => ps.any fun p => p.action.tag == k) "every kind drawn"
    let slots := blobEncode postedCodec ps 9
    assertThat (slots.all (·.length == slotContentBytes + 1)) "slot width"
    let wire := slots.map slotToElements
    assertThat (wire.all fun els => els.length == elementsPerSlot &&
      els.all fun e => e.length == 32 && e.head? == some 0) "element shape"
    assertEq ps (blobDecode postedCodec (wire.map slotOfElements)) "actions"
    assertEq slots.length (slotResults postedCodec slots).length "one result a slot"
}

/-- The largest policy, from the largest account number under the largest
    limits, takes all ten slots. -/
def largestPolicy : TestCase := {
  name := "the largest action takes the ten slots that are allowed"
  body := do
    let p : LocalPolicy :=
      { clauses := [.requireRecipientIn 1 ((List.range 109).map UInt64.ofNat)] }
    assertThat (decide (Action.fieldsBounded (.declareLocalPolicy p))) "policy inside its limit"
    let a := { posted (.declareLocalPolicy p) with signer := 0xFFFFFFFFFFFFFFFF, limits := {} }
    assertEq maxActionSlots (toSlots a.encode).length "slots"
    assertEq [a] (blobDecode postedCodec (blobEncode postedCodec [a] 3)) "round trip"
}

/-- Every malformed row does nothing at the broken slot and leaves the
    action after it alone. -/
def malformed : TestCase := {
  name := "a malformed slot does nothing and hides nothing"
  body := do
    let small := posted (.transfer 1 5 6 7)
    let long := posted (.declareLocalPolicy
      { clauses := [.requireRecipientIn 1 ((List.range 20).map UInt64.ofNat)] })
    let ls := toSlots long.encode
    let ss := toSlots small.encode
    let dec := blobDecode postedCodec
    assertEq 3 ls.length "the long action spans three slots"
    let setByte (slot : Stream) (i : Nat) (b : UInt8) := slot.set i b
    let first := ls.head!
    for b in [0, 1, 2, 4, 10, 11, 255] do
      assertEq [small] (dec (setByte first 0 b :: ls.drop 1 ++ ss)) s!"first byte {b}"
    assertEq [small] (dec (ls.take 2 ++ ss)) "a missing continuation"
    assertEq [small] (dec (first :: (ss ++ ls.drop 1))) "an action inside another one"
    assertEq [] (dec (ls.take 2)) "past the end of the row"
    assertEq [small] (dec (ls.map (fun s => setByte s 123 9) ++ ss)) "padding that is not zero"
    assertEq [] (dec [setByte ss.head! 1 200]) "a number wider than its field"
    assertEq [] (dec [setByte ss.head! 122 1]) "a stray byte in the padding"
    -- Kind 21 is a permanent hole; 233 of 256 kind bytes are nothing.
    let kindAt := 1 + (encodeShort small.signer.toNat).length + wireSignatureSize
    assertEq [] (dec [setByte ss.head! kindAt 21]) "a retired kind"
    -- One spelling: the amount 7 written in two bytes is refused.
    let loose := small.encode.take (small.encode.length - 2) ++ [2, 7, 0]
    assertEq (some small) (PostedAction.decode loose) "the reader is lenient"
    assertEq [] (dec (toSlots loose)) "the slot is not"
    -- An element with a non-zero top byte empties its slot.
    let els := slotToElements ss.head!
    assertEq [] (slotOfElements (els.set 2 ((els[2]!).set 0 1))) "a non-canonical element"
}

/-- No byte string makes a slot fail to have a result, and what is read is
    always what would be written. -/
def randomSlots : TestCase := {
  name := "mutated and random slots yield a canonical action or nothing"
  body := do
    let ps := generated 4 11
    let slots := blobEncode postedCodec ps 0
    let hits := (Gen.replicateGen 400 (do
      let i ← below slots.length
      let j ← below 124
      let b := UInt8.ofNat (← below 256)
      let row := slots.set i ((slots[i]!).set j b)
      let as := blobDecode postedCodec row
      pure (as.all fun a => (toSlots a.encode).all (row.contains ·)))).run' 3
    assertThat (hits.all id) "a result with another spelling"
    let noise := (Gen.replicateGen 64 (wireBytes 124)).run' 5
    assertEq [] (blobDecode postedCodec (noise.map (·.data.toList))) "random slots"
}

/-- The signature is checked over the bytes the signer saw. -/
def expansion : TestCase := {
  name := "a posted action expands to the signed one at the expected nonce"
  body := do
    let es : ExtendedState := advanceNonce (advanceNonce (advanceNonce ExtendedState.empty 5) 5) 5
    let st : SignedAction :=
      { action := .transfer 1 5 6 7, signer := 5, nonce := 3, sig := someSig, limits := {} }
    assertEq st.nonce (expandProjection es (projectSigned st)).nonce "nonce"
    assertEq (signingInput st.action st.signer st.nonce st.limits ⟨#[]⟩).toList
      (let e := expandProjection es (projectSigned st)
       (signingInput e.action e.signer e.nonce e.limits ⟨#[]⟩).toList) "signing input"
}

/-- A commitment that is the list itself. -/
def openList : VectorCommitment (List Stream) Unit where
  commit data := data
  verifyOpen data first values _ := values == (data.drop first).take values.length

/-- It binds, whatever openings are listed. -/
theorem openList_binding (S : List (Opening Unit)) : PositionBindingOn S openList :=
  fun _ _ h => eq_of_beq h

/-- Every segment of a batch, read from the one or two cells that cover
    it, gives what the whole batch gives.  The slot after the batch starts
    an action of somebody else, which the batch must not see. -/
def openings : TestCase := {
  name := "the cells over a segment decide its slots"
  body := do
    let ps := generated 6 13
    let used := (blobEncode postedCodec ps 0).length
    -- The batch ends inside a long action, whose rest is not the batch's.
    let long := posted (.declareLocalPolicy
      { clauses := [.requireRecipientIn 1 ((List.range 109).map UInt64.ofNat)] })
    let empty := (segmentSlots - (used + 4) % segmentSlots) % segmentSlots
    let row := blobEncode postedCodec ps empty ++ toSlots long.encode
    let size := used + empty + 4
    assertEq 0 (size % segmentSlots) "whole segments"
    let data := row.flatMap slotToElements
    let whole := slotResults postedCodec ((slotsOfElements data).take size)
    assertEq ps (whole.filterMap id) "the batch without the action it cuts"
    for j in List.range (size / 8) do
      let s := 8 * j
      let n := slotsToOpen size s 8
      let first := 64 * (elementsPerSlot * s / 64)
      let last := (elementsPerSlot * (s + n) + 63) / 64 * 64
      assertThat (last - first ≤ 128) "at most two cells"
      let values := (data.drop first).take (last - first)
      assertThat (openList.verifyOpen (openList.commit data) first values ()) "opens"
      let slots := openedSlots first values s n
      assertEq ((whole.drop s).take 8)
        ((List.range 8).map (slotResult postedCodec slots)) s!"segment {j}"
      assertThat (!openList.verifyOpen data first (values.set 3 [1]) ()) "a false opening"
    -- The theorem's hypotheses hold together: segment 0 of this batch.
    let _ : ∀ (data values : List Stream),
        openList.verifyOpen (openList.commit data) 0 values () = true →
        elementsPerSlot * (0 + slotsToOpen 16 0 8) ≤ 0 + values.length →
        elementsPerSlot * 16 ≤ data.length →
        ∀ i < 8, slotResult postedCodec (openedSlots 0 values 0 (slotsToOpen 16 0 8)) i =
          slotResult postedCodec ((slotsOfElements data).take 16) (0 + i) :=
      fun data values h hc hs => slotsAt_sound openList postedCodec data values () 0 16 0 8
        (openList_binding _) h (Nat.zero_le _) hc hs (Nat.zero_le _)
}

/-- API pins. -/
def pins : TestCase := {
  name := "blob slot API"
  body := do
    let _ : ∀ {α : Type} (c : SlotCodec α) (slots₁ slots₂ : List Stream) (s : Nat),
        (slots₁.drop s).take maxActionSlots = (slots₂.drop s).take maxActionSlots →
        slotResult c slots₁ s = slotResult c slots₂ s := @slot_result_local
    let _ : ∀ {α : Type} (c : SlotCodec α) (as : List α) (empty : Nat),
        (∀ a ∈ as, c.Writes a) → blobDecode c (blobEncode c as empty) = as :=
      @blobDecode_blobEncode
    let _ : ∀ p : PostedAction, p.fits → postedCodec.Writes p := @posted_fits_slots
    let _ : ∀ (st : SignedAction) (terms : Terms) (es : ExtendedState),
        widthGate (st.toLedger terms) es = true →
        st.sig.size = wireSignatureSize → (projectSigned st).fits := @projectSigned_fits
    let _ : ∀ (verify : PublicKey → ByteArray → Signature → Bool) (P : AuthorityPolicy)
        (deploymentId : ByteArray) (es : ExtendedState) (st : SignedAction),
        AdmissibleWith verify P deploymentId es st →
        expandProjection es (projectSigned st) = st := @expandProjection_sound
    let _ : ∀ {Com Proof α : Type} (VC : VectorCommitment Com Proof) (c : SlotCodec α)
        (data values : List Stream) (proof : Proof) (first size s k : Nat),
        PositionBindingOn [⟨data, first, values, proof⟩] VC →
        VC.verifyOpen (VC.commit data) first values proof = true →
        first ≤ elementsPerSlot * s →
        elementsPerSlot * (s + slotsToOpen size s k) ≤ first + values.length →
        elementsPerSlot * size ≤ data.length → s ≤ size →
        ∀ i < k, slotResult c (openedSlots first values s (slotsToOpen size s k)) i =
          slotResult c ((slotsOfElements data).take size) (s + i) := @slotsAt_sound
}

/-- The suite. -/
def tests : List TestCase :=
  [sizes, generatedRoundTrip, largestPolicy, malformed, randomSlots, openings,
    expansion, pins]

end BlobSlotsTests
end LegalKernel.Test.Encoding
