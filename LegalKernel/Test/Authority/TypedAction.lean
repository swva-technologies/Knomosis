-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Authority.TypedAction: the message a wallet signs
(`LegalKernel/Authority/TypedAction.lean`).

Whether a wallet would compute the same bytes from the type strings is
not decided here: the `signing_input.json` corpus goes to two independent
EIP-712 implementations, Foundry's (`CrossCheck/SigningInput.t.sol`) and
viem's (in Licio).
-/

import LegalKernel
import LegalKernel.Test.Framework
import LegalKernel.Test.RetiredTags
import LegalKernel.Test.Gen.Wire

namespace LegalKernel.Test.Authority.TypedActionTests

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Encoding
open LegalKernel.FaultProof
open LegalKernel.Test

/-- One generated action of every live kind. -/
def oneOfEach : List Action :=
  ((liveActionTags.mapM fun kind => Gen.wireSignedAction kind).run' 7).map (·.action)

/-- The member types a type string declares: the first word of each
    comma-separated part between its brackets. -/
def declaredTypes (s : String) : List String :=
  match (s.dropEnd 1).toString.splitOn "(" with
  | [_, members] => (members.splitOn ",").map fun m => (m.splitOn " ").headD ""
  | _ => []

/-- Whether a member may have the declared type. -/
def fits : String → TypedField → Bool
  | "uint64", .word n => n < 2 ^ 64
  | "uint256", .word _ | "bytes", .blob _ | "string", .blob _ => true
  | "bool", .word n => n < 2
  | "address", .word n => n < 2 ^ 160
  | _, _ => false

/-- A deployment id: 32 bytes. -/
def chain (n : UInt8) : ByteArray := ⟨Array.replicate 32 n⟩

/-- A transfer's message under the linked hash. -/
def base : ByteArray := signingInput (.transfer 1 10 20 30) 10 0 {} (chain 1)

/-- The suite. -/
def tests : List TestCase :=
  [ { name := "every kind declares the types of the members it has"
    , body := do
        for a in oneOfEach do
          let types := declaredTypes (typeString a)
          let fields := signedFields a 5 7 {}
          assertThat (types.length == fields.length && (types.zip fields).all fun (t, f) => fits t f)
            s!"{typeString a} does not describe its members"
    }
  , { name := "every kind has its own name"
    , body := do
        let names := oneOfEach.map typeString
        assertThat (names.eraseDups.length == liveActionTags.length) "two kinds share a type"
    }
  , { name := "a transfer reads as one"
    , body := assertEq
        "Transfer(uint64 resource,uint64 sender,uint64 recipient,uint256 amount,\
          uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
        (typeString (.transfer 1 10 20 30)) "type string"
    }
  , { name := "the message is 66 bytes and starts 0x19 0x01"
    , body := do
        assertEq 66 base.size "size"
        assertEq [0x19, 0x01] (base.toList.take 2) "prefix"
    }
  , { name := "the action, the signer, the nonce, the limits and the deployment each change it"
    , body := do
        for other in
          [ signingInput (.transfer 1 10 20 31) 10 0 {} (chain 1)
          , signingInput (.deposit 1 20 30 0) 10 0 {} (chain 1)
          , signingInput (.transfer 1 10 20 30) 11 0 {} (chain 1)
          , signingInput (.transfer 1 10 20 30) 10 1 {} (chain 1)
          , signingInput (.transfer 1 10 20 30) 10 0 { maxCharge := 5 } (chain 1)
          , signingInput (.transfer 1 10 20 30) 10 0 { lastTurn := 5 } (chain 1)
          , signingInput (.transfer 1 10 20 30) 10 0 { relayOnly := true } (chain 1)
          , signingInput (.transfer 1 10 20 30) 10 0 {} (chain 2) ] do
          assertThat (base ≠ other) "two different messages have the same bytes"
    }
  , { name := "signingInputWith_size API"
    , body := do
        let _proof : ∀ {H : ByteArray → ByteArray}, Hash32 H → ∀ (a : Action) (s : ActorId)
            (n : Nonce) (l : Limits) (d : ByteArray), (signingInputWith H a s n l d).size = 2 + d.size + 32 :=
          @signingInputWith_size
        pure ()
    }
  , { name := "signingInputWith_injective API"
    , body := do
        let _proof : ∀ {H : ByteArray → ByteArray}, Hash32 H → ∀ (a₁ a₂ : Action)
            (s₁ s₂ : ActorId) (n₁ n₂ : Nonce) (l₁ l₂ : Limits) (d₁ d₂ : ByteArray),
            Action.fieldsBounded a₁ → Action.fieldsBounded a₂ →
            n₁ < 256 ^ 8 → n₂ < 256 ^ 8 →
            CollisionFreeOn
              (signingPreimages H a₁ s₁ n₁ l₁ ++ signingPreimages H a₂ s₂ n₂ l₂) H →
            signingInputWith H a₁ s₁ n₁ l₁ d₁ = signingInputWith H a₂ s₂ n₂ l₂ d₂ →
            a₁ = a₂ ∧ s₁ = s₂ ∧ n₁ = n₂ ∧ l₁ = l₂ ∧ d₁ = d₂ :=
          @signingInputWith_injective
        pure ()
    }
  ]

end LegalKernel.Test.Authority.TypedActionTests
