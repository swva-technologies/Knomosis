-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Bridge.CrossCheck.PolicyTable — cross-stack corpus
for the policy-table encoding and hash (remediation plan PT.3).

A deployment's policy table is committed to by its hash, and the L1
checks admissions against the table it decodes (AD.6), so Lean, Rust
and Solidity must agree on the bytes, on what they refuse, and on the
hash.  The corpus `policy_table.json` carries:

  * `tables`: for each canonical table, its fields, `encodingHex`
    (hash independent) and `hashHex` (`PolicyTable.hash`, keccak only);
  * `rejects`: byte strings every decoder must refuse, one per way a
    table can fail to be canonical.

Consumers: `runtime/knomosis-l1-ingest/tests/cross_stack_policy_table.rs`
and `solidity/test/CrossCheck/PolicyTable.t.sol`.
-/

import LegalKernel.Bridge.HashAdaptor
import LegalKernel.Bridge.PolicyTables
import LegalKernel.Encoding.PolicyTable
import LegalKernel.Test.Bridge.CrossCheck.Framework
import LegalKernel.Test.Framework

namespace LegalKernel.Test.Bridge.CrossCheck

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Encoding
open LegalKernel.Test

namespace PolicyTableCorpus

/-- A table using every grant feature, rows ascending. -/
def fullTable : PolicyTable where
  rows := [ { signer := 1
            , rule := { grants := [ { kind := 0, resources := some [0, 1], selfBound := true
                                    , counterparties := some [2]
                                    , amountCaps := [(0, 100), (1, 50)] }
                                  , { kind := 25, counterparties := some [] } ]
                      , otherKinds := false } }
          , { signer := 7
            , rule := { grants := [{ kind := 1, resources := some [9] }, { kind := 2 }]
                      , otherKinds := false } }
          , { signer := 0xFFFFFFFFFFFFFFFF, rule := .deny } ]
  default := { grants := [{ kind := 25, selfBound := true, counterparties := some [3] }]
             , otherKinds := true }
  faultProofOnly := true

/-- A one-row table with `scope` resources and `caps` amount caps, to
    reach a chosen encoded size: 117 bytes, 9 per resource and 42 per
    cap. -/
def sizedTable (scope caps : Nat) : PolicyTable :=
  { rows := [{ signer := 1,
               rule := { grants := [{ kind := 0
                                    , resources := some ((List.range scope).map Nat.toUInt64)
                                    , amountCaps := (List.range caps).map (·.toUInt64, 1) }]
                       , otherKinds := false } }]
    default := .allowAll }

/-- The canonical corpus tables, with names. -/
def corpusTables : List (String × PolicyTable) :=
  [ ("unrestricted", unrestrictedTable)
  , ("gasPool", gasPoolTable 1000000000000000000 25)
  , ("gasPoolWideCaps", gasPoolTable (2 ^ 255) (2 ^ 256 - 1))
  , ("ammReserve", ammReserveTable)
  , ("full", fullTable)
  , ("largest", sizedTable 205 2)
  , ("emptyDeny", { rows := [], default := .deny })
  , ("deploymentAmm", deploymentTable none (some {}))
  , ("deploymentGasPoolAmm",
      deploymentTable (some { maxDrainPerActionEth := 1000000000000000000
                            , maxDrainPerActionBold := 25 }) (some {}))
  , ("binary", Bridge.binaryTable none none)
  , ("binaryGasPoolAmm",
      Bridge.binaryTable (some { maxDrainPerActionEth := 1000000000000000000
                               , maxDrainPerActionBold := 25 }) (some {})) ]

/-- The bytes of a table with arbitrary rows and default. -/
def rawTable (rows : List PolicyRow) (default : PolicyRule := .allowAll)
    (faultProofOnly : Bool := false) : ByteArray :=
  ⟨(PolicyTable.encode { rows, default, faultProofOnly }).toArray⟩

/-- A one-row table whose row holds the given grants. -/
def rawGrants (grants : List KindGrant) : ByteArray :=
  rawTable [{ signer := 1, rule := { grants, otherKinds := false } }]

/-- Byte strings every decoder must refuse, with the reason. -/
def rejects : List (String × ByteArray) :=
  [ ("rows not ascending",
      rawTable [{ signer := 2, rule := .deny }, { signer := 1, rule := .deny }])
  , ("duplicate signer",
      rawTable [{ signer := 1, rule := .deny }, { signer := 1, rule := .allowAll }])
  , ("grants not ascending", rawGrants [{ kind := 1 }, { kind := 0 }])
  , ("duplicate kind", rawGrants [{ kind := 0 }, { kind := 0, selfBound := true }])
  , ("default grants not ascending",
      rawTable [] { grants := [{ kind := 3 }, { kind := 2 }], otherKinds := true })
  , ("resources not ascending", rawGrants [{ kind := 0, resources := some [1, 0] }])
  , ("counterparties not ascending",
      rawGrants [{ kind := 0, counterparties := some [5, 5] }])
  , ("caps not ascending", rawGrants [{ kind := 0, amountCaps := [(1, 1), (0, 1)] }])
  , ("bool out of range",
      ⟨(Encodable.encode (T := List PolicyRow) [] ++ cborHeadEncode cbeTagArray 0 ++
        cborHeadEncode cbeTagUint 2 ++ Encodable.encode (T := Bool) false).toArray⟩)
  , ("option of length two",
      ⟨(cborHeadEncode cbeTagArray 1 ++ Encodable.encode (T := UInt64) 1 ++
        cborHeadEncode cbeTagArray 1 ++ Encodable.encode (T := Nat) 0 ++
        cborHeadEncode cbeTagArray 2 ++ cborHeadEncode cbeTagArray 0 ++
        cborHeadEncode cbeTagArray 0 ++ Encodable.encode (T := Bool) false ++
        cborHeadEncode cbeTagArray 0 ++ cborHeadEncode cbeTagArray 0 ++
        Encodable.encode (T := Bool) false ++
        cborHeadEncode cbeTagArray 0 ++ Encodable.encode (T := Bool) true ++
        Encodable.encode (T := Bool) false).toArray⟩)
  , ("cap in a uint head",
      ⟨(cborHeadEncode cbeTagArray 1 ++ Encodable.encode (T := UInt64) 1 ++
        cborHeadEncode cbeTagArray 1 ++ Encodable.encode (T := Nat) 0 ++
        cborHeadEncode cbeTagArray 0 ++ Encodable.encode (T := Bool) false ++
        cborHeadEncode cbeTagArray 0 ++
        cborHeadEncode cbeTagArray 1 ++ Encodable.encode (T := UInt64) 0 ++
        Encodable.encode (T := Nat) 5 ++
        Encodable.encode (T := Bool) false ++
        cborHeadEncode cbeTagArray 0 ++ Encodable.encode (T := Bool) true ++
        Encodable.encode (T := Bool) false).toArray⟩)
  , ("over the size limit", PolicyTable.encodeAsBytes (sizedTable 210 1))
  , ("trailing byte",
      ⟨(PolicyTable.encode unrestrictedTable ++ [0]).toArray⟩)
  , ("truncated",
      ⟨(PolicyTable.encode fullTable).dropLast.toArray⟩) ]

/-- Decode a complete byte string as a table. -/
def decodeAll (bs : ByteArray) : Except DecodeError PolicyTable :=
  Encodable.decodeAllBytes (T := PolicyTable) bs

/-- A JSON list of resource or actor ids. -/
def idsJson (xs : List UInt64) : Json := .arr (xs.map fun x => .str (toString x))

/-- An optional id list as JSON (`null` for `none`). -/
def optIdsJson : Option (List UInt64) → Json
  | some xs => idsJson xs
  | none => .null

/-- One grant as JSON. -/
def grantJson (g : KindGrant) : Json :=
  .obj
    [ ("kind",           .num g.kind)
    , ("resources",      optIdsJson g.resources)
    , ("selfBound",      .bool g.selfBound)
    , ("counterparties", optIdsJson g.counterparties)
    , ("amountCaps",     .arr (g.amountCaps.map fun c =>
                            .obj [("resource", .str (toString c.1)),
                                  ("cap", .str (toString c.2))])) ]

/-- One rule as JSON. -/
def ruleJson (rule : PolicyRule) : Json :=
  .obj [("grants", .arr (rule.grants.map grantJson)), ("otherKinds", .bool rule.otherKinds)]

/-- One canonical table as JSON. -/
def tableJson (name : String) (t : PolicyTable) : Json :=
  .obj
    [ ("name",           .str name)
    , ("rows",           .arr (t.rows.map fun row =>
                            .obj [("signer", .str (toString row.signer)),
                                  ("rule", ruleJson row.rule)]))
    , ("default",        ruleJson t.default)
    , ("faultProofOnly", .bool t.faultProofOnly)
    , ("encodingHex",    .str (hexFromBytes (PolicyTable.encodeAsBytes t)))
    , ("hashHex",        .str (hexFromBytes (PolicyTable.hash t))) ]

/-- The full fixture. -/
def encodeFixture : Json :=
  .obj
    [ ("identifier",        .str "knomosis/policy-table/v1")
    , ("isKeccak256Linked", .bool isKeccak256Linked)
    , ("hashIdentifier",    .str (Runtime.hashImplementationIdentifier ()))
    , ("domainHex",         .str (hexFromBytes policyTableDomain))
    , ("tableCount",        .num corpusTables.length)
    , ("rejectCount",       .num rejects.length)
    , ("tables",            .arr (corpusTables.map fun (n, t) => tableJson n t))
    , ("rejects",           .arr (rejects.map fun (why, bs) =>
                               .obj [("reason", .str why), ("bytesHex", .str (hexFromBytes bs))])) ]

/-- The fixture file name. -/
def fixtureName : String := "policy_table.json"

/-- Tests. -/
def tests : List TestCase :=
  [ { name := "policy-table: every corpus table is canonical"
    , body := do
        for (n, t) in corpusTables do
          assert (PolicyTable.isCanonical t) s!"{n} canonical"
    }
  , { name := "policy-table: every corpus table round-trips"
    , body := do
        for (n, t) in corpusTables do
          match decodeAll (PolicyTable.encodeAsBytes t) with
          | .ok t' => assert (PolicyTable.encode t' == PolicyTable.encode t) s!"{n} round-trip"
          | .error e => throw <| IO.userError s!"{n} failed to decode: {repr e}"
    }
  , { name := "policy-table: the size cases sit on either side of the limit"
    , body := do
        assertEq (expected := 2046) (actual := (PolicyTable.encode (sizedTable 205 2)).length)
          "largest"
        assertEq (expected := 2049) (actual := (PolicyTable.encode (sizedTable 210 1)).length)
          "over the limit"
    }
  , { name := "policy-table: every reject is refused"
    , body := do
        for (why, bs) in rejects do
          match decodeAll bs with
          | .ok _ => throw <| IO.userError s!"decoder accepted a reject: {why}"
          | .error _ => pure ()
    }
  , { name := "policy-table: distinct corpus tables encode distinctly"
    , body := do
        let encs := corpusTables.map fun (n, t) => (n, (PolicyTable.encode t))
        let rec check : List (String × Stream) → IO Unit
          | [] => pure ()
          | (n, e) :: rest => do
            for (n', e') in rest do
              assert (e != e') s!"{n} and {n'} share an encoding"
            check rest
        check encs
    }
  , { name := "policy-table: hash is 32 bytes"
    , body := do
        for (n, t) in corpusTables do
          assertEq (expected := 32) (actual := (PolicyTable.hash t).size) s!"{n} hash width"
    }
  , { name := "policy-table: API pins"
    , body := do
        let _ : ∀ (t : PolicyTable) (rest : Encoding.Stream), PolicyTable.isCanonical t = true →
            PolicyTable.decode (PolicyTable.encode t ++ rest) = .ok (t, rest) :=
          @PolicyTable.decode_encode
        let _ : ∀ (t₁ t₂ : PolicyTable), PolicyTable.isCanonical t₁ = true →
            PolicyTable.isCanonical t₂ = true →
            PolicyTable.encode t₁ = PolicyTable.encode t₂ → t₁ = t₂ :=
          @PolicyTable.encode_injective
        let _ : ∀ (s rest : Encoding.Stream) (t : PolicyTable),
            PolicyTable.decode s = .ok (t, rest) → PolicyTable.isCanonical t = true :=
          @PolicyTable.isCanonical_of_decode
        let _ : ∀ (t : PolicyTable), PolicyTable.isCanonical t = true → t.WellFormed :=
          @PolicyTable.wellFormed_of_isCanonical
        pure ()
    }
  , { name := "policy-table: write policy_table.json fixture file"
    , body := writeHashDependentFixture fixtureName encodeFixture.encode
    }
  ]

end PolicyTableCorpus

end LegalKernel.Test.Bridge.CrossCheck
