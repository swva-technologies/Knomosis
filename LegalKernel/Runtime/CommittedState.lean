-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Runtime.CommittedState: a state kept with the tree of its
cells (Genesis Plan §8.7, §15; remediation plan RX.5a).

The hash a log entry records for its post-state is the state root the
sequencer publishes, `commitExtendedState`.  The runtime and the replay
keep the state's tree beside the state, so the root of each entry costs
the cells its action writes and not the size of the state.

This module is non-TCB.
-/

import LegalKernel.FaultProof.StateTree
import LegalKernel.Runtime.Hash

namespace LegalKernel
namespace Runtime

open LegalKernel.Authority
open LegalKernel.FaultProof

/-- A state and the tree of its cells.  Built by `CommittedState.of` and
    stepped by `CommittedState.advance`; `CommittedState.advance_of` says
    the tree stays the state's own. -/
structure CommittedState where
  /-- The state. -/
  state : ExtendedState
  /-- The tree of the state's cells. -/
  tree  : SmtTree

/-- A state with its tree, built from every cell. -/
def CommittedState.of (es : ExtendedState) : CommittedState :=
  ⟨es, stateTree hashBytes es⟩

/-- The state root. -/
def CommittedState.root (cs : CommittedState) : ContentHash := cs.tree.hash

/-- The post-state `es'` of `st`, its tree updated in the cells `st`
    writes. -/
def CommittedState.advance (cs : CommittedState) (es' : ExtendedState) (st : SignedAction) :
    CommittedState :=
  ⟨es', stepTree hashBytes cs.state es' st cs.tree⟩

/-- The root is the published one. -/
theorem CommittedState.root_of (es : ExtendedState) :
    (CommittedState.of es).root = commitExtendedState es :=
  hash_stateTree hashBytes_size es

/-- The cells `st` writes in `es` and the cells `es` holds have distinct
    keys: no hash collision among the keys one step touches. -/
def StepKeysDistinct (es : ExtendedState) (st : SignedAction) : Prop :=
  KeyInjectiveOn hashBytes (st.action.writeCellsAt es st.signer ++ stateCellTags es)

/-- Advancing a state's own tree gives the post-state's own tree. -/
theorem CommittedState.advance_of (es : ExtendedState) (st : SignedAction) (idx : Nat)
    (h_keys : StepKeysDistinct es st) :
    (CommittedState.of es).advance (stepFunction es st idx) st = .of (stepFunction es st idx) :=
  congrArg (CommittedState.mk _) (stepTree_stateTree hashBytes_size es st idx h_keys)

end Runtime
end LegalKernel
