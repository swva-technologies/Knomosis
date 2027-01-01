-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.FaultProof.Cell

/-!
# Knomosis.CellTag — cells by their kind

A contract branches on the number of a cell's kind, and every record has one
of its own.  So `cases` on a cell tells the kinds of records apart here.
-/

namespace LegalKernel.FaultProof

universe u in
/-- A cell is of one of the kinds. -/
@[elab_as_elim, cases_eliminator]
def CellTag.byKind {motive : CellTag → Sort u}
    (balance : ∀ r a, motive (.balance r a)) (nonce : ∀ a, motive (.nonce a))
    (registry : ∀ a, motive (.registry a)) (localPolicy : ∀ a, motive (.localPolicy a))
    (bridgeNextDeposit : motive .bridgeNextDeposit) (bridgePending : ∀ w, motive (.bridgePending w))
    (bridgeNextWdId : motive .bridgeNextWdId) (budget : ∀ a, motive (.budget a))
    (room : ∀ r, motive (.room r)) (role : ∀ r a, motive (.role r a))
    (proposal : ∀ r n, motive (.proposal r n)) (vote : ∀ r n a, motive (.vote r n a))
    (swapPool : motive .swapPool) (swapRound : ∀ n, motive (.swapRound n))
    (swapOrder : ∀ n r a, motive (.swapOrder n r a)) (juryPool : ∀ p, motive (.juryPool p))
    (juryPlace : ∀ p i, motive (.juryPlace p i)) (dealCount : ∀ a, motive (.dealCount a))
    (deal : ∀ d, motive (.deal d)) (ballot : ∀ d a, motive (.ballot d a))
    (agent : ∀ r, motive (.record (.law (.agent r)))) (allowance : ∀ r n, motive (.record (.law (.allowance r n))))
    (shares : ∀ r, motive (.record (.law (.shares r)))) (lastShare : ∀ r a, motive (.record (.law (.lastShare r a)))) : ∀ t, motive t
  | .balance r a => balance r a
  | .nonce a => nonce a
  | .registry a => registry a
  | .localPolicy a => localPolicy a
  | .bridgeNextDeposit => bridgeNextDeposit
  | .bridgePending w => bridgePending w
  | .bridgeNextWdId => bridgeNextWdId
  | .budget a => budget a
  | .record (.room r) => room r
  | .record (.role r a) => role r a
  | .record (.proposal r n) => proposal r n
  | .record (.vote r n a) => vote r n a
  | .record .swapPool => swapPool
  | .record (.swapRound n) => swapRound n
  | .record (.swapOrder n r a) => swapOrder n r a
  | .record (.juryPool p) => juryPool p
  | .record (.juryPlace p i) => juryPlace p i
  | .record (.dealCount a) => dealCount a
  | .record (.deal d) => deal d
  | .record (.ballot d a) => ballot d a
  | .record (.law (.agent r)) => agent r
  | .record (.law (.allowance r n)) => allowance r n
  | .record (.law (.shares r)) => shares r
  | .record (.law (.lastShare r a)) => lastShare r a

end LegalKernel.FaultProof
