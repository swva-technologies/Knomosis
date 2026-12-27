<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->
# Deals and juries: design (JL.0)

Remediation-plan unit JL.0 (`docs/planning/remediation_plan.md` §12.5).

**Status: approved by the owner on 2026-12-27, the points of section 11 and
the nine statements of `docs/planning/statements/sp5.md` included.  Built the
same day (JL.1 to JL.4), before the testnet by the owner's decision.**

## 1. In one paragraph

A deal is a record on the ledger: who pays, who is paid, how much, which
jury pool decides if they disagree, and what the split is if nobody does.
The money waits in an account that has no key.  Most deals end when one side
closes them in the other's favour.  Otherwise each side files one split, and
three people drawn by Ethereum's randomness pick one of the two.  The side
whose split they reject pays them.  It may appeal once, to seven others.
Whatever anybody does or fails to do, the deal ends at a known time.

## 2. Decisions

| Question | Rule |
|---|---|
| Jurors | 3; the majority decides |
| What they decide | Which of the two offers applies, nothing in between |
| Their pay | 10% together, paid by the side they reject |
| Appeal | One, to 7 other jurors, on the appellant's bond |
| Deals covered | Any two people's; Licio opens with room grants |
| 10% of what | Of the gap between the two offers, a thirtieth for each juror, and at least the deal's minimum pay |
| Minority juror | Is paid like the others, so nobody gains by guessing the majority |
| Offers that meet, or a gap of at most three minimum pays | The midpoint, with no jury |
| Deposits | Each side has the dearest first jury on deposit: the payer from the start, the payee with its offer. The winner gets all of it back |
| Appeal bond | Seven jurors' pay. The appellant pays these jurors, win or lose. If it wins, the other side pays the first three |
| Time to answer an offer | 3 days, then the only offer applies; a day would not cover a weekend |
| Silent jurors | Three more are drawn each day, for 7 days. Only those who vote are paid |
| No jury after 7 days | The split both sides signed for that case. On appeal, the first ruling |
| Joining a pool | 4 weeks before the first case |
| Limits | A pool names the largest deal it takes, and the most that its open deals may hold together |

## 3. State

```lean
structure JuryPool where    -- number → pool
  keeper  : ActorId     -- fills the places
  places  : UInt64
  maxDeal : Amount
  maxOpen : Amount
  opened  : Amount      -- of the accepted deals that are not closed
structure Place where   -- (pool, place) → juror
  actor : ActorId
  since : Turn
  left  : Option Turn
structure DealTerms where
  text     : ByteArray  -- the agreement's hash, 32 bytes
  resource : ResourceId
  payer    : ActorId    -- an account, or a room's treasury
  agent    : ActorId    -- who acts for the payer: itself, or a person its room named
  payee    : ActorId
  pool     : PoolId
  amount   : Amount
  fallback : Amount     -- the payee's part if nobody decides
  last     : Turn       -- when that applies to a deal nobody contested
  minPay   : Amount     -- the least a juror is paid
structure JuryRound where
  start    : Turn
  places   : UInt64     -- how many the pool had then
  forPayer : UInt64
  forPayee : UInt64
  decided  : Option (Turn × Side)
structure Deal where    -- (payer, count) → deal
  terms    : DealTerms
  accepted : Bool
  byPayer  : Option Amount   -- both offers are the payee's part
  byPayee  : Option Amount
  offered  : Turn
  first    : Option JuryRound
  appeal   : Option (JuryRound × ActorId)
```

Five kinds of cell, from 22: a pool, a place, a payer's count of deals, a
deal, and a ballot by deal and juror.  A closed deal's cell goes.  Its
ballots stay, and the count makes sure its name is never used again.  An
empty component has no cell, so existing roots do not change.

**Where the money waits.**  One account without a key, the *court*, beside
the gas pool and the swap reserve.  Each deal's record says how much of it is
its own.  No amount is stored twice: what a deal holds follows from its terms
and the ballots cast.

## 4. Laws

| Action | Signer | Applies only if | Effect |
|---|---|---|---|
| `openPool` | its keeper | the number is free | Records the limits |
| `setPlace` | the keeper; a juror for its own exit | the place is the next one, or its juror left at least 8 days ago | Fills the place, or marks its juror as gone |
| `openDeal` | the payer | the terms are valid and `last` is ahead | The amount and the payer's deposit move to the court |
| `accept` | the payee | `last` is ahead, and both limits of the pool hold | The deal binds both |
| `offer` | either side | accepted, not over, no offer of that side yet | Files its split. The payee's deposit moves to the court. If the second offer leaves a gap, the case starts |
| `ballot` | the person drawn | section 5 | Counts the vote and pays the juror at once |
| `appeal` | the side that lost | within a day of the first ruling | The bond moves to the court, and a round of seven starts |
| `close` | anyone once the result is final; before a case, either side in the other's favour | the split named is the one the rules give | The court pays both sides, and the rest of the bond to the appellant. The deal's cell goes |

- **A room's deal** is opened by `enact`, with a new effect that names the
  terms.  So money still leaves a treasury only by a vote that passed.
- `close` before a case means: the payer accepts the payee's offer, or pays
  everything; the payee accepts the payer's offer, or gives everything back.
  Before the payee has accepted, the payer simply gets the money back.
- `offer` names the hash of that side's file.  It is in the log and not in
  the state; Licio holds the file itself.
- Actions name the amounts they move, so a step's balance changes can be read
  from the action alone.

| | `openPool` | `setPlace` | `openDeal` | `accept` | `offer` | `ballot` | `appeal` | `close` | `enact` a deal |
|---|---|---|---|---|---|---|---|---|---|
| Cells touched, my count | 4 | 5 | 7 | 5 | 7 | 8 | 7 | 9 | 8 |

The limit for a step is 32.  A swap order touches 9.  The dearest segment DG.7
measures is now four closing deals: 8.3 million gas for the refutation, of a
transaction's 16.8 million, against 8.25 million for four swap orders.

## 5. The draw

A case that is complete in period P (6 hours) is drawn from the randomness
of period P + 2.  L1 records that during P + 1, so nobody knows it when the
last offer is filed.  The wait is 6 to 12 hours.

    place = pick(randomness, deal, appeal, seat) mod (places the pool had)

A ballot names its seat, and applies only if

- the draw gives that seat the signer's place;
- the signer joined at least 4 weeks before the case was complete, and had
  not left by then;
- the signer is not the payer, its agent or the payee, and has no ballot in
  this deal yet, the first round included;
- fewer than 3 (or 7) have voted, and the result is not final.

Three seats are open on the first day, and three more each day after it.  In
an appeal it is seven.  A pool's keeper can add and remove people at any
time, but this never changes a case that has started: a juror who was removed
still sits, and the place stays reserved for 8 days.

## 6. How a deal ends

| Case | The payee gets | Final |
|---|---|---|
| Closed by one side | what the other asked or offered, or all or nothing | at once |
| Offers meet, or nearly | the midpoint | at once |
| One offer only | that offer | 3 days after it |
| No offer | the fallback | at `last` |
| Ruling | the winner's offer | a day after the majority |
| Appeal decided | the winner's offer | at the 4th equal vote |
| No majority in 7 days | the fallback; the sides share what jurors were paid | then |
| Appeal without a majority in 7 days | the first ruling | then |

So a deal ends **at most 18 days after `last`**.  A dispute whose offers
come within a day takes about 2.5 days to the ruling, one more for the
appeal, and about 1.5 with one.

**Example.**  A deal of 3,000 with offers of 900 and 2,100.  The gap is 1,200, so a juror
gets 40.

| Run of the model | Payer | Payee | Jurors |
|---|---|---|---|
| Payer pays without dispute | −3,000 | +3,000 | 0 |
| Payee wins 2 to 1 | −2,220 | +2,100 | 3 × 40 |
| Payer appeals and wins 4 to 1 | −1,100 | +780 | 8 × 40 |
| Payer appeals and loses 4 to 0 | −2,380 | +2,100 | 7 × 40 |
| No juror votes | −1,000 (the fallback) | +1,000 | 0 |

Without a dispute a deal takes 3 actions.  With one it takes 7 or 8, and an
appeal adds 5 to 8.  An action of a deal takes two or
three slots of a turn.

## 7. What was checked

The laws were first written as a runnable Lean model, which
`statements/sp5.md` holds whole.  They are now laws of the ledger
(`LegalKernel/Deals/`), and the statements hold along every run of the runtime
(`LegalKernel/Deals/Book.lean`, `LegalKernel/Runtime/DealReachable.lean`).

- **Proved**, with the three standard axioms at most:

| Theorem | Says |
|---|---|
| `deal_always_closes` | From 18 days after `last` anyone can close a deal, whatever its sides, jurors or pool keeper did |
| `close_pays_what_is_held` | A deal pays, however it ends, exactly what the court holds for it |
| `ruling_is_an_offer` | A jury's result is what the winner offered |
| `loser_pays` | The winner gets its share and its whole deposit |
| `result_final` | A final result never changes |
| `juror_is_drawn` | A ballot is cast only by the person drawn, who joined 4 weeks before, is no side of the deal and has no other ballot in it; the randomness is recorded after the case is complete |
| `juror_votes_once` | A person votes once in a deal, its appeal included |
| `court_holds_what_it_owes` | The court has at least what its open deals hold.  The runtime lets anybody send it money, which nobody gets back |
| `tally_is_ballots` | A jury's count is the ballots cast |

- **Random runs of the model:** 200 runs of 1,500 attempted
  actions, spoiled ones among them.  After each one the money adds
  up, the court holds what it owes, tallies are the ballots, limits hold, and
  a final result stays.  At the end a stranger could close every deal, and
  the court was empty.  Every ending of section 6 occurred.
- **Cases:** the example above, and 17
  forbidden moves, all refused.

- **The three stacks against each other:** random steps, segments and runs
  written by Lean, which the L1 contracts decide the same way
  (`scripts/verify_keccak_crossstack.sh`).  The nightly run fails if a rule of
  `DealSteps.sol` is never reached, accepted and refused.

## 8. What is still trusted

- **The pool's keeper** decides who is a juror.  One that fills its pool with
  its own people for 4 weeks can win any case in it.  Both sides name the pool
  when they sign, and its limits cap the loss.  Licio warns of small, young
  and private pools.
- **One person, one place** is Licio's identity check.  The ledger sees only
  accounts.
- **Bribes.**  Jurors are known once drawn, and ballots are public.  A bribe
  must buy 2 of 3 and then 4 of 7 others.  The fee does not prevent that; the limit
  on a deal keeps it from paying off.
- **Filling a pool.**  Somebody can lock its limit with deals between their
  own accounts until `last`.  It costs the use of the money.  The keeper sets
  the limit, and may set one that never binds.
- **The last L1 proposer** before a draw can hold it back by a block, and so
  choose between a few draws.
- **No draw.**  If nobody calls the inbox for a whole period, a case that
  was due that draw gets no jury, and its fallback applies.
- **The first offer is public** on the ledger.  Licio holds both until they
  are in; people who use the ledger directly see the other side's first.
- **Jurors can be wrong.**  If each is right 80% of the time, and they err
  independently, three are right 90% of the time and seven 97%.  A misleading
  file misleads them together, and then these figures are too good.

## 9. What changes elsewhere

| Where | Change |
|---|---|
| Step verifier | The draw of a period becomes an input of a step. A ballot needs one up to 8 days old, and a claim about a chain that is stuck can be disputed about 31 days after its period. The inbox kept 128 periods, 32 days, and now keeps 160, 40 days |
| Exit (BF.8a) | A closed chain pays each open deal: its result if that is final, else the fallback, deposits and unspent bond included. `exit_covered` says that the bridge has it |
| `treasury_outflow_requires_enactment` | Names the new effect beside the payout |
| Licio | Terms, offers, files and the juror's page; the AI shortens the file, has no vote, and jurors do not see what it thinks. A ruling never touches money outside the deal, punishes nobody and overrules no safety rule |

## 10. Plan entry

The units are in §12.5 of the plan.  The owner lifted the freeze on new laws
(plan §3.3) for these on 2026-12-27, so that the testnet starts with them.  The
external audit (OP.7) has to see them, and MV.2 to prove their bytes.

## 11. Points for the reviewer

1. **Eight laws** (section 4): two of them keep a pool.
2. **Three days to answer:** silence costs a side the whole case.
3. **The payer deposits the fee when it opens the deal**, a tenth on top of
   the amount.  A room cannot be asked for it later without another vote.
4. **The draw takes 6 to 12 hours** (section 5).
5. **A room's agent can give the whole deal away** by closing it in the
   payee's favour.  The room chooses the agent in the vote that funds the deal.
