# The contract changes before the testnet

Remediation-plan units SQ.9, SQ.10, DG.10, BF.9, BF.10, RX.11 and LI.9.
Each changes contracts that nobody can change once they are deployed, so
they are made together, before Sepolia, and the contracts' bytes are proved
once.

**Status: approved by the owner, 2027-01-01.**  The length in section 4 is
on a card of its own.

| Unit | In one line |
|---|---|
| SQ.9 | The list of sequencers has no empty places, ever |
| SQ.10 | L1 measures the gas of a posting instead of assuming it |
| DG.10 | A week stays a week if L1's blocks come faster |
| BF.9 | Deposits end two years after deployment; everything else goes on |
| BF.10 | Receipts that nobody reads are deleted |
| RX.11 | The ledger counts deposits instead of keeping a record of each |
| LI.9 | A signature names the chain and the bridge it is for |

## 1. The list of sequencers (SQ.9)

Today a seat keeps its place for a week after its sequencer has left, and
the list never gets shorter.  Draws that hit an empty place are repeated up
to 32 times.  Whoever recycles 40 ETH beside ten honest seats leaves 39% of
the turns without a sequencer after 247 days.

The plan was to hand out free places again and to let anyone move the last
seat into a free one.  There is a simpler rule:

> A period's list holds exactly the seats that can be drawn in it.  When a
> seat leaves, the last seat of the list takes its place.  A change counts
> from the second period after.

- No place is ever empty, so the first draw always finds a seat.  The 32
  tries go, and nobody has to tidy up.
- A seat has a number of its own, which is never used twice.  Its bond is
  found by that number wherever its place has moved to, so a broken promise
  costs the same as before.
- The list of a period is fixed before its randomness exists, as today.

The contract keeps, for each place, which seat has it from which period on.
`enter()` takes no argument any more.

    structure Seat where
      owner  : EthAddress
      leaves : Option Nat      -- the first period it is in no draw of
      gone   : Bool            -- its bond is burned or given back

    structure SeatList where
      seats : List Seat        -- by number
      drawn : Nat → List Nat   -- the seats in the draw of each period

## 2. Gas that L1 measures (SQ.10)

A batch's slots share its cost.  The contracts count 80,000 gas for a
posting and 110,000 for a relayed batch, fixed for good, while L1 changes
its prices about twice a year: the last change added a third.  If a posting
becomes dearer than the contract thinks, sequencers lose money on each.

The inbox measures instead.  It reads the gas left at the start and after
its last large write, adds what it cannot see, and keeps the figure in the
batch's record.  Lean, the refuter and the nodes take it from there.

| Part | How |
|---|---|
| Everything the call does up to its record | measured |
| The transaction itself, its data, the event | a constant, about 30,000, from a test |
| The blobs | as today: 131,072 blob gas each |

**Nobody gains by raising it.**  The call runs no code of the caller and has
no loop that the caller can lengthen without adding blobs.  Its gas changes
only with what L1 charges.  A poster gets 1.1 times the figure, and a user
never pays more than the limit they signed.

The pay of the first claimant counts 175,000 gas and is measured in the same
way.

Until a batch is on L1, a node counts the gas of the last batch it saw.

## 3. Windows in blocks and in time (DG.10)

A claim stands for 50,400 blocks: a week, as long as a block takes 12
seconds.  Ethereum is discussing 6.  The week would then be three
and a half days.

Every window that protects somebody now ends when **both** its blocks and
its time have passed.  Time alone would not do: if L1 stood still for a
week, a false claim could settle in its first block after.

| Window | Blocks | Time |
|---|---|---|
| A claim stands | 50,400 | 7 days |
| A rival can be shown | 43,200 | 6 days |
| A bond, a payment for a claim: after settling | 7,200 | 1 day |
| The chain closes: after a notice | 57,600 | 8 days |

Turns, periods, draws and the age of blobs stay in blocks.

**Closing takes a notice.**  Today the chain can be closed 31 days after the
end of an unsettled period, in blocks.  With both clocks nobody can say in
advance when a claim's time is over, so the rule becomes: 23 days after the
period anyone may give notice, no new claim for it is taken from then on, and
8 days later, if it is still not settled, anyone may close.  With blocks of
12 seconds that is the same 31 days.

**Postings stop only when nothing settles.**  A turn takes no batch if the
oldest unsettled period is nine days old.  With 6-second blocks a healthy
chain would always look that old, because a claim then stands for twice as
many blocks.  So there is a second condition: nothing has settled for two
days.

All of this works down to blocks of 4 seconds.

## 4. The last day for deposits (BF.9)

Nobody can change a deployment, so a better version is a new one.  Users
have to know when to move.  The bridge gets a date, fixed when it is
deployed and public, after which it takes no deposit.

**Two years.**  L1 changes its rules about twice a year, and each change was
a reason to look at these contracts again.  One year would make every room
move too often; after three, the contracts would be four to six L1 upgrades
old.

Nothing else looks at the date: withdrawals, their sale, the exit, votes,
swaps and sequencing go on for as long as somebody sequences and claims.

Deposit receipts (BF.10) go with the same change.  The inbox's record
replaced them, and nothing reads them.

## 5. One number for all deposits (RX.11)

The ledger keeps a record of every deposit it has credited, so that none is
credited twice.  The inbox numbers deposits without gaps and puts them in
order, so one number says the same: how many have been credited.

- A deposit runs if its number is exactly that one.
- The state no longer grows with every deposit.
- At the exit, a deposit is paid back if its number is not below it.

## 6. The signed form (LI.9)

Wallets are beginning to show what an action does in plain English, from a
public description.  They refuse one that does not say for which chain and
which contract it is.  Ours names neither: the domain a user signs has the
name, the version, and a hash of the deployment's id.

| | Fields of the domain |
|---|---|
| Today | `name`, `version`, `salt` = hash of the deployment's id |
| New | `name`, `version`, `chainId` = L1's, `verifyingContract` = the bridge |

The hash of the new domain **is** the deployment's id.  So there is one
name for a deployment on all sides, and the ledger no longer builds a domain
of its own.

On 2026-12-23 the chain id was left out, because then it would have been a
made-up number for L2, which wallets do not know.  This one is L1's.

## 7. Statements

Six headline theorems change, and one is new.  The Lean text is in
`statements/sp8.md`.

| Name | What changes |
|---|---|
| `draw_has_no_empty_place` (new) | Every place in a period's list is a seat that has not left |
| `holder_fixed` | Over the new list; it no longer needs to say how late a change may come |
| `settled_root_true`, `honest_bond_safe`, `true_claim_settles`, `exit_only_when_stuck` | The text stays; a block becomes a block and its time, and "over" means both |
| `poster_pay_le_charges`, `poster_pay_le_cost_plus_margin`, `charge_le_signed_max` | The text stays; the cost has the measured gas |
| `deposit_never_reapplied` | The deposits credited are the next ones in order, which also says that none comes twice |
| `only_recorded_deposits_credited`, `deposit_always_applies`, `exit_claim_sound`, `exit_claim_complete` | Over the count instead of the records |
| `signingInputWith_injective` | The deployment's id stands in the message itself |
