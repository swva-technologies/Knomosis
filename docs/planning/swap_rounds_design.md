<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->
# Swap rounds: design (SR.0)

Remediation-plan unit SR.0 (`docs/planning/remediation_plan.md` §10.9).
It replaces `reserveSwap`, which priced one swap after the other, by
rounds in which every order gets one price.  Whoever orders the actions
of a turn then gains nothing by placing its own swap around a user's.

**Status: approved by the owner on 2026-12-23, the points of section 7
included.**

## 1. A round

Round `r` is turns `2r` and `2r + 1`, 12 minutes.  It works on the
reserves `X` and `Y` that the pool has when the first order comes.  `Tx`
and `Ty` are what its orders have paid in.  All of them get the price

    p = N / D,   N = Y + 2·Ty,   D = X + 2·Tx

in units of Y for one of X.  It is the price the pool itself stands at
after the round, since `(Y + Ty − Tx·p) / (X + Tx − Ty/p) = p`.

| An order pays in | It gets |
|---|---|
| `q` of X | `⌊q · N · 9,970 / (D · 10,000)⌋` of Y |
| `q` of Y | `⌊q · D · 9,970 / (N · 10,000)⌋` of X |

The fee is today's 30 basis points.  It is taken from the output, so
that all orders share one price, and stays in the pool.  Everything
rounds in the pool's favour.

**The band.**  An order is refused if with it the price would leave

    0.98 · Y/X ≤ p ≤ 1.02 · Y/X.

Both sides count, so orders that cancel out do not use the band up.  One
side alone fills it with 1% of the reserve.  In a day of 120 rounds that
is 1.2 times the reserve.

**The order's minimum.**  An order names the least it will accept.  It is
refused if the worst price inside the band would give less.  So an
accepted order always gets its minimum, and nothing about it can change
after it was accepted.

An order also names its round and does nothing in another one.  A pool
below `Swaps.minimumLiquidity` takes no orders.

## 2. Cells

| Kind | Cell | Key | Holds |
|---|---|---|---|
| 19 | the pool | one | The last round with an order: its number, `X`, `Y`, `Tx`, `Ty`; and what the finished rounds still owe of each asset |
| 20 | a round | the round | The same five numbers, and how many order cells of it are open |
| 21 | an order | the round, the asset paid in, the account | What the account paid in |

The **reserve** is today's account without a key.  It holds the pool's money
and what rounds owe.  The pool's own part is the difference, so a deposit
that seeds the pool needs no swap cell, and money moves once, when an order
is settled.

The pool's cell and the round's hold the same numbers while the round is the
last one.  Without the copy, an order would have to write the cell of a
round that only the state knows, and a cell's key would depend on another
cell.

## 3. Laws

**Closing.**  When the pool's cell names a round that is over, both laws
first add what it owes, `⌊Tx·N·9,970/(D·10,000)⌋` of Y and
`⌊Ty·D·9,970/(N·10,000)⌋` of X, to what the cell says is owed.  What the
reserve holds beyond that is the next round's `X` and `Y`.  Deposits that
seeded the pool in the meantime are in it.

| Action | Signer | Applies only if | Effect |
|---|---|---|---|
| 33, `order round from amount minOut` | the account that swaps | now is in the round; the amount is not zero and the balance covers it; the pool is large enough; the band and the minimum hold | Closes the last round if it is over. The amount moves to the reserve. The three cells are updated |
| 34, `settle round from account amount` | anyone | the round is over; the order exists; `amount` is what the round pays it | Closes the round if it is the last one. The reserve pays the account the amount. The order's cell goes, and with the last of them the round's cell |

- An account's orders of one round and direction add up in one cell.  Each
  was checked against its own minimum, and all get the same price.
- A settlement names the amount, so a step's balance changes can be read
  from the action alone.  An account that ordered both ways is settled
  twice, once for each direction.
- It can be signed by anyone, so a wallet service can do it for its users.
  It costs one slot.
- Every number of a round is below 2^112, so no product overflows 256 bits
  on L1.
- **Cells touched:** at most 9 by an order and 8 by a settlement, the
  signer's nonce and the budgets included.  An ordinary transfer touches 5.
  DG.7 has to measure a segment of eight orders.  If it does not fit, the
  segment shrinks, as it would for any other kind.

**What the pool keeps.**  The total owed is rounded down once and each
payment again, so up to one unit per order stays in what is owed.

## 4. What holds

Proved in Lean (`LegalKernel/Swaps/`, `LegalKernel/Runtime/SwapReachable.lean`;
statements in `statements/sp4.md`).

| Theorem | Says |
|---|---|
| `round_price_uniform` | Every order of a round is paid at one price, inside the band |
| `accepted_order_settles` | An accepted order can be settled as soon as its round is over, and until it is |
| `round_conserves` | Swaps create and destroy nothing, the reserve holds what is owed, and `X·Y` does not fall across a round |
| `order_gets_its_minimum` | An accepted order is paid at least its minimum |

## 5. What does not get better

- A swap waits for the end of its round, up to 13 minutes, and for a
  settlement.
- **One-sided flow pays about twice today's price impact**, because every
  order pays the price at the end of the round and not the average on the
  way there.  The difference stays in the pool.
- Whoever orders last in a round knows the totals.  It can trade against
  outside markets, at the round's price and inside the band.
- Somebody can fill one side of the band to keep others out.  It buys 1%
  of the reserve, 2% above the opening price, each time.  Orders of the
  other side stay possible and push the price back.
- A holder can leave an order out.  The order then goes to the queue, for
  a later round.

## 6. What changes elsewhere

| Unit | Change |
|---|---|
| BF.8a | The exit also pays open orders, what their round pays them. A settled root ends a period and a period holds whole rounds, so no order in it is of a round still running. Without this rule the money of open orders would be stuck in an account nobody can sign for |
| SR.3 | `reserveSwap` and the quote page of the gateway go; the gateway serves the running round and an account's open orders |
| GP rows of the threat model | The holder of a turn can no longer place swaps around a user's |

## 7. Points for the reviewer

1. **The fee is taken from the output** and not from the input.
2. **No second account.**  The note first had an escrow for what rounds owe.
   The owner approved dropping it on 2026-12-24: the pool's cell counts it.
3. **A settlement is an action of its own.**  Paying out in the order law
   would need a list of unbounded length.
4. **The exit pays open orders** (section 6).
