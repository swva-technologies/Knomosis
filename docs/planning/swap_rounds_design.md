<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->
# Swap rounds: design (SR.0)

Remediation-plan unit SR.0 (`docs/planning/remediation_plan.md` §10.9).
It replaces `reserveSwap`, which prices one swap after the other, by
rounds in which every order gets one price.  Whoever orders the actions
of a turn then gains nothing by placing its own swap around a user's.

**Status: proposed.  No Lean or Solidity starts from it before the owner
has approved it.**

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
below `AmmMath.minimumLiquidity` takes no orders.

## 2. Cells

| Cell | Key | Holds |
|---|---|---|
| `pool` | one | The last round with an order: number, `X`, `Y`, `Tx`, `Ty`, and whether it was closed |
| `round r` | `r` | The same numbers for round `r`, and how many order cells of it are open |
| `order r a` | `(r, a)` | What account `a` paid in, of each asset |

There are two accounts without a key.  The **reserve** is today's.  The
**escrow** holds what closed rounds owe.

`pool` and `round r` hold the same numbers while `r` is the last round.
Without the copy, an order would have to write the cell of a round that
only the state knows, and a cell's key would depend on another cell.

## 3. Laws

**Closing.**  When `pool` names a round that is over and not closed, both
laws first move what it owes, `⌊Tx·N·9,970/(D·10,000)⌋` of Y and
`⌊Ty·D·9,970/(N·10,000)⌋` of X, from the reserve to the escrow.  What
the reserve then holds is the next round's `X` and `Y`.  Deposits that
seeded the pool in the meantime are in it.

| Action | Signer | Applies only if | Effect |
|---|---|---|---|
| `swapOrder round fromX amount minOut` | the account that swaps | now is in the round; the amount is not zero and the balance covers it; the pool is large enough; the band and the minimum hold | Closes the last round if it is over. The amount moves to the reserve. `pool`, `round` and `order` are updated |
| `swapSettle round account` | anyone | the round is over; the order exists | Closes the round if it is the last one. The escrow pays the account both outputs. The order cell goes, and with the last of them the round's cell |

- An account's orders of one round add up in one cell.  Each was checked
  against its own minimum, and all get the same price.
- `swapSettle` can be signed by anyone, so a wallet service can do it for
  its users.  It costs one slot.
- The indices are the next two free ones when SR.1 merges; the
  `reserveSwap` index becomes a permanent hole in SR.3.
- **Cells touched:** at most 11 by an order and 12 by a settlement, the
  signer's nonce, key and budget included.  An ordinary transfer touches
  5.  DG.7 has to measure a segment of eight orders.  If it does not fit,
  the segment shrinks, as it would for any other kind.

**What the escrow keeps.**  The total owed is rounded down once and each
payment again, so up to one unit per order stays there.

## 4. What holds

The last four lines were tried on 150,000 random rounds with exact
arithmetic, the fee and the rounding included, with reserves from 1,000
to 10^18 and orders both ways.  No round failed.

| Theorem | Says |
|---|---|
| `round_price_uniform` | Two orders of a round get the same price, up to rounding down |
| `accepted_order_settles` | An accepted order can be settled as soon as its round is over, and until it is |
| `round_conserves` | A round and its settlements create and destroy nothing |
| `round_price_within_band` | The price of every reached round is within 2% of its opening price |
| `order_gets_its_minimum` | An accepted order is paid at least its minimum |
| `round_product_nondecreasing` | `X·Y` does not fall across a round |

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
| BF.8a | The exit also pays open orders. A round that is over in the last settled state pays its outputs; an order of a round still running gets back what it paid in. Without this rule the money of open orders would be stuck in two accounts nobody can sign for |
| SR.3 | `reserveSwap` and the quote page of the gateway go; the gateway serves the running round and an account's open orders |
| GP rows of the threat model | The holder of a turn can no longer place swaps around a user's |

## 7. Points for the reviewer

1. **The fee is taken from the output** and not from the input.
2. **A second account without a key**, the escrow.
3. **A settlement is an action of its own.**  Paying out in the order law
   would need a list of unbounded length.
4. **The exit pays open orders** (section 6).
