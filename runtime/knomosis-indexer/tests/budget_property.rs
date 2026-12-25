// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Property test for the budget view: over random kernel-shaped event
//! streams (a charge never exceeds what the actor holds), the view
//! equals a `HashMap` model of the kernel's budget map after every
//! batch, and a delegated top-up credits the recipient alone.

use std::collections::HashMap;

use knomosis_amount::Amount;
use knomosis_indexer::budget_view::read_budget;
use knomosis_indexer::event::Event;
use knomosis_indexer::indexer::Indexer;
use knomosis_storage::sqlite::SqliteStorage;
use proptest::prelude::*;

const ACTORS: u64 = 4;

/// One generated step: which event, the actor it moves, the payer, and
/// a size.
type Step = (u8, u64, u64, u64);

fn step() -> impl Strategy<Value = Step> {
    (0u8..5, 0..ACTORS, 0..ACTORS, 0u64..1_000_000)
}

/// Turn a step into an event and apply it to the model.  A charge is
/// clamped to the actor's budget, as the kernel's gate guarantees.
fn event(model: &mut HashMap<u64, u64>, (kind, actor, payer, n): Step) -> Event {
    let budget = model.entry(actor).or_default();
    match kind {
        0 => {
            *budget += n;
            Event::DepositWithFeeCredited {
                recipient: actor,
                user_amount: Amount::from_u64(payer),
                pool_amount: Amount::from_u64(n),
                units: n,
                deposit_id: n,
            }
        }
        1 => {
            *budget += n;
            Event::ActionBudgetTopUp {
                recipient: actor,
                signer: payer,
                units: n,
                amount: Amount::from_u64(n),
            }
        }
        2 => {
            let amount = n.min(*budget);
            *budget -= amount;
            Event::BudgetConsumed { actor, amount }
        }
        3 => {
            let units = n.min(*budget);
            *budget -= units;
            Event::BudgetSold {
                seller: actor,
                units,
                amount: Amount::from_u64(units),
            }
        }
        _ => {
            *budget += n;
            Event::PosterPaid {
                poster: actor,
                units: n,
            }
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig {
        cases: 64,
        max_shrink_iters: 200,
        .. ProptestConfig::default()
    })]

    #[test]
    fn view_equals_the_kernel_budget(
        batches in prop::collection::vec(prop::collection::vec(step(), 1..=20), 1..=5),
    ) {
        let s = SqliteStorage::open_in_memory().unwrap();
        let mut ix = Indexer::open(&s).unwrap();
        let mut model = HashMap::new();
        for (i, batch) in batches.into_iter().enumerate() {
            let events: Vec<Event> =
                batch.into_iter().map(|st| event(&mut model, st)).collect();
            ix.apply_batch(i as u64 + 1, &events).unwrap();
            for actor in 0..ACTORS {
                prop_assert_eq!(
                    read_budget(&s, actor).unwrap(),
                    Amount::from_u64(model.get(&actor).copied().unwrap_or(0))
                );
            }
        }
    }
}
