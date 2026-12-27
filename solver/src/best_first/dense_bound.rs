//! Exact root-excluded cap and lazy support charges for dense cyclic products.
use super::super::model::Rational;
use super::{CardinalityOracle, JoinTree, Mask, PreparedCase, MAX_DENSE_RELATIONS};
use num_bigint::BigUint;
use num_traits::Zero;
use std::borrow::Borrow;
use std::cmp::Reverse;
use std::collections::BinaryHeap;

/// Greedily merge adjacent components, leaving the common root charge out of the cost.
pub(crate) fn greedy_witness<O: CardinalityOracle>(
    case: &PreparedCase<O>,
) -> Result<(BigUint, JoinTree, u64), String> {
    let graph = &case.graph;
    let n = graph.n;
    if n == 1 {
        return Ok((BigUint::ZERO, JoinTree::Leaf(0), 0));
    }
    let mut reads = 0;
    let mut active: Vec<_> = (0..n)
        .map(|i| ((1 as Mask) << i, JoinTree::Leaf(i)))
        .collect();
    let mut cost = BigUint::ZERO;
    // Cheapest adjacent components, updating just the new component's neighbors.
    let mut queue = BinaryHeap::new();
    let mut fresh = n;
    while active.len() > 2 {
        for (i, (a, _)) in active.iter().take(fresh).enumerate() {
            let adj = graph.frontier(*a);
            for (b, _) in &active[i + 1..] {
                if adj & b != 0 {
                    reads += 1;
                    queue.push(Reverse((case.card(*a | *b)?.borrow().clone(), *a, *b)));
                }
            }
        }
        let (card, i, j) = loop {
            let Reverse((c, a, b)) = queue
                .pop()
                .ok_or_else(|| "greedy witness found no adjacent components".to_string())?;
            if let (Some(i), Some(j)) = (
                active.iter().position(|x| x.0 == a),
                active.iter().position(|x| x.0 == b),
            ) {
                break (c, i.min(j), i.max(j));
            }
        };
        cost += card;
        let (b, right) = active.swap_remove(j);
        let (a, left) = active.swap_remove(i);
        active.push((a | b, JoinTree::Join(Box::new(left), Box::new(right))));
        let tail = active.len() - 1;
        active.swap(0, tail);
        fresh = 1;
    }
    let [(_, right), (_, left)]: [(_, _); 2] = active.try_into().expect("two final components");
    let plan = JoinTree::Join(Box::new(left), Box::new(right));
    Ok((cost, plan, reads))
}

pub(super) struct Bound {
    pub(super) cost: BigUint,
    pub(super) plan: JoinTree,
    limit: Vec<BigUint>,
    // 0: unseen; 1: the charge alone excludes improvement; otherwise card id + 2.
    slots: Vec<u32>,
    cards: Vec<BigUint>,
    logs: Vec<Vec<i128>>,
    threshold: i128,
    pub(super) reads: u64,
    pub(super) charge_additions: u64,
    pub(super) blocked: u64,
    pub(super) quick: u64,
}

impl Bound {
    pub(super) fn try_new<O: CardinalityOracle>(
        case: &PreparedCase<O>,
    ) -> Result<Option<Self>, String> {
        let graph = &case.graph;
        let n = graph.n;
        let Some(product) = case.cyclic_product() else {
            return Ok(None);
        };
        if n > MAX_DENSE_RELATIONS || graph.adjacency.iter().any(|m| m.count_ones() < 2) {
            return Ok(None);
        }
        let mut logs = vec![vec![0; n]; n];
        let mut positive = true;
        for (i, row) in logs.iter_mut().enumerate() {
            let base = &product.bases()[i];
            row[i] = dyadic_key(base);
            positive &= !base.numerator.is_zero();
            for (j, entry) in row.iter_mut().enumerate().skip(i + 1) {
                if let Some(f) = product.edge_factor(i, j) {
                    *entry = dyadic_key(f);
                    positive &= !f.numerator.is_zero();
                }
            }
        }
        let (cost, plan, reads) = greedy_witness(case)?;
        // Reaching this upper bound on 64 log2(cost / scale) rules out the raw
        // product even before flooring. Any zero factor disables the shortcut.
        let threshold = if positive {
            64 * (i128::from(cost.bits()) - i128::from(case.scale.bits()) + 1)
        } else {
            i128::MAX
        };
        let limit = vec![cost.clone(); n + 1];
        Ok(Some(Self {
            cost,
            plan,
            limit,
            slots: vec![0; 1 << n],
            cards: Vec::new(),
            logs,
            threshold,
            reads,
            charge_additions: 0,
            blocked: 0,
            quick: 0,
        }))
    }

    pub(super) fn admit<O: CardinalityOracle>(
        &mut self,
        case: &PreparedCase<O>,
        s: Mask,
        g: &mut BigUint,
    ) -> Result<bool, String> {
        let k = s.count_ones() as usize;
        if *g >= self.limit[k] {
            self.blocked += 1;
            return Ok(false);
        }
        if s == case.graph.full {
            return Ok(true);
        }
        // Only the support charge is reusable. An expensive split must not poison
        // the cache for a cheaper pair of children of the same parent.
        let i = s as usize;
        if self.slots[i] == 0 {
            self.slots[i] = 1;
            if self.too_large(s) {
                self.quick += 1;
            } else {
                let c = case.card(s)?.borrow().clone();
                self.reads += 1;
                if c < self.limit[k] {
                    // At most 2^20 slots, each with at most one retained charge.
                    self.slots[i] = self.cards.len() as u32 + 2;
                    self.cards.push(c);
                }
            }
        }
        if self.slots[i] != 1 {
            *g += &self.cards[(self.slots[i] - 2) as usize];
            self.charge_additions += 1;
            if *g < self.limit[k] {
                return Ok(true);
            }
        }
        self.blocked += 1;
        Ok(false)
    }

    fn too_large(&self, mut mask: Mask) -> bool {
        let mut score = 0;
        while mask != 0 {
            let i = mask.trailing_zeros() as usize;
            let mut row = mask;
            while row != 0 {
                score += self.logs[i][row.trailing_zeros() as usize];
                row &= row - 1;
            }
            mask &= mask - 1;
        }
        score >= self.threshold
    }
}

fn dyadic_key(f: &Rational) -> i128 {
    // For nonzero x,y: 2^(bits(x)-1) <= x, y < 2^bits(y).
    if f.numerator.bits().max(f.denominator.bits()) > 256 {
        return 64 * (i128::from(f.numerator.bits()) - i128::from(f.denominator.bits()) - 1);
    }
    let a = f.numerator.pow(64);
    let b = f.denominator.pow(64);
    i128::from(a.bits()) - i128::from(b.bits()) - 1
}

#[cfg(test)]
mod tests {
    use super::super::super::cardinality::FactorizedOracle;
    use super::super::super::model::{InputCase, PreparedInput};
    use super::super::{run_best_first, PartnerMode, ScheduleMode, SupportStateMode};
    use super::*;
    use serde_json::Value;
    use std::cell::Cell;
    use std::time::Duration;

    fn cycle(factors: &[&str], floor: Option<&str>) -> PreparedCase<FactorizedOracle> {
        let n = factors.len();
        let input = InputCase {
            name: "priced-cycle".to_string(),
            n,
            m: n,
            edges: (0..n).map(|i| [i, (i + 1) % n]).collect(),
            base_cards: Some(vec!["1".to_string(); n]),
            edge_selectivities: Some(factors.iter().map(|s| s.to_string()).collect()),
            card_floor: floor.map(str::to_string),
            ..InputCase::default()
        };
        let PreparedInput::Factorized(case) = PreparedInput::prepare(input).unwrap() else {
            panic!("expected a factorized cycle");
        };
        case
    }

    fn search(
        case: &PreparedCase<FactorizedOracle>,
        schedule: ScheduleMode,
        trace: bool,
        timeout: Option<Duration>,
    ) -> Value {
        run_best_first(
            case,
            PartnerMode::Bitmap,
            schedule,
            true,
            timeout,
            trace,
            false,
            false,
            SupportStateMode::Dense,
            true,
        )
        .unwrap()
    }

    #[test]
    fn strict_cap_finds_a_cheaper_bushy_plan_and_restores_the_root_once() {
        // Greedy pays 2 + 6. The opposite edges (1,2) and (3,0) cost 3 + 3.
        let case = cycle(&["2", "3", "100", "3"], None);
        assert_eq!(greedy_witness(&case).unwrap().0, BigUint::from(8u8));
        let result = search(&case, ScheduleMode::CappedCostDescSize, false, None);
        assert_eq!(result["bound_seeded"], false);
        assert_eq!(result["plan_valid"], true);
        assert_eq!(result["normalized_value"], "6");
        assert_eq!(result["root_cardinality"], "1800");
        assert_eq!(result["value"], "1806");
    }

    #[test]
    fn only_exhaustion_certifies_the_seed_with_zero_products_and_floors() {
        for (floor, expected) in [(None, "0"), (Some("1/2"), "3/2")] {
            let case = cycle(&["0", "3", "100", "3"], floor);
            let schedule = ScheduleMode::CappedCostDescSize;
            let result = search(&case, schedule, false, None);
            assert_eq!(result["bound_seeded"], true);
            assert_eq!(result["bound_fast"], 0);
            assert_eq!(result["plan_valid"], true);
            assert_eq!(result["value"], expected);
            assert!(result["root_settlement_order"].is_null());

            let stopped = search(&case, schedule, false, Some(Duration::ZERO));
            assert_eq!(stopped["status"], "timeout");
            assert_eq!(stopped["optimal"], false);
            assert!(stopped["plan"].is_null());
        }
    }

    #[test]
    fn first_touch_caches_the_charge_not_the_split_or_an_outside_estimate() {
        let case = cycle(&["2", "3", "100", "1", "3"], None);
        let reads = Cell::new(0);
        let case = case.counted(&reads);
        let mut bound = Bound::try_new(&case).unwrap().unwrap();
        assert_eq!(bound.reads, reads.get());
        let initial = reads.get();
        for _ in 0..2 {
            let mut cost = BigUint::ZERO;
            assert!(!bound.admit(&case, 0b1100, &mut cost).unwrap());
        }
        assert_eq!(bound.quick, 1);
        assert_eq!(reads.get(), initial);

        // On {0,1,2}, joining (1,2) first ties the cap (3 + 6 = 9). Starting
        // with (0,1) leaves a label of 8, admitted without an outside charge.
        assert_eq!(bound.cost, BigUint::from(9u8));
        let mut tied = BigUint::from(3u8);
        assert!(!bound.admit(&case, 0b0111, &mut tied).unwrap());
        let mut cheaper = BigUint::from(2u8);
        assert!(bound.admit(&case, 0b0111, &mut cheaper).unwrap());
        assert_eq!(cheaper, BigUint::from(8u8));
        assert_eq!(reads.get(), initial + 1);
        assert_eq!(bound.reads, reads.get());
    }

    #[test]
    fn explicit_descending_size_and_trace_capture_stay_uncapped() {
        let case = cycle(&["2", "3", "100", "3"], None);
        let explicit = search(&case, ScheduleMode::CostDescSize, false, None);
        let captured = search(&case, ScheduleMode::CappedCostDescSize, true, None);
        assert!(captured["root_prefix_events"].is_array());
        for result in [&explicit, &captured] {
            assert!(result.get("bound_pruned").is_none());
            assert_eq!(result["support_schedule"], "cost-desc-size");
            let stats = &result["stats"];
            assert_eq!(
                stats["numeric_additions"],
                stats["legal_pairs_generated"].as_u64().unwrap()
                    + stats["cardinality_evaluations"].as_u64().unwrap()
                    - 1
            );
        }
        assert_eq!(explicit["plan"], captured["plan"]);
        assert_eq!(
            explicit["legal_pairs_generated"],
            captured["legal_pairs_generated"]
        );
    }
}
