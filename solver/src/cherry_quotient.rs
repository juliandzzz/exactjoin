//! Strict-improvement certificates on a factorized tree. A cap applies to the
//! whole current support, including its root. Only a lifted physical plan
//! can reduce that cap; a completed relaxation can exclude a class, not win it.

use super::cardinality::{CardinalityOracle, FactorizedTreeData};
use super::colored_chart::{self, ChartLimits, PeelResult};
use super::hcherry::{self, CherryResult, SeedLimits};
use super::leaf_quotient::{self, ExactQuotient, Limits};
use super::model::{JoinTree, Mask, PreparedCase, SearchDeadline};
use num_bigint::BigUint;
use serde::Serialize;
use std::borrow::Borrow;

#[derive(Default)]
pub(super) struct Outcome {
    pub(super) best: Option<(BigUint, JoinTree)>,
    pub(super) complete: bool,
    pub(super) fallback: Option<colored_chart::FallbackBounds>,
}

#[derive(Default, Serialize)]
pub(super) struct Stats {
    pub(super) oracle_reads: u64,
    peeled: usize,
    forced_parents: Vec<Mask>,
    peeled_charge: Option<String>,
    affordable_classes: u8,
    homogeneous: bool,
    physical: Option<super::quotient_replay::Stats>,
    bushy_bound: bool,
    seed_inventories: Option<usize>,
    small_seed_cover: bool,
    matching_cover: Option<usize>,
    matching_cover_ns: u128,
    fixed_outside_labels: usize,
    fixed_pure_labels: usize,
    lowest_operands: Option<usize>,
    fixed_complete_charts: usize,
    fixed_outside_ns: u128,
    wing_calls: usize,
    color_ns: u128,
    homogeneous_ns: u128,
    inventory_ns: u128,
    wing_ns: u128,
    physical_ns: u128,
    improved_incumbent: Option<String>,
    certified: bool,
}

pub(super) fn run<O: CardinalityOracle, const COUNT: bool>(
    case: &PreparedCase<O>,
    incumbent: &BigUint,
    deadline: &SearchDeadline,
) -> Result<(Outcome, Stats), String> {
    if COUNT {
        let reads = std::cell::Cell::new(0);
        let (outcome, mut stats) = pipeline::<_, true>(&case.counted(&reads), incumbent, deadline)?;
        stats.oracle_reads = reads.get();
        Ok((outcome, stats))
    } else {
        pipeline::<_, false>(case, incumbent, deadline)
    }
}

fn pipeline<O: CardinalityOracle, const COUNT: bool>(
    case: &PreparedCase<O>,
    incumbent: &BigUint,
    deadline: &SearchDeadline,
) -> Result<(Outcome, Stats), String> {
    let tree = case
        .factorized_tree()
        .expect("factorized quotient dispatch");
    let mut stats = Stats::default();
    let mut ceiling = incumbent.clone();
    let mut provisional = None;
    if small_pair_domain(case, &ceiling)? {
        let stop = deadline.slice(25);
        let shot = hcherry::solve_two_cherry_scout(
            &case.graph,
            tree,
            case.graph.full,
            &ceiling,
            SeedLimits {
                max_work: 4096,
                max_candidates: 2048,
            },
            |s| case.card(s).map(|v| v.borrow().clone()),
            || stop.reached_now(),
        )?;
        if let Some((cost, plan)) = shot.best {
            ceiling = cost.clone();
            provisional = Some((cost, plan));
        }
    }
    let started = COUNT.then(std::time::Instant::now);
    let Some(peel) = colored_chart::peel_forced_cuts(
        case,
        case.graph.full,
        &ceiling,
        ChartLimits::default(),
        &deadline.slice(45),
    )?
    else {
        return Ok((
            Outcome {
                best: provisional,
                ..Outcome::default()
            },
            stats,
        ));
    };
    stats.color_ns = elapsed(started);
    stats.peeled = peel.cuts.len();
    if COUNT && stats.peeled != 0 {
        stats.forced_parents = peel.cuts.iter().map(|cut| cut.parent).collect();
        let removed = peel.cuts.iter().map(|cut| &cut.exact_cost).sum();
        stats.peeled_charge = Some(case.original_value(&removed).to_string_exact());
    }
    if peel.support.count_ones() <= 2 {
        let lo = peel.support.trailing_zeros() as usize;
        let (cost, plan) = if peel.support.count_ones() == 1 {
            (BigUint::default(), JoinTree::Leaf(lo))
        } else {
            let hi = (Mask::BITS - 1 - peel.support.leading_zeros()) as usize;
            (
                case.card(peel.support)?.borrow().clone(),
                JoinTree::Join(Box::new(JoinTree::Leaf(lo)), Box::new(JoinTree::Leaf(hi))),
            )
        };
        let best = (cost < peel.incumbent)
            .then(|| (&ceiling - &peel.incumbent + cost, peel.reconstruct(plan)))
            .or(provisional);
        stats.certified = true;
        return Ok((
            Outcome {
                best,
                complete: true,
                fallback: None,
            },
            stats,
        ));
    }
    let mut search = Residual::<O, COUNT> {
        peel: &peel,
        case,
        tree,
        deadline,
        cap: peel.incumbent.clone(),
        support: peel.support,
        bounds: peel.class_lower.clone(),
        best: None,
        stats: &mut stats,
    };
    let complete = peel.cannot_improve || search.solve()?;
    let best = search
        .best
        .take()
        .map(|plan| {
            let cost = &ceiling - &peel.incumbent + &search.cap;
            (cost, peel.reconstruct(plan))
        })
        .or(provisional);
    if COUNT {
        stats.improved_incumbent = best
            .as_ref()
            .map(|(cost, _)| case.original_value(cost).to_string_exact());
    }
    stats.certified = complete;
    let fallback = (!complete)
        .then(|| peel.into_fallback(&case.scale))
        .flatten();
    Ok((
        Outcome {
            best,
            complete,
            fallback,
        },
        stats,
    ))
}

// Enumerating a handful of affordable pairs is a witness heuristic only.
fn small_pair_domain<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    cap: &BigUint,
) -> Result<bool, String> {
    let root = case.card(case.graph.full)?;
    if root.borrow() >= cap {
        return Ok(false);
    }
    let remaining = cap - root.borrow();
    let mut edges = Vec::new();
    for u in 0..case.graph.n {
        let mut adj = case.graph.adjacency[u] & !((1 as Mask).wrapping_shl(u as u32) - 1);
        while adj != 0 {
            let v = adj & adj.wrapping_neg();
            adj ^= v;
            let edge = (1 << u) | v;
            let value = case.card(edge)?.borrow().clone();
            if value < remaining {
                edges.push((value, edge));
            }
        }
    }
    edges.sort_unstable();
    let mut count = 0;
    for (i, (a, ma)) in edges.iter().enumerate() {
        for (b, mb) in &edges[i + 1..] {
            if a + b >= remaining {
                break;
            }
            if ma & mb == 0 {
                count += 1;
                if count > 32 {
                    return Ok(false);
                }
            }
        }
    }
    Ok(count != 0)
}

fn elapsed(t: Option<std::time::Instant>) -> u128 {
    t.map_or(0, |t| t.elapsed().as_nanos())
}

enum InventoryStep {
    Done(bool),
    Candidates(Vec<leaf_quotient::SeedBound>),
}

struct Residual<'a, O, const COUNT: bool> {
    case: &'a PreparedCase<O>,
    peel: &'a PeelResult,
    tree: &'a FactorizedTreeData,
    deadline: &'a SearchDeadline,
    support: Mask,
    cap: BigUint,
    // None means impossible; indices 0..3 stand for 1, 2, 3, >=4 cherries.
    bounds: [Option<BigUint>; 4],
    best: Option<JoinTree>,
    stats: &'a mut Stats,
}

impl<O: CardinalityOracle, const COUNT: bool> Residual<'_, O, COUNT> {
    fn affordable(&self, class: usize) -> bool {
        self.bounds[class].as_ref().is_some_and(|lb| lb < &self.cap)
    }

    fn solve(&mut self) -> Result<bool, String> {
        self.stats.affordable_classes =
            (0..4).fold(0, |m, i| m | (u8::from(self.affordable(i)) << i));
        if self.stats.affordable_classes == 0 {
            return Ok(true);
        }
        if self.deadline.reached_now() {
            return Ok(false);
        }
        if (1..4).all(|c| !self.affordable(c)) && self.finish_small_classes(128)? {
            return Ok(true);
        }
        if let Some(core) = leaf_quotient::eligible_core(self.case, self.support, true, 0) {
            let hidden = (self.support ^ core).count_ones();
            if mask_rows(self.tree, core) <= 1_000_000 {
                let stop = self.deadline.slice(if hidden >= 8 { 300 } else { 45 });
                let start = COUNT.then(std::time::Instant::now);
                let result = leaf_quotient::exact(
                    self.case,
                    self.support,
                    &self.cap,
                    &stop,
                    Limits::default(),
                )?;
                self.stats.homogeneous_ns += elapsed(start);
                if let Some(result) = result {
                    self.stats.homogeneous = true;
                    if let ExactQuotient::Optimum { cost, plan } = result {
                        self.offer(cost, plan);
                    }
                    return Ok(true);
                }
            }
        }
        let pinned = if self.support == self.case.graph.full {
            0
        } else {
            leaf_quotient::smallest_contracting_pendant(self.case, self.support).unwrap_or(0)
        };
        let core = leaf_quotient::eligible_core(self.case, self.support, false, pinned)
            .expect("factorized residual");
        let rows = mask_rows(self.tree, core);
        if rows <= 8_000 {
            if let Some(b) = leaf_quotient::cherry_bounds(
                self.case,
                self.support,
                pinned,
                &self.cap,
                &self.deadline.slice(45),
                Limits::default(),
            )? {
                for (i, bound) in self.bounds.iter_mut().enumerate() {
                    if let Some(old) = bound {
                        *old = std::mem::take(old).max(b.by_count[i + 1].clone());
                    }
                }
                if (0..4).all(|c| !self.affordable(c)) {
                    return Ok(true);
                }
                if (1..4).all(|c| !self.affordable(c)) && self.finish_small_classes(128)? {
                    return Ok(true);
                }
            }
        } else if rows <= 40_000 && self.affordable(0) && self.finish_bushy_flag(pinned)? {
            return Ok(true);
        }
        let start = COUNT.then(std::time::Instant::now);
        let matches = colored_chart::small_matching_cover(
            self.case,
            self.peel,
            &self.cap,
            &self.deadline.slice(20),
        )?;
        self.stats.matching_cover_ns = elapsed(start);
        if let Some(matches) = matches {
            self.stats.matching_cover = Some(matches.len());
            if matches.is_empty() {
                return Ok(true);
            }
            if matches.len() <= 8 {
                let sets = matches
                    .into_iter()
                    .map(|(cherries, lower)| leaf_quotient::SeedBound { cherries, lower })
                    .collect();
                if self.finish_candidates(pinned, sets)? {
                    return Ok(true);
                }
            } else if rows > 200_000 {
                // Building the full mixed table can consume the whole slice on a
                // large backbone. Replay the already-complete finite cover instead.
                let mut pending = Vec::new();
                for (seeds, lower) in matches {
                    let h = seeds.len();
                    if lower >= self.cap || !self.affordable((h - 1).min(3)) {
                        continue;
                    }
                    if h <= 2 {
                        let result = self.wing(Some(&seeds), h, 4096, &self.deadline.slice(8))?;
                        if self.accept(result) {
                            continue;
                        }
                    }
                    pending.push(seeds);
                }
                return Ok(pending.is_empty() || self.physical(Some(&pending), |_| 0, 250)?);
            }
        }
        // With neither a forced root cut nor a cheap linear class, a large
        // unconditioned inventory offers no bounded-cherry completion target.
        // Return its reusable colored floor to ordinary search instead.
        if self.peel.cuts.is_empty() && !self.affordable(0) && self.affordable(3) && rows > 20_000 {
            return Ok(false);
        }
        if rows <= 1_500_000 {
            let cap = self.cap.clone();
            let stop = self
                .deadline
                .slice(if self.peel.cuts.is_empty() { 100 } else { 235 });
            let start = COUNT.then(std::time::Instant::now);
            let done = leaf_quotient::with_proper_lower(
                self.case,
                self.support,
                pinned,
                &cap,
                &stop,
                Limits::default(),
                |table| self.finish_inventory(table),
            )?;
            self.stats.inventory_ns += elapsed(start);
            match done {
                Some(InventoryStep::Done(done)) => return Ok(done),
                Some(InventoryStep::Candidates(sets)) => {
                    return self.finish_candidates(pinned, sets)
                }
                None => {}
            }
        }
        if !self.affordable(2) && !self.affordable(3) && self.finish_small_classes(8192)? {
            return Ok(true);
        }
        self.physical(None, |_| 0, 100)
    }

    fn finish_bushy_flag(&mut self, pinned: Mask) -> Result<bool, String> {
        if let Some(b) = leaf_quotient::bushy_bounds(
            self.case,
            self.support,
            pinned,
            &self.cap,
            &self.deadline.slice(50),
            Limits::default(),
        )? {
            self.stats.bushy_bound = true;
            if b.root_lower >= self.cap {
                return Ok(true);
            }
            for bound in self.bounds[1..].iter_mut().flatten() {
                if *bound < b.at_least_two {
                    *bound = b.at_least_two.clone();
                }
            }
            if (1..4).all(|c| !self.affordable(c)) {
                return self.finish_small_classes(128);
            }
        }
        Ok(false)
    }

    fn finish_inventory(
        &mut self,
        table: &mut leaf_quotient::MixedInventory<'_, '_, '_, O>,
    ) -> Result<InventoryStep, String> {
        use super::quotient_replay::FRACTION_BITS;
        let cover = if self.affordable(3) {
            table.seed_cover()?
        } else {
            table.seed_bounds()?
        };
        if let Some(seeds) = cover {
            self.stats.small_seed_cover =
                seeds.strategy == leaf_quotient::SeedStrategy::SmallEdgeCover;
            self.stats.seed_inventories = Some(seeds.seeds.len());
            if seeds.root_lower >= self.cap || seeds.seeds.is_empty() {
                return Ok(InventoryStep::Done(true));
            }
            if seeds.seeds.len() <= 32 {
                return Ok(InventoryStep::Candidates(seeds.seeds));
            }
            if seeds.seeds.len() <= 512 {
                let matches: Vec<_> = seeds.seeds.into_iter().map(|s| s.cherries).collect();
                return self
                    .physical(Some(&matches), |s| table.proper_at(s, FRACTION_BITS), 120)
                    .map(InventoryStep::Done);
            }
        }
        self.physical(None, |s| table.proper_at(s, FRACTION_BITS), 90)
            .map(InventoryStep::Done)
    }

    fn finish_candidates(
        &mut self,
        pinned: Mask,
        mut sets: Vec<leaf_quotient::SeedBound>,
    ) -> Result<bool, String> {
        // Each candidate is a separate conditional proof. Drop the unrestricted
        // table before building it; never combine bounds from different matchings.
        // Optimize the exactly schedulable classes before spending work on H>=4.
        // A better witness can make a previously affordable higher class disappear.
        sets.sort_unstable_by(|a, b| {
            (a.cherries.len() > 3)
                .cmp(&(b.cherries.len() > 3))
                .then_with(|| a.lower.cmp(&b.lower))
                .then_with(|| a.cherries.cmp(&b.cherries))
        });
        // An improved witness can tighten outside caps as well as root-class bounds.
        // Retry only unfinished families and only after a strict decrease.
        let few = sets.len() <= 3;
        for _ in 0..2 {
            let pass_cap = self.cap.clone();
            for seed in &mut sets {
                let h = seed.cherries.len();
                if h == 0 || !self.affordable((h - 1).min(3)) || seed.lower >= self.cap {
                    continue;
                }
                if self.deadline.reached_now() {
                    break;
                }
                if h == 1 {
                    let result =
                        self.wing(Some(&seed.cherries), 1, 256, &self.deadline.slice(15))?;
                    if self.accept(result) {
                        seed.lower = self.cap.clone();
                    }
                    continue;
                }
                let cap = self.cap.clone();
                let result = leaf_quotient::with_fixed_inventory(
                    self.case,
                    self.support,
                    pinned,
                    &seed.cherries,
                    &cap,
                    &self.deadline.slice(if few { 130 } else { 90 }),
                    Limits::default(),
                    |table| {
                        if COUNT {
                            self.stats.fixed_outside_labels += table.outside_labels();
                            self.stats.fixed_pure_labels += table.pure_labels();
                            self.stats.fixed_complete_charts +=
                                usize::from(table.outside_complete());
                            self.stats.fixed_outside_ns += table.outside_ns();
                        }
                        if seed.lower < table.root_lower {
                            seed.lower = table.root_lower.clone();
                        }
                        if table.root_lower >= self.cap {
                            return Ok(true);
                        }
                        if h == 3 {
                            if let Some(operands) = table.lowest_operands() {
                                self.stats.lowest_operands = Some(operands.len());
                                let stop = self.deadline.slice(75);
                                let r = hcherry::solve_lowest_operands(
                                    &self.case.graph,
                                    self.tree,
                                    self.support,
                                    &seed.cherries,
                                    operands,
                                    &self.cap,
                                    SeedLimits {
                                        max_work: 100_000,
                                        max_candidates: 2048,
                                    },
                                    |m| self.case.card(m).map(|v| v.borrow().clone()),
                                    || stop.reached_now(),
                                )?;
                                if self.accept(r) {
                                    return Ok(true);
                                }
                            }
                        }
                        if h <= 3 {
                            let start = COUNT.then(std::time::Instant::now);
                            let stop = self.deadline.slice(if few { 190 } else { 90 });
                            self.stats.wing_calls += 1;
                            let r = hcherry::solve_junction_cherries(
                                &self.case.graph,
                                self.tree,
                                self.support,
                                &seed.cherries,
                                &self.cap,
                                SeedLimits {
                                    max_work: 2_000_000,
                                    max_candidates: 250_000,
                                },
                                |m| self.case.card(m).map(|v| v.borrow().clone()),
                                || stop.reached_now(),
                                |m| table.eligible(m),
                                |m| table.pure_operand(m),
                            )?;
                            self.stats.wing_ns += elapsed(start);
                            if self.accept(r) {
                                return Ok(true);
                            }
                        }
                        let start = COUNT.then(std::time::Instant::now);
                        let exact = super::quotient_replay::replay_filtered(
                            self.case,
                            self.support,
                            &self.cap,
                            &self.deadline.slice(120),
                            |s| {
                                table
                                    .proper_at(s, super::quotient_replay::FRACTION_BITS)
                                    .max(
                                        self.peel
                                            .proper_lower(s, super::quotient_replay::FRACTION_BITS),
                                    )
                            },
                            Some(std::slice::from_ref(&seed.cherries)),
                            |s| table.eligible(s),
                        )?;
                        if let Some((cost, plan)) = exact.best {
                            self.offer(cost, plan);
                        }
                        self.stats.physical_ns += elapsed(start);
                        self.stats.physical = Some(exact.stats);
                        Ok(exact.complete)
                    },
                )?;
                let complete = match result {
                    Some(done) => done,
                    None if h <= 3 => {
                        let r =
                            self.wing(Some(&seed.cherries), h, 8192, &self.deadline.slice(60))?;
                        self.accept(r)
                    }
                    None => false,
                };
                if complete {
                    seed.lower = self.cap.clone();
                }
            }
            if self.cap == pass_cap || self.deadline.reached_now() {
                break;
            }
        }
        Ok(sets.iter().all(|s| {
            s.lower >= self.cap
                || (!s.cherries.is_empty() && !self.affordable((s.cherries.len() - 1).min(3)))
        }))
    }

    fn physical(
        &mut self,
        matches: Option<&[Vec<Mask>]>,
        mut inventory_proper: impl FnMut(Mask) -> u128,
        ms: u64,
    ) -> Result<bool, String> {
        let start = COUNT.then(std::time::Instant::now);
        let exact = super::quotient_replay::replay_with(
            self.case,
            self.support,
            &self.cap,
            &self.deadline.slice(ms),
            |s| {
                self.peel
                    .proper_lower(s, super::quotient_replay::FRACTION_BITS)
                    .max(inventory_proper(s))
            },
            matches,
        )?;
        if let Some((cost, plan)) = exact.best {
            self.offer(cost, plan);
        }
        self.stats.physical_ns += elapsed(start);
        self.stats.physical = Some(exact.stats);
        Ok(exact.complete)
    }

    fn finish_small_classes(&mut self, candidates: usize) -> Result<bool, String> {
        for i in 0..2 {
            if self.affordable(i) {
                let stop = self.deadline.slice(if i == 0 { 25 } else { 40 });
                let r = self.wing(None, i + 1, candidates, &stop)?;
                if self.accept(r) {
                    self.bounds[i] = Some(self.cap.clone());
                }
            }
        }
        Ok((0..4).all(|i| !self.affordable(i)))
    }

    fn wing(
        &mut self,
        seeds: Option<&[Mask]>,
        h: usize,
        candidates: usize,
        deadline: &SearchDeadline,
    ) -> Result<CherryResult, String> {
        self.stats.wing_calls += 1;
        let start = COUNT.then(std::time::Instant::now);
        let limits = SeedLimits {
            max_work: 8 * candidates,
            max_candidates: candidates,
        };
        let card = |mask| self.case.card(mask).map(|v| v.borrow().clone());
        let stop = || deadline.reached_now();
        let g = &self.case.graph;
        let result = match seeds {
            Some(seeds) => hcherry::solve_fixed_cherries(
                g,
                self.tree,
                self.support,
                seeds,
                &self.cap,
                limits,
                card,
                stop,
            ),
            None if h == 1 => {
                hcherry::solve_one_cherry(g, self.tree, self.support, &self.cap, limits, card, stop)
            }
            None => hcherry::solve_two_cherries(
                g,
                self.tree,
                self.support,
                &self.cap,
                limits,
                card,
                stop,
            ),
        };
        self.stats.wing_ns += elapsed(start);
        result
    }

    fn offer(&mut self, cost: BigUint, plan: JoinTree) {
        if cost < self.cap {
            self.cap = cost;
            self.best = Some(plan);
        }
    }

    fn accept(&mut self, result: CherryResult) -> bool {
        if let Some((cost, plan)) = result.best {
            self.offer(cost, plan);
        }
        result.complete
    }
}

fn mask_rows(tree: &FactorizedTreeData, mask: Mask) -> usize {
    fn visit(tree: &FactorizedTreeData, m: Mask, v: usize, p: usize, total: &mut usize) -> usize {
        let mut rooted = 1usize;
        for (w, _) in &tree.adj_q[v] {
            if *w != p && m & (1 << w) != 0 {
                rooted = rooted.saturating_mul(1usize.saturating_add(visit(tree, m, *w, v, total)));
            }
        }
        *total = total.saturating_add(rooted);
        rooted
    }
    let mut total = 0;
    if mask != 0 {
        visit(
            tree,
            mask,
            mask.trailing_zeros() as usize,
            usize::MAX,
            &mut total,
        );
    }
    total
}
