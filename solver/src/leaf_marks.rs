//! Compact strict-cap marker replay when the outside edge union is tiny.

use std::mem::size_of;

use num_bigint::BigUint;

use super::super::model::SearchDeadline;

use super::{
    vertices, ArcChoices, Attempt, Chart, Halt, Mask, Outside, SeedBound, State, COUNT_SLOTS,
    VERTICES,
};

const MAX_EDGES: usize = 5;
const MASK_SLOTS: usize = 1 << MAX_EDGES;
const MARK_MASK: u64 = (MASK_SLOTS - 1) as u64;
const MAX_PHASE_MS: u64 = 90;
const MAX_PHASE_WORK: usize = 12_000_000;
const MAX_EXTRA_BYTES: usize = 8 << 20;
const MAX_TOTAL_BYTES: usize = 32 << 20;
const UNREACHED: u32 = u32::MAX;

/// `eligible_edges` must contain every affordable pair from the complete outside
/// pass, in oriented child-vertex coordinates. `None` leaves an existing cover
/// untouched; `Some` is the complete strict marked chart, not a heuristic cover.
pub(super) fn replay(
    chart: &mut Chart<'_, '_, 1>,
    outside: &Outside,
    root: State,
    eligible_edges: Mask,
    edge_costs: &[u64; VERTICES],
    root_cost: &BigUint,
    incumbent: &BigUint,
    scale: &BigUint,
) -> Attempt<Option<Vec<SeedBound>>> {
    if eligible_edges.count_ones() as usize > MAX_EDGES {
        return Ok(None);
    }
    let deadline = chart.budget.deadline.slice(MAX_PHASE_MS);
    let result = marked(
        chart,
        outside,
        root,
        eligible_edges,
        edge_costs,
        root_cost,
        incumbent,
        scale,
        &deadline,
    );
    match result {
        Ok(seeds) => Ok(Some(seeds)),
        Err(Halt::Exhausted) => Ok(None),
        Err(error) => Err(error),
    }
}

fn marked(
    chart: &mut Chart<'_, '_, 1>,
    outside: &Outside,
    root: State,
    eligible_edges: Mask,
    edge_costs: &[u64; VERTICES],
    root_cost: &BigUint,
    incumbent: &BigUint,
    scale: &BigUint,
    deadline: &SearchDeadline,
) -> Attempt<Vec<SeedBound>> {
    let start_work = chart.budget.work;
    let markers = Markers::new(chart, eligible_edges);
    let mut rows = MarkRows::new(chart, outside, root, &markers, incumbent, scale)?;
    let mut minima = Minima::new();
    let mut charges = [0; COUNT_SLOTS];
    let mut reached = 0usize;

    // The inside build numbers core children before parents. Singleton appends
    // stay in the same row and use an earlier count.
    for (row, caps) in outside.rows[..=root.row].iter().enumerate() {
        let Some(caps) = caps else {
            continue;
        };
        rows.start_row(row);
        let core = chart.rows[row].core;
        let core_size = core.count_ones() as usize;
        chart.charges(core, &mut charges[..caps.len()]);
        for (count, &cap) in caps.iter().enumerate() {
            if cap == 0 {
                rows.end_state();
                continue;
            }
            if reached & 127 == 0
                && (deadline.reached_now() || chart.budget.work - start_work >= MAX_PHASE_WORK)
            {
                return Err(Halt::Exhausted);
            }
            reached += 1;
            chart.budget.step(1)?;
            let size = core_size + count;
            let charge = if size < 3 { 0 } else { charges[count] };
            let rest = cap.saturating_sub(charge);
            match size {
                1 => minima.lower(0, 0, rest),
                2 => {
                    for v in vertices(chart.cherry_edges(core) & eligible_edges) {
                        minima.lower(markers.by_vertex[v], edge_costs[v], rest);
                    }
                }
                _ if rest > 0 => {
                    let mut arcs = ArcChoices::new(chart, State::new(row, count));
                    while let Some(arc) = arcs.next(chart)? {
                        let left = rows.get(arc.left);
                        if left.is_empty() {
                            continue;
                        }
                        if let Some(right) = arc.right {
                            let right = rows.get(right);
                            if right.is_empty() {
                                continue;
                            }
                            chart.budget.step(left.len() * right.len())?;
                            minima.combine(left, right, rest, markers.matchings);
                        } else {
                            chart.budget.step(left.len())?;
                            for &packed in left {
                                let (mask, cost) = unpack(packed);
                                minima.lower(mask, cost, rest);
                            }
                        }
                    }
                }
                _ => {}
            }
            rows.push(&mut minima, charge)?;
            rows.end_state();
        }
    }
    if deadline.reached_now() || chart.budget.work - start_work >= MAX_PHASE_WORK {
        return Err(Halt::Exhausted);
    }
    let mut seeds = Vec::new();
    for &packed in rows.get(root) {
        let (mask, cost) = unpack(packed);
        let lower = root_cost + chart.grid.lower_scaled(cost, scale);
        if lower < *incumbent {
            let mut cherries = markers.cherries(mask);
            cherries.sort_unstable();
            seeds.push(SeedBound { cherries, lower });
        }
    }
    seeds.sort_unstable_by(|a, b| a.cherries.cmp(&b.cherries));
    Ok(seeds)
}

struct Markers {
    by_vertex: [u8; VERTICES],
    edges: [Mask; MAX_EDGES],
    matchings: u32,
}

impl Markers {
    fn new(chart: &Chart<'_, '_, 1>, eligible_edges: Mask) -> Self {
        let mut by_vertex = [0; VERTICES];
        let mut edges = [0; MAX_EDGES];
        for (color, v) in vertices(eligible_edges).enumerate() {
            by_vertex[v] = 1 << color;
            edges[color] = chart.layout.parent[v] | ((1 as Mask) << v);
        }
        let mut matchings = 0;
        for mask in 0u8..(1 << eligible_edges.count_ones()) {
            let mut used = 0;
            let mut valid = true;
            for (color, &edge) in edges.iter().enumerate() {
                if mask & (1 << color) != 0 {
                    if edge & used != 0 {
                        valid = false;
                        break;
                    }
                    used |= edge;
                }
            }
            if valid {
                matchings |= 1 << mask;
            }
        }
        Self {
            by_vertex,
            edges,
            matchings,
        }
    }

    fn cherries(&self, mask: u8) -> Vec<Mask> {
        self.edges
            .iter()
            .enumerate()
            .filter_map(|(i, &edge)| (mask & (1 << i) != 0).then_some(edge))
            .collect()
    }
}

// Prefix record offsets per outside count, with one base index per core row.
struct MarkRows {
    bases: Vec<u32>,
    ends: Vec<u32>,
    entries: Vec<u64>,
    limit: usize,
}

impl MarkRows {
    fn new(
        chart: &Chart<'_, '_, 1>,
        outside: &Outside,
        root: State,
        markers: &Markers,
        incumbent: &BigUint,
        scale: &BigUint,
    ) -> Attempt<Self> {
        let outside_headers = outside.rows.capacity() * size_of::<Option<Box<[u64]>>>();
        let outside_data = outside.labels * size_of::<u64>();
        let outside_boxes =
            outside.rows.iter().filter(|row| row.is_some()).count() * 2 * size_of::<usize>();
        let resident = chart.table_bytes() + outside_headers + outside_data + outside_boxes;
        let available = MAX_EXTRA_BYTES.min(MAX_TOTAL_BYTES.saturating_sub(resident));
        let record_offset_bytes = (root.row + outside.labels + 2) * size_of::<u32>();
        // Root output survives while compact rows are still borrowed. Count both
        // exact payload and transient widening of the scaled grid conversion.
        let output_record_bytes = 2 * incumbent.bits().div_ceil(8) as usize
            + 2 * size_of::<SeedBound>()
            + MAX_EDGES * size_of::<Mask>()
            + 32;
        let output_bytes = output_record_bytes * markers.matchings.count_ones() as usize
            + 4 * (incumbent.bits().max(scale.bits()).div_ceil(8) as usize + 64);
        let record_bytes = available
            .checked_sub(record_offset_bytes + output_bytes)
            .ok_or(Halt::Exhausted)?;
        let limit = (record_bytes / size_of::<u64>()).min(chart.budget.limits.max_seed_labels);
        if limit < outside.reached
            || outside.labels >= UNREACHED as usize
            || limit >= UNREACHED as usize
        {
            return Err(Halt::Exhausted);
        }
        let mut bases = reserved(root.row + 1)?;
        bases.resize(root.row + 1, UNREACHED);
        let mut ends = reserved(outside.labels + 1)?;
        ends.push(0);
        let entries = reserved(limit)?;
        Ok(Self {
            bases,
            ends,
            entries,
            limit,
        })
    }

    fn start_row(&mut self, row: usize) {
        self.bases[row] = (self.ends.len() - 1) as u32;
    }

    fn end_state(&mut self) {
        self.ends.push(self.entries.len() as u32);
    }

    #[inline]
    fn get(&self, state: State) -> &[u64] {
        let base = self.bases[state.row];
        if base == UNREACHED {
            return &[];
        }
        let start = base as usize + state.count;
        &self.entries[self.ends[start] as usize..self.ends[start + 1] as usize]
    }

    fn push(&mut self, minima: &mut Minima, charge: u64) -> Attempt<()> {
        let mut touched = std::mem::take(&mut minima.touched);
        if touched.count_ones() as usize > self.limit - self.entries.len() {
            return Err(Halt::Exhausted);
        }
        while touched != 0 {
            let mask = touched.trailing_zeros() as usize;
            touched &= touched - 1;
            let value = std::mem::replace(&mut minima.values[mask], u64::MAX) + charge;
            self.entries.push((value << MAX_EDGES) | mask as u64);
        }
        Ok(())
    }
}

fn reserved<T>(capacity: usize) -> Attempt<Vec<T>> {
    let mut values = Vec::new();
    values
        .try_reserve_exact(capacity)
        .map_err(|_| Halt::Exhausted)?;
    Ok(values)
}

struct Minima {
    values: [u64; MASK_SLOTS],
    touched: u32,
}

impl Minima {
    fn new() -> Self {
        Self {
            values: [u64::MAX; MASK_SLOTS],
            touched: 0,
        }
    }

    #[inline]
    fn lower(&mut self, mask: u8, value: u64, cap: u64) {
        let old = &mut self.values[mask as usize];
        if value < cap && value < *old {
            *old = value;
            self.touched |= 1 << mask;
        }
    }

    fn combine(&mut self, left: &[u64], right: &[u64], cap: u64, matchings: u32) {
        for &lhs in left {
            let (a, x) = unpack(lhs);
            if x >= cap {
                continue;
            }
            for &rhs in right {
                let (b, y) = unpack(rhs);
                let union = a | b;
                if a & b == 0 && (matchings & (1 << union)) != 0 {
                    self.lower(union, x + y, cap);
                }
            }
        }
    }
}

#[inline]
fn unpack(packed: u64) -> (u8, u64) {
    ((packed & MARK_MASK) as u8, packed >> MAX_EDGES)
}

#[cfg(test)]
mod tests {
    use std::time::Instant;

    use super::super::super::model::PreparedInput;
    use super::super::{
        exact_charge, mixed_chart, Layout, Limits, Projection, SeedPolicy, SeedStrategy,
    };
    use super::*;

    #[test]
    fn compact_marks_match_the_direct_recurrence_with_pendant_and_core_cherries() {
        let json = br#"{"cases":[{"name":"packed-cherries","n":6,"m":5,
            "edges":[[0,1],[1,2],[2,3],[1,4],[2,5]],
            "base_cards":["1","2","3","4","5/7","11/13"],
            "edge_selectivities":["1/2","2/3","3/4","3","2/5"],"card_floor":"1/3"}]}"#;
        let input: crate::input::InputRoot<'_, Mask> = serde_json::from_slice(json).unwrap();
        let PreparedInput::Factorized(case) =
            PreparedInput::prepare(input.cases.into_iter().next().unwrap()).unwrap()
        else {
            panic!("expected a factorized fixture");
        };
        let deadline = SearchDeadline::new(Instant::now(), None);
        let layout = Layout::new(&case, case.graph.full, Projection::Mixed { pinned: 0 }).unwrap();
        let root_cost = exact_charge(&case, case.graph.full).unwrap();
        let all_edges = vertices(layout.support)
            .filter(|&v| layout.parent[v] != 0)
            .fold(0, |mask, v| mask | ((1 as Mask) << v));
        for cap in [15u32, 100] {
            let incumbent = &root_cost + &case.scale * cap;
            let (mut chart, top) = mixed_chart::<1>(
                &layout,
                &root_cost,
                &incumbent,
                &case,
                &deadline,
                Limits::default(),
            )
            .unwrap();
            let root = top.unwrap();
            let (direct, strategy) = chart
                .seed_matchings(&case, root, &root_cost, &incumbent, SeedPolicy::Keep)
                .unwrap();
            assert_eq!(strategy, SeedStrategy::Direct);
            assert!(!direct.is_empty());
            let outside = chart
                .outside(root, Limits::default().max_seed_labels, 2)
                .unwrap();
            let edge_costs = chart.grid_cherry_prices(&case).unwrap();
            let packed = marked(
                &mut chart,
                &outside,
                root,
                all_edges,
                &edge_costs,
                &root_cost,
                &incumbent,
                &case.scale,
                &deadline,
            )
            .unwrap();
            let unpack = |seeds: Vec<SeedBound>| {
                seeds
                    .into_iter()
                    .map(|bound| (bound.cherries, bound.lower))
                    .collect::<Vec<_>>()
            };
            assert_eq!(unpack(packed), unpack(direct));
        }
    }
}
