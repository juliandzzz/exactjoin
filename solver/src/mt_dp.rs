//! Maximum-touch decomposition of floor-free product trees. Only the terminal and
//! prepared exterior subtrees (dummies) carry numerical parameters. Structural
//! transitions and replay are shared by the exact and rounded optimizers.

use super::cardinality::{CardinalityOracle, FactorizedTreeData};
use super::model::{
    exact_result_fields, rat_add as add, rat_mul, validate_plan, Graph, JoinTree, Mask,
    PreparedCase, Rational, SearchDeadline,
};
use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::Zero;
use serde_json::{json, Value};
use std::borrow::Borrow;
use std::cmp::Ordering;
use std::collections::HashMap;
use std::time::Instant;

/// The automatic route is deliberately narrower than the supported domain:
/// a contracting regular comb with at most two different pendant multipliers.
pub(super) fn auto_eligible<O: CardinalityOracle>(case: &PreparedCase<O>) -> bool {
    let Some(tree) = case.factorized_tree() else {
        return false;
    };
    let g = &case.graph;
    if g.n < 16 || g.m + 1 != g.n || tree.floor.is_some() {
        return false;
    }
    let (core, tips) = core_masks(g);
    if tips.count_ones() != 2 || core.count_ones() as usize * 2 != g.n || !positive(tree) {
        return false;
    }
    let mut distinct = Vec::with_capacity(2);
    for u in ids(core) {
        if (g.adjacency[u] & !core).count_ones() != 1 {
            return false;
        }
        for (v, q) in &tree.adj_q[u] {
            if core & (1 << v) == 0 {
                if q.numerator >= q.denominator {
                    return false;
                }
                if !distinct.contains(&q) {
                    if distinct.len() == 2 {
                        return false;
                    }
                    distinct.push(q);
                }
            }
        }
    }
    true
}

pub(super) fn run<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    eps: Option<&str>,
    started: Instant,
    mut deadline: SearchDeadline,
    instrument: bool,
) -> Result<Value, String> {
    let algorithm = if eps.is_some() {
        "mt-fptas"
    } else {
        "mt-exact"
    };
    let eps = eps
        .map(|s| {
            let value = Rational::parse(s).map_err(|e| format!("--mt-eps: {e}"))?;
            if value.numerator.is_zero() || value.numerator > value.denominator {
                return Err("--mt-eps must be in (0,1]".to_string());
            }
            Ok(value)
        })
        .transpose()?;
    let tree = case
        .factorized_tree()
        .ok_or_else(|| format!("{algorithm} requires a factorized tree"))?;
    if tree.floor.as_ref().is_some_and(|f| !f.numerator.is_zero()) || !positive(tree) {
        return Err(format!(
            "{algorithm} requires a floor-free tree with positive bases and selectivities"
        ));
    }
    let (core, tips) = core_masks(&case.graph);
    let c = tips.count_ones() as usize;
    // The chosen tip can never lie beyond a downward boundary. Every dummy
    // has a different remaining tip below it, even in a branching core.
    let max_ports = c.saturating_sub(1);
    let grid = eps
        .as_ref()
        .map(|e| (&e.denominator * (4 * (max_ports + 1) * tree.n)).div_ceil(&e.numerator));
    let root = ids(tips).next().or_else(|| ids(core).next()).unwrap_or(0);
    let mut stats = Stats::default();
    let result = if deadline.reached_now() {
        None
    } else {
        Solver::new(tree, core, root, grid, &mut deadline, &mut stats).solve(case.graph.full, root)
    };
    let elapsed = started.elapsed().as_nanos();
    let completed = if let Some((lower, plan)) = result.filter(|_| !deadline.reached_now()) {
        Some(verified_result(case, eps.as_ref(), lower, plan, elapsed)?)
    } else {
        None
    };
    let mut out = completed
        .filter(|_| !deadline.reached_now())
        .unwrap_or_else(|| {
            json!({
                "status": "timeout", "optimal": false, "exact_certified": false,
                "complete_algorithm_ns": null, "complete_algorithm_with_teardown_ns": null,
                "validation_ns": null, "teardown_ns": null,
                "cost": null, "value": null, "lower_bound": null, "certified_ratio": null,
                "normalized_value": null, "root_cardinality": null,
                "plan": null, "plan_valid": false, "plan_internal_nodes": null,
            })
        });
    out["algorithm"] = json!(algorithm);
    out["case"] = json!(case.name);
    out["n"] = json!(tree.n);
    out["m"] = json!(case.graph.m);
    out["cardinality_mode"] = json!(O::MODE);
    out["cardinality_rows"] = json!(case.cardinality_rows());
    out["counters_instrumented"] = json!(instrument);
    out["rational_scale"] = json!(case.scale.to_string());
    out["eps"] = json!(eps.as_ref().map(Rational::to_string_exact));
    out["core_leaf_count"] = json!(c);
    out["max_ports"] = json!(max_ports);
    out["mt_states"] = json!(stats.states);
    out["mt_transitions"] = json!(stats.transitions);
    let wall = started.elapsed();
    out["optimizer_wall_ns"] = json!(wall.as_nanos());
    out["elapsed_ms"] = json!(wall.as_secs_f64() * 1000.0);
    Ok(out)
}

fn verified_result<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    eps: Option<&Rational>,
    lower: Rational,
    plan: JoinTree,
    elapsed: u128,
) -> Result<Value, String> {
    let validation = Instant::now();
    let checked = validate_plan(case, &plan)?;
    let exact = &checked.scaled_cost * &lower.denominator == &case.scale * &lower.numerator;
    // The singleton has both costs zero. Its certificate ratio is one.
    let ratio = if exact {
        Rational::one()
    } else {
        Rational::new(
            &checked.scaled_cost * &lower.denominator,
            &case.scale * &lower.numerator,
        )?
    };
    let upper = eps.map_or_else(Rational::one, |e| add(e, &Rational::one()));
    if ratio.numerator < ratio.denominator || compare(&ratio, &upper).is_gt() {
        return Err("MT plan replay violates its cost certificate".into());
    }
    let root_card = case.card(case.graph.full)?;
    let normalized = if case.graph.n == 1 {
        BigUint::ZERO
    } else {
        &checked.scaled_cost - root_card.borrow()
    };
    let (_, value) = exact_result_fields(case, &checked.scaled_cost);
    Ok(json!({
        "status": if exact { "optimal" } else { "approximate" },
        "optimal": exact, "exact_certified": exact,
        "complete_algorithm_ns": elapsed, "complete_algorithm_with_teardown_ns": elapsed,
        "teardown_ns": 0, "cost": value, "value": value,
        "lower_bound": lower.to_string_exact(), "certified_ratio": ratio.to_string_exact(),
        "normalized_value": case.original_value(&normalized).to_string_exact(),
        "root_cardinality": case.original_value(root_card.borrow()).to_string_exact(),
        "plan": plan.to_json(), "plan_valid": true, "plan_internal_nodes": checked.internal_nodes,
        "validation_ns": validation.elapsed().as_nanos(),
    }))
}

fn positive(tree: &FactorizedTreeData) -> bool {
    tree.raw_bases
        .iter()
        .chain(&tree.rooting.parent_edge)
        .all(|x| !x.numerator.is_zero())
}

fn ids(mut mask: Mask) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if mask == 0 {
            return None;
        }
        let v = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        Some(v)
    })
}

fn core_masks(g: &Graph) -> (Mask, Mask) {
    let core = ids(g.full)
        .filter(|&v| g.adjacency[v].count_ones() >= 2)
        .fold(0, |m, v| m | (1 << v));
    let tips = ids(core)
        .filter(|&v| (g.adjacency[v] & core).count_ones() == 1)
        .fold(0, |m, v| m | (1 << v));
    (core, tips)
}

/// If even a fully leaf-reduced site is noncontracting across every core
/// edge, every connected core branch has multiplier >= 1 (multiply one
/// directed factor per site). Rotate each q <= 1 leaf down to its own
/// anchor, in increasing q order: it crosses only such branches or larger
/// leaves. An optimum then needs no nonempty pendant tail. Every remaining
/// core cut is still available by C on the far side then P of its dummy.
fn pendants_first(tree: &FactorizedTreeData, core: Mask) -> bool {
    if core.count_ones() < 2 {
        return false;
    }
    let mut local = vec![Rational::one(); tree.n];
    for u in ids(core) {
        for (v, q) in &tree.adj_q[u] {
            if core & (1 << v) == 0 {
                if q.numerator > q.denominator {
                    return false;
                }
                local[u] = rat_mul(&local[u], q);
            }
        }
    }
    ids(core).all(|u| {
        tree.adj_q[u].iter().all(|(v, q)| {
            core & (1 << v) == 0
                || &q.numerator * &local[*v].numerator >= &q.denominator * &local[*v].denominator
        })
    })
}

#[derive(Default)]
struct Stats {
    states: u64,
    transitions: u64,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct State {
    t: usize,
    live: Mask,  // real core sites and active pendants, excluding the terminal
    dummy: Mask, // prepared tasks, indexed by outside core endpoint
}

#[derive(Clone, Copy)]
struct Step {
    collapse: Option<usize>, // None postpones the intact branch instead
    x: usize,
    z: usize,
    tail: Mask,
    toll: Number,
    exterior: Number,
}

// In a core path there is at most one dummy. Keep that entire memo key
// inline; only branching cores need a dynamically sized tuple.
#[derive(PartialEq, Eq, Hash)]
enum Dummies {
    Empty,
    One(Number),
    Many(Box<[Number]>),
}

impl Dummies {
    fn from_mask(mask: Mask, value: impl Fn(usize) -> Number) -> Self {
        match mask.count_ones() {
            0 => Self::Empty,
            1 => Self::One(value(mask.trailing_zeros() as usize)),
            _ => Self::Many(ids(mask).map(value).collect()),
        }
    }

    fn values(&self) -> &[Number] {
        match self {
            Self::Empty => &[],
            Self::One(v) => std::slice::from_ref(v),
            Self::Many(v) => v,
        }
    }
}

#[derive(PartialEq, Eq, Hash)]
struct Ports {
    b: Number,
    a: Dummies, // increasing dummy endpoint id
}

struct Table {
    state: State,
    steps: Option<Vec<Step>>,
    memo: HashMap<Ports, usize>,
}

struct Choice {
    cost: Rational,
    split: Option<(usize, usize, usize)>, // step and two child choices
}

struct Solver<'a> {
    core: Mask,
    parent: Vec<usize>,
    child: Vec<Mask>,
    desc: Vec<Mask>,
    base: Vec<Number>,
    q: Vec<Number>,
    leaves: Vec<usize>,
    pendants_first: bool,
    numbers: Numbers,
    index: HashMap<State, usize>,
    tables: Vec<Table>,
    choices: Vec<Choice>,
    deadline: &'a mut SearchDeadline,
    stats: &'a mut Stats,
}

impl<'a> Solver<'a> {
    fn new(
        tree: &FactorizedTreeData,
        core: Mask,
        root: usize,
        grid: Option<BigUint>,
        deadline: &'a mut SearchDeadline,
        stats: &'a mut Stats,
    ) -> Self {
        let n = tree.n;
        let mut numbers = Numbers::new(grid);
        let base = tree
            .raw_bases
            .iter()
            .map(|b| numbers.port(b.clone()))
            .collect();
        let mut parent = vec![root; n];
        let mut child = vec![0; n];
        let mut desc: Vec<Mask> = (0..n).map(|v| 1 << v).collect();
        let mut q = vec![ONE; n];
        let mut walk = vec![root];
        for i in 0..n {
            let u = walk[i];
            for (v, value) in &tree.adj_q[u] {
                if *v != parent[u] {
                    parent[*v] = u;
                    child[u] |= 1 << v;
                    q[*v] = numbers.intern(value.clone());
                    walk.push(*v);
                }
            }
        }
        for &v in walk[1..].iter().rev() {
            desc[parent[v]] |= desc[v];
        }
        let mut leaves: Vec<_> = ids(desc[root] & !core & !(1 << root)).collect();
        leaves.sort_by(|&a, &b| compare(&numbers.values[q[a]], &numbers.values[q[b]]));
        Self {
            core,
            parent,
            child,
            desc,
            base,
            q,
            leaves,
            pendants_first: pendants_first(tree, core),
            numbers,
            index: HashMap::new(),
            tables: Vec::new(),
            choices: Vec::new(),
            deadline,
            stats,
        }
    }

    fn solve(&mut self, full: Mask, root: usize) -> Option<(Rational, JoinTree)> {
        let start = self.table(State {
            t: root,
            live: full ^ (1 << root),
            dummy: 0,
        });
        let best = self.query(
            start,
            Ports {
                b: self.base[root],
                a: Dummies::Empty,
            },
        )?;
        let mut prepared = vec![None; self.parent.len()];
        let plan = self.replay(start, best, JoinTree::Leaf(root), &mut prepared);
        Some((self.choices[best].cost.clone(), plan))
    }

    fn table(&mut self, state: State) -> usize {
        *self.index.entry(state).or_insert_with(|| {
            let id = self.tables.len();
            self.tables.push(Table {
                state,
                steps: None,
                memo: HashMap::new(),
            });
            id
        })
    }

    // Each child decreases 2 * real sites + active pendants + dummies. A
    // postponed sole direct chain would not decrease it, so exclude that P.
    fn steps(&mut self, s: State) -> Option<Vec<Step>> {
        let real = s.live & self.core;
        let mut steps = Vec::new();
        if real == 0 && (s.dummy == 0 || (s.live == 0 && s.dummy.is_power_of_two())) {
            return Some(steps);
        }
        let direct = self.child[s.t] & (s.live | s.dummy);
        let mut low = real;
        let mut tail = s.live ^ real;
        for pos in 0..=self.leaves.len() {
            if pos > 0 {
                let bit = 1 << self.leaves[pos - 1];
                if tail & bit == 0 {
                    continue;
                }
                tail ^= bit;
                low |= bit;
            }
            if self.pendants_first && tail != 0 {
                continue;
            }
            let toll = if tail == 0 {
                ZERO
            } else {
                let word = self.word(tail);
                let delta = self.constant(low);
                self.numbers.mul(delta, word)
            };
            for i in ids(real | s.dummy) {
                if self.deadline.expired() {
                    return None;
                }
                let bit = 1 << i;
                let live = low & self.desc[i];
                let dummy = s.dummy & self.desc[i];
                let outside = State {
                    t: s.t,
                    live: low ^ live,
                    dummy: s.dummy ^ dummy,
                };
                if real & bit != 0 {
                    let x = self.table(State {
                        t: i,
                        live: live ^ bit,
                        dummy,
                    });
                    let z = self.table(State {
                        dummy: outside.dummy | bit,
                        ..outside
                    });
                    steps.push(Step {
                        collapse: Some(i),
                        x,
                        z,
                        tail,
                        toll,
                        exterior: self.constant(live),
                    });
                }
                if direct != bit {
                    let x = self.table(State {
                        t: self.parent[i],
                        live,
                        dummy,
                    });
                    let z = self.table(outside);
                    steps.push(Step {
                        collapse: None,
                        x,
                        z,
                        tail,
                        toll,
                        exterior: self.constant(outside.live),
                    });
                }
            }
        }
        debug_assert!(!steps.is_empty());
        Some(steps)
    }

    fn constant(&mut self, mask: Mask) -> Number {
        ids(mask).fold(ONE, |acc, v| self.numbers.mul(acc, self.q[v]))
    }

    fn word(&mut self, mask: Mask) -> Number {
        let mut cost = Rational::zero();
        let mut acc = ONE;
        for &v in &self.leaves {
            if mask & (1 << v) != 0 {
                acc = self.numbers.mul(acc, self.q[v]);
                cost = add(&cost, &self.numbers.values[acc]);
            }
        }
        self.numbers.intern(cost)
    }

    fn query(&mut self, id: usize, ports: Ports) -> Option<usize> {
        if let Some(&known) = self.tables[id].memo.get(&ports) {
            return Some(known);
        }
        if self.deadline.expired() {
            return None;
        }
        self.stats.states += 1;
        let s = self.tables[id].state;
        debug_assert_eq!(ports.a.values().len(), s.dummy.count_ones() as usize);
        if self.tables[id].steps.is_none() {
            self.tables[id].steps = Some(self.steps(s)?);
        }
        let len = self.tables[id].steps.as_ref().unwrap().len();
        let mut best = None;
        if len == 0 {
            let factor = ports
                .a
                .values()
                .first()
                .copied()
                .unwrap_or_else(|| self.word(s.live));
            let value = self.numbers.mul(ports.b, factor);
            best = Some(Choice {
                cost: self.numbers.values[value].clone(),
                split: None,
            });
        } else {
            let total = self.numbers.product(ports.b, ports.a.values());
            for j in 0..len {
                if self.deadline.expired() {
                    return None;
                }
                self.stats.transitions += 1;
                let step = self.tables[id].steps.as_ref().unwrap()[j];
                let (px, pz) = self.split_ports(s, &ports, step);
                let x = self.query(step.x, px)?;
                let z = self.query(step.z, pz)?;
                let mut cost = add(&self.choices[x].cost, &self.choices[z].cost);
                if step.toll != ZERO {
                    let toll = self.numbers.mul(total, step.toll);
                    cost = add(&cost, &self.numbers.values[toll]);
                }
                if best
                    .as_ref()
                    .is_none_or(|old| compare(&cost, &old.cost).is_lt())
                {
                    best = Some(Choice {
                        cost,
                        split: Some((j, x, z)),
                    });
                }
            }
        }
        let choice = self.choices.len();
        self.choices.push(best.expect("nonempty MT recurrence"));
        self.tables[id].memo.insert(ports, choice);
        Some(choice)
    }

    // Within each child, no input port is used twice. Thus the product of
    // port errors can only grow at rounding, by at most (1 + 1/K)^(1+|J|)
    // per level. There are < 2n levels. Inherited ports are already on-grid.
    fn split_ports(&mut self, s: State, ports: &Ports, step: Step) -> (Ports, Ports) {
        let old = |v: usize| ports.a.values()[(s.dummy & ((1 << v) - 1)).count_ones() as usize];
        let ax = Dummies::from_mask(self.tables[step.x].state.dummy, old);
        let dz = self.tables[step.z].state.dummy;
        let (bx, az) = if let Some(i) = step.collapse {
            // X starts on singleton i. Its entire prepared output including
            // the entering edge is passed as one new dummy to Z.
            let v = self.numbers.product(step.exterior, ax.values());
            let new = self.numbers.round(v);
            let az = Dummies::from_mask(dz, |j| if i == j { new } else { old(j) });
            (self.base[i], az)
        } else {
            // Z runs first; X then attaches to the resulting terminal.
            let az = Dummies::from_mask(dz, old);
            let b = self.numbers.mul(ports.b, step.exterior);
            let v = self.numbers.product(b, az.values());
            (self.numbers.round(v), az)
        };
        (Ports { b: bx, a: ax }, Ports { b: ports.b, a: az })
    }

    // Values may be memoized across different exterior supports. Replay
    // substitutes the actual plans, consuming each prepared dummy once.
    fn replay(
        &self,
        id: usize,
        best: usize,
        mut b: JoinTree,
        a: &mut [Option<JoinTree>],
    ) -> JoinTree {
        let s = self.tables[id].state;
        let tail = if let Some((j, x, z)) = self.choices[best].split {
            let step = self.tables[id].steps.as_ref().expect("expanded MT state")[j];
            if let Some(i) = step.collapse {
                a[i] = Some(self.replay(step.x, x, JoinTree::Leaf(i), a));
                b = self.replay(step.z, z, b, a);
            } else {
                b = self.replay(step.z, z, b, a);
                b = self.replay(step.x, x, b, a);
            }
            step.tail
        } else if s.dummy != 0 {
            let block = a[s.dummy.trailing_zeros() as usize]
                .take()
                .expect("prepared dummy");
            return JoinTree::Join(Box::new(b), Box::new(block));
        } else {
            s.live
        };
        for &v in &self.leaves {
            if tail & (1 << v) != 0 {
                b = JoinTree::Join(Box::new(b), Box::new(JoinTree::Leaf(v)));
            }
        }
        b
    }
}

// Intern exact, reduced scales once. The DP keys and repeated products then
// only hash small indices, even when epsilon needs more than a machine limb.
type Number = usize;
const ZERO: Number = 0;
const ONE: Number = 1;

struct Numbers {
    grid: Option<BigUint>,
    values: Vec<Rational>,
    index: HashMap<Rational, Number>,
    products: HashMap<(Number, Number), Number>,
    rounded: HashMap<Number, Number>,
}

impl Numbers {
    fn new(grid: Option<BigUint>) -> Self {
        let mut numbers = Self {
            grid,
            values: Vec::new(),
            index: HashMap::new(),
            products: HashMap::new(),
            rounded: HashMap::new(),
        };
        numbers.intern(Rational::zero());
        numbers.intern(Rational::one());
        numbers
    }

    fn intern(&mut self, value: Rational) -> Number {
        *self.index.entry(value).or_insert_with_key(|v| {
            let id = self.values.len();
            self.values.push(v.clone());
            id
        })
    }

    fn port(&mut self, value: Rational) -> Number {
        let value = self.intern(value);
        self.round(value)
    }

    fn round(&mut self, id: Number) -> Number {
        let Some(k) = &self.grid else { return id };
        if let Some(&known) = self.rounded.get(&id) {
            return known;
        }
        let value = round_down(&self.values[id], k);
        let rounded = self.intern(value);
        self.rounded.insert(id, rounded);
        rounded
    }

    fn mul(&mut self, a: Number, b: Number) -> Number {
        if a == ONE || b == ZERO {
            return b;
        }
        if b == ONE || a == ZERO {
            return a;
        }
        let key = (a.min(b), a.max(b));
        if let Some(&id) = self.products.get(&key) {
            return id;
        }
        let product = rat_mul(&self.values[a], &self.values[b]);
        let id = self.intern(product);
        self.products.insert(key, id);
        id
    }

    fn product(&mut self, start: Number, xs: &[Number]) -> Number {
        xs.iter().fold(start, |p, &x| self.mul(p, x))
    }
}

fn compare(a: &Rational, b: &Rational) -> Ordering {
    if a.denominator == b.denominator {
        return a.numerator.cmp(&b.numerator);
    }
    (&a.numerator * &b.denominator).cmp(&(&b.numerator * &a.denominator))
}

fn round_down(x: &Rational, k: &BigUint) -> Rational {
    // Normalize x / 2^j into [1,2). Bit lengths give j or j+1; the
    // correction and floor are integer operations, including for x < 1.
    debug_assert!(!x.numerator.is_zero());
    let mut up = x.numerator.bits().saturating_sub(x.denominator.bits());
    let mut down = x.denominator.bits().saturating_sub(x.numerator.bits());
    if (&x.numerator << down) < (&x.denominator << up) {
        if up > 0 {
            up -= 1;
        } else {
            down += 1;
        }
    }
    let m = ((&x.numerator * k) << down) / (&x.denominator << up);
    Rational::new(m << up, k << down).expect("positive geometric grid denominator")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{parse_options, run_request};

    fn solve(c: &Value, algorithm: &str, extra: &[&str]) -> Result<Value, String> {
        let options = parse_options(
            ["--input", "-", "--algorithm", algorithm]
                .into_iter()
                .chain(extra.iter().copied())
                .map(str::to_owned),
        )?;
        let encoded = c.to_string();
        let case = serde_json::from_str(&encoded).unwrap();
        Ok(super::super::execute::run_case(case, &options)?.remove(0))
    }

    fn tree(parents: &[usize], leaves: &[usize]) -> Value {
        let k = parents.len() + 1;
        let n = k + leaves.len();
        let edges: Vec<_> = parents
            .iter()
            .chain(leaves)
            .enumerate()
            .map(|(i, &p)| [p, i + 1])
            .collect();
        let bases: Vec<_> = (0..n).map(|i| if i < k { "100" } else { "1" }).collect();
        let factors: Vec<_> = (1..n).map(|i| if i < k { "1" } else { "1/10" }).collect();
        json!({"name":"mt", "n":n, "m":n-1, "edges":edges,"base_cards":bases,"edge_selectivities":factors})
    }

    fn comb(m: usize) -> Value {
        tree(&(0..m - 1).collect::<Vec<_>>(), &(0..m).collect::<Vec<_>>())
    }

    #[test]
    fn equal_q_comb_b14() {
        let c = comb(14);
        let start = Instant::now();
        let row = solve(&c, "mt-exact", &[]).unwrap();
        eprintln!(
            "B_14: {:?}, {} states, {} transitions",
            start.elapsed(),
            row["mt_states"],
            row["mt_transitions"]
        );
        assert_eq!(row["status"], "optimal");
        assert_eq!(row["cost"], "100000020022740");
        assert_eq!(row["max_ports"], 1);
        assert_eq!(row["plan_internal_nodes"], 27);
        assert_eq!(row["plan_valid"], true);
    }

    fn rat(v: &Value) -> Rational {
        Rational::parse(v.as_str().unwrap()).unwrap()
    }

    fn differential(c: &Value, tips: u32) {
        let oracle = solve(c, "dpccp", &[]).unwrap();
        let exact = solve(c, "mt-exact", &[]).unwrap();
        assert_eq!(oracle["status"], "optimal");
        assert_eq!(exact["status"], "optimal");
        assert_eq!(exact["cost"], oracle["value"], "{c}");
        assert_eq!(exact["normalized_value"], oracle["normalized_value"]);
        assert_eq!(exact["lower_bound"], exact["value"]);
        assert_eq!(exact["plan_valid"], true);
        assert_eq!(exact["core_leaf_count"], tips);
        assert_eq!(exact["max_ports"], tips.saturating_sub(1));
        let opt = rat(&oracle["value"]);
        for epsilon in ["1", "1/2", "1/5", "1/10"] {
            let row = solve(c, "mt-fptas", &["--mt-eps", epsilon]).unwrap();
            assert_eq!(row["plan_valid"], true);
            let lb = rat(&row["lower_bound"]);
            let replay = rat(&row["cost"]);
            assert_eq!(row["eps"], epsilon);
            let factor = add(&Rational::one(), &rat(&row["eps"]));
            assert!(compare(&lb, &opt).is_le(), "{c} {row}");
            assert!(compare(&opt, &replay).is_le(), "{c} {row}");
            assert!(
                compare(&replay, &rat_mul(&factor, &lb)).is_le(),
                "{c} {row}"
            );
            assert_eq!(row["exact_certified"], lb == replay);
            assert_eq!(row["optimal"], lb == replay);
            assert_eq!(rat_mul(&lb, &rat(&row["certified_ratio"])), replay);
        }
    }

    #[test]
    fn exact_and_rounded_match_dpccp_across_tree_shapes() {
        for m in 4..=7 {
            differential(&comb(m), 2);
        }
        for (mut c, tips) in [
            (tree(&[], &[]), 0),
            (tree(&[], &[0]), 0),
            (tree(&[], &[0, 0, 0, 0, 0]), 0),
            (tree(&[0, 1, 2, 3], &[0, 4]), 2),
            (tree(&[0, 1, 2], &[0, 1, 1, 3, 3]), 2),
            (tree(&[0, 0, 0], &[1, 2, 3, 0, 0]), 3),
            (tree(&[0, 0, 0, 0], &[1, 2, 3, 4]), 4),
            (tree(&[0, 0, 0, 1, 1], &[2, 3, 4, 5]), 4),
        ] {
            let n = c["n"].as_u64().unwrap() as usize;
            let mut labels = |bases: &[&str], factors: &[&str]| {
                c["base_cards"] = json!(bases.iter().cycle().take(n).collect::<Vec<_>>());
                c["edge_selectivities"] =
                    json!(factors.iter().cycle().take(n - 1).collect::<Vec<_>>());
                differential(&c, tips);
            };
            labels(&["1"], &["1"]);
            labels(&["2", "3", "4"], &["1/11", "1/7"]);
            labels(&["5/3", "2", "11"], &["1/4", "1", "3/13"]);
            labels(&["9", "7", "4"], &["1/2", "3/4"]);
        }
    }

    #[test]
    fn near_ties_require_unrounded_plan_replay() {
        // Vertex zero is pendant. Rounding changes the preferred plan here.
        let c = json!({
            "name": "near", "n": 5, "m": 4,
            "edges": [[2,1],[0,1],[4,2],[3,2]], "base_cards": vec!["2"; 5],
            "edge_selectivities": ["124971/250000", "500103/1000000", "249947/500000", "499909/1000000"],
        });
        differential(&c, 2);
        let opt = solve(&c, "dpccp", &[]).unwrap();
        let row = solve(&c, "mt-fptas", &["--mt-eps", "1"]).unwrap();
        assert!(compare(&rat(&opt["value"]), &rat(&row["cost"])).is_lt());
    }

    #[test]
    fn high_bit_core_and_mixed_width_cli_batch() {
        let mut edges = vec![[0, 127], [127, 1]];
        edges.extend((2..127).map(|v| [0, v]));
        let wide = json!({
            "name": "wide", "n": 128, "m": 127, "edges": edges,
            "base_cards": vec!["1";128], "edge_selectivities": vec!["1";127],
        });
        let request = json!({"cases": [tree(&[], &[]), wide]});
        for algorithm in ["mt-exact", "mt-fptas"] {
            let options = parse_options(
                ["--input", "-", "--algorithm", algorithm]
                    .into_iter()
                    .map(str::to_owned),
            )
            .unwrap();
            let response =
                run_request(&serde_json::to_vec(&request).unwrap(), &options, 0).unwrap();
            let rows = response["results"].as_array().unwrap();
            assert_eq!(rows.len(), 2);
            assert_eq!(rows[0]["cost"], "0");
            assert_eq!(rows[0]["certified_ratio"], "1");
            assert_eq!(rows[1]["cost"], "127");
            assert_eq!(rows[1]["plan_valid"], true);
        }
    }

    #[test]
    fn exact_grid_floor_handles_small_large_and_boundary_values() {
        let k = BigUint::from(173u32);
        let alpha = Rational::parse("174/173").unwrap();
        for text in [
            "1e-121",
            "1/3",
            "1/2",
            "11/12",
            "1",
            "1.999999999999999999999",
            "2",
            "1e137",
        ] {
            let x = Rational::parse(text).unwrap();
            let y = round_down(&x, &k);
            assert_eq!(y, round_down(&y, &k));
            assert!(compare(&y, &x).is_le());
            assert!(compare(&x, &rat_mul(&alpha, &y)).is_le());
        }
        let mut c = comb(3);
        c["base_cards"][0] = json!("1/3");
        c["card_floor"] = json!("0");
        let row = solve(&c, "mt-fptas", &[]).unwrap();
        assert_eq!(row["eps"], "1/2");
        assert_eq!(row["exact_certified"], false);
        assert_eq!(row["status"], "approximate");
        assert_eq!(
            solve(&c, "mt-fptas", &["--mt-eps", ".2"]).unwrap()["eps"],
            "1/5"
        );
        assert_eq!(
            solve(&c, "mt-fptas", &["--mt-eps", "1e-33"]).unwrap()["plan_valid"],
            true
        );
    }

    #[test]
    fn validates_domain_and_timeout() {
        let c = comb(3);
        for s in ["0", "-1", "3/2", "2/0", "bad"] {
            assert!(solve(&c, "mt-fptas", &["--mt-eps", s])
                .unwrap_err()
                .contains("--mt-eps"));
        }
        assert!(solve(&c, "mt-exact", &["--mt-eps", "1"]).is_err());
        for alg in ["mt-exact", "mt-fptas"] {
            let row = solve(&c, alg, &["--timeout-ms", "0"]).unwrap();
            assert_eq!(row["status"], "timeout");
            assert!(row["plan"].is_null() && row["lower_bound"].is_null());
            let mut bad = c.clone();
            bad["card_floor"] = json!("1");
            assert!(solve(&bad, alg, &[]).unwrap_err().contains("floor-free"));
            for key in ["base_cards", "edge_selectivities"] {
                let mut bad = c.clone();
                bad[key][0] = json!("0");
                assert!(solve(&bad, alg, &[]).unwrap_err().contains("positive"));
            }
            let cycle = json!({"name":"cycle", "n":3, "m":3,"edges":[[0,1],[1,2],[2,0]], "base_cards":vec!["1";3], "edge_selectivities":vec!["1";3]});
            let table = json!({"name":"table", "n":1,"m":0,"edges":[],"cards":{"1":"2"}});
            for bad in [cycle, table] {
                assert!(solve(&bad, alg, &[])
                    .unwrap_err()
                    .contains("factorized tree"));
            }
        }
    }

    #[test]
    fn unfinished_tree_search_hands_off_after_both_fast_checks() {
        use super::super::{model::PreparedInput, support_bnb};
        use crate::bnb_config::{SupportBnbConfig, EXACT_AUTO_TREE};

        // A probe-only warmup avoids relying on the speed of the test host.
        let config = SupportBnbConfig {
            quotient_warmup_ms: Some(0),
            ..EXACT_AUTO_TREE
        };
        // The alternating classes leave 786,324 connected supports in the
        // residual core, above the single-class chart budget of 300,000.
        let mut c = comb(32);
        for i in 0..32 {
            c["base_cards"][i] = json!(if i % 5 == 0 { "16" } else { "8" });
            c["edge_selectivities"][31 + i] = json!(if i % 2 == 1 { "1/2" } else { "1/4" });
        }
        for i in 0..31 {
            c["edge_selectivities"][i] = json!(if i % 3 == 0 { "1/8" } else { "1/4" });
        }
        let text = c.to_string();
        let PreparedInput::Factorized(case) =
            PreparedInput::prepare(serde_json::from_str(&text).unwrap()).unwrap()
        else {
            unreachable!()
        };
        let result = support_bnb::run_stage(&case, config, None, false, None).unwrap();
        assert!(matches!(result, support_bnb::Stage::MaximumTouch));
        let timeout =
            support_bnb::run_stage(&case, config, Some(std::time::Duration::ZERO), false, None)
                .unwrap();
        assert!(matches!(timeout, support_bnb::Stage::Finished(row) if row["status"] == "timeout"));
    }

    #[test]
    fn auto_only_admits_long_floorless_contracting_regular_combs() {
        use super::super::model::PreparedInput;
        let eligible = |c: &Value| {
            let text = c.to_string();
            let PreparedInput::Factorized(case) =
                PreparedInput::prepare(serde_json::from_str(&text).unwrap()).unwrap()
            else {
                unreachable!()
            };
            auto_eligible(&case)
        };
        assert!(!eligible(&comb(7)));
        let mut c = comb(8);
        assert!(eligible(&c));
        c["card_floor"] = json!("0");
        assert!(!eligible(&c));
        c["card_floor"] = Value::Null;
        c["edge_selectivities"][7] = json!("1/2");
        assert!(eligible(&c));
        c["edge_selectivities"][8] = json!("1/3");
        assert!(!eligible(&c));
        c["edge_selectivities"][7] = json!("1");
        assert!(!eligible(&c));
        let mut easy = comb(8);
        easy["base_cards"] = json!(vec!["1"; 16]);
        assert!(eligible(&easy));
        let out = solve(&easy, "exact-auto", &[]).unwrap();
        assert_eq!(out["dispatch_engine"], "tree-bnb-quotient");
        assert_eq!(out["value"], solve(&easy, "mt-exact", &[]).unwrap()["cost"]);
    }
}
