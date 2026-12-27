#[path = "support_cuts.rs"]
mod cuts;
#[path = "local_shape_cache.rs"]
mod local_shape_cache;

use local_shape_cache::{ChartId, LocalShapes, MIN_REGION, NO_CHART, WARMUP_PROBES};

use std::borrow::Borrow;
use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap};
use std::hash::{BuildHasherDefault, Hasher};
use std::time::{Duration, Instant};

use num_bigint::BigUint;
use num_traits::Zero;
use serde::Serialize;
use serde_json::{json, Value};

use super::cardinality::CardinalityOracle;
use super::colored_chart::FallbackBounds;
use super::model::{
    exact_result_fields, validate_plan, JoinTree, Mask, PreparedCase, SearchDeadline,
};
use super::{bushy_ikkbz, cyclic_bounds, cyclic_wings, strong_bounds};
use crate::bnb_config::SupportBnbConfig;

#[derive(Default)]
struct MaskFxHasher(u64);

impl Hasher for MaskFxHasher {
    #[inline]
    fn finish(&self) -> u64 {
        // Multiplication alone leaves the low bucket bits identical for all
        // supports differing only at high vertices. Fold those bits back in.
        let x = (self.0 ^ (self.0 >> 33)).wrapping_mul(0xff51_afd7_ed55_8ccd);
        x ^ (x >> 33)
    }

    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.write_u64(u64::from(b));
        }
    }

    #[inline]
    fn write_u64(&mut self, value: u64) {
        self.0 = (self.0.rotate_left(5) ^ value).wrapping_mul(0x517cc1b727220a95);
    }

    #[inline]
    fn write_u128(&mut self, value: u128) {
        let upper = (value >> u64::BITS) as u64;
        // The small-mask path is exactly the original one-word hash.
        if upper != 0 {
            self.write_u64(upper);
        }
        self.write_u64(value as u64);
    }
}

type MaskMap<T = usize> = HashMap<Mask, T, BuildHasherDefault<MaskFxHasher>>;

pub(crate) fn run_support_bnb<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    config: SupportBnbConfig,
    timeout: Option<Duration>,
    instrument: bool,
) -> Result<Value, String> {
    run_support_bnb_with_seed(case, config, timeout, instrument, None)
}

pub(crate) fn run_support_bnb_with_seed<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    config: SupportBnbConfig,
    timeout: Option<Duration>,
    instrument: bool,
    initial_seed: Option<(BigUint, JoinTree)>,
) -> Result<Value, String> {
    match run_stage(case, config, timeout, instrument, initial_seed)? {
        Stage::Finished(row) => Ok(row),
        Stage::MaximumTouch => unreachable!("only exact-auto enables the MT handoff"),
    }
}

pub(super) enum Stage {
    Finished(Value),
    MaximumTouch,
}

pub(super) fn run_stage<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    config: SupportBnbConfig,
    timeout: Option<Duration>,
    instrument: bool,
    initial_seed: Option<(BigUint, JoinTree)>,
) -> Result<Stage, String> {
    if instrument {
        execute::<O, true>(case, config, timeout, initial_seed)
    } else {
        execute::<O, false>(case, config, timeout, initial_seed)
    }
}

fn execute<O: CardinalityOracle, const COUNT: bool>(
    case: &PreparedCase<O>,
    config: SupportBnbConfig,
    timeout: Option<Duration>,
    initial_seed: Option<(BigUint, JoinTree)>,
) -> Result<Stage, String> {
    let started = Instant::now();
    if config.use_star_certificate {
        if let Some((center, leaves)) = case.exact_star_leaf_order() {
            return execute_star_certificate::<O, COUNT>(case, config, center, leaves, started)
                .map(Stage::Finished);
        }
    }
    let eligible = config.local_shape_bound
        && case.graph.n >= MIN_REGION as usize
        && case.factorized_tree().is_some()
        && LocalShapes::fits_root(
            case.graph.n as u32,
            &case.scale,
            config.two_cherry_search || config.shape_cherry_classes,
        );
    let config = SupportBnbConfig {
        local_shape_bound: eligible,
        // In combined mode G runs only with a regional triple-class certificate.
        two_cherry_search: config.two_cherry_search && (!config.local_shape_bound || eligible),
        ..config
    };
    let shape_proper = if config.shape_bound {
        case.factorized_tree()
            .map(|tree| strong_bounds::proper_scaled(tree, &case.scale))
    } else {
        None
    };
    let mut work = Work {
        shape_bound_used: shape_proper.is_some(),
        ..Work::default()
    };
    if COUNT {
        work.shape_bound_root_proper = shape_proper
            .as_ref()
            .map(|proper| case.original_value(&proper[case.graph.n]).to_string_exact());
    }
    let mut search = Search::<O, COUNT> {
        case,
        config,
        index: MaskMap::default(),
        previews: HashMap::default(),
        cyclic: None,
        shape_proper,
        local_shapes: None,
        fallback: None,
        startup: None,
        terminal: None,
        nodes: Vec::new(),
        cherries: Vec::new(),
        edge_lams: Vec::new(),
        deadline: SearchDeadline::new(started, timeout),
        work,
        chain_cache: HashMap::default(),
        warmup: None,
        root_pair_floor: None,
        cached_branch_entries: 0,
        is_path: case.graph.adjacency.iter().all(|&m| m.count_ones() <= 2),
    };
    let (optimum, plan) = match search.solve(initial_seed) {
        Ok(solution) => solution,
        Err(Stop::MaximumTouch) => return Ok(Stage::MaximumTouch),
        Err(Stop::Input(message)) => return Err(message),
        Err(Stop::Interrupted(reason)) => {
            let optimizer_wall_ns = started.elapsed().as_nanos();
            let work = search.finish_work();
            return Ok(Stage::Finished(json!({
                "algorithm": config.algorithm,
                "status": reason.status(),
                "optimal": false,
                "case": case.name,
                "n": case.graph.n,
                "m": case.graph.m,
                "counters_instrumented": COUNT,
                "cardinality_mode": O::MODE,
                "cardinality_rows": case.cardinality_rows(),
                "optimizer_wall_ns": optimizer_wall_ns,
                "complete_algorithm_ns": null,
                "complete_algorithm_with_teardown_ns": null,
                "teardown_ns": null,
                "validation_ns": null,
                "value": null,
                "normalized_value": null,
                "root_cardinality": null,
                "plan": null,
                "plan_valid": false,
                "plan_internal_nodes": null,
                "stats": COUNT.then_some(work),
            })));
        }
    };
    let teardown_started = Instant::now();
    let complete_algorithm_ns = teardown_started.duration_since(started).as_nanos();
    let work = search.finish_work();
    let teardown_ns = teardown_started.elapsed().as_nanos();
    let complete_algorithm_with_teardown_ns = complete_algorithm_ns + teardown_ns;
    finalize_optimal::<O, COUNT>(
        case,
        config.algorithm,
        &optimum,
        &plan,
        complete_algorithm_ns,
        teardown_ns,
        complete_algorithm_with_teardown_ns,
        work,
    )
    .map(Stage::Finished)
}

fn execute_star_certificate<O: CardinalityOracle, const COUNT: bool>(
    case: &PreparedCase<O>,
    config: SupportBnbConfig,
    center: usize,
    leaves: &[usize],
    started: Instant,
) -> Result<Value, String> {
    let mut mask = (1 as Mask) << center;
    let mut plan = JoinTree::Leaf(center);
    let mut optimum = BigUint::zero();
    let mut work = Work {
        star_certificate_used: true,
        ..Work::default()
    };
    for &leaf in leaves {
        mask |= (1 as Mask) << leaf;
        if COUNT {
            work.cardinality_value_queries += 1;
            work.cardinality_oracle_calls += 1;
        }
        optimum += case.card(mask)?.borrow();
        plan = JoinTree::Join(Box::new(plan), Box::new(JoinTree::Leaf(leaf)));
    }
    let complete_algorithm_ns = started.elapsed().as_nanos();
    if COUNT {
        work.initial_incumbent = Some(case.original_value(&optimum).to_string_exact());
    }
    finalize_optimal::<O, COUNT>(
        case,
        config.algorithm,
        &optimum,
        &plan,
        complete_algorithm_ns,
        0,
        complete_algorithm_ns,
        work,
    )
}

#[allow(clippy::too_many_arguments)]
fn finalize_optimal<O: CardinalityOracle, const COUNT: bool>(
    case: &PreparedCase<O>,
    algorithm: &str,
    optimum: &BigUint,
    plan: &JoinTree,
    complete_algorithm_ns: u128,
    teardown_ns: u128,
    complete_algorithm_with_teardown_ns: u128,
    work: Work,
) -> Result<Value, String> {
    let validation_started = Instant::now();
    let verified = validate_plan(case, plan)?;
    if &verified.scaled_cost != optimum {
        return Err(format!(
            "{algorithm}: extracted value {optimum} differs from plan {}",
            verified.scaled_cost
        ));
    }
    let validation_ns = validation_started.elapsed().as_nanos();
    let root_card = if case.graph.n > 1 {
        case.card(case.graph.full)?.borrow().clone()
    } else {
        BigUint::zero()
    };
    let normalized = optimum - &root_card;
    let (_, value) = exact_result_fields(case, optimum);
    let (_, normalized_value) = exact_result_fields(case, &normalized);
    let (_, root_cardinality) = exact_result_fields(case, &root_card);
    Ok(json!({
        "algorithm": algorithm,
        "status": "optimal",
        "optimal": true,
        "case": case.name,
        "n": case.graph.n,
        "m": case.graph.m,
        "counters_instrumented": COUNT,
        "cardinality_mode": O::MODE,
        "cardinality_rows": case.cardinality_rows(),
        "complete_algorithm_ns": complete_algorithm_ns,
        "teardown_ns": teardown_ns,
        "complete_algorithm_with_teardown_ns": complete_algorithm_with_teardown_ns,
        "validation_ns": validation_ns,
        "value": value,
        "normalized_value": normalized_value,
        "root_cardinality": root_cardinality,
        "plan": plan.to_json(),
        "plan_valid": verified.root_mask == case.graph.full,
        "plan_internal_nodes": verified.internal_nodes,
        "stats": COUNT.then_some(work),
    }))
}

#[derive(Default, Serialize)]
struct Work {
    memo_supports: u64,
    expanded_supports: u64,
    candidate_cuts: u64,
    certificate_rows_read: u64,
    certificate_extension_reads: u64,
    linear_cut_sets: u64,
    cut_evaluations: u64,
    cut_generator_visits: u64,
    cardinality_value_queries: u64,
    cardinality_oracle_calls: u64,
    greedy_pairs: u64,
    probes: u64,
    ikkbz_one_shot_solves: u64,
    ikkbz_heavy_peels: u64,
    d2_one_shot_solves: u64,
    h2_searches: u64,
    h2_witnesses: u64,
    h2_complete: u64,
    h2_one_shot_solves: u64,
    kernel_probes: u64,
    kernel_prunes: u64,
    initial_greedy_ns: u128,
    initial_incumbent: Option<String>,
    star_certificate_used: bool,
    shape_bound_used: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    cyclic_wings: Option<cyclic_wings::Stats>,
    #[serde(skip_serializing_if = "Option::is_none")]
    cyclic_wings_certified: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    cherry_quotient: Option<super::cherry_quotient::Stats>,
    #[serde(skip_serializing_if = "Option::is_none")]
    startup_dual: Option<super::startup_dual::Stats>,
    #[serde(skip_serializing_if = "Option::is_none")]
    terminal: Option<super::terminal::Stats>,
    shape_bound_root_proper: Option<String>,
    local_shape_charts: usize,
    local_shape_build_ns: u128,
    local_shape_root_build_ns: u128,
    local_shape_row_budget_bytes: usize,
    local_shape_prunes: u64,
    triple_shape_exclusions: u64,
    pair_shape_exclusions: u64,
    pair_shape_one_shots: u64,
}

#[derive(Clone, Copy)]
struct Cut(usize, usize);

struct PrevPeel {
    measure: bushy_ikkbz::Measure,
    min_vert: usize,
    adj_mask: Mask,
}

#[inline]
fn peel_gt(measure: &bushy_ikkbz::Measure, min_a: usize, prev: &PrevPeel) -> bool {
    measure
        .rank_cmp(&prev.measure)
        .then_with(|| min_a.cmp(&prev.min_vert))
        .is_gt()
}

const MAX_CACHED_NODE_BRANCHES: usize = 128;
const MAX_TOTAL_CACHED_BRANCHES: usize = 32_768;
const MAX_CHAIN_CACHE_ENTRIES: usize = 2_048;
const MAX_EAGER_NODES: usize = 262_144;

struct SpineKey {
    measure: bushy_ikkbz::Measure,
    min_vert: usize,
    blk_mask: Mask,
    adj_mask: Mask,
}

struct PeelBranch {
    left_mask: Mask,
    verts: Vec<usize>,
    suffix_cost: BigUint,
    spine: Option<Box<SpineKey>>,
}

enum Branch {
    Cut(Mask, Mask),
    Peel(Box<PeelBranch>),
}

enum Proof {
    Trivial,
    Greedy,
    Cut(Cut),
    Suffix(usize, Vec<usize>),
}

struct Incumbent {
    value: BigUint,
    cut: Cut,
}

struct CachedBranches {
    valid_until: Option<BigUint>,
    branches: Vec<Branch>,
}

struct Node {
    mask: Mask,
    size: u32,
    card: BigUint,
    improved_lower: Option<BigUint>,
    greedy: Option<Box<Incumbent>>,
    proof: Option<Box<Proof>>,
    cached: Option<Box<CachedBranches>>,
    ebij_checked: bool,
    fallback_checked: bool,
    chart: ChartId,
}

impl Node {
    #[inline]
    fn lower(&self) -> &BigUint {
        self.improved_lower.as_ref().unwrap_or(&self.card)
    }

    fn certify(&mut self, value: BigUint, proof: Proof) {
        self.improved_lower = Some(value);
        self.proof = Some(Box::new(proof));
        self.cached = None;
    }
}

#[derive(Debug)]
enum Stop {
    MaximumTouch,
    Interrupted(Interruption),
    Input(String),
}

#[derive(Debug)]
enum Interruption {
    Timeout,
    ProbeLimit,
}

impl Interruption {
    fn status(&self) -> &'static str {
        match self {
            Self::Timeout => "timeout",
            Self::ProbeLimit => "probe-limit",
        }
    }
}

type SearchResult<T> = Result<T, Stop>;

struct Search<'a, O, const COUNT: bool> {
    case: &'a PreparedCase<O>,
    config: SupportBnbConfig,
    index: MaskMap,
    previews: MaskMap<BigUint>,
    cyclic: Option<cyclic_bounds::Certificates>,
    shape_proper: Option<Box<[BigUint]>>,
    local_shapes: Option<Box<LocalShapes>>,
    fallback: Option<FallbackBounds>,
    startup: Option<super::startup_dual::Bounds>,
    terminal: Option<Box<super::terminal::Search<'a>>>,
    nodes: Vec<Node>,
    cherries: Vec<(Mask, usize)>,
    edge_lams: Vec<(Mask, BigUint, BigUint)>,
    deadline: SearchDeadline,
    work: Work,
    chain_cache: HashMap<(Mask, u8), Vec<bushy_ikkbz::FlatBlock>, BuildHasherDefault<MaskFxHasher>>,
    cached_branch_entries: usize,
    is_path: bool,
    root_pair_floor: Option<BigUint>,
    warmup: Option<(Instant, Option<u64>)>,
}

impl<O: CardinalityOracle, const COUNT: bool> Search<'_, O, COUNT> {
    fn solve(
        &mut self,
        initial_seed: Option<(BigUint, JoinTree)>,
    ) -> SearchResult<(BigUint, JoinTree)> {
        let mut wing_seed = initial_seed;
        if wing_seed.is_none() && self.config.cyclic_wings {
            let (outcome, stats) =
                cyclic_wings::solve(self.case, &mut self.deadline).map_err(Stop::Input)?;
            if COUNT {
                self.work.cardinality_value_queries +=
                    stats.setup_cardinality_reads + stats.cardinality_reads;
                self.work.cyclic_wings = Some(stats);
                self.work.cyclic_wings_certified =
                    Some(matches!(outcome, cyclic_wings::Outcome::Certified { .. }));
            }
            match outcome {
                cyclic_wings::Outcome::Certified { cost, plan } => {
                    return Ok((cost, plan));
                }
                cyclic_wings::Outcome::TimedOut => {
                    return Err(Stop::Interrupted(Interruption::Timeout));
                }
                cyclic_wings::Outcome::Feasible { cost, plan } => {
                    wing_seed = Some((cost, plan));
                }
                cyclic_wings::Outcome::Skipped => {}
            }
        }
        let root = self.optimize(wing_seed)?;
        Ok((self.nodes[root].lower().clone(), self.plan(root, false)))
    }

    fn optimize(&mut self, wing_seed: Option<(BigUint, JoinTree)>) -> SearchResult<usize> {
        if self.config.use_cyclic_bounds && self.case.graph.m >= self.case.graph.n {
            self.cyclic = self.case.cyclic_certificates();
            if let Some(cert) = &self.cyclic {
                self.work.certificate_rows_read = cert.table_rows_read;
                self.work.certificate_extension_reads = cert.table_extension_reads;
            }
        }
        if self.config.use_cherry
            || self.config.filter_budget_cuts
            || self.config.edge_bijection_cherry_lb
            || self.config.single_cherry_linearity
            || self.config.active_core_collapse
            || self.config.lindp_seeding
            || self.config.two_cherry_search
        {
            self.initialize_cherries()?;
        }
        let greedy_started = COUNT.then(Instant::now);
        let root = self.greedy()?;
        if let Some((cost, plan)) = wing_seed {
            self.install_seed(&cost, &plan)?;
        }
        if self.config.excess_prefix && self.nodes[root].proof.is_none() {
            self.seed_excess_prefix(root)?;
        }
        let limit = self.config.max_probes;
        let defer_lindp = self.config.lindp_seeding
            && self.nodes[root].proof.is_none()
            && self.case.factorized_tree().is_some()
            && self.case.graph.n >= 8
            && !self.is_path;
        if defer_lindp && limit.is_none_or(|max| max > 8) {
            const QUICK_ROOT_PROBES: u64 = 8;
            let quick_cap = self.greedy_value(root).clone();
            self.config.max_probes = Some(QUICK_ROOT_PROBES);
            let quick = self.probe(root, &quick_cap, None);
            self.config.max_probes = limit;
            match quick {
                Ok(_) => {
                    if let Some(started) = greedy_started {
                        self.work.initial_greedy_ns = started.elapsed().as_nanos();
                        self.work.initial_incumbent = Some(
                            self.case
                                .original_value(self.greedy_value(root))
                                .to_string_exact(),
                        );
                    }
                    return Ok(root);
                }
                Err(Stop::Interrupted(Interruption::ProbeLimit))
                    if limit != Some(self.work.probes) => {}
                Err(other) => return Err(other),
            }
            self.refresh_greedy_values();
            if self.nodes[root].proof.is_none() {
                let before = self.greedy_value(root).clone();
                self.seed_linearized_dp()?;
                if self.config.excess_prefix
                    && self.nodes[root].proof.is_none()
                    && self.greedy_value(root) < &before
                {
                    self.seed_excess_prefix(root)?;
                }
            }
        } else if defer_lindp {
            let before = self.greedy_value(root).clone();
            self.seed_linearized_dp()?;
            if self.config.excess_prefix
                && self.nodes[root].proof.is_none()
                && self.greedy_value(root) < &before
            {
                self.seed_excess_prefix(root)?;
            }
        }
        if self.config.two_cherry_search
            && !self.config.local_shape_bound
            && self.nodes[root].proof.is_none()
        {
            self.seed_two_cherries(root)?;
        }
        if let Some(started) = greedy_started {
            self.work.initial_greedy_ns = started.elapsed().as_nanos();
            self.work.initial_incumbent = Some(
                self.case
                    .original_value(self.greedy_value(root))
                    .to_string_exact(),
            );
        }
        if self.nodes[root].proof.is_some() {
            return Ok(root);
        }
        let cap = self.nodes[root].greedy.as_ref().unwrap().value.clone();
        // Interrupt only at a probe boundary. Completed memo proofs remain valid;
        // active frames have not published bounds from incomplete branch scans.
        const QUOTIENT_WARMUP: u64 = 256;
        if self.config.cherry_quotient
            && self.case.graph.n >= 16
            && self.case.factorized_tree().is_some()
            && limit.is_none_or(|max| QUOTIENT_WARMUP < max)
        {
            let warmup_ms = match (self.config.quotient_warmup_ms, self.deadline.remaining_ms()) {
                (Some(cap_ms), Some(rem)) => cap_ms.min((rem / 4).max(20)),
                (Some(cap_ms), None) => cap_ms,
                (None, _) => 45,
            };
            self.warmup = Some((Instant::now() + Duration::from_millis(warmup_ms), limit));
            self.config.max_probes = Some(QUOTIENT_WARMUP);
            let warmup = self.probe(root, &cap, None);
            self.warmup = None;
            self.config.max_probes = limit;
            match warmup {
                Ok(_) => return Ok(root),
                Err(Stop::Interrupted(Interruption::ProbeLimit))
                    if limit != Some(self.work.probes) => {}
                Err(other) => return Err(other),
            }
            self.refresh_greedy_values();
            if self.nodes[root].proof.is_some() {
                return Ok(root);
            }
            let mut startup = None;
            if self.config.startup_dual
                && limit.is_none()
                && !self.is_path
                && self.case.graph.n >= 32
            {
                if let Some(outcome) =
                    super::startup_dual::run(self.case, self.greedy_value(root), &self.deadline)
                        .map_err(Stop::Input)?
                {
                    if COUNT {
                        self.work.cardinality_value_queries += outcome.stats.oracle_reads;
                        self.work.startup_dual = Some(outcome.stats);
                    }
                    if let Some((cost, plan)) = outcome.best {
                        self.install_seed(&cost, &plan)?;
                    }
                    if self.deadline.reached_now() {
                        return Err(Stop::Interrupted(Interruption::Timeout));
                    }
                    startup = outcome.fallback;
                    if outcome.complete {
                        self.certify_node(root, self.greedy_value(root).clone(), Proof::Greedy);
                    }
                    if self.nodes[root].proof.is_some() {
                        return Ok(root);
                    }
                }
            }
            let cap = self.greedy_value(root).clone();
            if let Some(bounds) = startup.as_ref().filter(|_| self.case.graph.n > 64) {
                self.terminal = super::terminal::Search::new(
                    self.case,
                    bounds,
                    self.shape_proper.as_deref(),
                    &self.deadline,
                )
                .map(Box::new);
                if bounds.linear_root >= cap
                    && self.terminal.as_mut().is_some_and(|t| {
                        t.excludes(self.case.graph.full, &self.nodes[root].card, &cap)
                    })
                {
                    self.certify_node(root, cap, Proof::Greedy);
                    return Ok(root);
                }
            }
            let sliced_deadline = self.config.quotient_budget_pct.map(|pct| {
                let slice_ms = match self.deadline.remaining_ms() {
                    Some(rem) => {
                        let hi = (rem / 2).max(1);
                        let lo = 30.min(hi);
                        ((rem.saturating_mul(u64::from(pct))) / 100).clamp(lo, hi)
                    }
                    None => 250,
                };
                self.deadline.slice(slice_ms)
            });
            let quotient_deadline = sliced_deadline.as_ref().unwrap_or(&self.deadline);
            let (outcome, stats) =
                super::cherry_quotient::run::<O, COUNT>(self.case, &cap, quotient_deadline)
                    .map_err(Stop::Input)?;
            if COUNT {
                self.work.cardinality_value_queries += stats.oracle_reads;
                self.work.cherry_quotient = Some(stats);
            }
            if let Some((cost, plan)) = outcome.best {
                if cost >= cap {
                    return Err(Stop::Input("invalid cherry quotient incumbent".into()));
                }
                self.install_seed(&cost, &plan)?;
            }
            let bound = self.greedy_value(root).clone();
            if outcome.complete {
                self.certify_node(root, bound, Proof::Greedy);
            } else if self.nodes[root].proof.is_none() {
                if self.deadline.reached_now() {
                    return Err(Stop::Interrupted(Interruption::Timeout));
                }
                // Do not preempt a fast quotient proof on equal or repeated
                // pendant classes. Only the unfinished fallback is replaced.
                if self.config.mt_handoff && super::mt_dp::auto_eligible(self.case) {
                    return Err(Stop::MaximumTouch);
                }
                self.startup = startup;
                self.fallback = outcome.fallback;
                self.probe(root, &bound, None)?;
            }
        } else {
            self.probe(root, &cap, None)?;
        }
        debug_assert!(self.nodes[root].proof.is_some());
        Ok(root)
    }

    fn finish_work(mut self) -> Work {
        self.work.terminal = self.terminal.map(|t| t.stats);
        self.work.memo_supports = self.nodes.len() as u64;
        self.work.cardinality_oracle_calls = self.work.cardinality_value_queries
            + self.work.certificate_rows_read
            + self.work.certificate_extension_reads;
        self.work
    }

    #[inline]
    fn checkpoint(&mut self) -> SearchResult<()> {
        if self.deadline.expired() {
            Err(Stop::Interrupted(Interruption::Timeout))
        } else {
            Ok(())
        }
    }

    fn raw_card(&mut self, mask: Mask) -> SearchResult<BigUint> {
        if let Some(&id) = self.index.get(&mask) {
            return Ok(self.nodes[id].card.clone());
        }
        if let Some(price) = self.previews.get(&mask) {
            return Ok(price.clone());
        }
        if COUNT {
            self.work.cardinality_value_queries += 1;
        }
        let price = self.case.card(mask).map_err(Stop::Input)?;
        // Repeated previews dominate tree cut screening. Bound the retained
        // limb payload to 16 MiB and transfer ownership on memo insertion.
        const MAX_PREVIEWS: usize = 32_768;
        if self.config.startup_dual && price.borrow().bits() <= 4096 {
            if self.previews.len() == MAX_PREVIEWS {
                self.previews.clear();
            }
            self.previews.insert(mask, price.borrow().clone());
        }
        Ok(price.borrow().clone())
    }

    fn initialize_cherries(&mut self) -> SearchResult<()> {
        for i in 0..self.case.graph.n {
            let mut neighbors = self.case.graph.adjacency[i] & !(((1 as Mask) << i) - 1);
            while neighbors != 0 {
                let bit = neighbors & neighbors.wrapping_neg();
                neighbors ^= bit;
                let pair_mask = ((1 as Mask) << i) | bit;
                let id = self.id(pair_mask)?;
                self.cherries.push((pair_mask, id));
            }
        }
        self.cherries
            .sort_unstable_by(|&(_, a), &(_, b)| self.nodes[a].card.cmp(&self.nodes[b].card));
        if self.config.edge_bijection_cherry_lb {
            if let Some(tree) = self.case.factorized_tree() {
                let mut lams = Vec::with_capacity(self.cherries.len());
                for &(pair_mask, cid) in &self.cherries {
                    let u = pair_mask.trailing_zeros() as usize;
                    let v = (Mask::BITS - 1 - pair_mask.leading_zeros()) as usize;
                    let lam = tree.adj_lam[u]
                        .iter()
                        .find(|&&(nb, _)| nb == v)
                        .map(|(_, l)| l.clone())
                        .unwrap_or(BigUint::ZERO);
                    let delta = &self.nodes[cid].card - &lam;
                    lams.push((pair_mask, lam, delta));
                }
                self.edge_lams = lams;
            }
        }
        Ok(())
    }

    fn id(&mut self, mask: Mask) -> SearchResult<usize> {
        if let Some(&id) = self.index.get(&mask) {
            return Ok(id);
        }
        self.checkpoint()?;
        let size = mask.count_ones();
        let card = if size == 1 {
            BigUint::ZERO
        } else if let Some(price) = self.previews.remove(&mask) {
            price
        } else {
            if COUNT {
                self.work.cardinality_value_queries += 1;
            }
            self.case.card(mask).map_err(Stop::Input)?.borrow().clone()
        };
        let cherry = if self.config.use_cherry && size > 2 {
            self.cherries
                .iter()
                .find(|&&(pair_mask, _)| pair_mask & mask == pair_mask)
                .map(|&(_, id)| &self.nodes[id].card)
        } else {
            None
        };
        let mut improved_lower = cherry
            .max(self.shape_excess(size))
            .max(self.memo_excess(mask))
            .map(|excess| &card + excess);
        // Look up an already-memoized expanding-free kernel without BigUint arithmetic.
        if size > 2 && self.config.expanding_kernel && !self.is_path {
            if let Some(tree) = self.case.factorized_tree() {
                let kern = bushy_ikkbz::expanding_kernel_mask(&self.case.graph, tree, mask);
                if kern != mask {
                    if let Some(&kid) = self.index.get(&kern) {
                        let klb = (&card + self.nodes[kid].lower()) - &self.nodes[kid].card;
                        if improved_lower.as_ref().is_none_or(|cur| &klb > cur) {
                            improved_lower = Some(klb);
                        }
                    }
                }
            }
        }
        let id = self.nodes.len();
        self.index.insert(mask, id);
        self.nodes.push(Node {
            mask,
            size,
            card,
            improved_lower,
            greedy: None,
            proof: (size <= 2).then(|| Box::new(Proof::Trivial)),
            cached: None,
            ebij_checked: size <= 2,
            fallback_checked: self.fallback.is_some() || self.startup.is_some(),
            chart: NO_CHART,
        });
        Ok(id)
    }

    fn greedy(&mut self) -> SearchResult<usize> {
        let graph = &self.case.graph;
        let mut active = Vec::with_capacity(graph.n);
        for v in 0..graph.n {
            active.push((self.id((1 as Mask) << v)?, graph.adjacency[v]));
        }
        let mut heap = BinaryHeap::new();
        for (i, &(left, frontier)) in active.iter().enumerate() {
            for (j, &(right, _)) in active.iter().enumerate().skip(i + 1) {
                if frontier & self.nodes[right].mask != 0 {
                    self.greedy_offer(&mut heap, i, j, left, right)?;
                }
            }
        }
        for _ in 1..graph.n {
            self.checkpoint()?;
            let (i, j, left, right, parent) = loop {
                let Reverse((_, i, j, left, right, parent)) =
                    heap.pop().expect("connected quotient");
                if active[i].0 == left && active[j].0 == right {
                    break (i, j, left, right, parent);
                }
            };
            let value =
                &self.nodes[parent].card + self.greedy_value(left) + self.greedy_value(right);
            self.nodes[parent].greedy = Some(Box::new(Incumbent {
                value,
                cut: Cut(left, right),
            }));
            self.certify_greedy_tie(parent);
            let frontier = (active[i].1 | active[j].1) & !self.nodes[parent].mask;
            active[i] = (parent, frontier);
            active[j] = (usize::MAX, 0);
            for (k, &(other, _)) in active.iter().enumerate() {
                if other != usize::MAX && frontier & self.nodes[other].mask != 0 {
                    self.greedy_offer(&mut heap, i, k, parent, other)?;
                }
            }
        }
        Ok(active[0].0)
    }

    fn linearized_dp_on_seq_f64(&self, seq: &[usize]) -> Option<(f64, JoinTree)> {
        let m_n = seq.len();
        if m_n == 0 {
            return None;
        }
        if m_n == 1 {
            return Some((f64::NEG_INFINITY, JoinTree::Leaf(seq[0])));
        }
        let tree = self.case.factorized_tree()?;
        let graph = &self.case.graph;
        let total_cells = m_n * m_n;
        let mut masks: Vec<Mask> = vec![0; total_cells];
        let mut log_prods: Vec<f64> = vec![0.0; total_cells];
        let mut edge_counts: Vec<u16> = vec![0; total_cells];
        let mut max_log = f64::NEG_INFINITY;
        for i in 0..m_n {
            let v = seq[i];
            let idx = i * m_n + i;
            masks[idx] = (1 as Mask) << v;
            log_prods[idx] = tree.log_bases[v];
            edge_counts[idx] = 0;
        }
        let parent = &tree.rooting.parent;
        let children_mask = &tree.children_mask;
        let log_parent_edge = &tree.log_parent_edge;
        for len in 2..=m_n {
            let need_edges = (len - 1) as u16;
            for i in 0..=(m_n - len) {
                let j = i + len - 1;
                let prev_idx = i * m_n + (j - 1);
                let idx = i * m_n + j;
                let v = seq[j];
                let prev_mask = masks[prev_idx];
                masks[idx] = prev_mask | ((1 as Mask) << v);
                let mut lp = log_prods[prev_idx] + tree.log_bases[v];
                let mut ec = edge_counts[prev_idx];
                if v != 0 && (prev_mask & ((1 as Mask) << parent[v])) != 0 {
                    lp += log_parent_edge[v];
                    ec += 1;
                }
                let mut ch = prev_mask & children_mask[v];
                while ch != 0 {
                    let c = ch.trailing_zeros() as usize;
                    lp += log_parent_edge[c];
                    ec += 1;
                    ch &= ch - 1;
                }
                log_prods[idx] = lp;
                edge_counts[idx] = ec;
                if ec == need_edges {
                    let lc = match tree.log_floor {
                        Some(lf) => lp.max(lf),
                        None => lp,
                    };
                    if lc.is_finite() && lc > max_log {
                        max_log = lc;
                    }
                }
            }
        }
        let mut dp: Vec<f64> = vec![f64::INFINITY; total_cells];
        let mut split: Vec<Vec<usize>> = vec![vec![0; m_n]; m_n];
        for i in 0..m_n {
            dp[i * m_n + i] = 0.0;
        }
        for len in 2..=m_n {
            let need_edges = (len - 1) as u16;
            for i in 0..=(m_n - len) {
                let j = i + len - 1;
                let idx = i * m_n + j;
                if edge_counts[idx] != need_edges {
                    continue;
                }
                let mut best_sub = f64::INFINITY;
                let mut best_k = i;
                let mut adjacent: Mask = 0;
                for k in i..j {
                    adjacent |= graph.adjacency[seq[k]];
                    let dl = dp[i * m_n + k];
                    if !dl.is_finite() {
                        continue;
                    }
                    let dr = dp[(k + 1) * m_n + j];
                    if !dr.is_finite() {
                        continue;
                    }
                    if adjacent & masks[(k + 1) * m_n + j] != 0 {
                        let cand = dl + dr;
                        if cand < best_sub {
                            best_sub = cand;
                            best_k = k;
                        }
                    }
                }
                if best_sub.is_finite() {
                    let lp = log_prods[idx];
                    let lc = match tree.log_floor {
                        Some(lf) => lp.max(lf),
                        None => lp,
                    };
                    let c_ij = if lc.is_finite() && max_log.is_finite() {
                        (lc - max_log).exp()
                    } else {
                        0.0
                    };
                    dp[idx] = best_sub + c_ij;
                    split[i][j] = best_k;
                }
            }
        }
        let root_val = dp[m_n - 1];
        if !root_val.is_finite() {
            return None;
        }
        let log_cost = if root_val > 0.0 && max_log.is_finite() {
            root_val.ln() + max_log
        } else {
            f64::NEG_INFINITY
        };
        Some((log_cost, reconstruct_interval(seq, &split, 0, m_n - 1)))
    }

    fn log_card_tree_mask(&self, mask: Mask) -> f64 {
        let tree = self.case.factorized_tree().unwrap();
        let parent = &tree.rooting.parent;
        let mut rem = mask;
        let mut lp = 0.0f64;
        while rem != 0 {
            let v = rem.trailing_zeros() as usize;
            rem &= rem - 1;
            lp += tree.log_bases[v];
            if v != 0 && (mask & ((1 as Mask) << parent[v])) != 0 {
                lp += tree.log_parent_edge[v];
            }
        }
        match tree.log_floor {
            Some(lf) => lp.max(lf),
            None => lp,
        }
    }

    fn best_lindp_sub_f64(
        &mut self,
        mask: Mask,
        max_roots: usize,
    ) -> SearchResult<(f64, JoinTree)> {
        let sz = mask.count_ones();
        if sz == 1 {
            return Ok((
                f64::NEG_INFINITY,
                JoinTree::Leaf(mask.trailing_zeros() as usize),
            ));
        }
        if sz == 2 {
            let a = mask.trailing_zeros() as usize;
            let b = (Mask::BITS - 1 - mask.leading_zeros()) as usize;
            let c = self.log_card_tree_mask(mask);
            return Ok((
                c,
                JoinTree::Join(Box::new(JoinTree::Leaf(a)), Box::new(JoinTree::Leaf(b))),
            ));
        }
        let tree = self.case.factorized_tree().unwrap();
        let mut roots = Vec::with_capacity(max_roots);
        let mut seen = 0 as Mask;
        for &(pair_mask, _) in &self.cherries {
            if pair_mask & mask != pair_mask {
                continue;
            }
            let a = pair_mask.trailing_zeros() as usize;
            let b = (Mask::BITS - 1 - pair_mask.leading_zeros()) as usize;
            for r in [a, b] {
                if seen & ((1 as Mask) << r) == 0 {
                    seen |= (1 as Mask) << r;
                    roots.push(r);
                    if roots.len() >= max_roots {
                        break;
                    }
                }
            }
            if roots.len() >= max_roots {
                break;
            }
        }
        let mut best: Option<(f64, JoinTree)> = None;
        for r in roots {
            self.checkpoint()?;
            let seq = bushy_ikkbz::ikkbz_order_from_root_in(tree, mask, r);
            if let Some((cost, plan)) = self.linearized_dp_on_seq_f64(&seq) {
                if best.as_ref().is_none_or(|(b, _)| cost < *b) {
                    best = Some((cost, plan));
                }
            }
        }
        Ok(best.expect("connected tree subset"))
    }

    fn seed_two_cherries(&mut self, root: usize) -> SearchResult<()> {
        let node = &self.nodes[root];
        let mask = node.mask;
        if node.size < 4
            || node.proof.is_some()
            || self.is_path
            || !self
                .case
                .factorized_tree()
                .is_some_and(|t| mask & !t.floor_free_mask == 0)
        {
            return Ok(());
        }
        let cap = self.greedy_value(root).clone();
        let remaining = &cap - &node.card;
        if self.min_two_cherries(mask).is_some_and(|d| d < remaining) {
            self.root_pair_floor = self.search_two_cherries(root, &cap)?;
        }
        Ok(())
    }

    fn min_two_cherries(&self, mask: Mask) -> Option<BigUint> {
        bushy_ikkbz::min_disjoint_cherry_pair(mask, &self.cherries, |id| &self.nodes[id].card)
    }

    fn affordable_triple(&self, mask: Mask, budget: &BigUint) -> bool {
        // The global edge list is sorted by exact (scaled) C(edge).
        for (i, &(a, ai)) in self.cherries.iter().enumerate() {
            let ca = &self.nodes[ai].card;
            if ca >= budget {
                break;
            }
            if a & mask != a {
                continue;
            }
            let left = budget - ca;
            for (j, &(b, bi)) in self.cherries.iter().enumerate().skip(i + 1) {
                let cb = &self.nodes[bi].card;
                if cb >= &left {
                    break;
                }
                if b & mask != b || a & b != 0 {
                    continue;
                }
                let last = &left - cb;
                for &(c, ci) in &self.cherries[j + 1..] {
                    if self.nodes[ci].card >= last {
                        break;
                    }
                    if c & mask == c && c & (a | b) == 0 {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// On exhaustive completion every two-cherry plan costs at least the
    /// returned threshold. A capped search contributes a witness only.
    fn search_two_cherries(&mut self, id: usize, cap: &BigUint) -> SearchResult<Option<BigUint>> {
        use super::hcherry::{solve_two_cherries, SeedLimits};
        let mask = self.nodes[id].mask;
        let case = self.case;
        let root = mask == case.graph.full;
        let tree = case.factorized_tree().expect("guarded by tree certificate");
        if COUNT {
            self.work.h2_searches += 1;
        }
        let result = solve_two_cherries(
            &case.graph,
            tree,
            mask,
            cap,
            SeedLimits {
                max_work: if root { 1024 } else { 128 },
                max_candidates: if root { 128 } else { 16 },
            },
            |s| {
                if let Some(&known) = self.index.get(&s) {
                    return Ok(self.nodes[known].card.clone());
                }
                if COUNT {
                    self.work.cardinality_value_queries += 1;
                }
                case.card(s).map(|v| v.borrow().clone())
            },
            || self.deadline.reached_now(),
        )
        .map_err(Stop::Input)?;
        let threshold = if let Some((cost, plan)) = result.best {
            debug_assert!(cost < *cap);
            self.record_incumbent_tree(&plan)?;
            if root {
                self.refresh_greedy_values();
            }
            if COUNT {
                self.work.h2_witnesses += 1;
            }
            cost
        } else {
            cap.clone()
        };
        if COUNT && result.complete {
            self.work.h2_complete += 1;
        }
        Ok(result.complete.then_some(threshold))
    }

    /// If true, every improving plan is linear: triples are unaffordable and
    /// the complete two-cherry search excludes improvement under the live cap.
    fn pair_class_excluded(
        &mut self,
        id: usize,
        bound: &mut BigUint,
        witness: &mut Option<Proof>,
    ) -> SearchResult<bool> {
        let node = &self.nodes[id];
        let mask = node.mask;
        if !self.config.two_cherry_search
            || node.size < 4
            || self.is_path
            || !self
                .case
                .factorized_tree()
                .is_some_and(|t| mask & !t.floor_free_mask == 0)
        {
            return Ok(false);
        }
        let remaining = &*bound - &node.card;
        if self.min_two_cherries(mask).is_none_or(|d| d >= remaining) {
            return Ok(false);
        }
        if self.config.local_shape_bound {
            let excludes = self
                .local_shapes
                .as_ref()
                .and_then(|charts| charts.triple(node.chart, node.size))
                .is_some_and(|d| d >= &remaining);
            if !excludes {
                return Ok(false);
            }
            if COUNT {
                self.work.triple_shape_exclusions += 1;
            }
        } else if self.affordable_triple(mask, &remaining) {
            return Ok(false);
        }
        let floor = if mask == self.case.graph.full && !self.config.local_shape_bound {
            self.root_pair_floor.clone()
        } else {
            self.search_two_cherries(id, bound)?
        };
        if let Some(greedy) = &self.nodes[id].greedy {
            if greedy.value <= *bound {
                *bound = greedy.value.clone();
                *witness = Some(Proof::Greedy);
            }
        }
        Ok(floor.is_some_and(|f| f >= *bound))
    }

    fn seed_linearized_dp(&mut self) -> SearchResult<()> {
        #[inline]
        fn log_add(a: f64, b: f64) -> f64 {
            if a == f64::NEG_INFINITY {
                return b;
            }
            if b == f64::NEG_INFINITY {
                return a;
            }
            let (hi, lo) = if a >= b { (a, b) } else { (b, a) };
            hi + (lo - hi).exp().ln_1p()
        }
        let Some(tree) = self.case.factorized_tree() else {
            return Ok(());
        };
        let n = tree.n;
        if n < 8 || self.is_path {
            return Ok(());
        }
        let mut roots = Vec::with_capacity(6);
        let mut seen_roots = 0 as Mask;
        for &(pair_mask, _) in &self.cherries {
            let a = pair_mask.trailing_zeros() as usize;
            let b = (Mask::BITS - 1 - pair_mask.leading_zeros()) as usize;
            for r in [a, b] {
                if seen_roots & ((1 as Mask) << r) == 0 {
                    seen_roots |= (1 as Mask) << r;
                    roots.push(r);
                    if roots.len() >= 6 {
                        break;
                    }
                }
            }
            if roots.len() >= 6 {
                break;
            }
        }
        let parent = &tree.rooting.parent;
        let children_mask = &tree.children_mask;
        let log_parent_edge = &tree.log_parent_edge;
        let mut cands: Vec<(f64, Vec<usize>)> = Vec::with_capacity(roots.len());
        for r in roots {
            self.checkpoint()?;
            let seq = bushy_ikkbz::ikkbz_order_from_root(tree, r);
            let mut mask = (1 as Mask) << seq[0];
            let mut lp = tree.log_bases[seq[0]];
            let mut log_cost = f64::NEG_INFINITY;
            for &v in &seq[1..] {
                lp += tree.log_bases[v];
                if v != 0 && (mask & ((1 as Mask) << parent[v])) != 0 {
                    lp += log_parent_edge[v];
                }
                let mut ch = mask & children_mask[v];
                while ch != 0 {
                    let c = ch.trailing_zeros() as usize;
                    lp += log_parent_edge[c];
                    ch &= ch - 1;
                }
                mask |= (1 as Mask) << v;
                let lc = match tree.log_floor {
                    Some(lf) => lp.max(lf),
                    None => lp,
                };
                log_cost = log_add(log_cost, lc);
            }
            cands.push((log_cost, seq));
        }
        cands.sort_unstable_by(|a, b| a.0.total_cmp(&b.0));
        let mut best_ld = JoinTree::Leaf(cands[0].1[0]);
        for &v in &cands[0].1[1..] {
            best_ld = JoinTree::Join(Box::new(best_ld), Box::new(JoinTree::Leaf(v)));
        }
        let mut best_cost = cands[0].0;
        let mut best_seq_tree: Option<JoinTree> = None;
        for (_, seq) in cands.into_iter().take(2) {
            self.checkpoint()?;
            if let Some((cost, plan)) = self.linearized_dp_on_seq_f64(&seq) {
                if cost < best_cost {
                    best_cost = cost;
                    best_seq_tree = Some(plan);
                }
            }
        }
        let mut best_cut_tree: Option<JoinTree> = None;
        if n >= 16 {
            let full = self.case.graph.full;
            let c_full = self.log_card_tree_mask(full);
            let mut cuts: Vec<(f64, Mask, Mask)> = Vec::new();
            let num_edges = self.cherries.len();
            for ci in 0..num_edges {
                let pair_mask = self.cherries[ci].0;
                let u = pair_mask.trailing_zeros() as usize;
                let v = (Mask::BITS - 1 - pair_mask.leading_zeros()) as usize;
                let left = tree.rooting.side(full, u, v);
                let right = full ^ left;
                if left.count_ones() >= 2 && right.count_ones() >= 2 {
                    let lb = log_add(
                        self.log_card_tree_mask(left),
                        self.log_card_tree_mask(right),
                    );
                    if log_add(c_full, lb) < best_cost {
                        cuts.push((lb, left, right));
                    }
                }
            }
            cuts.sort_unstable_by(|a, b| a.0.total_cmp(&b.0));
            for (lb, left, right) in cuts.into_iter().take(6) {
                if log_add(c_full, lb) >= best_cost {
                    break;
                }
                let (cl, tl) = self.best_lindp_sub_f64(left, 2)?;
                if log_add(c_full, cl) >= best_cost {
                    continue;
                }
                let (cr, tr) = self.best_lindp_sub_f64(right, 2)?;
                let total = log_add(c_full, log_add(cl, cr));
                if total < best_cost {
                    best_cost = total;
                    best_cut_tree = Some(JoinTree::Join(Box::new(tl), Box::new(tr)));
                }
            }
        }
        self.record_incumbent_tree(&best_ld)?;
        if let Some(plan) = &best_seq_tree {
            self.record_incumbent_tree(plan)?;
        }
        if let Some(plan) = &best_cut_tree {
            self.record_incumbent_tree(plan)?;
        }
        self.refresh_greedy_values();
        Ok(())
    }

    fn seed_excess_prefix(&mut self, root: usize) -> SearchResult<()> {
        let Some(prefix) = super::excess_prefix::search(
            self.case,
            &self.nodes[root].card,
            self.greedy_value(root),
            &self.deadline,
        ) else {
            return Ok(());
        };
        if COUNT {
            self.work.cardinality_value_queries += prefix.reads;
        }
        if let Some((cost, plan)) = prefix.improvement {
            self.install_seed(&cost, &plan)?;
        }
        if self.deadline.reached_now() {
            return Err(Stop::Interrupted(Interruption::Timeout));
        }
        if prefix.lower > *self.nodes[root].lower() {
            self.nodes[root].improved_lower = Some(prefix.lower);
            self.certify_greedy_tie(root);
        }
        Ok(())
    }

    fn install_seed(&mut self, cost: &BigUint, plan: &JoinTree) -> SearchResult<()> {
        let checked = validate_plan(self.case, plan).map_err(Stop::Input)?;
        if COUNT {
            self.work.cardinality_value_queries += checked.internal_nodes as u64;
        }
        if &checked.scaled_cost != cost {
            return Err(Stop::Input("primal seed and oracle costs disagree".into()));
        }
        self.record_incumbent_tree(plan)?;
        self.refresh_greedy_values();
        Ok(())
    }

    fn record_incumbent_tree(&mut self, tree: &JoinTree) -> SearchResult<usize> {
        match tree {
            JoinTree::Leaf(v) => self.id((1 as Mask) << *v),
            JoinTree::Join(l, r) => {
                let lid = self.record_incumbent_tree(l)?;
                let rid = self.record_incumbent_tree(r)?;
                let pid = self.id(self.nodes[lid].mask | self.nodes[rid].mask)?;
                let val = &self.nodes[pid].card + self.greedy_value(lid) + self.greedy_value(rid);
                if self.nodes[pid]
                    .greedy
                    .as_ref()
                    .is_none_or(|g| val < g.value)
                {
                    self.nodes[pid].greedy = Some(Box::new(Incumbent {
                        value: val,
                        cut: Cut(lid, rid),
                    }));
                    self.certify_greedy_tie(pid);
                }
                Ok(pid)
            }
        }
    }

    fn refresh_greedy_values(&mut self) {
        let mut greedy_ids: Vec<usize> = (0..self.nodes.len())
            .filter(|&id| self.nodes[id].greedy.is_some())
            .collect();
        greedy_ids.sort_unstable_by_key(|&id| self.nodes[id].size);
        for id in greedy_ids {
            let Cut(l, r) = self.nodes[id].greedy.as_ref().unwrap().cut;
            let val = &self.nodes[id].card + self.greedy_value(l) + self.greedy_value(r);
            let g = self.nodes[id].greedy.as_mut().unwrap();
            if val < g.value {
                g.value = val;
                self.certify_greedy_tie(id);
            }
        }
    }

    fn greedy_offer(
        &mut self,
        heap: &mut BinaryHeap<Reverse<(BigUint, usize, usize, usize, usize, usize)>>,
        i: usize,
        j: usize,
        left: usize,
        right: usize,
    ) -> SearchResult<()> {
        if COUNT {
            self.work.greedy_pairs += 1;
        }
        let p = self.id(self.nodes[left].mask | self.nodes[right].mask)?;
        let (i, j, left, right) = if i < j {
            (i, j, left, right)
        } else {
            (j, i, right, left)
        };
        heap.push(Reverse((self.nodes[p].card.clone(), i, j, left, right, p)));
        Ok(())
    }

    fn greedy_value(&self, id: usize) -> &BigUint {
        let node = &self.nodes[id];
        node.greedy.as_ref().map_or_else(
            || {
                debug_assert_eq!(node.size, 1);
                &node.card
            },
            |g| &g.value,
        )
    }

    #[inline]
    fn shape_excess(&self, size: u32) -> Option<&BigUint> {
        self.shape_proper
            .as_ref()
            .map(|proper| &proper[size as usize])
            .filter(|excess| !excess.is_zero())
    }

    fn id_in(&mut self, mask: Mask, parent: ChartId) -> SearchResult<usize> {
        let id = self.id(mask)?;
        self.inherit_shape(id, parent);
        Ok(id)
    }

    fn inherit_shape(&mut self, id: usize, parent: ChartId) {
        let Some(charts) = &self.local_shapes else {
            return;
        };
        let node = &mut self.nodes[id];
        let chart = charts.inherited(node.chart, parent);
        if chart == node.chart {
            return;
        }
        node.chart = chart;
        if node.proof.is_none() {
            let lower = &node.card + charts.proper(chart, node.mask);
            if &lower > node.lower() {
                node.improved_lower = Some(lower);
                self.certify_greedy_tie(id);
            }
        }
    }

    fn refine_shape(&mut self, id: usize, cap: &BigUint) {
        let classed = self.config.two_cherry_search || self.config.shape_cherry_classes;
        let scale = &self.case.scale;
        if self.local_shapes.is_none() {
            let tree = self
                .case
                .factorized_tree()
                .expect("eligible regional chart");
            let start = COUNT.then(Instant::now);
            let mut charts = LocalShapes::new(tree);
            charts.build(self.case.graph.full, NO_CHART, scale, classed);
            if let Some(start) = start {
                self.work.local_shape_root_build_ns = start.elapsed().as_nanos();
                self.work.local_shape_build_ns += self.work.local_shape_root_build_ns;
                self.work.local_shape_row_budget_bytes = charts.row_budget_used();
                self.work.local_shape_charts = 1;
            }
            self.local_shapes = Some(Box::new(charts));
        }
        self.inherit_shape(id, NO_CHART);
        let node = &self.nodes[id];
        let (mask, parent) = (node.mask, node.chart);
        let charts = self.local_shapes.as_mut().unwrap();
        if node.proof.is_none()
            && node.lower() < cap
            && charts.should_refine(parent, mask, scale, classed)
        {
            let start = COUNT.then(Instant::now);
            let new_chart = charts.build(mask, parent, scale, classed);
            if let Some(start) = start {
                self.work.local_shape_build_ns += start.elapsed().as_nanos();
                self.work.local_shape_charts = charts.len();
                self.work.local_shape_row_budget_bytes = charts.row_budget_used();
            }
            self.inherit_shape(id, new_chart);
        }
        if COUNT && self.nodes[id].lower() >= cap {
            self.work.local_shape_prunes += 1;
        }
    }

    #[inline]
    fn inherit_fallback(&mut self, id: usize) {
        if self.nodes[id].fallback_checked
            || self.nodes[id].proof.is_some()
            || (self.fallback.is_none() && self.startup.is_none())
        {
            return;
        }
        self.nodes[id].fallback_checked = true;
        if let Some(excess) = self.memo_excess(self.nodes[id].mask) {
            let lower = &self.nodes[id].card + excess;
            if &lower > self.nodes[id].lower() {
                self.nodes[id].improved_lower = Some(lower);
                self.certify_greedy_tie(id);
            }
        }
    }

    // Use the size-only exit when screening cuts. Look up the mask-specific
    // price just once, when a new or warm support enters the fallback memo.
    #[inline]
    fn memo_excess(&self, mask: Mask) -> Option<&BigUint> {
        self.fallback_excess(mask)
            .max(self.startup.as_ref().and_then(|b| b.active_proper(mask)))
    }

    #[inline]
    fn fallback_excess(&self, mask: Mask) -> Option<&BigUint> {
        self.fallback
            .as_ref()
            .and_then(|bounds| bounds.proper(mask))
            .max(
                self.startup
                    .as_ref()
                    .and_then(|b| b.proper(mask.count_ones())),
            )
    }

    fn peek_lower(&mut self, mask: Mask, parent: ChartId) -> SearchResult<BigUint> {
        if let Some(&nid) = self.index.get(&mask) {
            self.inherit_shape(nid, parent);
            self.inherit_fallback(nid);
            return Ok(self.nodes[nid].lower().clone());
        }
        let size = mask.count_ones();
        if size == 1 {
            return Ok(BigUint::ZERO);
        }
        let mut lower = self.raw_card(mask)?;
        let local = self
            .local_shapes
            .as_ref()
            .map(|charts| charts.proper(parent, mask));
        if let Some(excess) = self
            .shape_excess(size)
            .max(local)
            .max(self.fallback_excess(mask))
        {
            lower += excess;
        }
        Ok(lower)
    }

    fn clear_cached_branches(&mut self, id: usize) {
        if let Some(c) = self.nodes[id].cached.take() {
            self.cached_branch_entries =
                self.cached_branch_entries.saturating_sub(c.branches.len());
        }
    }

    fn store_cached_branches(
        &mut self,
        id: usize,
        valid_until: Option<BigUint>,
        branches: Vec<Branch>,
    ) {
        self.clear_cached_branches(id);
        if branches.len() <= MAX_CACHED_NODE_BRANCHES
            && self.cached_branch_entries + branches.len() <= MAX_TOTAL_CACHED_BRANCHES
        {
            self.cached_branch_entries += branches.len();
            self.nodes[id].cached = Some(Box::new(CachedBranches {
                valid_until,
                branches,
            }));
        }
    }

    fn certify_node(&mut self, id: usize, value: BigUint, proof: Proof) {
        self.clear_cached_branches(id);
        self.nodes[id].certify(value, proof);
    }

    fn certify_greedy_tie(&mut self, id: usize) {
        let tie = self.nodes[id].proof.is_none()
            && self.nodes[id]
                .greedy
                .as_ref()
                .is_some_and(|g| &g.value == self.nodes[id].lower());
        if tie {
            self.clear_cached_branches(id);
            self.nodes[id].proof = Some(Box::new(Proof::Greedy));
        }
    }

    fn enumerate_standard(
        &mut self,
        id: usize,
        budget: Option<&BigUint>,
        rem_cap: &BigUint,
    ) -> SearchResult<(Option<BigUint>, Vec<Branch>)> {
        if COUNT {
            self.work.expanded_supports += 1;
        }
        let support = self.nodes[id].mask;
        let chart = self.nodes[id].chart;
        let d2 = budget.and_then(|_| {
            bushy_ikkbz::min_disjoint_cherry_pair(support, &self.cherries, |cid| {
                &self.nodes[cid].card
            })
        });
        let linear = budget.is_some_and(|b| d2.as_ref().is_none_or(|d| d >= b));
        // A missing disjoint pair means bushy cuts are impossible at *every* cap.
        let mut excluded = if linear { d2 } else { None };
        let masks = if linear {
            if COUNT {
                self.work.linear_cut_sets += 1;
            }
            let mut out = Vec::new();
            let mut rem = support;
            while rem != 0 {
                let bit = rem & rem.wrapping_neg();
                rem ^= bit;
                if COUNT {
                    self.work.cut_generator_visits += 1;
                }
                if self.case.graph.connected(support ^ bit) {
                    out.push((bit, support ^ bit));
                }
            }
            out
        } else {
            cuts::connected_cuts::<COUNT>(
                &self.case.graph,
                support,
                &mut self.deadline,
                &mut self.work.cut_generator_visits,
            )
            .ok_or(Stop::Interrupted(Interruption::Timeout))?
        };
        let mut keyed = Vec::with_capacity(masks.len().min(64));
        for (left, right) in masks {
            self.checkpoint()?;
            if COUNT {
                self.work.candidate_cuts += 1;
            }
            if let Some(b) = budget {
                let cheapest = |s: Mask| {
                    self.cherries
                        .iter()
                        .find(|&&(pair, _)| pair & s == pair)
                        .map(|&(_, i)| &self.nodes[i].card)
                };
                let sum = match (cheapest(left), cheapest(right)) {
                    (Some(x), Some(y)) => x + y,
                    (Some(x), None) | (None, Some(x)) => x.clone(),
                    (None, None) => BigUint::ZERO,
                };
                if &sum >= b {
                    if excluded.as_ref().is_none_or(|prev| sum < *prev) {
                        excluded = Some(sum);
                    }
                    continue;
                }
            }
            let (l, r) = if (left.count_ones(), left) <= (right.count_ones(), right) {
                (left, right)
            } else {
                (right, left)
            };
            let lb_sum = if self.nodes.len() < MAX_EAGER_NODES {
                let lid = self.id_in(l, chart)?;
                let rid = self.id_in(r, chart)?;
                self.nodes[lid].lower() + self.nodes[rid].lower()
            } else {
                self.peek_lower(l, chart)? + self.peek_lower(r, chart)?
            };
            if &lb_sum >= rem_cap {
                if excluded.as_ref().is_none_or(|prev| lb_sum < *prev) {
                    excluded = Some(lb_sum);
                }
                continue;
            }
            keyed.push((lb_sum, l, r));
        }
        keyed.sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| (a.1, a.2).cmp(&(b.1, b.2))));
        let valid_until = excluded.map(|extra| &self.nodes[id].card + extra);
        let branches = keyed
            .into_iter()
            .map(|(_, l, r)| Branch::Cut(l, r))
            .collect();
        Ok((valid_until, branches))
    }

    // Removing the initial edge gives the two independent pendant forests.
    // Both one-shot certificates have a floor-free anchor at either endpoint.
    fn price_cherry(&mut self, mask: Mask, cid: usize) -> (Vec<usize>, BigUint) {
        let tree = self.case.factorized_tree().expect("IKKBZ tree");
        let cherry = &self.nodes[cid];
        let a = cherry.mask.trailing_zeros() as usize;
        let b = (Mask::BITS - 1 - cherry.mask.leading_zeros()) as usize;
        let left = tree.rooting.side(mask, a, b);
        let sides = [
            (left ^ (1 << a), a as u8),
            (mask ^ left ^ (1 << b), b as u8),
        ];
        if self.chain_cache.len() + 2 > MAX_CHAIN_CACHE_ENTRIES {
            self.chain_cache.clear();
        }
        for (heavy, anchor) in sides {
            if heavy != 0 {
                self.chain_cache.entry((heavy, anchor)).or_insert_with(|| {
                    bushy_ikkbz::chain_for_anchor(tree, usize::from(anchor), heavy)
                });
            }
        }
        let [x, y] = sides.map(|key| self.chain_cache.get(&key).map_or(&[][..], Vec::as_slice));
        bushy_ikkbz::merge_chains(x, y, mask.count_ones() as usize - 2, &cherry.card)
    }

    fn probe(
        &mut self,
        id: usize,
        cap: &BigUint,
        prev_peel: Option<&PrevPeel>,
    ) -> SearchResult<Option<BigUint>> {
        self.checkpoint()?;
        let mut limit = self.config.max_probes;
        if limit == Some(self.work.probes) {
            // Poll the clock only every 256 probes during the optional phase.
            // A fast query finishes on the original search stack, without a
            // restart or any quotient allocation. Never pass a user probe cap.
            if let Some((not_before, user_limit)) = self.warmup {
                if user_limit != limit && Instant::now() < not_before {
                    limit = Some((self.work.probes + 256).min(user_limit.unwrap_or(u64::MAX)));
                    self.config.max_probes = limit;
                }
            }
            if limit == Some(self.work.probes) {
                return Err(Stop::Interrupted(Interruption::ProbeLimit));
            }
        }
        if COUNT || limit.is_some() || self.config.local_shape_bound {
            self.work.probes += 1;
        }
        self.inherit_fallback(id);
        if self.config.local_shape_bound
            && self.work.probes >= WARMUP_PROBES
            && self.nodes[id].size >= MIN_REGION
            && self.nodes[id].proof.is_none()
            && self.nodes[id].lower() < cap
        {
            self.refine_shape(id, cap);
        }
        let node = &self.nodes[id];
        if node.lower() >= cap {
            return Ok(None);
        }
        if node.proof.is_some() {
            return Ok(Some(node.lower().clone()));
        }
        let mut bound = cap.clone();
        let mut witness: Option<Proof> = None;
        if let Some(greedy) = &node.greedy {
            if greedy.value <= bound {
                bound = greedy.value.clone();
                witness = Some(Proof::Greedy);
            }
        }
        let card = node.card.clone();
        let mask = node.mask;
        let node_size = node.size;
        let chart = node.chart;

        // Theorem A (lazy per-probe): Combined Edge-Bijection + Cherry lower bound.
        if !self.nodes[id].ebij_checked {
            if let Some(cert) = &self.cyclic {
                self.nodes[id].ebij_checked = true;
                let excess = cert.forest_excess(mask, |e| &self.nodes[self.index[&e]].card);
                let lb = &card + excess;
                if lb > *self.nodes[id].lower() {
                    self.nodes[id].improved_lower = Some(lb);
                }
                if self.nodes[id].lower() >= &bound {
                    if let Some(proof) = witness {
                        let result = (&bound < cap).then(|| bound.clone());
                        self.certify_node(id, bound, proof);
                        return Ok(result);
                    }
                    self.certify_greedy_tie(id);
                    return Ok(None);
                }
            }
        }

        if !self.nodes[id].ebij_checked && node_size > 2 && !self.edge_lams.is_empty() {
            self.nodes[id].ebij_checked = true;
            let mut sum_lam = BigUint::ZERO;
            let mut top1_lam: Option<(&BigUint, usize)> = None;
            let mut top2_lam: Option<(&BigUint, usize)> = None;
            let mut bot1_delta: Option<(&BigUint, usize)> = None;
            let mut bot2_delta: Option<(&BigUint, usize)> = None;
            for (idx, &(pair_mask, ref lam, ref delta)) in self.edge_lams.iter().enumerate() {
                if pair_mask & mask != pair_mask {
                    continue;
                }
                sum_lam += lam;
                if top1_lam.is_none_or(|(best, _)| lam > best) {
                    top2_lam = top1_lam;
                    top1_lam = Some((lam, idx));
                } else if top2_lam.is_none_or(|(best, _)| lam > best) {
                    top2_lam = Some((lam, idx));
                }
                if bot1_delta.is_none_or(|(best, _)| delta < best) {
                    bot2_delta = bot1_delta;
                    bot1_delta = Some((delta, idx));
                } else if bot2_delta.is_none_or(|(best, _)| delta < best) {
                    bot2_delta = Some((delta, idx));
                }
            }
            if let (Some((l1, li1)), Some((l2, _)), Some((d1, di1)), Some((d2, _))) =
                (top1_lam, top2_lam, bot1_delta, bot2_delta)
            {
                let excess = if di1 != li1 {
                    (&sum_lam - l1) + d1
                } else {
                    let opt_a = (&sum_lam - l2) + d1;
                    let opt_b = (&sum_lam - l1) + d2;
                    if opt_a <= opt_b {
                        opt_a
                    } else {
                        opt_b
                    }
                };
                let ebij = &card + excess;
                if &ebij > self.nodes[id].lower() {
                    self.nodes[id].improved_lower = Some(ebij);
                    self.certify_greedy_tie(id);
                }
                if self.nodes[id].lower() >= &bound {
                    if let Some(proof) = witness {
                        let improved = (&bound < cap).then(|| bound.clone());
                        self.certify_node(id, bound, proof);
                        return Ok(improved);
                    }
                    return Ok(None);
                }
            }
        }

        // Complete the affordable classes before recursing on a reduced kernel.
        let chart_linear = (self.config.single_cherry_linearity || self.config.two_cherry_search)
            && !self.is_path
            && self
                .case
                .factorized_tree()
                .is_some_and(|tree| mask & !tree.floor_free_mask == 0)
            && (((self.config.shape_cherry_classes || self.config.two_cherry_search)
                && self
                    .local_shapes
                    .as_ref()
                    .and_then(|charts| charts.pair(chart, node_size))
                    .is_some_and(|floor| &card + floor >= bound))
                || self
                    .fallback
                    .as_ref()
                    .is_some_and(|bounds| bounds.excludes_multi(mask, &card, &bound))
                || self
                    .startup
                    .as_ref()
                    .is_some_and(|bounds| bounds.excludes_multi(mask, &card, &bound)));
        // This is a fresh path proof for this mask and cap. The exact LD
        // solver below is still required: exclusion supplies no witness.
        let chart_linear = chart_linear
            || (node_size >= 22
                && mask != self.case.graph.full
                && self
                    .terminal
                    .as_mut()
                    .is_some_and(|t| t.excludes(mask, &card, &bound)));
        if COUNT && chart_linear {
            self.work.pair_shape_exclusions += 1;
        }
        let pair_excluded =
            chart_linear || self.pair_class_excluded(id, &mut bound, &mut witness)?;
        // Theorem C: Exact Expanding-Kernel Lower Bounding + Active Kernel Probe.
        if node_size > 2 && !pair_excluded {
            let kernel = if let Some(cert) = &self.cyclic {
                Some(cert.kernel(&self.case.graph, mask))
            } else if self.config.expanding_kernel && !self.is_path {
                self.case
                    .factorized_tree()
                    .map(|tree| bushy_ikkbz::expanding_kernel(&self.case.graph, tree, mask))
            } else {
                None
            };
            if let Some((kern, stripped_lam)) = kernel {
                if kern != mask {
                    let kid = self.id_in(kern, chart)?;
                    let update_and_check =
                        |this: &mut Self,
                         id: usize,
                         kid: usize,
                         card: &BigUint,
                         stripped_lam: &BigUint| {
                            let k_lb = this.nodes[kid].lower();
                            let lb1 = (card + k_lb) - &this.nodes[kid].card;
                            let lb2 = k_lb + stripped_lam;
                            let klb = if lb1 >= lb2 { lb1 } else { lb2 };
                            if &klb > this.nodes[id].lower() {
                                this.nodes[id].improved_lower = Some(klb);
                                this.certify_greedy_tie(id);
                            }
                        };
                    update_and_check(self, id, kid, &card, &stripped_lam);
                    if self.nodes[id].lower() >= &bound {
                        if let Some(proof) = witness {
                            let improved = (&bound < cap).then(|| bound.clone());
                            self.certify_node(id, bound, proof);
                            return Ok(improved);
                        }
                        if COUNT {
                            self.work.kernel_prunes += 1;
                        }
                        return Ok(None);
                    }
                    if self.nodes[kid].proof.is_none() {
                        let kcap1 = (&bound - &card) + &self.nodes[kid].card;
                        let kcap = if bound > stripped_lam {
                            let kcap2 = &bound - &stripped_lam;
                            if kcap1 <= kcap2 {
                                kcap1
                            } else {
                                kcap2
                            }
                        } else {
                            BigUint::ZERO
                        };
                        if &kcap > self.nodes[kid].lower() {
                            if COUNT {
                                self.work.kernel_probes += 1;
                            }
                            self.probe(kid, &kcap, None)?;
                            update_and_check(self, id, kid, &card, &stripped_lam);
                            if self.nodes[id].lower() >= &bound {
                                if let Some(proof) = witness {
                                    let improved = (&bound < cap).then(|| bound.clone());
                                    self.certify_node(id, bound, proof);
                                    return Ok(improved);
                                }
                                if COUNT {
                                    self.work.kernel_prunes += 1;
                                }
                                return Ok(None);
                            }
                        }
                    }
                }
            }
        }

        // Theorem B: Single-Cherry Linearity Theorem (Exact D2 Multi-Edge One-Shot IKKBZ Collapse).
        if (self.config.single_cherry_linearity || self.config.two_cherry_search)
            && !self.is_path
            && node_size > 2
        {
            if let Some(tree) = self.case.factorized_tree() {
                if (mask & tree.floor_free_mask) == mask {
                    let rem_budget = &bound - &card;
                    let d2 = if pair_excluded {
                        Some(rem_budget.clone())
                    } else {
                        self.min_two_cherries(mask)
                    };
                    if d2.as_ref().is_none_or(|d| d >= &rem_budget) {
                        if COUNT {
                            if chart_linear {
                                self.work.pair_shape_one_shots += 1;
                            } else if pair_excluded {
                                self.work.h2_one_shot_solves += 1;
                            } else {
                                self.work.d2_one_shot_solves += 1;
                            }
                        }
                        let mut best_ld: Option<(BigUint, usize, Vec<usize>)> = None;
                        let mut first_untested: Option<BigUint> = None;
                        let num_cherries = self.cherries.len();
                        for ci in 0..num_cherries {
                            let (pair_mask, cid) = self.cherries[ci];
                            if pair_mask & mask != pair_mask {
                                continue;
                            }
                            if &self.nodes[cid].card >= &rem_budget {
                                first_untested = Some(self.nodes[cid].card.clone());
                                break;
                            }
                            self.checkpoint()?;
                            let (order, total) = self.price_cherry(mask, cid);
                            if best_ld.as_ref().is_none_or(|(best, _, _)| &total < best) {
                                best_ld = Some((total, cid, order));
                            }
                        }
                        let ceiling =
                            match (d2.map(|d| &card + d), first_untested.map(|c| &card + c)) {
                                (Some(a), Some(b)) => Some(if a <= b { a } else { b }),
                                (Some(a), None) => Some(a),
                                (None, Some(b)) => Some(b),
                                (None, None) => None,
                            };
                        if let Some((best_val, edge_id, order)) = best_ld {
                            if ceiling.as_ref().is_none_or(|theta| &best_val <= theta) {
                                if let Some(proof) = witness {
                                    if bound <= best_val {
                                        let improved = (&bound < cap).then(|| bound.clone());
                                        self.certify_node(id, bound, proof);
                                        return Ok(improved);
                                    }
                                }
                                let improved = (&best_val < cap).then(|| best_val.clone());
                                self.certify_node(id, best_val, Proof::Suffix(edge_id, order));
                                return Ok(improved);
                            }
                        }
                        let theta = ceiling.expect("size >= 3 tree has ceiling when uncertified");
                        if let Some(proof) = witness {
                            let improved = (&bound < cap).then(|| bound.clone());
                            self.certify_node(id, bound, proof);
                            return Ok(improved);
                        }
                        if &theta > self.nodes[id].lower() {
                            self.nodes[id].improved_lower = Some(theta);
                            self.certify_greedy_tie(id);
                        }
                        return Ok(None);
                    }
                }
            }
        }

        // Check if cached branches are still valid for `bound`.
        let cached_usable = self.nodes[id]
            .cached
            .as_ref()
            .is_some_and(|c| c.valid_until.as_ref().is_none_or(|theta| &bound <= theta));

        let (valid_until, branches) = if cached_usable {
            let c = self.nodes[id].cached.take().unwrap();
            self.cached_branch_entries =
                self.cached_branch_entries.saturating_sub(c.branches.len());
            (c.valid_until, c.branches)
        } else {
            self.clear_cached_branches(id);
            if self.config.active_core_collapse
                && !self.is_path
                && self.case.factorized_tree().is_some()
            {
                let tree = self.case.factorized_tree().unwrap();
                let rem_budget = &bound - &card;
                let active = bushy_ikkbz::compute_active_core(
                    &self.case.graph,
                    tree,
                    mask,
                    &self.cherries,
                    |cid| &self.nodes[cid].card,
                    &rem_budget,
                );
                let Some(active) = active else {
                    // No edge in `mask` has C(e) < bound - card: cherry lower bound prunes immediately.
                    if let Some(proof) = witness {
                        let improved = (&bound < cap).then(|| bound.clone());
                        self.certify_node(id, bound, proof);
                        return Ok(improved);
                    }
                    if &bound > self.nodes[id].lower() {
                        self.nodes[id].improved_lower = Some(bound);
                        self.certify_greedy_tie(id);
                    }
                    return Ok(None);
                };
                let mut valid_until = active.min_heavy_edge.map(|m| &card + m);
                // One-shot O(|S| log |S|) exact IKKBZ solve when Active Core is a single floor-free cheap edge!
                if active.core_mask.count_ones() == 2
                    && (tree.floor_free_mask & active.core_mask) == active.core_mask
                {
                    if COUNT {
                        self.work.ikkbz_one_shot_solves += 1;
                    }
                    let edge_id = self.id(active.core_mask)?;
                    let (order, total) = self.price_cherry(mask, edge_id);
                    if valid_until.as_ref().is_none_or(|theta| &total <= theta) {
                        // Exact optimum certified for `id`!
                        if let Some(proof) = witness {
                            if bound <= total {
                                let improved = (&bound < cap).then(|| bound.clone());
                                self.certify_node(id, bound, proof);
                                return Ok(improved);
                            }
                        }
                        let improved = (&total < cap).then(|| total.clone());
                        self.certify_node(id, total, Proof::Suffix(edge_id, order));
                        return Ok(improved);
                    }
                    // Otherwise `total > theta >= bound`: `theta` is a certified lower bound!
                    let theta = valid_until.unwrap();
                    if let Some(proof) = witness {
                        let improved = (&bound < cap).then(|| bound.clone());
                        self.certify_node(id, bound, proof);
                        return Ok(improved);
                    }
                    if &theta > self.nodes[id].lower() {
                        self.nodes[id].improved_lower = Some(theta);
                        self.certify_greedy_tie(id);
                    }
                    return Ok(None);
                }
                // Build reduced Bushy-IKKBZ branches: |K|-1 core edge cuts + <=1 terminal peel per anchor.
                if COUNT {
                    self.work.expanded_supports += 1;
                }
                let core_cuts =
                    bushy_ikkbz::core_edge_cuts(&self.case.graph, mask, active.core_mask);
                let mut keyed: Vec<(BigUint, Branch)> = Vec::with_capacity(core_cuts.len() + 4);
                if active.core_mask != mask {
                    let mut rem = active.core_mask;
                    while rem != 0 {
                        let bit = rem & rem.wrapping_neg();
                        rem ^= bit;
                        let anchor = bit.trailing_zeros() as usize;
                        let heavy_mask = bushy_ikkbz::anchor_heavy_mask(
                            &self.case.graph,
                            mask,
                            active.core_mask,
                            anchor,
                        );
                        if heavy_mask == 0 {
                            continue;
                        }
                        self.checkpoint()?;
                        if COUNT {
                            self.work.ikkbz_heavy_peels += 1;
                            self.work.candidate_cuts += 1;
                        }
                        let key = (heavy_mask, anchor as u8);
                        if !self.chain_cache.contains_key(&key) {
                            if self.chain_cache.len() >= MAX_CHAIN_CACHE_ENTRIES {
                                self.chain_cache.clear();
                            }
                            let c = bushy_ikkbz::chain_for_anchor(tree, anchor, heavy_mask);
                            self.chain_cache.insert(key, c);
                        }
                        let last_blk = self.chain_cache[&key].last().expect("nonempty heavy chain");
                        let verts = last_blk.verts.clone();
                        let mut blk_mask = 0 as Mask;
                        for &v in &verts {
                            blk_mask |= (1 as Mask) << v;
                        }
                        let spine = self.config.canonical_spine.then(|| {
                            let mut adj_mask = 0 as Mask;
                            let mut min_vert = usize::MAX;
                            for &v in &verts {
                                adj_mask |= self.case.graph.adjacency[v];
                                if v < min_vert {
                                    min_vert = v;
                                }
                            }
                            adj_mask &= !blk_mask;
                            Box::new(SpineKey {
                                measure: last_blk.measure.clone(),
                                min_vert,
                                blk_mask,
                                adj_mask,
                            })
                        });
                        let left_mask = mask ^ blk_mask;
                        let suffix_cost = if verts.len() == 1 {
                            card.clone()
                        } else {
                            let mut cur_mask = left_mask;
                            let mut acc = BigUint::ZERO;
                            for &v in &verts[..verts.len() - 1] {
                                cur_mask |= (1 as Mask) << v;
                                acc += self.raw_card(cur_mask)?;
                            }
                            acc + &card
                        };
                        let lb = self.peek_lower(left_mask, chart)? + &suffix_cost;
                        if &lb >= &bound {
                            if valid_until.as_ref().is_none_or(|prev| lb < *prev) {
                                valid_until = Some(lb);
                            }
                            continue;
                        }
                        keyed.push((
                            lb,
                            Branch::Peel(Box::new(PeelBranch {
                                left_mask,
                                verts,
                                suffix_cost,
                                spine,
                            })),
                        ));
                    }
                }
                for (left, right) in core_cuts {
                    self.checkpoint()?;
                    if COUNT {
                        self.work.candidate_cuts += 1;
                    }
                    let (l, r) = if (left.count_ones(), left) <= (right.count_ones(), right) {
                        (left, right)
                    } else {
                        (right, left)
                    };
                    let mut lb = &card + self.peek_lower(l, chart)?;
                    if lb < bound {
                        lb += self.peek_lower(r, chart)?;
                    }
                    if &lb >= &bound {
                        if valid_until.as_ref().is_none_or(|prev| lb < *prev) {
                            valid_until = Some(lb);
                        }
                        continue;
                    }
                    keyed.push((lb, Branch::Cut(l, r)));
                }
                keyed.sort_unstable_by(|a, b| a.0.cmp(&b.0));
                (valid_until, keyed.into_iter().map(|(_, b)| b).collect())
            } else {
                let rem_cap = &bound - &card;
                let budget = self.config.filter_budget_cuts.then_some(&rem_cap);
                self.enumerate_standard(id, budget, &rem_cap)?
            }
        };

        let canonical_spine = self.config.canonical_spine
            && !self.is_path
            && self
                .case
                .factorized_tree()
                .is_some_and(|t| (mask & t.floor_free_mask) == mask);
        let mut min_failed_lb: Option<BigUint> = None;
        let mut skipped_indices: Vec<usize> = Vec::new();
        let mut pass = 0u8;
        loop {
            let iter_len = if pass == 0 {
                branches.len()
            } else {
                skipped_indices.len()
            };
            for pos in 0..iter_len {
                let bi = if pass == 0 { pos } else { skipped_indices[pos] };
                let branch = &branches[bi];
                self.checkpoint()?;
                if COUNT {
                    self.work.cut_evaluations += 1;
                }
                match branch {
                    Branch::Cut(l_mask, r_mask) => {
                        let (l_mask, r_mask) = (*l_mask, *r_mask);
                        let is_leaf_cut = canonical_spine && l_mask.count_ones() == 1;
                        let mut leaf_pp: Option<PrevPeel> = None;
                        if is_leaf_cut {
                            let leaf_mask = l_mask;
                            let v = leaf_mask.trailing_zeros() as usize;
                            let par_mask = self.case.graph.adjacency[v] & r_mask;
                            let p = par_mask.trailing_zeros() as usize;
                            let tree = self.case.factorized_tree().unwrap();
                            let q = tree.adj_q[p]
                                .iter()
                                .find(|&&(nb, _)| nb == v)
                                .map(|(_, q)| q)
                                .expect("tree leaf neighbor");
                            let measure = bushy_ikkbz::Measure::single(q);
                            if pass == 0 {
                                if let Some(pp) = prev_peel {
                                    if (pp.adj_mask & leaf_mask) == 0 && peel_gt(&measure, v, pp) {
                                        skipped_indices.push(bi);
                                        continue;
                                    }
                                }
                            }
                            leaf_pp = Some(PrevPeel {
                                measure,
                                min_vert: v,
                                adj_mask: self.case.graph.adjacency[v],
                            });
                        }
                        let rest = &bound - &card;
                        let lb_l = self.peek_lower(l_mask, chart)?;
                        let lb_r = self.peek_lower(r_mask, chart)?;
                        let lb_sum = lb_l + &lb_r;
                        if lb_sum >= rest {
                            if witness.is_none() {
                                let cut_lb = &card + lb_sum;
                                if min_failed_lb.as_ref().is_none_or(|best| &cut_lb < best) {
                                    min_failed_lb = Some(cut_lb);
                                }
                            }
                            continue;
                        }
                        let l = self.id_in(l_mask, chart)?;
                        let left_cap = &rest - &lb_r;
                        let Some(left) = self.probe(l, &left_cap, None)? else {
                            if witness.is_none() {
                                let cut_lb = &card + self.nodes[l].lower() + &lb_r;
                                if min_failed_lb.as_ref().is_none_or(|best| &cut_lb < best) {
                                    min_failed_lb = Some(cut_lb);
                                }
                            }
                            continue;
                        };
                        let r = self.id_in(r_mask, chart)?;
                        let right_cap = &rest - &left;
                        let Some(right) = self.probe(r, &right_cap, leaf_pp.as_ref())? else {
                            if witness.is_none() {
                                let cut_lb = &card + &left + self.nodes[r].lower();
                                if min_failed_lb.as_ref().is_none_or(|best| &cut_lb < best) {
                                    min_failed_lb = Some(cut_lb);
                                }
                            }
                            continue;
                        };
                        bound = &card + left + right;
                        witness = Some(Proof::Cut(Cut(l, r)));
                        if &bound == self.nodes[id].lower() {
                            skipped_indices.clear();
                            break;
                        }
                    }
                    Branch::Peel(peel) => {
                        let PeelBranch {
                            left_mask,
                            verts,
                            suffix_cost,
                            spine,
                        } = peel.as_ref();
                        if pass == 0 && canonical_spine {
                            if let (Some(pp), Some(sk)) = (prev_peel, spine.as_deref()) {
                                if (pp.adj_mask & sk.blk_mask) == 0
                                    && peel_gt(&sk.measure, sk.min_vert, pp)
                                {
                                    skipped_indices.push(bi);
                                    continue;
                                }
                            }
                        }
                        let left_mask = *left_mask;
                        if suffix_cost >= &bound {
                            if witness.is_none() {
                                let cut_lb = self.peek_lower(left_mask, chart)? + suffix_cost;
                                if min_failed_lb.as_ref().is_none_or(|best| &cut_lb < best) {
                                    min_failed_lb = Some(cut_lb);
                                }
                            }
                            continue;
                        }
                        let left_cap = &bound - suffix_cost;
                        let lb_l = self.peek_lower(left_mask, chart)?;
                        if lb_l >= left_cap {
                            if witness.is_none() {
                                let cut_lb = lb_l + suffix_cost;
                                if min_failed_lb.as_ref().is_none_or(|best| &cut_lb < best) {
                                    min_failed_lb = Some(cut_lb);
                                }
                            }
                            continue;
                        }
                        let next_pp = if canonical_spine {
                            spine.as_deref().map(|sk| PrevPeel {
                                measure: sk.measure.clone(),
                                min_vert: sk.min_vert,
                                adj_mask: sk.adj_mask,
                            })
                        } else {
                            None
                        };
                        let l = self.id_in(left_mask, chart)?;
                        let Some(left_opt) = self.probe(l, &left_cap, next_pp.as_ref())? else {
                            if witness.is_none() {
                                let cut_lb = self.nodes[l].lower() + suffix_cost;
                                if min_failed_lb.as_ref().is_none_or(|best| &cut_lb < best) {
                                    min_failed_lb = Some(cut_lb);
                                }
                            }
                            continue;
                        };
                        bound = left_opt + suffix_cost;
                        witness = Some(Proof::Suffix(l, verts.clone()));
                        if &bound == self.nodes[id].lower() {
                            skipped_indices.clear();
                            break;
                        }
                    }
                }
            }
            // An improving rotation need not be represented by the parent's
            // budget-dependent branches. Defer these cuts, but never certify
            // a value or lower bound from an incomplete branch scan.
            if pass == 0 && !skipped_indices.is_empty() {
                pass = 1;
            } else {
                break;
            }
        }
        if let Some(proof) = witness {
            debug_assert!(valid_until.as_ref().is_none_or(|theta| &bound <= theta));
            let improved = (&bound < cap).then(|| bound.clone());
            self.certify_node(id, bound, proof);
            return Ok(improved);
        }
        let mut new_lower = match min_failed_lb {
            Some(tight) if tight > bound => tight,
            _ => bound,
        };
        if let Some(theta) = &valid_until {
            if &new_lower > theta {
                new_lower = theta.clone();
            }
        }
        debug_assert!(self.nodes[id]
            .greedy
            .as_ref()
            .is_none_or(|g| new_lower <= g.value));
        if &new_lower > self.nodes[id].lower() {
            self.nodes[id].improved_lower = Some(new_lower);
        }
        self.certify_greedy_tie(id);
        self.store_cached_branches(id, valid_until, branches);
        Ok(None)
    }

    fn plan(&self, id: usize, force_greedy: bool) -> JoinTree {
        let node = &self.nodes[id];
        if node.size == 1 {
            return JoinTree::Leaf(node.mask.trailing_zeros() as usize);
        }
        if node.size == 2 {
            return JoinTree::Join(
                Box::new(JoinTree::Leaf(node.mask.trailing_zeros() as usize)),
                Box::new(JoinTree::Leaf(
                    (Mask::BITS - 1 - node.mask.leading_zeros()) as usize,
                )),
            );
        }
        if force_greedy {
            let Cut(l, r) = node.greedy.as_ref().unwrap().cut;
            return JoinTree::Join(Box::new(self.plan(l, true)), Box::new(self.plan(r, true)));
        }
        match node.proof.as_deref().unwrap() {
            Proof::Greedy => {
                let Cut(l, r) = node.greedy.as_ref().unwrap().cut;
                JoinTree::Join(Box::new(self.plan(l, true)), Box::new(self.plan(r, true)))
            }
            Proof::Cut(Cut(l, r)) => JoinTree::Join(
                Box::new(self.plan(*l, false)),
                Box::new(self.plan(*r, false)),
            ),
            Proof::Suffix(base, verts) => {
                let mut acc = self.plan(*base, false);
                for &v in verts {
                    acc = JoinTree::Join(Box::new(acc), Box::new(JoinTree::Leaf(v)));
                }
                acc
            }
            Proof::Trivial => unreachable!(),
        }
    }
}

fn reconstruct_interval(seq: &[usize], split: &[Vec<usize>], i: usize, j: usize) -> JoinTree {
    if i == j {
        return JoinTree::Leaf(seq[i]);
    }
    let k = split[i][j];
    JoinTree::Join(
        Box::new(reconstruct_interval(seq, split, i, k)),
        Box::new(reconstruct_interval(seq, split, k + 1, j)),
    )
}

#[cfg(test)]
mod tests {
    use super::super::dpccp::run_dpccp;
    use super::super::model::{InputCase, PreparedInput};
    use super::*;
    use crate::bnb_config::{BUSHY_IKKBZ, CYCLIC_BNB, SUPPORT_BNB};

    #[test]
    fn cyclic_wing_dispatch_certifies_direct_and_partitioned_wings() {
        for (bases, wing, expected) in [
            (vec!["1", "1", "1", "1"], vec![[0, 3]], "3"),
            // Partitioned wing DP certifies preassembly too (exact 15 vs singleton-only 16).
            (vec!["2", "2", "2", "1", "1"], vec![[0, 3], [3, 4]], "15"),
        ] {
            let mut edges = vec![[0, 1], [1, 2], [2, 0]];
            edges.extend(wing);
            let json = json!({"name":"cyclic-wing", "n":bases.len(), "m":edges.len(),
                "edges":edges, "base_cards":bases, "edge_selectivities":vec!["1"; edges.len()]})
            .to_string();
            let input = serde_json::from_str(&json).unwrap();
            let PreparedInput::Factorized(case) = PreparedInput::prepare(input).unwrap() else {
                panic!("expected a factorized fixture");
            };
            let reference = run_dpccp(&case, None, false, false, false).unwrap();
            assert_eq!(reference["value"], expected);
            for base in [
                BUSHY_IKKBZ,
                CYCLIC_BNB,
                crate::bnb_config::EXACT_AUTO_CYCLIC_BNB,
            ] {
                let config = SupportBnbConfig {
                    cyclic_wings: true,
                    ..base
                };
                let result = run_support_bnb(&case, config, None, true).unwrap();
                assert_eq!(result["status"], "optimal");
                assert_eq!(result["value"], reference["value"]);
                assert_eq!(result["plan_valid"], true);
                let stats = &result["stats"];
                assert_eq!(stats["cyclic_wings_certified"], true);
                let wing = &stats["cyclic_wings"];
                assert!(wing["states"].as_u64().unwrap() > 0);
                let wing_reads = wing["setup_cardinality_reads"].as_u64().unwrap()
                    + wing["cardinality_reads"].as_u64().unwrap();
                assert!(wing_reads > 0);
                let total = stats["cardinality_oracle_calls"].as_u64().unwrap();
                assert_eq!(total, wing_reads);
                assert_eq!(stats["probes"], 0);
                let stopped = run_support_bnb(&case, config, Some(Duration::ZERO), true).unwrap();
                assert_eq!(stopped["status"], "timeout");
                assert!(stopped["value"].is_null() && stopped["plan"].is_null());
            }
        }
    }

    #[test]
    fn missed_wing_certificate_improves_only_the_incumbent() {
        let input = serde_json::from_str(
            r#"{
            "name":"seed-miss", "n":6, "m":6,
            "edges":[[0,1],[1,2],[0,2],[0,3],[3,4],[1,5]],
            "base_cards":["7","9","8","3","7","9"],
            "edge_selectivities":["2","1/3","1/2","2","1/2","1/5"]
        }"#,
        )
        .unwrap();
        let PreparedInput::Factorized(case) = PreparedInput::prepare(input).unwrap() else {
            unreachable!()
        };
        let reference = run_dpccp(&case, None, false, false, false).unwrap();
        assert_eq!(reference["value"], "65673/10");
        // Single-prefix fallback misses certification and yields a tighter feasible seed.
        let (outcome, _) = cyclic_wings::solve_single_prefix(
            &case,
            &mut SearchDeadline::new(Instant::now(), None),
        )
        .unwrap();
        let cyclic_wings::Outcome::Feasible { cost, plan } = outcome else {
            panic!("expected single-prefix feasible witness");
        };
        let unseeded = run_support_bnb(&case, CYCLIC_BNB, None, true).unwrap();
        assert_eq!(unseeded["stats"]["initial_incumbent"], "13415/2");
        assert_eq!(unseeded["value"], reference["value"]);
        let seeded =
            run_support_bnb_with_seed(&case, CYCLIC_BNB, None, true, Some((cost, plan))).unwrap();
        assert_eq!(seeded["stats"]["initial_incumbent"], "32994/5");
        assert_eq!(seeded["value"], reference["value"]);
        // Unified cyclic_wings certifies the optimum directly.
        let certified = run_support_bnb(
            &case,
            SupportBnbConfig {
                cyclic_wings: true,
                ..CYCLIC_BNB
            },
            None,
            true,
        )
        .unwrap();
        assert_eq!(certified["stats"]["cyclic_wings_certified"], true);
        assert_eq!(certified["value"], reference["value"]);
    }

    #[test]
    fn strict_probe_limit_stops_before_entering_another_probe() {
        let input = serde_json::from_str(r#"{
            "name":"budget-path", "n":4, "m":3, "edges":[[0,1],[1,2],[2,3]],
            "cards":{"1":"1","2":"1","4":"1","8":"1","3":"1","6":"3/2","12":"3","7":"100","14":"1","15":"10"}
        }"#).unwrap();
        let case = PreparedCase::prepare(input).unwrap();
        let full = run_support_bnb(&case, BUSHY_IKKBZ, None, true).unwrap();
        let probes = full["stats"]["probes"].as_u64().unwrap();
        assert!(probes > 1, "fixture must exercise recursive probes");
        assert_eq!(full["status"], "optimal");
        assert_eq!(full["value"], "25/2");
        assert_eq!(full["stats"]["initial_incumbent"], "14");

        for max in 0..probes {
            let config = SupportBnbConfig {
                max_probes: Some(max),
                ..BUSHY_IKKBZ
            };
            let stopped = run_support_bnb(&case, config, None, true).unwrap();
            assert_eq!(stopped["status"], "probe-limit");
            assert_eq!(stopped["optimal"], false);
            assert!(stopped["value"].is_null());
            assert!(stopped["plan"].is_null());
            assert_eq!(stopped["stats"]["probes"], max);
            assert_eq!(stopped["stats"]["initial_incumbent"], "14");

            let uninstrumented = run_support_bnb(&case, config, None, false).unwrap();
            assert_eq!(uninstrumented["status"], "probe-limit");
            assert!(uninstrumented["stats"].is_null());
        }

        let exact_budget = SupportBnbConfig {
            max_probes: Some(probes),
            ..BUSHY_IKKBZ
        };
        let solved = run_support_bnb(&case, exact_budget, None, true).unwrap();
        assert_eq!(solved["status"], "optimal");
        assert_eq!(solved["value"], full["value"]);
        assert_eq!(solved["plan"], full["plan"]);
        assert_eq!(solved["stats"]["probes"], probes);
    }

    #[test]
    fn zero_probe_limit_allows_a_star_certificate() {
        let input = serde_json::from_str(
            r#"{
            "name":"budget-star", "n":4, "m":3, "edges":[[0,1],[0,2],[0,3]],
            "base_cards":["1","1","1","1"], "edge_selectivities":["1","1","1"]
        }"#,
        )
        .unwrap();
        let PreparedInput::Factorized(case) = PreparedInput::prepare(input).unwrap() else {
            panic!("expected a factorized fixture");
        };
        let config = SupportBnbConfig {
            max_probes: Some(0),
            ..BUSHY_IKKBZ
        };
        let result = run_support_bnb(&case, config, None, true).unwrap();
        assert_eq!(result["status"], "optimal");
        assert_eq!(result["value"], "3");
        assert_eq!(result["stats"]["initial_incumbent"], "3");
        assert_eq!(result["stats"]["probes"], 0);
        assert_eq!(result["stats"]["star_certificate_used"], true);
    }

    #[test]
    fn deferred_spine_branches_are_checked_before_certifying_optimality() {
        let input = InputCase {
            name: "core-spine-interaction".into(),
            n: 8,
            m: 7,
            edges: vec![[0, 1], [1, 2], [1, 3], [1, 4], [1, 5], [2, 6], [4, 7]],
            base_cards: Some(
                ["16", "16", "256", "16", "8", "16", "1", "16"]
                    .map(str::to_owned)
                    .to_vec(),
            ),
            edge_selectivities: Some(
                ["1/512", "1/32", "1/4", "1/256", "1/4", "1/32", "1/256"]
                    .map(str::to_owned)
                    .to_vec(),
            ),
            ..InputCase::default()
        };
        let PreparedInput::Factorized(case) = PreparedInput::prepare(input).unwrap() else {
            panic!("expected a factorized fixture");
        };
        let oracle = run_dpccp(&case, None, false, false, false).unwrap();
        assert_eq!(oracle["status"], "optimal");
        assert_eq!(oracle["value"], "2169/4096");
        let config = SupportBnbConfig {
            active_core_collapse: true,
            canonical_spine: true,
            ..SUPPORT_BNB
        };
        let actual = run_support_bnb(&case, config, None, true).unwrap();
        assert_eq!(actual["status"], "optimal");
        assert_eq!(actual["plan_valid"], true);
        assert_eq!(actual["value"], oracle["value"]);
    }

    #[test]
    fn every_toggle_subset_matches_dpccp() {
        let edges = vec![
            [0, 1],
            [1, 2],
            [1, 3],
            [3, 4],
            [3, 5],
            [5, 6],
            [5, 7],
            [7, 8],
        ];
        for (factors, floor) in [
            (["1/8", "2", "1/8", "2", "1/8", "3", "1/7", "2"], None),
            (["1/3"; 8], None),
            (
                ["1/4", "3/2", "1/5", "2", "0", "3", "1/7", "1/2"],
                Some("2/3"),
            ),
        ] {
            let case = InputCase {
                name: "branched-factorized-tree".into(),
                n: 9,
                m: edges.len(),
                edges: edges.clone(),
                base_cards: Some(
                    ["3", "7", "2", "5", "3", "1", "3", "11", "2"]
                        .map(str::to_owned)
                        .to_vec(),
                ),
                edge_selectivities: Some(factors.map(str::to_owned).to_vec()),
                card_floor: floor.map(str::to_owned),
                ..InputCase::default()
            };
            let PreparedInput::Factorized(prepared) = PreparedInput::prepare(case).unwrap() else {
                panic!("expected a factorized fixture");
            };
            let oracle = run_dpccp(&prepared, None, false, false, false).unwrap();
            for mask in 0u8..128 {
                let enabled = |bit: u32| mask & (1 << bit) != 0;
                let config = SupportBnbConfig {
                    edge_bijection_cherry_lb: enabled(0),
                    single_cherry_linearity: enabled(1),
                    expanding_kernel: enabled(2),
                    active_core_collapse: enabled(3),
                    canonical_spine: enabled(4),
                    lindp_seeding: enabled(5),
                    two_cherry_search: enabled(6),
                    ..BUSHY_IKKBZ
                };
                let actual = run_support_bnb(&prepared, config, None, true).unwrap();
                assert_eq!(actual["status"], "optimal", "mask={mask:06b}");
                assert_eq!(actual["plan_valid"], true, "mask={mask:06b}");
                assert_eq!(actual["value"], oracle["value"], "mask={mask:06b}");
            }
        }
    }

    #[test]
    fn refresh_greedy_values_matches_reconstructed_plan_cost() {
        let edges = vec![
            [0, 1],
            [1, 2],
            [1, 3],
            [3, 4],
            [3, 5],
            [5, 6],
            [5, 7],
            [7, 8],
        ];
        let input = InputCase {
            name: "refresh-greedy-invariant".into(),
            n: 9,
            m: edges.len(),
            edges,
            base_cards: Some(
                ["3", "7", "2", "5", "3", "1", "3", "11", "2"]
                    .map(str::to_owned)
                    .to_vec(),
            ),
            edge_selectivities: Some(
                ["1/8", "2", "1/8", "2", "1/8", "3", "1/7", "2"]
                    .map(str::to_owned)
                    .to_vec(),
            ),
            ..InputCase::default()
        };
        let PreparedInput::Factorized(case) = PreparedInput::prepare(input).unwrap() else {
            panic!("expected factorized");
        };
        let mut search = Search::<_, false> {
            case: &case,
            config: BUSHY_IKKBZ,
            index: MaskMap::default(),
            previews: HashMap::default(),
            cyclic: None,
            shape_proper: None,
            local_shapes: None,
            fallback: None,
            startup: None,
            terminal: None,
            nodes: Vec::new(),
            cherries: Vec::new(),
            edge_lams: Vec::new(),
            deadline: SearchDeadline::new(Instant::now(), None),
            work: Work::default(),
            chain_cache: HashMap::default(),
            warmup: None,
            root_pair_floor: None,
            cached_branch_entries: 0,
            is_path: false,
        };
        search.initialize_cherries().unwrap();
        let root = search.greedy().unwrap();
        search.seed_linearized_dp().unwrap();
        fn tree_cost<O: CardinalityOracle>(
            case: &PreparedCase<O>,
            t: &JoinTree,
        ) -> (Mask, BigUint) {
            match t {
                JoinTree::Leaf(v) => ((1 as Mask) << *v, BigUint::ZERO),
                JoinTree::Join(l, r) => {
                    let (lm, lc) = tree_cost(case, l);
                    let (rm, rc) = tree_cost(case, r);
                    let m = lm | rm;
                    let c = case.card(m).unwrap().borrow().clone();
                    (m, c + lc + rc)
                }
            }
        }
        for id in 0..search.nodes.len() {
            if let Some(g) = &search.nodes[id].greedy {
                let plan = search.plan(id, true);
                let (m, exact) = tree_cost(&case, &plan);
                assert_eq!(m, search.nodes[id].mask);
                assert_eq!(g.value, exact, "stale greedy value on node {id}");
            }
        }
        assert!(search.nodes[root].greedy.is_some());
    }

    #[test]
    fn quotient_fallback_strengthens_warm_and_new_nodes() {
        let edges = vec![[0, 1], [1, 2], [2, 3]];
        let input = InputCase {
            name: "recycled-chart".into(),
            n: 4,
            m: edges.len(),
            edges,
            base_cards: Some(vec!["2".into(); 4]),
            edge_selectivities: Some(vec!["1".into(); 3]),
            ..InputCase::default()
        };
        let PreparedInput::Factorized(case) = PreparedInput::prepare(input).unwrap() else {
            panic!("expected factorized");
        };
        let mut search = Search::<_, false> {
            case: &case,
            config: crate::bnb_config::SUPPORT_BNB_PLAIN,
            index: MaskMap::default(),
            previews: HashMap::default(),
            cyclic: None,
            shape_proper: None,
            local_shapes: None,
            fallback: None,
            startup: None,
            terminal: None,
            nodes: Vec::new(),
            cherries: Vec::new(),
            edge_lams: Vec::new(),
            deadline: SearchDeadline::new(Instant::now(), None),
            work: Work::default(),
            chain_cache: HashMap::default(),
            cached_branch_entries: 0,
            is_path: true,
            root_pair_floor: None,
            warmup: None,
        };
        let warm = search.id(0b0111).unwrap();
        assert_eq!(search.nodes[warm].lower(), &(&case.scale * 8u32));
        let cap = &case.scale * 100u32;
        let peel = super::super::colored_chart::peel_forced_cuts(
            &case,
            case.graph.full,
            &cap,
            Default::default(),
            &search.deadline,
        )
        .unwrap()
        .unwrap();
        search.fallback = peel.into_fallback(&case.scale);
        assert!(search.fallback.is_some());

        let expected = &case.scale * 12u32;
        assert_eq!(search.peek_lower(0b0111, NO_CHART).unwrap(), expected);
        assert!(search.nodes[warm].fallback_checked);
        assert_eq!(search.nodes[warm].lower(), &expected);
        assert_eq!(search.peek_lower(0b1110, NO_CHART).unwrap(), expected);
        let fresh = search.id(0b1110).unwrap();
        assert_eq!(search.nodes[fresh].lower(), &expected);
    }

    #[test]
    fn mask_hash_distributes_changes_above_the_bucket_bits() {
        let buckets: std::collections::HashSet<_> = (8..Mask::BITS)
            .map(|bit| hash_mask(1 << bit) & 255)
            .collect();
        assert!(buckets.len() > (Mask::BITS as usize - 8) / 2);
    }

    wide_test! {
        #[test]
        fn mask_hash_distinguishes_upper_word_bits() {
            use std::collections::HashSet;

            let masks: [Mask; 4] = [1, 1 << 64, 1 << 127, (1 << 127) | 1];
            assert_eq!(
                masks.map(hash_mask).into_iter().collect::<HashSet<_>>().len(),
                masks.len()
            );
        }
    }

    fn hash_mask(mask: Mask) -> u64 {
        use std::hash::Hash;

        let mut hasher = MaskFxHasher::default();
        mask.hash(&mut hasher);
        hasher.finish()
    }
}
