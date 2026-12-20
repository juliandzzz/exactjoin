use super::cardinality::{
    CardinalityOracle, ExactTableOracle, FactorizedOracle, FactorizedTreeData, GeneralProduct,
};
use super::cyclic_bounds::Certificates;
use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::{One, Zero};
use serde_json::{json, Value};
use std::borrow::Borrow;
use std::collections::HashMap;
use std::time::{Duration, Instant};

pub(crate) type Mask = super::Word;
pub(crate) type InputCase<'a> = crate::input::InputCase<'a, Mask>;

pub(crate) struct SearchDeadline {
    expires_at: Option<Instant>,
    poll_count: u8,
}

impl SearchDeadline {
    pub(crate) fn new(started: Instant, timeout: Option<Duration>) -> Self {
        Self {
            expires_at: timeout.map(|duration| started + duration),
            poll_count: 0,
        }
    }

    /// An opportunistic stage may yield early, never extend the parent deadline.
    pub(crate) fn slice(&self, milliseconds: u64) -> Self {
        let stop = Instant::now() + Duration::from_millis(milliseconds);
        Self {
            expires_at: Some(self.expires_at.map_or(stop, |end| end.min(stop))),
            poll_count: 0,
        }
    }

    /// Unsampled expiry check for phase boundaries and expensive individual states.
    pub(crate) fn reached_now(&self) -> bool {
        self.expires_at.is_some_and(|end| Instant::now() >= end)
    }

    pub(crate) fn remaining_ms(&self) -> Option<u64> {
        self.expires_at.map(|end| {
            end.saturating_duration_since(Instant::now())
                .as_millis()
                .min(u128::from(u64::MAX)) as u64
        })
    }

    pub(crate) fn expired(&mut self) -> bool {
        let Some(expires_at) = self.expires_at else {
            return false;
        };
        // Read the clock on the first poll, then every 256 work checkpoints.
        let check_clock = self.poll_count == 0;
        self.poll_count = self.poll_count.wrapping_add(1);
        check_clock && Instant::now() >= expires_at
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct Rational {
    pub numerator: BigUint,
    pub denominator: BigUint,
}

impl Rational {
    #[inline]
    pub fn zero() -> Self {
        Self {
            numerator: BigUint::zero(),
            denominator: BigUint::one(),
        }
    }

    #[inline]
    pub fn one() -> Self {
        Self {
            numerator: BigUint::one(),
            denominator: BigUint::one(),
        }
    }

    pub fn new(numerator: BigUint, denominator: BigUint) -> Result<Self, String> {
        if denominator.is_zero() {
            return Err("rational denominator must be positive".to_string());
        }
        if denominator.is_one() {
            return Ok(Self {
                numerator,
                denominator,
            });
        }
        let gcd = numerator.gcd(&denominator);
        Ok(Self {
            numerator: numerator / &gcd,
            denominator: denominator / gcd,
        })
    }

    pub fn parse(text: &str) -> Result<Self, String> {
        let text = text.trim();
        if text.starts_with('-') {
            return Err(format!("negative cardinality is unsupported: {text}"));
        }
        if text.is_empty() || text.starts_with('+') {
            return Err(format!("invalid exact rational cardinality: {text:?}"));
        }
        if let Some((num, den)) = text.split_once('/') {
            if den.contains('/') || num.contains('.') || den.contains('.') {
                return Err(format!("invalid rational cardinality: {text:?}"));
            }
            let numerator = BigUint::parse_bytes(num.as_bytes(), 10)
                .ok_or_else(|| format!("invalid rational numerator: {num:?}"))?;
            let denominator = BigUint::parse_bytes(den.as_bytes(), 10)
                .ok_or_else(|| format!("invalid rational denominator: {den:?}"))?;
            return Self::new(numerator, denominator);
        }
        if let Some((mantissa, exponent)) = text.split_once(['e', 'E']) {
            const MAX_EXPONENT_MAGNITUDE: u32 = 10_000;
            let exponent: i32 = exponent
                .parse()
                .map_err(|_| format!("invalid scientific cardinality: {text:?}"))?;
            if exponent.unsigned_abs() > MAX_EXPONENT_MAGNITUDE {
                return Err(format!(
                    "cardinality exponent exceeds {MAX_EXPONENT_MAGNITUDE}: {text:?}"
                ));
            }
            let value = Self::parse(mantissa)?;
            let power = BigUint::from(10u8).pow(exponent.unsigned_abs());
            return if exponent >= 0 {
                Self::new(value.numerator * power, value.denominator)
            } else {
                Self::new(value.numerator, value.denominator * power)
            };
        }
        if let Some((whole, fractional)) = text.split_once('.') {
            if fractional.is_empty() || whole.contains('.') {
                return Err(format!("invalid decimal cardinality: {text:?}"));
            }
            let whole = if whole.is_empty() { "0" } else { whole };
            if !whole.bytes().all(|b| b.is_ascii_digit())
                || !fractional.bytes().all(|b| b.is_ascii_digit())
            {
                return Err(format!("invalid decimal cardinality: {text:?}"));
            }
            let digits = format!("{whole}{fractional}");
            let numerator = BigUint::parse_bytes(digits.as_bytes(), 10)
                .ok_or_else(|| format!("invalid decimal cardinality: {text:?}"))?;
            let denominator = BigUint::from(10u8).pow(fractional.len() as u32);
            return Self::new(numerator, denominator);
        }
        let numerator = BigUint::parse_bytes(text.as_bytes(), 10)
            .ok_or_else(|| format!("invalid integer cardinality: {text:?}"))?;
        Self::new(numerator, BigUint::one())
    }

    pub fn to_string_exact(&self) -> String {
        if self.denominator.is_one() {
            self.numerator.to_string()
        } else {
            format!("{}/{}", self.numerator, self.denominator)
        }
    }
}

#[inline]
pub(crate) fn rat_mul(a: &Rational, b: &Rational) -> Rational {
    if a.numerator.is_zero() || b.numerator.is_zero() {
        return Rational::zero();
    }
    if a.numerator.is_one() && a.denominator.is_one() {
        return b.clone();
    }
    if b.numerator.is_one() && b.denominator.is_one() {
        return a.clone();
    }
    Rational::new(&a.numerator * &b.numerator, &a.denominator * &b.denominator)
        .expect("positive denominator")
}

#[inline]
pub(crate) fn rat_add(a: &Rational, b: &Rational) -> Rational {
    if a.numerator.is_zero() {
        return b.clone();
    }
    if b.numerator.is_zero() {
        return a.clone();
    }
    if a.denominator.is_one() && b.denominator.is_one() {
        return Rational {
            numerator: &a.numerator + &b.numerator,
            denominator: BigUint::one(),
        };
    }
    let num = &a.numerator * &b.denominator + &b.numerator * &a.denominator;
    let den = &a.denominator * &b.denominator;
    Rational::new(num, den).expect("positive denominator")
}

#[derive(Clone, Debug)]
pub struct Graph {
    pub n: usize,
    pub full: Mask,
    pub adjacency: Vec<Mask>,
    pub m: usize,
}

impl Graph {
    pub fn new(n: usize, edges: &[[usize; 2]], declared_m: usize) -> Result<Self, String> {
        if n == 0 {
            return Err("graph must contain at least one relation".to_string());
        }
        if n > Mask::BITS as usize {
            return Err(format!(
                "unsupported relation count n={n}; native support masks are limited to {} relations",
                Mask::BITS
            ));
        }
        if declared_m != edges.len() {
            return Err(format!(
                "declared edge count {declared_m} differs from {} input edges",
                edges.len()
            ));
        }
        let full = full_mask(n);
        let mut adjacency: Vec<Mask> = vec![0; n];
        let mut unique = std::collections::HashSet::with_capacity(edges.len());
        for &[left, right] in edges {
            if left >= n || right >= n {
                return Err(format!(
                    "edge endpoint out of range: ({left}, {right}) for n={n}"
                ));
            }
            if left == right {
                return Err(format!("self-loop is not allowed: ({left}, {right})"));
            }
            let edge = if left < right {
                (left, right)
            } else {
                (right, left)
            };
            if !unique.insert(edge) {
                return Err(format!(
                    "duplicate undirected edge: ({}, {})",
                    edge.0, edge.1
                ));
            }
            adjacency[left] |= 1 << right;
            adjacency[right] |= 1 << left;
        }
        let graph = Self {
            n,
            full,
            adjacency,
            m: edges.len(),
        };
        if !graph.connected(full) {
            return Err("input relation graph is disconnected".to_string());
        }
        Ok(graph)
    }

    pub fn neighbors(&self, support: Mask) -> Mask {
        let mut remaining = support;
        let mut result: Mask = 0;
        while remaining != 0 {
            let vertex = remaining.trailing_zeros() as usize;
            remaining &= remaining - 1;
            result |= self.adjacency[vertex];
        }
        result & !support & self.full
    }

    pub fn frontier(&self, support: Mask) -> Mask {
        self.neighbors(support)
    }

    pub fn connected(&self, support: Mask) -> bool {
        if support == 0 || support & !self.full != 0 {
            return false;
        }
        let start = support & support.wrapping_neg();
        let mut reached = start;
        let mut frontier = start;
        while frontier != 0 {
            let vertex = frontier.trailing_zeros() as usize;
            frontier &= frontier - 1;
            let new_vertices = self.adjacency[vertex] & support & !reached;
            reached |= new_vertices;
            frontier |= new_vertices;
        }
        reached == support
    }

    pub fn crossing(&self, left: Mask, right: Mask) -> bool {
        left & right == 0 && self.frontier(left) & right != 0
    }
}

pub(crate) fn full_mask(n: usize) -> Mask {
    if n >= Mask::BITS as usize {
        Mask::MAX
    } else {
        (1 << n) - 1
    }
}

pub(crate) enum PreparedInput {
    Table(PreparedCase<ExactTableOracle>),
    Factorized(PreparedCase<FactorizedOracle>),
}

impl PreparedInput {
    pub(crate) fn prepare(input: InputCase<'_>) -> Result<Self, String> {
        if input.base_cards.is_none()
            && input.edge_selectivities.is_none()
            && input.card_floor.is_none()
        {
            return PreparedCase::prepare(input).map(Self::Table);
        }
        if !input.cards.is_empty() {
            return Err(format!(
                "{} supplies both a cardinality table and factorized fields",
                input.name
            ));
        }
        let started = Instant::now();
        let graph = Graph::new(input.n, &input.edges, input.m)?;
        let bases = input
            .base_cards
            .as_deref()
            .ok_or_else(|| "factorized input requires base_cards".to_string())?;
        let factors = input
            .edge_selectivities
            .as_deref()
            .ok_or_else(|| "factorized input requires edge_selectivities".to_string())?;
        if bases.len() != graph.n {
            return Err(format!(
                "{} provides {} base_cards, expected {}",
                input.name,
                bases.len(),
                graph.n
            ));
        }
        if factors.len() != graph.m {
            return Err(format!(
                "{} provides {} edge_selectivities, expected {}",
                input.name,
                factors.len(),
                graph.m
            ));
        }
        let (oracle, scale) =
            FactorizedOracle::new(bases, &input.edges, factors, input.card_floor.as_deref())?;
        Ok(Self::Factorized(PreparedCase {
            name: input.name,
            graph,
            oracle,
            scale,
            expected_connected_support_count: input.connected_support_count,
            maximum_scaled_card_bits: None,
            preparation_ns: started.elapsed().as_nanos(),
        }))
    }
}

#[derive(Debug)]
pub struct PreparedCase<O = ExactTableOracle> {
    pub name: String,
    pub graph: Graph,
    pub scale: BigUint,
    oracle: O,
    pub expected_connected_support_count: Option<usize>,
    pub maximum_scaled_card_bits: Option<u64>,
    pub preparation_ns: u128,
}

impl PreparedCase<FactorizedOracle> {
    pub(crate) fn from_factorized_rationals(
        name: String,
        n: usize,
        edges: &[[usize; 2]],
        bases: Vec<Rational>,
        selectivities: Vec<Rational>,
        floor: Option<Rational>,
    ) -> Result<Self, String> {
        let started = Instant::now();
        let graph = Graph::new(n, edges, edges.len())?;
        if bases.len() != graph.n {
            return Err(format!("{name} provides {} base_cards, expected {}", bases.len(), graph.n));
        }
        if selectivities.len() != graph.m {
            return Err(format!("{name} provides {} edge_selectivities, expected {}", selectivities.len(), graph.m));
        }
        let parsed_edges: Vec<([usize; 2], Rational)> =
            edges.iter().copied().zip(selectivities).collect();
        let (oracle, scale) = FactorizedOracle::from_rationals(bases, parsed_edges, floor);
        Ok(Self {
            name,
            graph,
            oracle,
            scale,
            expected_connected_support_count: None,
            maximum_scaled_card_bits: None,
            preparation_ns: started.elapsed().as_nanos(),
        })
    }
}

impl PreparedCase {
    pub fn prepare(input: InputCase<'_>) -> Result<Self, String> {
        if input.cards.is_empty() {
            return Err(format!(
                "{} requires cards or a factorized cardinality model",
                input.name
            ));
        }
        let started = std::time::Instant::now();
        let graph = Graph::new(input.n, &input.edges, input.m)?;
        // Integer-only requests avoid staging a Rational per support and a second map build.
        let integer_only = input.cards.values().all(|text| {
            let text = text.trim();
            !text.is_empty() && text.bytes().all(|byte| byte.is_ascii_digit())
        });
        let mut rationals = Vec::with_capacity(if integer_only { 0 } else { input.cards.len() });
        let mut scaled_cards =
            HashMap::with_capacity(if integer_only { input.cards.len() } else { 0 });
        let mut maximum_scaled_card_bits = 0u64;
        let mut scale = BigUint::one();
        for (&mask, value_text) in &input.cards {
            if mask == 0 || mask & !graph.full != 0 {
                return Err(format!(
                    "support mask {mask} is outside the nonempty graph support space in {}",
                    input.name
                ));
            }
            if !graph.connected(mask) {
                return Err(format!(
                    "cardinality supplied for disconnected support {mask} in {}",
                    input.name
                ));
            }
            if integer_only {
                let scaled = BigUint::parse_bytes(value_text.trim().as_bytes(), 10)
                    .expect("integer-only cardinalities were prevalidated");
                maximum_scaled_card_bits = maximum_scaled_card_bits.max(scaled.bits());
                scaled_cards.insert(mask, scaled);
            } else {
                let value = Rational::parse(value_text)?;
                if !value.denominator.is_one() {
                    scale = scale.lcm(&value.denominator);
                }
                rationals.push((mask, value));
            }
        }
        if let Some(expected) = input.connected_support_count {
            if expected != input.cards.len() {
                return Err(format!(
                    "{} declares {expected} connected supports but provides {} cardinalities",
                    input.name,
                    input.cards.len()
                ));
            }
        }
        if !integer_only {
            scaled_cards = HashMap::with_capacity(rationals.len());
            for (mask, value) in rationals {
                let scaled = if scale.is_one() && value.denominator.is_one() {
                    value.numerator
                } else {
                    let factor = &scale / &value.denominator;
                    let scaled = &value.numerator * factor;
                    // Check the exact inverse rescaling before discarding the source rational.
                    if &scaled * &value.denominator != &value.numerator * &scale {
                        return Err(format!(
                            "exact cardinality rescaling failed for support {mask}"
                        ));
                    }
                    scaled
                };
                maximum_scaled_card_bits = maximum_scaled_card_bits.max(scaled.bits());
                scaled_cards.insert(mask, scaled);
            }
        }
        if !scaled_cards.contains_key(&graph.full) {
            return Err(format!(
                "{} is missing its full-support cardinality",
                input.name
            ));
        }
        Ok(Self {
            name: input.name,
            graph,
            scale,
            oracle: scaled_cards,
            expected_connected_support_count: input.connected_support_count,
            maximum_scaled_card_bits: Some(maximum_scaled_card_bits),
            preparation_ns: started.elapsed().as_nanos(),
        })
    }
}

/// An instrumented view shares the underlying oracle. The ordinary solver has
/// neither an atomic nor a counter branch in the cardinality hot path.
pub(crate) struct CountedOracle<'a, O> {
    inner: &'a O,
    reads: &'a std::cell::Cell<u64>,
}

impl<O: CardinalityOracle> CardinalityOracle for CountedOracle<'_, O> {
    const MODE: &'static str = O::MODE;
    type Value<'a> = O::Value<'a> where Self: 'a;

    fn card(&self, support: Mask, scale: &BigUint) -> Option<Self::Value<'_>> {
        self.reads.set(self.reads.get() + 1);
        self.inner.card(support, scale)
    }

    fn table_rows(&self) -> usize {
        self.inner.table_rows()
    }

    fn cyclic_certificates(&self, graph: &Graph, scale: &BigUint) -> Option<Certificates> {
        self.inner.cyclic_certificates(graph, scale)
    }

    fn floored_product(&self) -> Option<(&BigUint, &FactorizedOracle)> {
        self.inner.floored_product()
    }

    fn cyclic_product(&self) -> Option<&GeneralProduct> {
        self.inner.cyclic_product()
    }

    fn floor_free_cyclic_product(&self) -> bool {
        self.inner.floor_free_cyclic_product()
    }

    fn exact_star_leaf_order(&self) -> Option<(usize, &[usize])> {
        self.inner.exact_star_leaf_order()
    }

    fn factorized_tree(&self) -> Option<&FactorizedTreeData> {
        self.inner.factorized_tree()
    }
}

impl<O: CardinalityOracle> PreparedCase<O> {
    pub(crate) fn counted<'a>(
        &'a self,
        reads: &'a std::cell::Cell<u64>,
    ) -> PreparedCase<CountedOracle<'a, O>> {
        PreparedCase {
            name: self.name.clone(),
            graph: self.graph.clone(),
            scale: self.scale.clone(),
            oracle: CountedOracle { inner: &self.oracle, reads },
            expected_connected_support_count: self.expected_connected_support_count,
            maximum_scaled_card_bits: self.maximum_scaled_card_bits,
            preparation_ns: self.preparation_ns,
        }
    }

    #[inline]
    pub fn card(&self, support: Mask) -> Result<O::Value<'_>, String> {
        self.oracle.card(support, &self.scale).ok_or_else(|| {
            format!(
                "missing exact cardinality for connected support {support} in {}",
                self.name
            )
        })
    }

    pub fn cardinality_rows(&self) -> usize {
        self.oracle.table_rows()
    }

    pub(crate) fn cyclic_certificates(&self) -> Option<Certificates> {
        self.oracle.cyclic_certificates(&self.graph, &self.scale)
    }

    pub(crate) fn floored_product(&self) -> Option<(&BigUint, &FactorizedOracle)> {
        self.oracle.floored_product()
    }

    pub(crate) fn cyclic_product(&self) -> Option<&GeneralProduct> {
        self.oracle.cyclic_product()
    }

    #[inline]
    pub(crate) fn floor_free_cyclic_product(&self) -> bool {
        self.oracle.floor_free_cyclic_product()
    }

    #[inline]
    pub(crate) fn exact_star_leaf_order(&self) -> Option<(usize, &[usize])> {
        self.oracle.exact_star_leaf_order()
    }

    #[inline]
    pub(crate) fn factorized_tree(&self) -> Option<&FactorizedTreeData> {
        self.oracle.factorized_tree()
    }

    pub fn original_value(&self, scaled_value: &BigUint) -> Rational {
        // Q is positive. Use the same exact normalization as input parsing.
        Rational::new(scaled_value.clone(), self.scale.clone()).expect("positive common scale")
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum JoinTree {
    Leaf(usize),
    Join(Box<JoinTree>, Box<JoinTree>),
}

impl JoinTree {
    pub fn to_json(&self) -> Value {
        match self {
            Self::Leaf(vertex) => json!(vertex),
            Self::Join(left, right) => json!([left.to_json(), right.to_json()]),
        }
    }
}

pub fn reconstruct(
    splits: &HashMap<Mask, (Mask, Mask)>,
    support: Mask,
) -> Result<JoinTree, String> {
    if support.count_ones() == 1 {
        return Ok(JoinTree::Leaf(support.trailing_zeros() as usize));
    }
    let (left, right) = splits
        .get(&support)
        .copied()
        .ok_or_else(|| format!("no stored split for nonsingleton support {support}"))?;
    Ok(JoinTree::Join(
        Box::new(reconstruct(splits, left)?),
        Box::new(reconstruct(splits, right)?),
    ))
}

#[derive(Clone, Debug)]
pub struct ValidatedPlan {
    pub root_mask: Mask,
    pub scaled_cost: BigUint,
    pub internal_nodes: usize,
}

pub fn validate_plan<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    plan: &JoinTree,
) -> Result<ValidatedPlan, String> {
    fn visit<O: CardinalityOracle>(
        case: &PreparedCase<O>,
        tree: &JoinTree,
        seen_leaves: &mut Mask,
        internal_nodes: &mut usize,
    ) -> Result<(Mask, BigUint), String> {
        match tree {
            JoinTree::Leaf(vertex) => {
                if *vertex >= case.graph.n {
                    return Err(format!("plan leaf relation {vertex} is out of range"));
                }
                let bit: Mask = 1 << vertex;
                if *seen_leaves & bit != 0 {
                    return Err(format!("plan repeats relation {vertex}"));
                }
                *seen_leaves |= bit;
                Ok((bit, BigUint::zero()))
            }
            JoinTree::Join(left, right) => {
                let (left_mask, left_cost) = visit(case, left, seen_leaves, internal_nodes)?;
                let (right_mask, right_cost) = visit(case, right, seen_leaves, internal_nodes)?;
                if left_mask & right_mask != 0 {
                    return Err("plan join children overlap".to_string());
                }
                if !case.graph.connected(left_mask) || !case.graph.connected(right_mask) {
                    return Err("plan join has a disconnected child support".to_string());
                }
                if !case.graph.crossing(left_mask, right_mask) {
                    return Err("plan join has no crossing graph edge (Cartesian join)".to_string());
                }
                let parent = left_mask | right_mask;
                if !case.graph.connected(parent) {
                    return Err("plan join creates a disconnected parent support".to_string());
                }
                let mut cost = left_cost + right_cost;
                cost += case.card(parent)?.borrow();
                *internal_nodes += 1;
                Ok((parent, cost))
            }
        }
    }

    let mut seen_leaves: Mask = 0;
    let mut internal_nodes = 0usize;
    let (root_mask, scaled_cost) = visit(case, plan, &mut seen_leaves, &mut internal_nodes)?;
    if root_mask != case.graph.full || seen_leaves != case.graph.full {
        return Err(format!(
            "plan covers mask {root_mask}, expected full mask {}",
            case.graph.full
        ));
    }
    Ok(ValidatedPlan {
        root_mask,
        scaled_cost,
        internal_nodes,
    })
}

pub fn exact_result_fields<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    scaled_value: &BigUint,
) -> (String, String) {
    let original = case.original_value(scaled_value);
    (scaled_value.to_string(), original.to_string_exact())
}

#[cfg(test)]
mod input_cardinality_tests {
    use super::*;
    use std::borrow::Cow;

    type InputRoot<'a> = crate::input::InputRoot<'a, Mask>;

    #[test]
    fn graph_masks_cover_word_boundary_vertices() {
        let n = Mask::BITS as usize;
        assert_eq!(full_mask(0), 0);
        assert_eq!(full_mask(n - 1), Mask::MAX >> 1);
        assert_eq!(full_mask(n), Mask::MAX);
        assert!(Graph::new(0, &[], 0).is_err());
        assert!(Graph::new(n + 1, &[], 0).is_err());

        let edges: Vec<_> = (0..n - 1).map(|v| [v, v + 1]).collect();
        let graph = Graph::new(n, &edges, edges.len()).unwrap();
        let (a, b, c): (Mask, Mask, Mask) = (1 << (n - 3), 1 << (n - 2), 1 << (n - 1));
        assert_eq!(graph.full, Mask::MAX);
        assert_eq!(graph.adjacency[n - 2], a | c);
        assert_eq!(graph.frontier(c), b);
        assert!(graph.connected(b | c));
        assert!(!graph.connected(a | c));
        assert!(graph.crossing(b, c));
    }

    #[test]
    fn table_keys_at_word_limit_survive_preparation() {
        let n = Mask::BITS as usize;
        let edges: Vec<_> = (0..n - 1).map(|v| [v, v + 1]).collect();
        let top_bit: Mask = 1 << (n - 1);
        let json = json!({"cases": [{
            "name": "wide-table", "n": n, "m": edges.len(), "edges": edges,
            "cards": {(Mask::MAX.to_string()): "19", (top_bit.to_string()): "7"},
        }]})
        .to_string();
        let root: InputRoot<'_> = serde_json::from_slice(json.as_bytes()).unwrap();
        assert!(matches!(
            root.cases[0].cards.get(&Mask::MAX),
            Some(Cow::Borrowed("19"))
        ));
        let prepared = PreparedCase::prepare(root.cases.into_iter().next().unwrap()).unwrap();
        assert_eq!(prepared.card(Mask::MAX).unwrap(), &BigUint::from(19u8));
        assert_eq!(prepared.card(top_bit).unwrap(), &BigUint::from(7u8));
        assert!(!prepared.floor_free_cyclic_product());
    }

    #[test]
    fn card_text_borrows_plain_json_and_preserves_escaped_strings() {
        let plain = br#"{"cases":[{"name":"plain","n":2,"m":1,"edges":[[0,1]],"cards":{"1":"9","2":"15","3":"24"}}]}"#;
        let root: InputRoot<'_> = serde_json::from_slice(plain).unwrap();
        assert!(
            matches!(root.cases[0].cards.get(&3), Some(Cow::Borrowed(value)) if *value == "24")
        );
        let prepared = PreparedCase::prepare(root.cases.into_iter().next().unwrap()).unwrap();
        assert_eq!(prepared.card(3).unwrap().to_string(), "24");

        let escaped = br#"{"cases":[{"name":"escaped","n":2,"m":1,"edges":[[0,1]],"cards":{"1":"9","2":"1\u0035","3":"24"}}]}"#;
        let root: InputRoot<'_> = serde_json::from_slice(escaped).unwrap();
        assert!(matches!(root.cases[0].cards.get(&2), Some(Cow::Owned(value)) if value == "15"));
        let prepared = PreparedCase::prepare(root.cases.into_iter().next().unwrap()).unwrap();
        assert_eq!(prepared.card(2).unwrap().to_string(), "15");
    }

    #[test]
    fn integer_fast_path_preserves_large_values_and_fractional_fallback() {
        let large = "18446744073709551616000";
        let large_case = PreparedCase::prepare(InputCase {
            name: "large-integer".to_string(),
            n: 2,
            m: 1,
            edges: vec![[0, 1]],
            cards: [
                (1, large.to_string().into()),
                (2, "19".to_string().into()),
                (3, "23".to_string().into()),
            ]
            .into_iter()
            .collect(),
            connected_support_count: Some(3),
            ..InputCase::default()
        })
        .unwrap();
        assert_eq!(large_case.card(1).unwrap().to_string(), large);
        assert_eq!(large_case.scale, BigUint::one());

        let fractional = PreparedCase::prepare(InputCase {
            name: "fractional".to_string(),
            n: 2,
            m: 1,
            edges: vec![[0, 1]],
            cards: [
                (1, "5/3".to_string().into()),
                (2, "2.50".to_string().into()),
                (3, "7/4".to_string().into()),
            ]
            .into_iter()
            .collect(),
            connected_support_count: Some(3),
            ..InputCase::default()
        })
        .unwrap();
        assert_eq!(
            fractional
                .original_value(fractional.card(1).unwrap())
                .to_string_exact(),
            "5/3"
        );
        assert_eq!(
            fractional
                .original_value(fractional.card(2).unwrap())
                .to_string_exact(),
            "5/2"
        );
        assert_eq!(
            fractional
                .original_value(fractional.card(3).unwrap())
                .to_string_exact(),
            "7/4"
        );
    }

    #[derive(serde::Deserialize)]
    struct R171InputRoot {
        cases: Vec<R171InputCase>,
    }

    #[derive(serde::Deserialize)]
    struct R171InputCase {
        cards: HashMap<u64, String>,
    }

    fn assert_matches_r171_card_map(json: &[u8]) {
        let baseline = serde_json::from_slice::<R171InputRoot>(json);
        let candidate = serde_json::from_slice::<InputRoot<'_>>(json);
        assert_eq!(baseline.is_ok(), candidate.is_ok(), "input: {json:?}");
        if let (Ok(baseline), Ok(candidate)) = (baseline, candidate) {
            assert_eq!(baseline.cases.len(), candidate.cases.len());
            for (baseline_case, candidate_case) in baseline.cases.iter().zip(&candidate.cases) {
                assert_eq!(baseline_case.cards.len(), candidate_case.cards.len());
                for (mask, value) in &baseline_case.cards {
                    assert_eq!(
                        candidate_case
                            .cards
                            .get(&Mask::from(*mask))
                            .map(|text| text.as_ref()),
                        Some(value.as_str())
                    );
                }
            }
        }
    }

    #[test]
    fn card_map_deserialization_matches_r171_u64_string_map() {
        let card_maps = [
            r#"{"1":"first","01":"last"}"#,
            r#"{"1":"first","1":"last"}"#,
            r#"{"\u0031":"escaped-key","2":"escaped-value \u0032"}"#,
            r#"{"+1":"plus"}"#,
            r#"{" 1":"whitespace"}"#,
            r#"{"-0":"negative-zero"}"#,
            r#"{"1.0":"decimal"}"#,
            r#"{"1e0":"exponent"}"#,
            r#"{"340282366920938463463374607431768211456":"overflow"}"#,
            r#"{"1":7}"#,
        ];
        for cards in card_maps {
            let json = format!(
                r#"{{"cases":[{{"name":"compat","n":2,"m":1,"edges":[[0,1]],"cards":{cards}}}]}}"#
            );
            assert_matches_r171_card_map(json.as_bytes());
        }
    }
}
