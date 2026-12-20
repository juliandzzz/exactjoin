//! On large positive wing products, certify a linear optimum without visiting
//! the Cartesian product of per-anchor schedules. No partial order scan proves
//! a bound: on refusal or slice expiry we leave the ordinary wing solver intact.
use super::super::{
    bushy_ikkbz,
    model::{rat_mul, Rational},
    startup_dual,
};
use super::*;

impl Forest {
    fn descendants(&self, v: usize) -> Mask {
        vertices(self.children[v]).fold(bit(v), |m, u| m | self.descendants(u))
    }

    // The full-core prefix domain alone contains at least this many states
    // (the all-singleton partition contributes every prefix at each anchor).
    pub(super) fn large_domain(&self) -> bool {
        vertices(self.core).fold(1usize, |n, v| {
            n.saturating_mul(self.descendants(v).count_ones() as usize)
        }) > MAX_STATES
    }

    // A cut either severs a wing bridge or splits the core with whole wings.
    fn cuts(&self, g: &Graph) -> Vec<Mask> {
        let mut cuts: Vec<_> = vertices(g.full ^ self.core)
            .map(|v| self.descendants(v))
            .collect();
        let rest = self.core & (self.core - 1);
        let mut a = rest;
        while a != 0 {
            if g.connected(a) && g.connected(self.core ^ a) {
                cuts.push(vertices(a).fold(0, |m, v| m | self.descendants(v)));
            }
            a = (a - 1) & rest;
        }
        cuts
    }
}

impl<O: CardinalityOracle> Attempt<'_, O> {
    pub(super) fn startup_certificate(
        &mut self,
        f: &Forest,
        product: &GeneralProduct,
        root: &BigUint,
    ) -> Result<Option<Outcome>, Stop> {
        let g = &self.case.graph;
        let deadline = self.deadline.slice(75);
        let cuts = f.cuts(g);
        let prices = self.cut_prices(g.full, &cuts)?;
        let (terminal, residual) = &prices.peels[0];
        // Avoid the agenda when a cheap two-sided cut makes a linear
        // certificate unlikely. Refusal leaves the wing solver unrestricted.
        if prices.fork.as_ref().is_some_and(|x| x < terminal) {
            return Ok(None);
        }
        let mut edges = Vec::with_capacity(g.m);
        let mut adj = vec![vec![]; g.n];
        for (u, row) in adj.iter_mut().enumerate() {
            for v in vertices(g.adjacency[u]) {
                if u < v {
                    let edge = bit(u) | bit(v);
                    edges.push((self.setup_card(edge)?.borrow().clone(), edge));
                }
                if (bit(u) | bit(v)) & !f.core != 0 {
                    row.push((v, product.leaf_multiplier(u, v)));
                }
            }
        }
        edges.sort_unstable();
        let Some(exits) = startup_dual::wing_exits(
            self.case,
            &edges,
            &deadline,
            &mut self.stats.setup_cardinality_reads,
        )?
        else {
            return Ok(None);
        };

        // Refine the cheapest terminal peel by one more cut. Every connected
        // cut of the residual extends to an original cut by returning the peeled
        // vertex to a neighbor’s side, so projecting this inventory is complete.
        let next = self
            .cut_prices(*residual, &cuts)?
            .nonlinear(&exits, &exits.nonlinear);
        let ceiling = root + prices.nonlinear(&exits, (&next).max(&exits.nonlinear));
        let mut orders = Orders {
            graph: g,
            product,
            core: f.core,
            deadline,
            adj,
            count: &mut self.stats.startup_orders,
            best: None,
        };
        for (charge, cherry) in edges {
            // For n >= 4 a linear plan pays three distinct charges here.
            let lower = &charge + terminal + root;
            if lower > ceiling || orders.best.as_ref().is_some_and(|(x, _)| lower >= *x) {
                break;
            }
            let mut prefix = cherry & f.core;
            if prefix == 0 {
                prefix = vertices(f.core)
                    .map(bit)
                    .find(|a| f.descendants(a.trailing_zeros() as usize) & cherry != 0)
                    .unwrap();
            }
            let last = prefix.trailing_zeros() as usize;
            if !orders.visit(prefix, last, cherry, &charge) {
                return Ok(None);
            }
        }
        Ok(orders
            .best
            .filter(|(cost, _)| *cost <= ceiling)
            .map(|(cost, order)| Outcome::Certified {
                cost,
                plan: startup_dual::linear_tree(&order),
            }))
    }

    fn cut_prices(&mut self, support: Mask, cuts: &[Mask]) -> Result<CutPrices, Stop> {
        let g = &self.case.graph;
        let mut prices = CutPrices::default();
        for &cut in cuts {
            self.poll()?;
            let a = cut & support;
            let b = support ^ a;
            if a == 0 || b == 0 || (support != g.full && (!g.connected(a) || !g.connected(b))) {
                continue;
            }
            if a.is_power_of_two() || b.is_power_of_two() {
                let large = if a.is_power_of_two() { b } else { a };
                prices
                    .peels
                    .push((self.setup_card(large)?.borrow().clone(), large));
            } else {
                let x = self.setup_card(a)?;
                let y = self.setup_card(b)?;
                minimize(&mut prices.fork, x.borrow() + y.borrow());
            }
        }
        prices.peels.sort_unstable();
        Ok(prices)
    }
}

#[derive(Default)]
struct CutPrices {
    peels: Vec<(BigUint, Mask)>,
    fork: Option<BigUint>,
}

impl CutPrices {
    fn nonlinear(&self, exits: &startup_dual::WingExits, first: &BigUint) -> BigUint {
        let mut best = self.fork.as_ref().map(|x| x + &exits.any);
        for (i, (price, _)) in self.peels.iter().enumerate() {
            minimize(
                &mut best,
                price + if i == 0 { first } else { &exits.nonlinear },
            );
        }
        best.expect("connected support has a cut")
    }
}

fn minimize(best: &mut Option<BigUint>, value: BigUint) {
    if best.as_ref().is_none_or(|x| value < *x) {
        *best = Some(value);
    }
}

struct Orders<'a> {
    graph: &'a Graph,
    product: &'a GeneralProduct,
    core: Mask,
    deadline: SearchDeadline,
    adj: Vec<Vec<(usize, Rational)>>,
    count: &'a mut u64,
    best: Option<(BigUint, Vec<usize>)>,
}

impl Orders<'_> {
    // Fix the connected order in which the core appears. Replace core edges
    // by a precedence chain; each new vertex pays ALL predicates to earlier
    // core vertices. The remaining appends form a rooted forest at the initial
    // cherry, so IKKBZ optimizes every interleaving with this core order.
    fn visit(&mut self, prefix: Mask, last: usize, cherry: Mask, charge: &BigUint) -> bool {
        if self.deadline.reached_now() {
            return false;
        }
        if prefix == self.core {
            *self.count += 1;
            let mut ends = vertices(cherry);
            let a = ends.next().unwrap();
            let b = ends.next().unwrap();
            let allowed = self.graph.full ^ cherry;
            let left = bushy_ikkbz::chain_for_anchor_stable(&self.adj, a, allowed);
            let right = bushy_ikkbz::chain_for_anchor_stable(&self.adj, b, allowed);
            let (suffix, cost) = bushy_ikkbz::merge_chains(&left, &right, self.graph.n - 2, charge);
            debug_assert_eq!(suffix.len() + 2, self.graph.n);
            if self.best.as_ref().is_none_or(|(old, _)| cost < *old) {
                self.best = Some((cost, [a, b].into_iter().chain(suffix).collect()));
            }
            return true;
        }
        for v in vertices(self.graph.neighbors(prefix) & self.core) {
            let mut q = self.product.bases()[v].clone();
            for u in vertices(self.graph.adjacency[v] & prefix) {
                if let Some(sel) = self.product.edge_factor(u, v) {
                    q = rat_mul(&q, sel);
                }
            }
            self.adj[last].push((v, q));
            if !self.visit(prefix | bit(v), v, cherry, charge) {
                return false;
            }
            self.adj[last].pop();
        }
        true
    }
}
