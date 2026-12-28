//! Positive raw products: union the canonical schedules of all affordable wing partitions.
use super::super::best_first::greedy_witness;
use super::*;

struct Operand {
    cost: BigUint,
    split: Mask,
    effect: Effect,
}

struct Run {
    effect: Effect,
    atoms: Vec<Mask>,
}

struct Axis {
    anchor: Mask,
    // Incoming atomic append choices by reached prefix. Empty prefix comes first.
    prefixes: Vec<(Mask, Vec<Mask>)>,
}

enum Split {
    Leaf(usize),
    Append(usize, Mask),
    Cut(usize, usize),
}

struct Cell {
    card: BigUint,
    cost: BigUint,
    split: Split,
}

fn descendants(f: &Forest, mut wave: Mask) -> Mask {
    let mut all = wave;
    while wave != 0 {
        wave = vertices(wave).fold(0, |acc, v| acc | f.children[v]);
        all |= wave;
    }
    all
}

fn normalize(
    f: &Forest,
    sides: &HashMap<Mask, Operand>,
    mut children: Mask,
    joined: Mask,
) -> Vec<Run> {
    let mut blocks = Vec::new();
    while children != 0 {
        let mut mask = children & children.wrapping_neg();
        children ^= mask;
        let pending = loop {
            let below = vertices(mask).fold(0, |acc, v| acc | f.children[v]) & !mask;
            if below & joined == 0 {
                break below;
            }
            mask |= below & joined;
        };
        let op = &sides[&mask];
        let mut block = Run {
            effect: op.effect.clone(),
            atoms: vec![mask],
        };
        let mut rest = normalize(f, sides, pending, joined).into_iter().peekable();
        while let Some(next) =
            rest.next_if(|next| next.effect.rank_cmp(&block.effect) != Ordering::Greater)
        {
            block.effect.append(&next.effect);
            block.atoms.extend(next.atoms);
        }
        blocks.push(block);
        blocks.extend(rest);
    }
    blocks.sort_by(|x, y| x.effect.rank_cmp(&y.effect));
    blocks
}

impl<O: CardinalityOracle> Attempt<'_, O> {
    // Tree-only operands have a unique upward neighbor. Any split cuts one tree edge.
    fn operand(
        &mut self,
        f: &Forest,
        s: Mask,
        sides: &mut HashMap<Mask, Operand>,
    ) -> Result<(), Stop> {
        if sides.contains_key(&s) {
            return Ok(());
        }
        self.poll()?;
        let mut top = s;
        let mut best = None;
        for v in vertices(s) {
            top &= !f.children[v];
            for child in vertices(f.children[v] & s) {
                let l = descendants(f, bit(child)) & s;
                let r = s ^ l;
                self.operand(f, l, sides)?;
                self.operand(f, r, sides)?;
                let cost = &sides[&l].cost + &sides[&r].cost;
                if best.as_ref().is_none_or(|(old, _)| cost < *old) {
                    best = Some((cost, l));
                }
            }
        }
        debug_assert!(top.is_power_of_two());
        let u = top.trailing_zeros() as usize;
        let parent = self.case.graph.adjacency[u] & !f.children[u];
        debug_assert!(parent.is_power_of_two());
        let effect = Effect::extension(
            self.setup_card(s | parent)?.borrow(),
            self.setup_card(parent)?.borrow(),
        );
        let (cost, split) = match best {
            Some((cost, l)) => (cost + self.setup_card(s)?.borrow(), l),
            None => (BigUint::ZERO, 0),
        };
        sides.insert(
            s,
            Operand {
                cost,
                split,
                effect,
            },
        );
        Ok(())
    }

    fn axis(
        &mut self,
        f: &Forest,
        a: usize,
        cap: &BigUint,
        sides: &mut HashMap<Mask, Operand>,
    ) -> Result<Axis, Stop> {
        let roots = f.children[a];
        let all = descendants(f, roots);
        let internal = all ^ roots;
        if internal.count_ones() > 10 {
            return Err(Stop::Skipped);
        }
        let mut prefixes = std::collections::BTreeMap::<Mask, Vec<Mask>>::new();
        prefixes.insert(0, Vec::new());
        // A selected bit contracts that vertex into the operand of its parent.
        let mut joined: Mask = 0;
        loop {
            self.poll()?;
            let mut bill = BigUint::ZERO;
            for root in vertices(all ^ joined) {
                let mut s = bit(root);
                loop {
                    let below = vertices(s).fold(0, |acc, v| acc | f.children[v]) & joined & !s;
                    if below == 0 {
                        break;
                    }
                    s |= below;
                }
                self.operand(f, s, sides)?;
                bill += &sides[&s].cost;
            }
            // Keep the all-singleton path even when the seed already meets the bound.
            if bill < *cap || joined == 0 {
                let mut prefix = 0;
                for block in normalize(f, sides, roots, joined) {
                    for atom in block.atoms {
                        prefix |= atom;
                        let arcs = prefixes.entry(prefix).or_default();
                        if !arcs.contains(&atom) {
                            arcs.push(atom);
                        }
                    }
                }
                debug_assert_eq!(prefix, all);
            }
            if joined == internal {
                break;
            }
            joined = joined.wrapping_sub(internal) & internal;
        }
        self.stats.blocks += prefixes.len() as u64 - 1;
        Ok(Axis {
            anchor: bit(a),
            prefixes: prefixes.into_iter().collect(),
        })
    }

    // Every proper charge at a child touching the core is disjoint from any wing bill.
    fn core_floor(&mut self, f: &Forest) -> Result<BigUint, Stop> {
        let g = &self.case.graph;
        let mut low = None;
        let mut score = |s: Mask| -> Result<BigUint, Stop> {
            if s & f.core == 0 || s.is_power_of_two() {
                Ok(BigUint::ZERO)
            } else {
                Ok(self.setup_card(s)?.borrow().clone())
            }
        };
        let mut offer = |left: Mask| -> Result<(), Stop> {
            let cost = score(left)? + score(g.full ^ left)?;
            if low.as_ref().is_none_or(|old| cost < *old) {
                low = Some(cost);
            }
            Ok(())
        };
        for v in vertices(g.full ^ f.core) {
            offer(descendants(f, bit(v)))?;
        }
        let available = f.core & (f.core - 1);
        let mut s = available;
        while s != 0 {
            if g.connected(s) && g.connected(f.core ^ s) {
                offer(descendants(f, s))?;
            }
            s = (s - 1) & available;
        }
        Ok(low.unwrap())
    }

    pub(super) fn partitioned(&mut self, f: &Forest) -> Result<Outcome, Stop> {
        let graph = &self.case.graph;
        let (cap, plan, reads) = greedy_witness(self.case)?;
        self.stats.setup_cardinality_reads += reads;
        let mandatory = self.core_floor(f)?;
        let available = if mandatory < cap {
            &cap - mandatory
        } else {
            BigUint::ZERO
        };
        let mut sides = HashMap::new();
        let mut axes = Vec::new();
        for v in vertices(f.core).filter(|&v| f.children[v] != 0) {
            axes.push(self.axis(f, v, &available, &mut sides)?);
        }
        // Store domains consecutively; project parent digits onto both halves of each cut.
        let mut ranges = HashMap::<Mask, usize>::new();
        let mut domains = Vec::new();
        let mut total = 0usize;
        let mut subset: Mask = 0;
        while subset != f.core {
            subset = subset.wrapping_sub(f.core) & f.core;
            if !graph.connected(subset) {
                continue;
            }
            let active: Vec<_> = axes.iter().filter(|x| subset & x.anchor != 0).collect();
            let mut size = 1usize;
            for x in &active {
                size = size.checked_mul(x.prefixes.len()).ok_or(Stop::Skipped)?;
            }
            let base = total;
            total = total
                .checked_add(size)
                .filter(|&t| t <= 900_000)
                .ok_or(Stop::Skipped)?;
            let mut cuts = Vec::new();
            let available = subset & (subset - 1);
            let mut l = available;
            while l != 0 {
                self.stats.core_cut_probes += 1;
                if let (Some(&il), Some(&ir)) = (ranges.get(&l), ranges.get(&(subset ^ l))) {
                    cuts.push((l, il, ir));
                }
                l = (l - 1) & available;
            }
            domains.push((subset, active, cuts));
            ranges.insert(subset, base);
        }
        let mut entries: Vec<Cell> = Vec::with_capacity(total);
        for (subset, active, mut cuts) in domains {
            let mut offsets = vec![0usize; active.len()];
            let mut strides = vec![(1usize, 1usize); cuts.len()];
            let mut stride = 1;
            let mut deltas = Vec::new();
            let mut arcs = Vec::new();
            for axis in &active {
                let mut step = Vec::new();
                for ((left, _, _), (l, r)) in cuts.iter().zip(&mut strides) {
                    let s = if left & axis.anchor != 0 { l } else { r };
                    step.push(*s);
                    *s *= axis.prefixes.len();
                }
                deltas.push(step);
                let mut axis_arcs = Vec::new();
                for (idx, (prefix, atoms)) in axis.prefixes.iter().enumerate() {
                    let mut row = Vec::new();
                    for &atom in atoms {
                        let prev = axis
                            .prefixes
                            .binary_search_by_key(&(prefix ^ atom), |p| p.0)
                            .unwrap();
                        row.push((stride * (idx - prev), atom, &sides[&atom]));
                    }
                    axis_arcs.push(row);
                }
                arcs.push(axis_arcs);
                stride *= axis.prefixes.len();
            }
            'cells: loop {
                self.poll()?;
                let mut best = None;
                let mut card = None;
                for (axis, &digit) in arcs.iter().zip(&offsets) {
                    for &(delta, atom, side) in &axis[digit] {
                        let i = entries.len() - delta;
                        let prev = &entries[i];
                        if card.is_none() {
                            card = Some(side.effect.charge(&prev.card)?);
                        }
                        offer(&mut best, &prev.cost, &side.cost, Split::Append(i, atom));
                        self.stats.transitions += 1;
                    }
                }
                for &(_, l, r) in &cuts {
                    offer(
                        &mut best,
                        &entries[l].cost,
                        &entries[r].cost,
                        Split::Cut(l, r),
                    );
                }
                self.stats.transitions += cuts.len() as u64;
                let card = match card {
                    Some(c) => c,
                    None => self.setup_card(subset)?.borrow().clone(),
                };
                let (cost, split) = match best {
                    Some((sum, l)) => (sum + &card, l),
                    None => {
                        debug_assert!(subset.is_power_of_two());
                        (BigUint::ZERO, Split::Leaf(subset.trailing_zeros() as usize))
                    }
                };
                entries.push(Cell { card, cost, split });
                self.stats.states += 1;
                for ((axis, digit), step) in active.iter().zip(&mut offsets).zip(&deltas) {
                    let advance = *digit + 1 < axis.prefixes.len();
                    for ((left, l, r), delta) in cuts.iter_mut().zip(step) {
                        let index = if *left & axis.anchor != 0 { l } else { r };
                        if advance {
                            *index += delta;
                        } else {
                            *index -= *digit * delta;
                        }
                    }
                    if advance {
                        *digit += 1;
                        continue 'cells;
                    }
                    *digit = 0;
                }
                break;
            }
        }
        let root = entries.last().unwrap();
        // The greedy budget excludes the root, while each cell includes its own join.
        let seed = cap + &root.card;
        let (cost, plan) = if root.cost < seed {
            (
                root.cost.clone(),
                recover(entries.len() - 1, &entries, &sides),
            )
        } else {
            (seed, plan)
        };
        self.check_time()?;
        Ok(Outcome::Certified { cost, plan })
    }
}

fn offer(best: &mut Option<(BigUint, Split)>, x: &BigUint, y: &BigUint, l: Split) {
    if best.as_ref().is_some_and(|(b, _)| x >= b || y >= b) {
        return;
    }
    let sum = x + y;
    if best.as_ref().is_none_or(|(b, _)| sum < *b) {
        *best = Some((sum, l));
    }
}

fn join(l: JoinTree, r: JoinTree) -> JoinTree {
    JoinTree::Join(Box::new(l), Box::new(r))
}

fn operand_plan(s: Mask, sides: &HashMap<Mask, Operand>) -> JoinTree {
    if s.is_power_of_two() {
        return JoinTree::Leaf(s.trailing_zeros() as usize);
    }
    let l = sides[&s].split;
    join(operand_plan(l, sides), operand_plan(s ^ l, sides))
}

fn recover(id: usize, entries: &[Cell], sides: &HashMap<Mask, Operand>) -> JoinTree {
    match entries[id].split {
        Split::Leaf(v) => JoinTree::Leaf(v),
        Split::Cut(l, r) => join(recover(l, entries, sides), recover(r, entries, sides)),
        Split::Append(i, s) => join(recover(i, entries, sides), operand_plan(s, sides)),
    }
}
