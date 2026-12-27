use super::*;
use std::str::FromStr;

fn rat(s: &str) -> BigRational {
    BigRational::from_str(s).unwrap()
}

fn query(bases: &[u32], attrs: &[(usize, &str)]) -> Query {
    Query::new(
        bases.iter().copied().map(BigInt::from).collect(),
        attrs.iter().map(|(e, f)| (*e, rat(f))).collect(),
        None,
    )
    .unwrap()
}

#[test]
fn invalid_data_and_witnesses_are_rejected() {
    let bases = vec![1.into(), 1.into()];
    for attrs in [
        vec![],
        vec![(0, rat("1"))],
        vec![(7, rat("1"))],
        vec![(3, rat("2"))],
        vec![(3, rat("0"))],
    ] {
        assert!(Query::new(bases.clone(), attrs, None).is_err());
    }
    for table in [
        HashMap::new(),
        HashMap::from([(1, rat("2")), (2, rat("1")), (3, rat("0"))]),
        HashMap::from([(1, rat("1")), (2, rat("1")), (3, rat("-1"))]),
    ] {
        assert!(Query::new(bases.clone(), vec![(3, rat("1"))], Some(table)).is_err());
    }
    let q = query(&[1, 1, 1], &[(3, "1"), (6, "1")]);
    for p in [
        Plan::Leaf(3),
        Plan::Join(vec![Plan::Leaf(0); 3]),
        Plan::Join((0..3).map(Plan::Leaf).collect()),
    ] {
        assert!(q.replay(&p, Policy::Keep, Mode::Nested).is_none());
    }
    assert!(tariff(&[rat("1")], &[2]).is_err());
}

#[test]
fn exact_caps_duplicate_rows_and_private_leaf_pins() {
    let q = query(&[4; 4], &[(3, "1/4"), (6, "1"), (12, "1"), (9, "1")]);
    for (p, n) in [(Policy::Keep, 80), (Policy::Project, 76)] {
        let exact = BigRational::from_integer(n.into());
        assert!(solve(&q, p, Mode::Nested, Some(&exact)).0.is_none());
        let cap = &exact + rat("1/99999999999999999999999999999999999999999999");
        assert_eq!(
            solve(&q, p, Mode::Nested, Some(&cap)).0.unwrap().cost,
            exact
        );
    }
    let q = query(&[4; 3], &[(7, "1"), (7, "1"), (1, "1"), (2, "1")]);
    assert_eq!(q.full_atom(), Some(rat("80")));
    assert_eq!(
        q.replay(
            &Plan::Join((0..3).map(Plan::Leaf).collect()),
            Policy::Project,
            Mode::Nested
        ),
        Some(rat("80"))
    );
}

#[test]
fn unequal_pendant_bases_and_z41() {
    let q = query(
        &[4, 4, 4, 1, 4],
        &[(3, "1"), (6, "1"), (5, "1"), (9, "1"), (17, "1/3")],
    );
    assert_eq!(
        solve(&q, Policy::Project, Mode::Nested, None)
            .0
            .unwrap()
            .cost,
        rat("302/3")
    );
    let q = query(
        &[6, 6, 17, 2],
        &[
            (7, "1/3"),
            (5, "1"),
            (9, "1"),
            (6, "1"),
            (10, "1"),
            (12, "1"),
        ],
    );
    for (mode, n) in [
        (Mode::Binary, "172"),
        (Mode::Flat, "170"),
        (Mode::Nested, "169"),
    ] {
        assert_eq!(solve(&q, Policy::Keep, mode, None).0.unwrap().cost, rat(n));
    }
}

// Independent partition recurrence: choose the block containing the least
// remaining bit. No seed, caps, rank conservation, ordering or dominance.
fn partitions(q: &Query, left: Mask, blocks: &mut Vec<Mask>, visit: &mut impl FnMut(&[Mask])) {
    if left == 0 {
        if blocks.len() >= 2 {
            visit(blocks);
        }
        return;
    }
    let mut b = left;
    while b != 0 {
        if b & left.wrapping_neg() & left != 0 && !q.price[b].is_zero() {
            blocks.push(b);
            partitions(q, left ^ b, blocks, visit);
            blocks.pop();
        }
        b = (b - 1) & left;
    }
}

fn exhaustive(q: &Query, policy: Policy) -> BigRational {
    let mut costs = vec![BigInt::zero(); q.full + 1];
    for &s in &q.supports {
        if s.is_power_of_two() {
            continue;
        }
        let mut best = None;
        partitions(q, s, &mut Vec::new(), &mut |blocks| {
            let mut cost: BigInt = blocks.iter().map(|&b| &costs[b]).sum();
            if blocks.len() >= 3 {
                let mut rows = Vec::new();
                for &e in &q.edges {
                    let mut row = 0usize;
                    for (i, &b) in blocks.iter().enumerate() {
                        if b & e != 0
                            && (policy == Policy::Keep || b.is_power_of_two() || e & !b != 0)
                        {
                            row |= 1 << i;
                        }
                    }
                    if row != 0 {
                        rows.push(row);
                    }
                }
                if rows
                    .iter()
                    .map(|r| r.count_ones() as usize - 1)
                    .sum::<usize>()
                    < blocks.len()
                {
                    return;
                }
                cost += q.work(blocks, &rows);
            }
            if best.as_ref().is_none_or(|v| &cost < v) {
                best = Some(cost);
            }
        });
        costs[s] = &q.pay[s] + best.unwrap();
    }
    q.units(costs.pop().unwrap())
}

#[test]
fn exhaustive_vs_pruned_350_cyclic_queries_both_policies() {
    // A random recursive tree with one non-tree pair, plus arbitrary ECs.
    let mut state = 606042u64;
    let mut draw = |n: usize| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        usize::try_from(state % u64::try_from(n).unwrap()).unwrap()
    };
    for case in 0..350 {
        let n = 4 + case % 4;
        let bases: Vec<BigInt> = (0..n).map(|_| BigInt::from(1 + draw(12))).collect();
        let mut scopes: Vec<usize> = (1..n).map(|i| (1 << i) | (1 << draw(i))).collect();
        let pairs: Vec<_> = (1usize..(1 << n))
            .filter(|s| s.count_ones() == 2 && !scopes.contains(s))
            .collect();
        scopes.push(pairs[draw(pairs.len())]);
        for _ in 0..case % 3 {
            scopes.push(1 + draw((1 << n) - 1));
        }
        let attrs: Vec<_> = scopes
            .into_iter()
            .map(|s| (s, rat(["1", "1/3", "2/7", "1/41"][draw(4)])))
            .collect();
        let mut q = Query::new(bases.clone(), attrs.clone(), None).unwrap();
        if case % 5 == 0 {
            let table = q
                .supports
                .iter()
                .map(|&s| {
                    let value = if s.is_power_of_two() {
                        q.price[s].clone()
                    } else {
                        BigRational::new(draw(40).into(), (draw(10) + 1).into())
                    };
                    (s, value)
                })
                .collect();
            q = Query::new(bases, attrs, Some(table)).unwrap();
        }
        assert!(q.rank[q.full] > 0);
        for p in [Policy::Keep, Policy::Project] {
            let expected = exhaustive(&q, p);
            assert_eq!(
                solve(&q, p, Mode::Nested, None).0.unwrap().cost,
                expected,
                "case {case}, {p:?}"
            );
        }
    }
}
