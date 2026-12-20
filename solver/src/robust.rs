//! Two-sided probe uncertainty and two-path, three-scenario regret. This is
//! a local physical policy, independent of the exact logical cost model.

/// Treat changed tuples as possible new filter matches, not as known matches.
/// This is a risk radius, not an upper bound on the actual cardinality.
pub(crate) fn probe_factor(rows: f64, tuples: f64, changes: i64, cap: u32) -> f64 {
    if !rows.is_finite()
        || !tuples.is_finite()
        || rows < 1.0
        || tuples <= rows
        || changes <= 0
        || cap <= 1
    {
        return 1.0;
    }
    (1.0 + changes as f64 / rows)
        .min(tuples / rows)
        .min(f64::from(cap))
}

/// Full path costs at low, nominal and high probe counts (planner units).
pub(crate) struct Costs {
    pub(crate) low: f64,
    pub(crate) nominal: f64,
    pub(crate) high: f64,
}

impl Costs {
    fn valid(&self) -> bool {
        self.low > 0.0
            && self.low <= self.nominal
            && self.nominal <= self.high
            && self.high.is_finite()
    }

    // Ratio to the cheaper of the two paths, worst over all three scenarios.
    fn regret_against(&self, rival: &Self) -> f64 {
        (self.low / rival.low)
            .max(self.nominal / rival.nominal)
            .max(self.high / rival.high)
            .max(1.0)
    }
}

/// Keep the incumbent on ties, malformed costs or too much nominal loss.
pub(crate) fn prefer_hash(index_loop: Costs, hash: Costs) -> bool {
    const NOMINAL_BUDGET: f64 = 1.10;
    index_loop.valid()
        && hash.valid()
        && hash.nominal / index_loop.nominal <= NOMINAL_BUDGET
        && hash.regret_against(&index_loop) < index_loop.regret_against(&hash)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn radius_respects_changes_population_and_operator_cap() {
        assert_eq!(probe_factor(20.0, 1000.0, 80, 10), 5.0);
        assert_eq!(probe_factor(20.0, 1000.0, 200, 10), 10.0);
        assert_eq!(probe_factor(20.0, 60.0, 200, 10), 3.0);
        assert_eq!(probe_factor(20.0, 1000.0, 200, 1), 1.0);
        assert_eq!(probe_factor(20.0, 1000.0, 0, 10), 1.0);
        assert_eq!(probe_factor(f64::NAN, 1000.0, 80, 10), 1.0);
    }

    fn costs(nominal: f64, high: f64) -> Costs {
        Costs {
            low: nominal,
            nominal,
            high,
        }
    }

    #[test]
    fn a_crossing_is_not_enough_to_switch() {
        assert!(prefer_hash(costs(100.0, 300.0), costs(110.0, 140.0)));
        assert!(!prefer_hash(costs(100.0, 300.0), costs(111.0, 140.0)));
        assert!(!prefer_hash(costs(100.0, 205.0), costs(108.0, 200.0)));
        assert!(!prefer_hash(costs(100.0, 210.0), costs(105.0, 200.0)));
    }

    #[test]
    fn downward_drift_can_outweigh_an_upside_crossing() {
        let index = Costs {
            low: 60.0,
            ..costs(100.0, 130.0)
        };
        let hash = Costs {
            low: 98.0,
            ..costs(104.0, 109.0)
        };
        assert!(!prefer_hash(index, hash));
    }

    #[test]
    fn reject_invalid_or_nonmonotone_scenarios() {
        for bad in [0.0, -1.0, f64::NAN, f64::INFINITY] {
            assert!(!prefer_hash(costs(100.0, bad), costs(105.0, 120.0)));
            assert!(!prefer_hash(costs(100.0, 300.0), costs(bad, 120.0)));
        }
        assert!(!prefer_hash(costs(100.0, 300.0), costs(105.0, 103.0)));
    }
}
