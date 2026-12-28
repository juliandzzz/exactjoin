//! Shared branch-and-bound options and algorithm presets.

#[derive(Clone, Copy)]
pub(crate) struct SupportBnbConfig {
    pub(crate) algorithm: &'static str,
    pub(crate) use_cherry: bool,
    pub(crate) use_star_certificate: bool,
    pub(crate) use_cyclic_bounds: bool,
    pub(crate) filter_budget_cuts: bool,
    pub(crate) edge_bijection_cherry_lb: bool,
    pub(crate) single_cherry_linearity: bool,
    pub(crate) expanding_kernel: bool,
    pub(crate) active_core_collapse: bool,
    pub(crate) canonical_spine: bool,
    pub(crate) lindp_seeding: bool,
    pub(crate) excess_prefix: bool,
    pub(crate) two_cherry_search: bool,
    pub(crate) shape_bound: bool,
    pub(crate) startup_dual: bool,
    pub(crate) cherry_quotient: bool,
    pub(crate) local_shape_bound: bool,
    pub(crate) shape_cherry_classes: bool,
    pub(crate) cyclic_wings: bool,
    pub(crate) mt_handoff: bool,
    // Optional warmup delay and percentage slice for staged cherry-quotient escalation.
    pub(crate) quotient_warmup_ms: Option<u64>,
    pub(crate) quotient_budget_pct: Option<u8>,
    // Counts probe entries, including memoized hits, but not incumbent setup.
    pub(crate) max_probes: Option<u64>,
}

pub(crate) const SUPPORT_BNB: SupportBnbConfig = SupportBnbConfig {
    use_cyclic_bounds: false,
    filter_budget_cuts: false,
    algorithm: "support-bnb",
    use_cherry: true,
    use_star_certificate: true,
    edge_bijection_cherry_lb: false,
    single_cherry_linearity: false,
    expanding_kernel: false,
    active_core_collapse: false,
    canonical_spine: false,
    lindp_seeding: false,
    excess_prefix: false,
    two_cherry_search: false,
    shape_bound: false,
    cherry_quotient: false,
    local_shape_bound: false,
    shape_cherry_classes: false,
    startup_dual: false,
    cyclic_wings: false,
    mt_handoff: false,
    quotient_warmup_ms: None,
    quotient_budget_pct: None,
    max_probes: None,
};

pub(crate) const SUPPORT_BNB_PLAIN: SupportBnbConfig = SupportBnbConfig {
    use_cyclic_bounds: false,
    filter_budget_cuts: false,
    algorithm: "support-bnb-plain",
    use_cherry: false,
    use_star_certificate: false,
    ..SUPPORT_BNB
};

pub(crate) const BUSHY_IKKBZ: SupportBnbConfig = SupportBnbConfig {
    use_cyclic_bounds: false,
    filter_budget_cuts: false,
    algorithm: "bushy-ikkbz",
    edge_bijection_cherry_lb: true,
    single_cherry_linearity: true,
    expanding_kernel: true,
    active_core_collapse: true,
    canonical_spine: false,
    lindp_seeding: true,
    // Bounded two-cherry enumeration is exact but slower on the 500 ms NR cohort.
    two_cherry_search: false,
    ..SUPPORT_BNB
};

pub(crate) const CYCLIC_BNB: SupportBnbConfig = SupportBnbConfig {
    algorithm: "cyclic-bnb",
    use_cyclic_bounds: true,
    filter_budget_cuts: true,
    ..SUPPORT_BNB
};

pub(crate) const CYCLIC_BNB_LOCAL: SupportBnbConfig = SupportBnbConfig {
    algorithm: "cyclic-bnb-local",
    filter_budget_cuts: true,
    ..SUPPORT_BNB
};

/// Unified zero-flag preset for exact factorized trees:
/// ABCDF + regional shapes (H), then MT on low-rank combs or the cherry quotient.
pub(crate) const EXACT_AUTO_TREE: SupportBnbConfig = SupportBnbConfig {
    algorithm: "exact-auto",
    excess_prefix: true,
    local_shape_bound: true,
    startup_dual: true,
    cherry_quotient: true,
    mt_handoff: true,
    quotient_warmup_ms: Some(52),
    quotient_budget_pct: Some(30),
    ..BUSHY_IKKBZ
};

// Wide trees frequently close in the startup proof. Leave more of the
// deadline for unrestricted search if the subsequent quotient also fails.
pub(crate) const EXACT_AUTO_WIDE_TREE: SupportBnbConfig = SupportBnbConfig {
    quotient_warmup_ms: Some(16),
    quotient_budget_pct: Some(10),
    ..EXACT_AUTO_TREE
};

/// Unified zero-flag preset for large factorized cyclic graphs (n > 20)
/// after cyclic-wing certification does not close the instance.
pub(crate) const EXACT_AUTO_CYCLIC_BNB: SupportBnbConfig = SupportBnbConfig {
    algorithm: "exact-auto",
    cyclic_wings: false,
    use_cyclic_bounds: true,
    ..SUPPORT_BNB
};
