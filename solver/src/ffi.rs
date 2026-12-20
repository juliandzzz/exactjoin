//! C-ABI FFI entrypoint for embedding `exactjoin` inside external database
//! optimizers (such as PostgreSQL's `join_search_hook`).

#[cfg(test)]
use crate::{bnb_config, run_request, search_modes, Options};
use serde_json::Value;
use std::slice;
use std::time::Duration;

fn flatten_plan(
    node: &Value,
    n: usize,
    out_left: &mut Vec<i32>,
    out_right: &mut Vec<i32>,
) -> Result<i32, String> {
    if let Some(leaf) = node.as_u64() {
        let idx = usize::try_from(leaf).map_err(|_| "leaf index overflow".to_string())?;
        if idx >= n {
            return Err(format!("leaf index {idx} out of range 0..{n}"));
        }
        return Ok(idx as i32);
    }
    let pair = node
        .as_array()
        .filter(|arr| arr.len() == 2)
        .ok_or_else(|| "invalid join plan node".to_string())?;
    let l = flatten_plan(&pair[0], n, out_left, out_right)?;
    let r = flatten_plan(&pair[1], n, out_left, out_right)?;
    let id = (n + out_left.len()) as i32;
    out_left.push(l);
    out_right.push(r);
    Ok(id)
}

fn engine_code(name: Option<&str>) -> i32 {
    match name {
        Some("tree-bnb-quotient") => 1,
        Some("cyclic-wings") => 2,
        Some("bf-dense-cyclic") => 3,
        Some("cyclic-wings-bnb") => 4,
        Some("support-bnb-cyclic") => 5,
        Some("bf-dense-table") => 6,
        Some("uniform-clique") => 7,
        Some("weighted-twin") => 8,
        Some("mt-exact") => 9,
        _ => 0,
    }
}

/// Solve an exact cross-product-free binary bushy join ordering instance under
/// the factorized cardinality model `C(S) = max(card_floor, prod b_v * prod f_e)`
/// using the unified zero-flag `exact-auto` engine.
/// Finite nonnegative doubles are interpreted as their exact binary values.
///
/// Writes the optimal binary join tree in postorder into `out_left[0..n-1]` and
/// `out_right[0..n-1]`, where IDs `0..n-1` are base relations and ID `n + i` is
/// the result of merge `i`.
///
/// Returns:
/// - `0`: certified optimal plan written
/// - `1`: timed out or could not certify within `timeout_ms`
/// - `-1`: invalid input or internal error
///
/// # Safety
/// For the duration of the call, non-null buffers must be aligned and valid
/// for their element type. `edge_u`, `edge_v` and `edge_sels` each supply
/// `m` initialized elements; `base_cards` supplies `n`. `out_left` and
/// `out_right` each receive `n - 1` elements. The optional `out_solve_ms`
/// and `out_engine_id` each receive one element if non-null. All outputs
/// must be writable and disjoint from one another and the inputs.
#[no_mangle]
pub unsafe extern "C" fn exactjoin_solve_factorized(
    n: u32,
    m: u32,
    edge_u: *const u32,
    edge_v: *const u32,
    base_cards: *const f64,
    edge_sels: *const f64,
    card_floor: f64,
    timeout_ms: u64,
    out_left: *mut i32,
    out_right: *mut i32,
    out_solve_ms: *mut f64,
    out_engine_id: *mut i32,
) -> i32 {
    let result = std::panic::catch_unwind(|| -> i32 {
        let n_usize = n as usize;
        let m_usize = m as usize;
        if !(2..=128).contains(&n_usize)
            || !(n_usize - 1..=n_usize * (n_usize - 1) / 2).contains(&m_usize)
        {
            return -1;
        }
        if edge_u.is_null()
            || edge_v.is_null()
            || base_cards.is_null()
            || edge_sels.is_null()
            || out_left.is_null()
            || out_right.is_null()
        {
            return -1;
        }
        let eu = slice::from_raw_parts(edge_u, m_usize);
        let ev = slice::from_raw_parts(edge_v, m_usize);
        let bc = slice::from_raw_parts(base_cards, n_usize);
        let es = slice::from_raw_parts(edge_sels, m_usize);

        let mut edges = Vec::with_capacity(m_usize);
        for i in 0..m_usize {
            let u = eu[i] as usize;
            let v = ev[i] as usize;
            if u >= n_usize || v >= n_usize || u == v {
                return -1;
            }
            edges.push([u, v]);
        }
        let timeout = (timeout_ms > 0).then(|| Duration::from_millis(timeout_ms));
        let Ok(row) = (if n_usize <= u64::BITS as usize {
            crate::native64::execute::run_factorized_exact_auto(
                n_usize, &edges, bc, es, card_floor, timeout,
            )
        } else {
            crate::native128::execute::run_factorized_exact_auto(
                n_usize, &edges, bc, es, card_floor, timeout,
            )
        }) else {
            return -1;
        };
        if !out_engine_id.is_null() {
            *out_engine_id = engine_code(row["dispatch_engine"].as_str());
        }
        if row["optimal"].as_bool() != Some(true) || row["plan_valid"].as_bool() != Some(true) {
            if !out_solve_ms.is_null() {
                let ns = row["optimizer_wall_ns"].as_u64().unwrap_or(0) as f64;
                *out_solve_ms = ns / 1e6;
            }
            return 1;
        }
        if !out_solve_ms.is_null() {
            let ns = row["complete_algorithm_ns"].as_u64().unwrap_or(0) as f64;
            *out_solve_ms = ns / 1e6;
        }
        let mut lefts = Vec::with_capacity(n_usize - 1);
        let mut rights = Vec::with_capacity(n_usize - 1);
        if flatten_plan(&row["plan"], n_usize, &mut lefts, &mut rights).is_err() {
            return -1;
        }
        if lefts.len() != n_usize - 1 || rights.len() != n_usize - 1 {
            return -1;
        }
        let out_l = slice::from_raw_parts_mut(out_left, n_usize - 1);
        let out_r = slice::from_raw_parts_mut(out_right, n_usize - 1);
        out_l.copy_from_slice(&lefts);
        out_r.copy_from_slice(&rights);
        0
    });
    result.unwrap_or(-1)
}

/// Solve tied equivalence classes on their primal graph. The exact product
/// contains `f_e ^ max(0, |e ∩ S| - 1)` for each EC; only internal outputs
/// (including the root) are charged and floored. Values are exact binary64.
/// Returns 0 on success, 1 for timeout/resource or size limits, -1 for
/// malformed inputs or an internal error. Zero timeout disables the deadline.
///
/// # Safety
/// `ec_offsets`, `ec_members`, `base_rows` and `ec_factors` must supply
/// `m+1`, `nnz`, `n` and `m` initialized elements, respectively. All buffers
/// must be valid and aligned for the call. Outputs must be writable and
/// disjoint from each other and inputs: `n-1` postorder children per side,
/// one element for each non-null optional time/engine pointer.
#[no_mangle]
pub unsafe extern "C" fn exactjoin_solve_ec(
    n: u32,
    m: u32,
    nnz: u32,
    ec_offsets: *const u32,
    ec_members: *const u32,
    base_rows: *const f64,
    ec_factors: *const f64,
    floor: f64,
    timeout_ms: u64,
    out_left: *mut i32,
    out_right: *mut i32,
    out_solve_ms: *mut f64,
    out_engine_id: *mut i32,
) -> i32 {
    // SAFETY: identical buffers and lengths; NULL selects primal legality.
    unsafe {
        exactjoin_solve_ec_with_adjacency(
            n,
            m,
            nnz,
            ec_offsets,
            ec_members,
            base_rows,
            ec_factors,
            floor,
            timeout_ms,
            out_left,
            out_right,
            out_solve_ms,
            out_engine_id,
            std::ptr::null(),
        )
    }
}

/// Restrict legal joins to an explicit connected subgraph of the primal graph.
///
/// # Safety
/// As for [`exactjoin_solve_ec`]. If non-null, `adjacency` supplies `n*n`
/// initialized row-major bytes and must not overlap any output buffer.
#[no_mangle]
pub unsafe extern "C" fn exactjoin_solve_ec_with_adjacency(
    n: u32,
    m: u32,
    nnz: u32,
    ec_offsets: *const u32,
    ec_members: *const u32,
    base_rows: *const f64,
    ec_factors: *const f64,
    floor: f64,
    timeout_ms: u64,
    out_left: *mut i32,
    out_right: *mut i32,
    out_solve_ms: *mut f64,
    out_engine_id: *mut i32,
    adjacency: *const u8,
) -> i32 {
    let mut plans = 0;
    let mut joins = 0;
    // SAFETY: K=1 has the original postorder layout and needs no parent array.
    unsafe {
        exactjoin_solve_ec_topk(
            n,
            m,
            nnz,
            ec_offsets,
            ec_members,
            base_rows,
            ec_factors,
            floor,
            timeout_ms,
            out_left,
            out_right,
            out_solve_ms,
            out_engine_id,
            adjacency,
            1,
            std::ptr::null(),
            std::ptr::null_mut(),
            &mut plans,
            &mut joins,
        )
    }
}

/// Rank distinct unordered EC trees, then publish their pooled split DAG.
/// Equal colors permit (but do not force) interchangeable weighted aliases.
/// NULL colors permit all such swaps. See `exactjoin.h` for node numbering.
///
/// # Safety
/// Same input requirements as [`exactjoin_solve_ec_with_adjacency`]. Non-null
/// `colors` supplies n initialized u32s. Disjoint writable output arrays have
/// k*(n-1) elements each (`out_parent` may be null for k=1). Both counts
/// require one writable u32; no outputs may overlap inputs or each other.
#[no_mangle]
pub unsafe extern "C" fn exactjoin_solve_ec_topk(
    n: u32,
    m: u32,
    nnz: u32,
    ec_offsets: *const u32,
    ec_members: *const u32,
    base_rows: *const f64,
    ec_factors: *const f64,
    floor: f64,
    timeout_ms: u64,
    out_left: *mut i32,
    out_right: *mut i32,
    out_solve_ms: *mut f64,
    out_engine_id: *mut i32,
    adjacency: *const u8,
    k: u32,
    colors: *const u32,
    out_parent: *mut i32,
    out_plans: *mut u32,
    out_joins: *mut u32,
) -> i32 {
    use crate::ec_solver::{EcSolver, Error, MAX_RANK_SUM, MAX_RELS, MAX_TOPK};
    use std::time::Instant;

    let start = Instant::now();
    let result = std::panic::catch_unwind(|| {
        let (n, m, nnz) = (n as usize, m as usize, nnz as usize);
        if !(2..=MAX_RELS).contains(&n)
            || m == 0
            || nnz / 2 < m
            || nnz > n.saturating_mul(m)
            || ec_offsets.is_null()
            || ec_members.is_null()
            || base_rows.is_null()
            || ec_factors.is_null()
            || out_left.is_null()
            || out_right.is_null()
            || !(1..=MAX_TOPK).contains(&(k as usize))
            || (k > 1 && out_parent.is_null())
            || out_plans.is_null()
            || out_joins.is_null()
        {
            return Err(Error::Invalid);
        }
        if nnz - m > MAX_RANK_SUM {
            return Err(Error::Uncertified);
        }
        // SAFETY: lengths are bounded above; the caller guarantees readable,
        // aligned input arrays, including any optional adjacency matrix.
        let (offsets, members, bases, factors, adj, colors) = unsafe {
            (
                slice::from_raw_parts(ec_offsets, m + 1),
                slice::from_raw_parts(ec_members, nnz),
                slice::from_raw_parts(base_rows, n),
                slice::from_raw_parts(ec_factors, m),
                (!adjacency.is_null()).then(|| slice::from_raw_parts(adjacency, n * n)),
                (!colors.is_null()).then(|| slice::from_raw_parts(colors, n)),
            )
        };
        let mut solver = EcSolver::new(offsets, members, bases, factors, floor, adj)?;
        let timeout = (timeout_ms != 0).then(|| Duration::from_millis(timeout_ms));
        let dag = solver.solve_topk(k as usize, colors, start, timeout)?;
        let joins = dag.joins.len();
        if !(n - 1..=k as usize * (n - 1)).contains(&joins) {
            return Err(Error::Invalid);
        }
        // SAFETY: checked sizes and required pointers; caller supplies
        // separate writable arrays, counts and optional engine ID.
        unsafe {
            for (i, (l, r, parent)) in dag.joins.into_iter().enumerate() {
                out_left.add(i).write(l);
                out_right.add(i).write(r);
                if !out_parent.is_null() {
                    out_parent.add(i).write(parent);
                }
            }
            out_plans.write(dag.plans as u32);
            out_joins.write(joins as u32);
            if !out_engine_id.is_null() {
                out_engine_id.write(solver.engine_id());
            }
        }
        Ok(())
    });
    if !out_solve_ms.is_null() {
        // SAFETY: the optional pointer names one writable double.
        unsafe { out_solve_ms.write(start.elapsed().as_secs_f64() * 1000.0) };
    }
    match result {
        Ok(Ok(())) => 0,
        Ok(Err(Error::Uncertified)) => 1,
        Ok(Err(Error::Invalid)) | Err(_) => -1,
    }
}

/// Certify a postorder merge forest for an incidence tree. Outputs are
/// published only on success. A core larger than `core_target` is valid.
///
/// # Safety
/// EC arrays as for [`exactjoin_solve_ec`]. `pinned` supplies n bytes (0/1).
/// Supply disjoint writable buffers for n-1 left/right IDs, n root IDs and
/// one root count. No output may alias any input.
#[no_mangle]
pub unsafe extern "C" fn exactjoin_preprocess_ec(
    n: u32,
    m: u32,
    nnz: u32,
    ec_offsets: *const u32,
    ec_members: *const u32,
    base_rows: *const f64,
    ec_factors: *const f64,
    pinned: *const u8,
    core_target: u32,
    out_left: *mut i32,
    out_right: *mut i32,
    out_roots: *mut i32,
    out_core_size: *mut u32,
) -> i32 {
    use crate::ec_solver::{preprocess::preprocess, Error, MAX_RANK_SUM, MAX_RELS};

    let result = std::panic::catch_unwind(|| {
        let (n, m, nnz) = (n as usize, m as usize, nnz as usize);
        if !(2..=MAX_RELS).contains(&n)
            || m == 0
            || nnz / 2 < m
            || nnz > n.saturating_mul(m)
            || core_target == 0
            || ec_offsets.is_null()
            || ec_members.is_null()
            || base_rows.is_null()
            || ec_factors.is_null()
            || pinned.is_null()
            || out_left.is_null()
            || out_right.is_null()
            || out_roots.is_null()
            || out_core_size.is_null()
        {
            return Err(Error::Invalid);
        }
        if nnz - m > MAX_RANK_SUM {
            return Err(Error::Uncertified);
        }
        // SAFETY: bounded lengths above; caller guarantees initialized inputs.
        let (offsets, members, bases, factors, pins) = unsafe {
            (
                slice::from_raw_parts(ec_offsets, m + 1),
                slice::from_raw_parts(ec_members, nnz),
                slice::from_raw_parts(base_rows, n),
                slice::from_raw_parts(ec_factors, m),
                slice::from_raw_parts(pinned, n),
            )
        };
        let mut mask = 0u128;
        for (i, &pin) in pins.iter().enumerate() {
            if pin > 1 {
                return Err(Error::Invalid);
            }
            mask |= u128::from(pin) << i;
        }
        let forest = preprocess(offsets, members, bases, factors, mask, core_target as usize)?;
        // SAFETY: each merge reduces the live count by one, so there are at
        // most n-1 merges and n roots. Caller supplies separate outputs.
        unsafe {
            for (i, (a, b)) in forest.joins.into_iter().enumerate() {
                out_left.add(i).write(a);
                out_right.add(i).write(b);
            }
            std::ptr::copy_nonoverlapping(forest.roots.as_ptr(), out_roots, forest.roots.len());
            out_core_size.write(forest.roots.len() as u32);
        }
        Ok(())
    });
    match result {
        Ok(Ok(())) => 0,
        Ok(Err(Error::Uncertified)) => 1,
        Ok(Err(Error::Invalid)) | Err(_) => -1,
    }
}

/// Upper probe multiplier from a filtered relation and its change count.
/// Returns the neutral multiplier 1 for invalid or uninformative inputs.
#[no_mangle]
pub extern "C" fn exactjoin_probe_factor(rows: f64, tuples: f64, changes: i64, cap: u32) -> f64 {
    crate::robust::probe_factor(rows, tuples, changes, cap)
}

/// Return 1 iff the hash path strictly reduces worst relative regret within
/// a 10% nominal budget; invalid or nonmonotone cost triples return 0.
#[no_mangle]
pub extern "C" fn exactjoin_prefer_hash(
    loop_low: f64,
    loop_nominal: f64,
    loop_high: f64,
    hash_low: f64,
    hash_nominal: f64,
    hash_high: f64,
) -> i32 {
    use crate::robust::{prefer_hash, Costs};

    i32::from(prefer_hash(
        Costs {
            low: loop_low,
            nominal: loop_nominal,
            high: loop_high,
        },
        Costs {
            low: hash_low,
            nominal: hash_nominal,
            high: hash_high,
        },
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn probe_policy_ffi_keeps_cost_pairs_in_planner_order() {
        assert_eq!(exactjoin_probe_factor(28.0, 1024.0, 252, 5), 5.0);
        assert_eq!(exactjoin_probe_factor(28.0, 1024.0, -1, 5), 1.0);
        assert_eq!(
            exactjoin_prefer_hash(90.0, 100.0, 250.0, 99.0, 104.0, 120.0),
            1
        );
        assert_eq!(
            exactjoin_prefer_hash(90.0, 100.0, 250.0, 99.0, 125.0, 130.0),
            0
        );
        assert_eq!(
            exactjoin_prefer_hash(90.0, 100.0, 250.0, 99.0, 110.0, f64::NAN),
            0
        );
    }

    #[test]
    fn preprocess_validates_before_publishing_a_forest() {
        let call = |pins: [u8; 3], members: [u32; 4], target| {
            let mut left = [-1; 2];
            let mut right = [-1; 2];
            let mut roots = [-1; 3];
            let mut count = 0;
            // SAFETY: all input and output buffers have the documented sizes.
            let status = unsafe {
                exactjoin_preprocess_ec(
                    3,
                    2,
                    4,
                    [0, 2, 4].as_ptr(),
                    members.as_ptr(),
                    [1.; 3].as_ptr(),
                    [1.; 2].as_ptr(),
                    pins.as_ptr(),
                    target,
                    left.as_mut_ptr(),
                    right.as_mut_ptr(),
                    roots.as_mut_ptr(),
                    &mut count,
                )
            };
            (status, count, roots, left, right)
        };
        let bad = (-1, 0, [-1; 3], [-1; 2], [-1; 2]);
        assert_eq!(call([0, 2, 0], [0, 1, 1, 2], 1), bad);
        assert_eq!(call([0; 3], [0, 1, 1, 1], 1), bad);
        assert_eq!(call([0; 3], [0, 1, 1, 0], 1), bad);
        assert_eq!(call([0; 3], [0, 1, 1, 2], 0), bad);
        assert_eq!(
            call([1, 0, 0], [0, 1, 1, 2], 1),
            (0, 2, [0, 3, -1], [1, -1], [2, -1])
        );
    }

    #[test]
    fn ec_topk_publishes_only_complete_dags_and_respects_physical_colors() {
        let call = |k, colors: *const u32, parent: bool| {
            let mut left = [-1; 6];
            let mut right = [-1; 6];
            let mut parents = [-1; 6];
            let mut plans = 0;
            let mut joins = 0;
            // SAFETY: for valid K the three disjoint arrays fit all splits.
            // Null required pointers and out-of-range K must fail before use.
            let rc = unsafe {
                exactjoin_solve_ec_topk(
                    3,
                    1,
                    3,
                    [0, 3].as_ptr(),
                    [0, 1, 2].as_ptr(),
                    [1.; 3].as_ptr(),
                    [1.].as_ptr(),
                    1.,
                    0,
                    left.as_mut_ptr(),
                    right.as_mut_ptr(),
                    std::ptr::null_mut(),
                    std::ptr::null_mut(),
                    std::ptr::null(),
                    k,
                    colors,
                    if parent {
                        parents.as_mut_ptr()
                    } else {
                        std::ptr::null_mut()
                    },
                    &mut plans,
                    &mut joins,
                )
            };
            if rc != 0 {
                assert_eq!([left, right, parents], [[-1; 6]; 3]);
            } else {
                assert_eq!(parents[joins as usize - 1], if plans == 1 { 4 } else { 6 });
            }
            (rc, plans, joins)
        };
        let none = std::ptr::null();
        assert_eq!(call(3, none, true), (0, 1, 2));
        assert_eq!(call(3, [0, 1, 2].as_ptr(), true), (0, 3, 6));
        for (k, parent) in [(0, true), (33, true), (2, false)] {
            assert_eq!(call(k, none, parent), (-1, 0, 0));
        }
    }

    #[test]
    fn ec_publishes_a_complete_postorder_and_engine_id() {
        let mut left = [-1; 3];
        let mut right = [-1; 3];
        let mut engine = -1;
        let mut ms = -1.;
        // SAFETY: two CSR rows and four inputs; all output buffers are disjoint.
        let rc = unsafe {
            exactjoin_solve_ec(
                4,
                2,
                5,
                [0, 3, 5].as_ptr(),
                [2, 0, 1, 3, 1].as_ptr(),
                [1., 8., 1., 1.].as_ptr(),
                [1., 0.].as_ptr(),
                0.,
                0,
                left.as_mut_ptr(),
                right.as_mut_ptr(),
                &mut ms,
                &mut engine,
            )
        };
        assert_eq!((rc, engine), (0, 10));
        assert!(ms >= 0.);
        let mut sets = vec![1u8, 2, 4, 8];
        for (l, r) in left.into_iter().zip(right) {
            let (a, b) = (sets[l as usize], sets[r as usize]);
            assert_eq!(a & b, 0);
            assert!([0b0111, 0b1010].iter().any(|e| e & a != 0 && e & b != 0));
            sets.push(a | b);
        }
        assert_eq!(sets[4], 0b1010);
        assert_eq!(sets[6], 0b1111);
    }

    #[test]
    fn ec_rejects_malformed_csr_or_disconnected_inputs_without_publishing() {
        let mut left = [-1; 2];
        let mut right = [-1; 2];
        for (offsets, members) in [
            ([0, 3, 4], [0, 1, 2, 0]),
            ([0, 5, 4], [0, 1, 2, 0]),
            ([0, 2, 4], [0, 0, 1, 2]),
            ([0, 2, 4], [0, 1, 1, 3]),
            ([0, 2, 4], [0, 1, 1, 0]),
        ] {
            // SAFETY: all arrays have the declared sizes; only values are invalid.
            let rc = unsafe {
                exactjoin_solve_ec(
                    3,
                    2,
                    4,
                    offsets.as_ptr(),
                    members.as_ptr(),
                    [1.; 3].as_ptr(),
                    [1.; 2].as_ptr(),
                    1.,
                    0,
                    left.as_mut_ptr(),
                    right.as_mut_ptr(),
                    std::ptr::null_mut(),
                    std::ptr::null_mut(),
                )
            };
            assert_eq!(rc, -1);
            assert_eq!((left, right), ([-1; 2], [-1; 2]));
        }
    }

    #[test]
    fn ec_timeout_does_not_publish_a_partial_plan() {
        let mut left = [-1; 23];
        let mut right = [-1; 23];
        let members: Vec<_> = (0..24).collect();
        // SAFETY: one 24-member class, disjoint plan buffers of length 23.
        let rc = unsafe {
            exactjoin_solve_ec(
                24,
                1,
                24,
                [0, 24].as_ptr(),
                members.as_ptr(),
                [1.; 24].as_ptr(),
                [1.].as_ptr(),
                1.,
                1,
                left.as_mut_ptr(),
                right.as_mut_ptr(),
                std::ptr::null_mut(),
                std::ptr::null_mut(),
            )
        };
        assert_eq!(rc, 1);
        assert_eq!((left, right), ([-1; 23], [-1; 23]));
    }

    #[test]
    fn ffi_solves_bushy_path_and_returns_valid_postorder() {
        // 4-vertex path where bushy (0,1)+(2,3) beats every left-deep tree.
        let edge_u = [0u32, 1, 2];
        let edge_v = [1u32, 2, 3];
        let base_cards = [100.0, 100.0, 100.0, 100.0];
        let edge_sels = [1e-4, 1.0, 1e-4];
        let mut out_l = [-1i32; 3];
        let mut out_r = [-1i32; 3];
        let mut solve_ms = -1.0f64;
        let mut engine_id = -1i32;
        let rc = unsafe {
            exactjoin_solve_factorized(
                4,
                3,
                edge_u.as_ptr(),
                edge_v.as_ptr(),
                base_cards.as_ptr(),
                edge_sels.as_ptr(),
                1.0,
                500,
                out_l.as_mut_ptr(),
                out_r.as_mut_ptr(),
                &mut solve_ms,
                &mut engine_id,
            )
        };
        assert_eq!(rc, 0);
        assert_eq!(engine_id, 1); // tree-bnb-quotient
        assert!(solve_ms >= 0.0);
        // Root merge (index 2) must combine intermediate nodes 4 and 5 (bushy!).
        let mut root_children = [out_l[2], out_r[2]];
        root_children.sort();
        assert_eq!(root_children, [4, 5]);
    }

    #[test]
    fn ffi_preserves_binary_factors_when_decimal_rounding_reverses_the_optimum() {
        // K₅: the first three multipliers at 0 equal one. The fourth is
        // (1+d)(1-d) = 1-d², strictly smaller even though f64 rounds it to one.
        let d = 3.0 / 2.0_f64.powi(52);
        let u = [0u32, 0, 0, 0, 1, 1, 1, 2, 2, 3];
        let v = [1u32, 2, 3, 4, 2, 3, 4, 3, 4, 4];
        let bases = [2.0, 8.0, 8.0, 8.0, 8.0 * (1.0 + d)];
        let mut factors = [1.0; 10];
        factors[..3].fill(0.125);
        factors[3] = (1.0 - d) / 8.0;
        let mut left = [-1; 4];
        let mut right = [-1; 4];
        let mut engine_id = -1;
        // SAFETY: the four inputs and two disjoint outputs have the required lengths.
        let rc = unsafe {
            exactjoin_solve_factorized(
                5,
                10,
                u.as_ptr(),
                v.as_ptr(),
                bases.as_ptr(),
                factors.as_ptr(),
                1.0,
                500,
                left.as_mut_ptr(),
                right.as_mut_ptr(),
                std::ptr::null_mut(),
                &mut engine_id,
            )
        };
        assert_eq!(rc, 0);
        assert_eq!(engine_id, 8);
        let mut first = [left[0], right[0]];
        first.sort_unstable();
        assert_eq!(first, [0, 4]);
    }

    #[test]
    fn ffi_returns_a_labeled_weighted_twin_plan() {
        // K₂,₃: both parts are independent, so each join needs a crossing edge.
        let u = [0u32, 0, 0, 1, 1, 1];
        let v = [2u32, 3, 4, 2, 3, 4];
        let mut left = [-1; 4];
        let mut right = [-1; 4];
        let mut engine_id = -1;
        // SAFETY: all input and output buffers have the specified lengths.
        let rc = unsafe {
            exactjoin_solve_factorized(
                5,
                6,
                u.as_ptr(),
                v.as_ptr(),
                [2.0; 5].as_ptr(),
                [0.5; 6].as_ptr(),
                1.0,
                500,
                left.as_mut_ptr(),
                right.as_mut_ptr(),
                std::ptr::null_mut(),
                &mut engine_id,
            )
        };
        assert_eq!(rc, 0);
        assert_eq!(engine_id, 8);
        let mut supports = vec![1u8, 2, 4, 8, 16];
        for (l, r) in left.into_iter().zip(right) {
            let a = supports[l as usize];
            let b = supports[r as usize];
            assert_eq!(a & b, 0);
            assert!((a & 3 != 0 && b & 28 != 0) || (a & 28 != 0 && b & 3 != 0));
            supports.push(a | b);
        }
        assert_eq!(supports.last(), Some(&31));
    }

    #[test]
    fn ffi_short_budgets_never_panic_on_large_trees() {
        // Regression test for short-budget clamp panic (rem < 60ms) on large floored/unfloored trees.
        let n = 64usize;
        let mut edge_u = Vec::with_capacity(n - 1);
        let mut edge_v = Vec::with_capacity(n - 1);
        for v in 1..n {
            edge_u.push((v / 2) as u32);
            edge_v.push(v as u32);
        }
        let base_cards: Vec<f64> = (0..n).map(|i| 100.0 + ((i * 73) % 500) as f64).collect();
        let edge_sels: Vec<f64> = (0..n - 1)
            .map(|i| if i % 3 == 0 { 0.002 } else { 0.08 })
            .collect();
        for &floor in &[0.0f64, 1.0f64] {
            for &timeout_ms in &[1u64, 10, 40, 50] {
                let mut out_l = vec![-1i32; n - 1];
                let mut out_r = vec![-1i32; n - 1];
                let mut solve_ms = -1.0f64;
                let mut engine_id = -1i32;
                let rc = unsafe {
                    exactjoin_solve_factorized(
                        n as u32,
                        (n - 1) as u32,
                        edge_u.as_ptr(),
                        edge_v.as_ptr(),
                        base_cards.as_ptr(),
                        edge_sels.as_ptr(),
                        floor,
                        timeout_ms,
                        out_l.as_mut_ptr(),
                        out_r.as_mut_ptr(),
                        &mut solve_ms,
                        &mut engine_id,
                    )
                };
                assert!(
                    rc == 0 || rc == 1,
                    "unexpected error rc={rc} at floor={floor}, timeout_ms={timeout_ms}"
                );
            }
        }
    }

    #[test]
    fn native64_exact_auto_and_tdsum_match_dpccp_across_random_graphs() {
        // Exercises the production u64 exact-auto dispatch and tree-split TDsum against DPccp.
        let mut state: u64 = 0x5EED_64B1_CAFE_1234;
        let mut next_u64 = || {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            state
        };
        for trial in 0..30usize {
            let n = 5 + (trial % 6);
            let mut edges = Vec::new();
            for v in 1..n {
                let p = (next_u64() as usize) % v;
                edges.push([p, v]);
            }
            // Add 0, 1, or 2 extra cycle edges on half the trials.
            if trial % 2 == 1 {
                for _ in 0..((trial % 3) + 1) {
                    let u = (next_u64() as usize) % n;
                    let v = (next_u64() as usize) % n;
                    if u != v {
                        let e = if u < v { [u, v] } else { [v, u] };
                        if !edges.contains(&e) {
                            edges.push(e);
                        }
                    }
                }
            }
            let base_cards: Vec<String> = (0..n)
                .map(|_| format!("{}", 10 + (next_u64() % 400)))
                .collect();
            let edge_sels: Vec<String> = (0..edges.len())
                .map(|_| format!("1/{}", 2 + (next_u64() % 120)))
                .collect();
            let floor = if trial % 3 == 0 {
                Some("1".to_string())
            } else {
                None
            };
            let payload = serde_json::json!({
                "cases": [{
                    "name": format!("u64-oracle-{trial}"),
                    "n": n,
                    "m": edges.len(),
                    "edges": edges,
                    "base_cards": base_cards,
                    "edge_selectivities": edge_sels,
                    "card_floor": floor,
                }]
            })
            .to_string();
            let mk_opts = |alg: &str| Options {
                input: "-".to_string(),
                case_name: None,
                algorithm: alg.to_string(),
                mt_eps: None,
                early_stop: true,
                timeout: Some(Duration::from_secs(5)),
                bushy_config: bnb_config::BUSHY_IKKBZ,
                trace: false,
                trace_limit: 0,
                tie_order: search_modes::TieOrder::Fifo,
                instrument: false,
                phase_counters: false,
                capture_pairs: false,
                capture_supports: false,
                support_state_mode: search_modes::SupportStateMode::Dense,
            };
            let r_auto =
                &run_request(payload.as_bytes(), &mk_opts("exact-auto"), 0).unwrap()["results"][0];
            let r_dp =
                &run_request(payload.as_bytes(), &mk_opts("dpccp"), 0).unwrap()["results"][0];
            let r_td = &run_request(payload.as_bytes(), &mk_opts("partition-tdsum"), 0).unwrap()
                ["results"][0];
            assert_eq!(r_auto["status"], "optimal", "trial {trial}");
            assert_eq!(r_dp["status"], "optimal", "trial {trial}");
            assert_eq!(r_td["status"], "optimal", "trial {trial}");
            assert_eq!(
                r_auto["value"], r_dp["value"],
                "exact-auto vs dpccp trial {trial}"
            );
            assert_eq!(r_td["value"], r_dp["value"], "tdsum vs dpccp trial {trial}");
        }
    }
}
