//! C-ABI FFI entrypoint for embedding `exactjoin` inside external database
//! optimizers (such as PostgreSQL's `join_search_hook`).

#[cfg(test)]
use crate::{bnb_config, run_request, search_modes, Options};
#[cfg(test)]
use num_bigint::BigUint;
#[cfg(test)]
use serde_json::json;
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

/// Encode the supplied binary64 value itself, not a decimal that rounds back to it.
#[cfg(test)]
fn dyadic_text(val: f64) -> Option<String> {
    if !val.is_finite() || val < 0.0 {
        return None;
    }
    if val == 0.0 {
        return Some("0".into());
    }

    // Subnormals have no hidden bit and share the smallest normal exponent.
    let bits = val.to_bits();
    let exponent = (bits >> 52) as i32;
    let fraction = bits & ((1u64 << 52) - 1);
    let significand = if exponent == 0 {
        fraction
    } else {
        fraction | (1 << 52)
    };
    let twos = significand.trailing_zeros();
    let odd = significand >> twos;
    let power = exponent.max(1) - 1023 - 52 + twos as i32;
    // The numerator needs at most 1024 bits and the denominator at most 1075.
    Some(if power >= 0 {
        (BigUint::from(odd) << power.unsigned_abs()).to_string()
    } else {
        let denominator = BigUint::from(1u8) << power.unsigned_abs();
        format!("{odd}/{denominator}")
    })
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dyadic_text_covers_binary64_extremes_and_rejects_invalid_factors() {
        assert_eq!(dyadic_text(-0.0).as_deref(), Some("0"));
        assert_eq!(dyadic_text(0.125).as_deref(), Some("1/8"));
        assert_eq!(dyadic_text(12.0).as_deref(), Some("12"));
        let one = BigUint::from(1u8);
        for (value, numerator, shift) in [
            (f64::from_bits(1), 1_u64, 1074_u32),
            (f64::from_bits(6), 3, 1073),
            (f64::MIN_POSITIVE, 1, 1022),
            (1e-300, 6_032_057_205_060_441, 1049),
        ] {
            assert_eq!(
                dyadic_text(value).unwrap(),
                format!("{numerator}/{}", &one << shift)
            );
        }
        let max = BigUint::from((1u64 << 53) - 1) << 971u32;
        assert_eq!(dyadic_text(f64::MAX).unwrap(), max.to_string());
        for val in [
            -1.0,
            -f64::from_bits(1),
            f64::NAN,
            f64::INFINITY,
            f64::NEG_INFINITY,
        ] {
            assert!(dyadic_text(val).is_none());
        }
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
