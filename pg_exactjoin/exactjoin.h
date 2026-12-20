#ifndef EXACTJOIN_H
#define EXACTJOIN_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Physical probe guard independent of the logical solver. Neutral factor 1
 * on invalid/no drift. Prefer hash (1) only on strictly lower three-scenario
 * relative regret and <=10% estimated nominal loss. Cost triples must be
 * finite, positive and nondecreasing; otherwise keep (0). */
double exactjoin_probe_factor(double rows, double tuples, int64_t changes, uint32_t cap);
int32_t exactjoin_prefer_hash(double loop_low, double loop_nominal, double loop_high,
                              double hash_low, double hash_nominal, double hash_high);

/*
 * Solve exact cross-product-free binary bushy join ordering under the
 * factorized model C(S) = max(card_floor, prod b_v * prod f_e) using
 * exactjoin's unified zero-flag `exact-auto` engine.
 *
 * Finite nonnegative doubles denote their exact binary values. Supply n bases,
 * m entries per edge array, and two disjoint n-1 element plan buffers. All
 * outputs must be disjoint from the inputs and one another. The solve time
 * and engine ID pointers may be NULL.
 *
 * Returns:
 *   0  - certified optimal plan written to out_left[0..n-2], out_right[0..n-2]
 *   1  - timeout / uncertified within timeout_ms
 *  -1  - invalid input or internal error
 */
int32_t exactjoin_solve_factorized(
    uint32_t n,
    uint32_t m,
    const uint32_t *edge_u,
    const uint32_t *edge_v,
    const double *base_cards,
    const double *edge_sels,
    double card_floor,
    uint64_t timeout_ms,
    int32_t *out_left,
    int32_t *out_right,
    double *out_solve_ms,
    int32_t *out_engine_id
);

/*
 * Exact tied equivalence classes, with the same buffer ownership, binary64
 * interpretation and status codes as above (1 also covers resource limits).
 * ec_offsets[m+1] starts at 0 and ends at nnz; ec_members[nnz] is the
 * concatenation of m rows of >= 2 distinct relation IDs in [0,n). Supply
 * n base_rows and m ec_factors. Each EC contributes one factor per crossing
 * cut. Floor the charge, NOT the propagated product, including at the root.
 * Legal pairs share an EC. The graph must be connected. Engine 10 uses port
 * cuts on incidence trees (2 <= n <= 128); 11 uses general cuts (n <= 20).
 * nnz - m <= 256; timeout_ms = 0 disables the deadline, not the state limit.
 * On success node n+i has children out_left[i], out_right[i] (i=0..n-2).
 */
int32_t exactjoin_solve_ec(
    uint32_t n, uint32_t m, uint32_t nnz,
    const uint32_t *ec_offsets, const uint32_t *ec_members,
    const double *base_rows, const double *ec_factors, double floor,
    uint64_t timeout_ms, int32_t *out_left, int32_t *out_right,
    double *out_solve_ms, int32_t *out_engine_id
);

/* Incidence-tree EC reductions, using the same input and status conventions.
 * No timeout or floor is needed: the certificates hold for any charge floor.
 * Each pinned[n] byte is 0 or 1. Pinned leaves remain singleton roots.
 * Supply left/right[n-1], roots[n], and a core count. On success, the first
 * n-core_size joins have IDs n+i in postorder. The core_size root IDs form
 * a disjoint cover, possibly larger than core_target if no certificate applies.
 * core_target must be positive. Non-trees return 1, outputs only on success. */
int32_t exactjoin_preprocess_ec(
    uint32_t n, uint32_t m, uint32_t nnz,
    const uint32_t *ec_offsets, const uint32_t *ec_members,
    const double *base_rows, const double *ec_factors,
    const uint8_t *pinned, uint32_t core_target,
    int32_t *out_left, int32_t *out_right,
    int32_t *out_roots, uint32_t *out_core_size
);

/* Optional explicit legality: a symmetric n*n row-major 0/1 matrix defining
 * a connected subgraph of the primal graph. NULL means full primal closure. */
int32_t exactjoin_solve_ec_with_adjacency(
    uint32_t n, uint32_t m, uint32_t nnz,
    const uint32_t *ec_offsets, const uint32_t *ec_members,
    const double *base_rows, const double *ec_factors, double floor,
    uint64_t timeout_ms, int32_t *out_left, int32_t *out_right,
    double *out_solve_ms, int32_t *out_engine_id, const uint8_t *adjacency
);

#define EXACTJOIN_MAX_TOPK 32

/* Rank up to k (1..32) unordered binary trees by exact tied-EC cost.
 * Quotient by swaps preserving base rows, the weighted EC multiset, legality
 * and optional colors[n]. NULL colors treats all aliases as one color; use
 * distinct colors to retain aliases with different physical properties.
 * Outputs: k*(n-1) slots each for left, right, parent (parent optional at
 * k=1), and one uint32_t each for out_plans and out_joins. On success the
 * first out_joins triples form the union of distinct splits. Leaf IDs are
 * 0..n-1. Consecutive groups with the same parent ID, starting at n, each
 * create one support from earlier supports. The last group is the root.
 * Pooled paths may recombine trees. K=1 preserves the original postorder.
 * Status codes, limits and ownership as above; counts and plan buffers are
 * written only on success. */
int32_t exactjoin_solve_ec_topk(
    uint32_t n, uint32_t m, uint32_t nnz,
    const uint32_t *ec_offsets, const uint32_t *ec_members,
    const double *base_rows, const double *ec_factors, double floor,
    uint64_t timeout_ms, int32_t *out_left, int32_t *out_right,
    double *out_solve_ms, int32_t *out_engine_id, const uint8_t *adjacency,
    uint32_t k, const uint32_t *colors, int32_t *out_parent,
    uint32_t *out_plans, uint32_t *out_joins
);

#ifdef __cplusplus
}
#endif

#endif /* EXACTJOIN_H */
