#ifndef EXACTJOIN_H
#define EXACTJOIN_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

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

#ifdef __cplusplus
}
#endif

#endif /* EXACTJOIN_H */
