import JoinOrderNext.TreeApprox.Contract
import JoinOrderNext.TreeApprox.Gauge
import JoinOrderNext.TreeApprox.Sharp
import JoinOrderNext.TreeApprox.Amplify

/-! # Approximation regimes for product trees

* `linearize`, `contracting_optimal_leftDeep`: exact left-deep dominance.
* `uniformly_expanding`: recursive minimax by product, then support size.
  `projection_loss` is locally sharp (`Sharp.z07`). `PendantExample.z22`
  demonstrates why singleton keys must first be normalized if expansion
  holds only between nonsingleton supports.
* `amplify_gap`, `x3c_power_gap`, `x3c_unary_gap`: strict numerical gaps
  for valid plans. These are not assertions about complexity classes. -/

namespace JoinOrder.TreeApprox

open QueryGraph AlgebraComplete Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {p : Problem V}

/-- Normalize pendant factors, choose a recursive minimax split in the new
representation, and measure its approximation in the original problem. -/
theorem nonsingleton_expanding (d : Factors p) (hg : (queryGraph p).IsTree)
    (hz : d.floor = 0) (hb : ∀ i, 0 < d.base i) (he : ∀ e ∈ queryEdges p, 0 < d.edge e)
    (hm : NonsingletonMonotone p) :
    ∃ (q : Problem V) (f : Factors q) (t : JoinTree V),
      q.Adj = p.Adj ∧ Expanding f ∧ (∀ s, IsValidPlan p s → COut q s = COut p s) ∧
      Greedy q univ t ∧ IsValidPlan p t ∧ ∀ s, IsValidPlan p s → COut p t ≤ 4 / 3 * COut p s := by
  obtain ⟨q, f, ha, hf, hc⟩ := exists_expanding_gauge d hb he hz hg.isAcyclic hm
  have graph : queryGraph q = queryGraph p := by
    ext x y
    simp only [queryGraph, CrossAdj, ha]
  obtain ⟨t, ht, hv, bound⟩ := uniformly_expanding f (graph.symm ▸ hg) hf.zero hf.base hf.edge hf.expand
  have valid := (TreeCuts.valid_iff ha t).mp hv
  refine ⟨q, f, t, ha, hf, hc, ht, valid, fun s hs => ?_⟩
  rw [← hc t valid, ← hc s hs]
  exact bound s ((TreeCuts.valid_iff ha s).mpr hs)

end JoinOrder.TreeApprox
