import JoinOrderNext.H3Budget
import JoinOrderNext.H3Encoding
import JoinOrderNext.H3Factors
import JoinOrderNext.H3Witness

/-! # Three affordable cherries encode PARTITION

`Input.partition_reduction` is the binary-precision threshold reduction for
`9n + 7` vertices. `Input.attained_reduction` supplies a strict-improvement
incumbent for the lifted list of `n + 2` items. In both, `Reduction.decision`
permits arbitrary join trees and `Reduction.restricted` permits any further
restriction retaining the prescribed-order, three-cherry solutions.
`Input.optimal_iff` additionally characterizes the attained unrestricted optimum.

The cardinality in `Input.problem` is the product of the selected bases and
the factors of the internal edges, without a floor. Proofs use the native
`JoinTree`, `COut`, `IsValidPlan`, `QueryGraph.cherries` and `XPComplete.hD`.
Polynomial bit counts are for reduced binary rationals, not unary magnitudes.
The complexity of PARTITION and the machine model for polynomial time are
external. No claim of strong hardness or a pseudopolynomial algorithm is made.

`Witness.Z35_h3_fixed_order_frustration` is a separate ten-vertex certificate,
not a premise of the reduction. -/

namespace JoinOrder.H3.Input
open QueryGraph
open scoped Classical
noncomputable section

variable {n : ℕ} [NeZero n] (p : Input n)

omit [NeZero n] in
/-- The signed formulation is standard equal-subset-sum PARTITION on item
indices (equal-valued items need not be distinct). -/
theorem yes_iff_partition :
    p.Yes ↔ ∃ A : Finset (Fin n), ∑ i ∈ A, p.w i = ∑ i ∈ Aᶜ, p.w i := by
  have test (s : Signs n) (A : Finset (Fin n)) (ha : ∀ i, i ∈ A ↔ s i = true) :
      p.imbalance s = 0 ↔ ∑ i ∈ A, p.w i = ∑ i ∈ Aᶜ, p.w i := by
    have e : p.imbalance s = ((∑ i ∈ A, p.w i : ℕ) : ℚ) - ((∑ i ∈ Aᶜ, p.w i : ℕ) : ℚ) := by
      rw [imbalance, ← Finset.sum_add_sum_compl A, Nat.cast_sum, Nat.cast_sum, sub_eq_add_neg,
        ← Finset.sum_neg_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun i hi => by simp [spin, (ha i).mp hi]
      · apply Finset.sum_congr rfl
        intro i hi
        have h : s i ≠ true := mt (ha i).mpr (Finset.mem_compl.mp hi)
        simp [spin, h]
    rw [e, sub_eq_zero, Nat.cast_inj]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨Finset.univ.filter fun i => s i, (test s _ (by simp)).mp hs⟩
  · rintro ⟨A, hA⟩
    exact ⟨fun i => decide (i ∈ A), (test _ A (by simp)).mpr hA⟩

/-- A reduction certificate, including the geometry and the actual affordable
matching budget at the tested threshold. -/
structure Reduction (source : Prop) (u : ℚ) : Prop where
  tree : (queryGraph p.problem).IsTree
  subcubic : ∀ v, ((queryGraph p.problem).neighborSet v).ncard ≤ 3
  size : Fintype.card (V n) = 9 * n + 7
  positive : ∀ v, ∃ k : ℕ, 0 < k ∧ p.vertexBase v = k
  subunit : ∀ e, 0 < p.factor e ∧ p.factor e < 1
  raw : ∃ d : XPBounds.Factors p.problem, d.floor = 0 ∧ d.base = p.vertexBase ∧
    (∀ e, d.sel (endsOf e) = p.factor e) ∧ (∀ S ∈ queryEdges p.problem, 0 < d.sel S ∧ d.sel S < 1)
  budget : XPComplete.hD p.problem u = 3
  cherries : ∀ T, IsValidPlan p.problem T → COut p.problem T < u →
    (QueryGraph.cherries T).length = 3
  yes : source → ∃ T, IsValidPlan p.problem T ∧ FixedOrder T ∧
    (QueryGraph.cherries T).length = 3 ∧ COut p.problem T < u
  no : ¬source → ∀ T, IsValidPlan p.problem T → u ≤ COut p.problem T

namespace Reduction
variable {p} {source : Prop} {u : ℚ} (r : p.Reduction source u)
include r

theorem restricted (ok : JoinTree (V n) → Prop)
    (keep : ∀ T, FixedOrder T → (QueryGraph.cherries T).length = 3 → ok T) :
    source ↔ ∃ T, IsValidPlan p.problem T ∧ ok T ∧ COut p.problem T < u := by
  constructor
  · intro h
    obtain ⟨T, ht, ho, hc, hlt⟩ := r.yes h
    exact ⟨T, ht, keep T ho hc, hlt⟩
  · rintro ⟨T, ht, _, hlt⟩
    by_contra hn
    exact hlt.not_ge (r.no hn T ht)

theorem decision : source ↔ ∃ T, IsValidPlan p.problem T ∧ COut p.problem T < u := by
  simpa using r.restricted (fun _ => True) (by simp)

theorem fixed : source ↔ ∃ T, IsValidPlan p.problem T ∧ FixedOrder T ∧
    (QueryGraph.cherries T).length = 3 ∧ COut p.problem T < u := by
  simpa only [and_assoc] using r.restricted
    (fun T => FixedOrder T ∧ (QueryGraph.cherries T).length = 3) (fun _ ho hc => ⟨ho, hc⟩)

end Reduction

private theorem reduce {source : Prop} {u : ℚ} (hu : 2 * p.M < u ∧ u < 4 * p.M)
    (hy : source → ∃ z, p.direct z < u) (hn : ¬source → ∀ z, u ≤ p.direct z) :
    p.Reduction source u := by
  have h := p.bounds
  have hp := p.products h
  refine ⟨p.tree, p.degree, vertices n, p.integer_base h, p.strict_factor h,
    p.floor_free, p.budget h hp (p.prices h hp) u hu, ?_, ?_, ?_⟩
  · exact fun T ht hlt => (p.decode T ht (hlt.trans hu.2)).1
  · intro hyes
    obtain ⟨z, hz⟩ := hy hyes
    obtain ⟨T, ht, ho, hc, hpz⟩ := p.encode z
    exact ⟨T, ht, ho, hc, hpz.trans_lt hz⟩
  · intro hno T ht
    obtain ⟨z, hz⟩ := p.dominates T ht
    exact (hn hno z).trans hz

/-- Free threshold. All primitives and the threshold satisfy `encoding_bits`. -/
theorem partition_reduction : p.Reduction p.Yes p.cap :=
  p.reduce p.cap_range p.binary_yes (fun hn z => (p.binary_no hn z).le)

theorem partition_iff : p.Yes ↔ ∃ T, IsValidPlan p.problem T ∧ COut p.problem T < p.cap :=
  p.partition_reduction.decision

/-- NO instances of the free-threshold version have no ties at the cap. -/
theorem strict_no (hn : ¬p.Yes) (T : JoinTree (V n)) (ht : IsValidPlan p.problem T) :
    p.cap < COut p.problem T := by
  obtain ⟨z, hz⟩ := p.dominates T ht
  exact (p.binary_no hn z).trans_le hz

omit [NeZero n] in
/-- The known candidate is a genuine fixed-order three-cherry plan. The exact
cap is computed from two masks, without querying the source decision. -/
theorem attained_reduction :
    p.lift.Reduction p.Yes p.incumbent ∧
    ∃ T, IsValidPlan p.lift.problem T ∧ FixedOrder T ∧ (QueryGraph.cherries T).length = 3 ∧
      COut p.lift.problem T = p.incumbent := by
  refine ⟨p.lift.reduce p.incumbent_range p.incumbent_yes p.incumbent_no, ?_⟩
  obtain ⟨z, hz⟩ := p.incumbent_mask
  rw [← hz]
  exact p.lift.encode z

omit [NeZero n] in
/-- The attained price itself has polynomial length in the original input. -/
theorem incumbent_bits :
    encodingBits p.incumbent ≤ planBudget (n + 2) (n + p.maxItemBits + 10) := by
  obtain ⟨_, t, ht, _, _, he⟩ := p.attained_reduction
  rw [← he]
  exact (p.lift.plan_bits t ht).trans (planBudget_mono p.lift_bits)

omit [NeZero n] in
theorem strict_improvement :
    ∃ t, IsValidPlan p.lift.problem t ∧ FixedOrder t ∧ (QueryGraph.cherries t).length = 3 ∧
      XPComplete.hD p.lift.problem (COut p.lift.problem t) = 3 ∧
      (p.Yes ↔ ∃ T, IsValidPlan p.lift.problem T ∧ COut p.lift.problem T < COut p.lift.problem t) := by
  obtain ⟨r, t, ht, ho, hc, he⟩ := p.attained_reduction
  exact ⟨t, ht, ho, hc, he.symm ▸ r.budget, he.symm ▸ r.decision⟩

end
end JoinOrder.H3.Input
