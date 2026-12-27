import JoinOrderNext.CostBasic

/-!
# Detecting edge charges on a single cycle

The two plans share a path and attach the last two vertices in opposite orders.
A bound on every full tree, not just on the two rotations, certifies the tie.
-/

namespace JoinOrder.CostEquivalence

open JoinTree QueryGraph
noncomputable section

/-- `C_(k+3)`: consecutive edges in the natural order and the closing edge. -/
def cycleEdges (k : ℕ) : Finset (Finset (Fin (k+3))) :=
  insert {Fin.last (k+2), 0}
    (Finset.univ.image fun i : Fin (k+2) => ({i.castSucc, i.succ} : Finset (Fin (k+3))))

def edgeCharge (Ψ : ℚ → ℝ) : LocalCost := fun x y z => z + Ψ (z / (x*y))

/-- Preservation of optimal ties only, without any requirement on nontied plans. -/
def CycleTies (k : ℕ) (Ψ : ℚ → ℝ) : Prop :=
  ∀ q : FactorizedProblem true (Fin (k+3)), q.E = cycleEdges k →
    ∀ s u, IsOptimalPlan q.problem s → IsOptimalPlan q.problem u →
      planCost (edgeCharge Ψ) q.problem s = planCost (edgeCharge Ψ) q.problem u

section LowerBound

variable {R : Type*} [Fintype R] [DecidableEq R] {p : Problem R}
  (floor : ∀ S, 1 ≤ p.card S)

include floor

private theorem unit_lower (u : JoinTree R) : (u.leaves.length : ℚ) - 1 ≤ COut p u := by
  induction u with
  | leaf i => simp
  | join l r il ir =>
    rw [leaves_join, List.length_append, Nat.cast_add, COut_join]
    linarith [floor (l.leafSet ∪ r.leafSet)]

private theorem join_lower (l r : JoinTree R) :
    ((join l r).leaves.length : ℚ) - 2 + p.card (join l r).leafSet ≤ COut p (join l r) := by
  rw [leaves_join, List.length_append, Nat.cast_add, COut]
  linarith [unit_lower floor l, unit_lower floor r]

variable {a b : R} {w : ℚ} (heavy : ∀ S, a ∈ S ∨ b ∈ S → w ≤ p.card S)

include heavy

private theorem below_heavy {u : JoinTree R} (h : COut p u < (u.leaves.length : ℚ) - 2 + w)
    {i : R} (hi : i = a ∨ i = b) (hiu : i ∈ u.leafSet) : u = leaf i := by
  cases u with
  | leaf j => simp at hiu; rw [hiu]
  | join l r =>
    have hw := heavy (join l r).leafSet (by rcases hi with rfl | rfl <;> simp only [hiu, true_or, or_true])
    linarith [join_lower floor l r]

/-- On at least three leaves, the root and a proper join must incur the heavy charge. -/
private theorem two_heavy_lower (hab : a ≠ b) (u : JoinTree R)
    (hsize : 3 ≤ u.leaves.length) (ha : a ∈ u.leafSet) (hb : b ∈ u.leafSet) :
    (u.leaves.length : ℚ) - 3 + 2*w ≤ COut p u := by
  cases u with
  | leaf i => simp at hsize
  | join l r =>
    have hw := heavy (join l r).leafSet (Or.inl ha)
    rw [leaves_join, List.length_append, Nat.cast_add, COut]
    by_contra! h
    have hl : COut p l < (l.leaves.length : ℚ) - 2 + w := by linarith [unit_lower floor r]
    have hr : COut p r < (r.leaves.length : ℚ) - 2 + w := by linarith [unit_lower floor l]
    have hleaf (i : R) (hi : i = a ∨ i = b) (hmem : i ∈ (join l r).leafSet) :
        l = leaf i ∨ r = leaf i := by
      rw [leafSet_join] at hmem
      exact (Finset.mem_union.mp hmem).imp (below_heavy floor heavy hl hi)
        (below_heavy floor heavy hr hi)
    rcases hleaf a (.inl rfl) ha with rfl | rfl <;>
      rcases hleaf b (.inr rfl) hb with h | h <;> simp_all

end LowerBound

section Witness

variable (k : ℕ)

private def A : Fin (k+3) := Fin.last (k+2)
private def B : Fin (k+3) := (Fin.last (k+1)).castSucc

private theorem ne_AB : A k ≠ B k := by simp [A, B, Fin.ext_iff]

private theorem ne_A0 : A k ≠ 0 := by simp [A, Fin.ext_iff]

private theorem consecutive (i : Fin (k+2)) :
    ({i.castSucc, i.succ} : Finset (Fin (k+3))) ∈ cycleEdges k :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))

private theorem closing : ({A k, 0} : Finset (Fin (k+3))) ∈ cycleEdges k :=
  Finset.mem_insert_self _ _

private theorem lastEdge : ({B k, A k} : Finset (Fin (k+3))) ∈ cycleEdges k :=
  consecutive k (Fin.last (k+1))

variable {a t : ℚ} (ha : Factor true a) (ht : Factor true t)

private def witness : FactorizedProblem true (Fin (k+3)) where
  E := cycleEdges k
  b x := (if x = A k then (a*t)⁻¹ else 1) * (if x = B k then t⁻¹ else 1)
  f e := (if e = {A k, 0} then a else 1) * (if e = {B k, A k} then t else 1)
  size := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact Finset.card_pair (ne_A0 k)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      apply Finset.card_pair
      simp [Fin.ext_iff]
  base := by
    intro x
    have := ha.1
    have := ht.1
    split_ifs <;> positivity
  factor := by
    intro e _
    apply Factor.mul
    · split; exact ha; simp [Factor]
    · split; exact ht; simp [Factor]

/-- When both heavy vertices occur, the `{B,A}` edge cancels the base of `B`. -/
private theorem witness_card (S : Finset (Fin (k+3))) :
    (witness k ha ht).problem.card S =
      if A k ∈ S then (if 0 ∈ S then t⁻¹ else (a*t)⁻¹) else if B k ∈ S then t⁻¹ else 1 := by
  simp only [FactorizedProblem.problem, witness, Finset.prod_mul_distrib, Finset.prod_ite_eq',
    edgesIn, Finset.mem_filter, closing, lastEdge, true_and, Finset.insert_subset_iff,
    Finset.singleton_subset_iff]
  have ha0 := ha.1.ne'
  have ht0 := ht.1.ne'
  by_cases hA : A k ∈ S <;> by_cases hB : B k ∈ S <;> by_cases h0 : 0 ∈ S <;>
    simp [hA, hB, h0] <;> field_simp

private theorem witness_heavy (S : Finset (Fin (k+3))) (h : A k ∈ S ∨ B k ∈ S) :
    t⁻¹ ≤ (witness k ha ht).problem.card S := by
  rw [witness_card]
  split
  · split
    · exact le_rfl
    · exact inv_anti₀ (mul_pos ha.1 ht.1) (mul_le_of_le_one_left ht.1.le (ha.2 rfl))
  · rename_i hA
    rw [ite_eq_left (h.resolve_left hA)]

private theorem witness_floor (S : Finset (Fin (k+3))) : 1 ≤ (witness k ha ht).problem.card S := by
  by_cases h : A k ∈ S ∨ B k ∈ S
  · exact ((one_le_inv₀ ht.1).mpr (ht.2 rfl)).trans (witness_heavy k ha ht S h)
  · rw [witness_card, ite_eq_right (not_or.mp h).1, ite_eq_right (not_or.mp h).2]

private theorem witness_lower : Lower (witness k ha ht).problem Finset.univ (k + 2*t⁻¹) := by
  intro u hu
  have hlen : u.leaves.length = k + 3 := by
    rw [← List.toFinset_card_of_nodup hu.2.1]
    change u.leafSet.card = _
    rw [hu.1, Finset.card_univ, Fintype.card_fin]
  have h := two_heavy_lower (witness_floor k ha ht) (witness_heavy k ha ht) (ne_AB k) u
    (by omega) (by simp [hu.1]) (by simp [hu.1])
  rw [hlen, Nat.cast_add] at h
  linarith

private theorem extend_on {R : Type*} [Fintype R] [DecidableEq R] {p : Problem R}
    {S : Finset R} {u : JoinTree R} (hu : On p S u) {i : R} (hi : i ∉ S)
    (hc : ∃ j ∈ S, CrossAdj p i j) : On p (insert i S) (join (leaf i) u) := by
  obtain ⟨j, hj, hij⟩ := hc
  have hnot : i ∉ u.leaves := by simpa [← hu.1, leafSet] using hi
  refine ⟨by simp [hu.1], by simp [hnot, hu.2.1], ?_⟩
  exact ⟨⟨i, by simp, j, hu.1.symm ▸ hj, hij⟩, trivial, hu.2.2⟩

private def segment (m : ℕ) : Finset (Fin (k+3)) := Finset.univ.filter fun i => i.val ≤ m

private theorem segment_card {m : ℕ} (hm : m ≤ k) :
    (witness k ha ht).problem.card (segment k m) = 1 := by
  rw [witness_card]
  simp [segment, A, B, show ¬k+2 ≤ m by omega, show ¬k+1 ≤ m by omega]

private theorem path_plan (m : ℕ) (hm : m ≤ k) :
    ∃ u, On (witness k ha ht).problem (segment k m) u ∧ COut (witness k ha ht).problem u = m := by
  induction m with
  | zero =>
    have h : segment k 0 = {0} := by ext; simp [segment]
    rw [h]
    exact ⟨leaf 0, ⟨by simp, by simp, trivial⟩, by simp⟩
  | succ m ih =>
    obtain ⟨u, hu, hcost⟩ := ih (by omega)
    let i : Fin (k+2) := ⟨m, by omega⟩
    have hstep : insert i.succ (segment k m) = segment k (m+1) := by
      ext x
      simp [segment, Fin.ext_iff, i]
      omega
    have hnext : On (witness k ha ht).problem (insert i.succ (segment k m))
        (join (leaf i.succ) u) := by
      apply extend_on hu (by simp [i, segment])
      exact ⟨i.castSucc, by simp [i, segment], .inr ⟨by simp [Fin.ext_iff], consecutive k i⟩⟩
    rw [hstep] at hnext
    refine ⟨_, hnext, ?_⟩
    rw [COut, hnext.1, COut_leaf, hcost, segment_card k ha ht hm, Nat.cast_succ]
    ring

private def attach (x y : Fin (k+3)) (u : JoinTree (Fin (k+3))) :=
  join (leaf y) (join (leaf x) u)

private theorem attach_optimal {u : JoinTree (Fin (k+3))}
    (hu : On (witness k ha ht).problem (segment k k) u)
    (hcost : COut (witness k ha ht).problem u = k) {x y : Fin (k+3)}
    (hx : x ∉ segment k k) (hy : y ∉ segment k k) (hne : y ≠ x)
    (hfull : insert y (insert x (segment k k)) = Finset.univ)
    (cx : ∃ j ∈ segment k k, CrossAdj (witness k ha ht).problem x j)
    (cy : ∃ j ∈ segment k k, CrossAdj (witness k ha ht).problem y j)
    (hfirst : (witness k ha ht).problem.card (insert x (segment k k)) = t⁻¹)
    (hroot : (witness k ha ht).problem.card Finset.univ = t⁻¹) :
    IsOptimalPlan (witness k ha ht).problem (attach k x y u) := by
  have h₁ := extend_on hu hx cx
  have h₂ : On (witness k ha ht).problem Finset.univ (attach k x y u) := by
    unfold attach
    rw [← hfull]
    obtain ⟨j, hj, hyj⟩ := cy
    exact extend_on h₁ (by simp [hne, hy]) ⟨j, Finset.mem_insert_of_mem hj, hyj⟩
  refine ⟨on_univ_iff_valid.mp h₂, fun s hs => ?_⟩
  have hl := witness_lower k ha ht s (on_univ_iff_valid.mpr hs)
  unfold attach at h₂ ⊢
  rw [COut, h₂.1, hroot, COut_leaf, COut, h₁.1, hfirst, COut_leaf, hcost]
  linarith

/-- The two last joins group the same three path-boundary factors as `(a,t)` and `(1,a*t)`. -/
theorem cycle_equation {k : ℕ} {Ψ : ℚ → ℝ} (h : CycleTies k Ψ)
    (ha : Factor true a) (ht : Factor true t) :
    Ψ a + Ψ t = Ψ 1 + Ψ (a*t) := by
  obtain ⟨u, hu, hcost⟩ := path_plan k ha ht k le_rfl
  have hA : A k ∉ segment k k := by simp [segment, A]
  have hB : B k ∉ segment k k := by simp [segment, B]
  have h0 : (0 : Fin (k+3)) ∈ segment k k := by simp [segment]
  have hAB := ne_AB k
  have hfull : insert (B k) (insert (A k) (segment k k)) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    simp [A, B, segment, Fin.ext_iff]
    omega
  have hfull' : insert (A k) (insert (B k) (segment k k)) = Finset.univ :=
    (Finset.insert_comm _ _ _).trans hfull
  have cA : ∃ j ∈ segment k k, CrossAdj (witness k ha ht).problem (A k) j :=
    ⟨0, h0, .inl ⟨ne_A0 k, closing k⟩⟩
  have cB : ∃ j ∈ segment k k, CrossAdj (witness k ha ht).problem (B k) j := by
    let i : Fin (k+2) := ⟨k, by omega⟩
    exact ⟨i.castSucc, by simp [i, segment], .inr ⟨by simp [i, B, Fin.ext_iff], consecutive k i⟩⟩
  have firstA : (witness k ha ht).problem.card (insert (A k) (segment k k)) = t⁻¹ := by
    simp [witness_card, h0]
  have firstB : (witness k ha ht).problem.card (insert (B k) (segment k k)) = t⁻¹ := by
    simp [witness_card, hAB, hA]
  have root : (witness k ha ht).problem.card Finset.univ = t⁻¹ := by simp [witness_card]
  have heq := h (witness k ha ht) rfl _ _
    (attach_optimal k ha ht hu hcost hA hB hAB.symm hfull cA cB firstA root)
    (attach_optimal k ha ht hu hcost hB hA hAB hfull' cB cA firstB root)
  have baseA : (witness k ha ht).problem.card {A k} = (a*t)⁻¹ := by
    simp [witness_card, (ne_A0 k).symm]
  have baseB : (witness k ha ht).problem.card {B k} = t⁻¹ := by
    simp [witness_card, hAB]
  simp only [attach, planCost, leafSet_leaf, leafSet_join, hu.1, Finset.singleton_union,
    hfull, hfull', firstA, firstB, root, baseA, baseB, segment_card k ha ht le_rfl, add_zero,
    edgeCharge, mul_one] at heq
  have ha0 := ha.1.ne'
  have ht0 := ht.1.ne'
  rw [show t⁻¹ / (t⁻¹ * t⁻¹) = t by field_simp,
    show t⁻¹ / (a*t)⁻¹ = a by field_simp,
    show t⁻¹ / ((a*t)⁻¹ * t⁻¹) = a*t by field_simp,
    div_self (inv_ne_zero ht0)] at heq
  linarith

end Witness

section Extension

variable {k : ℕ} {Ψ : ℚ → ℝ}

theorem cycleTies_of_tests (h : Tests true (edgeCharge Ψ) (cycleEdges k)) : CycleTies k Ψ := by
  intro q hq s u hs hu
  exact le_antisymm (((h q hq s).mpr hs).2 u hu.1) (((h q hq u).mpr hu).2 s hs.1)

/-- Cauchy equation on the capped factors of this one fixed cycle. -/
theorem cycle_capped (h : CycleTies k Ψ) {a t : ℚ} (ha : Factor true a) (ht : Factor true t) :
    Ψ (a*t) - Ψ 1 = (Ψ a - Ψ 1) + (Ψ t - Ψ 1) := by
  linarith [cycle_equation h ha ht]

/-- Extend the centered charge by inversion, without using `Ψ` above one. -/
def edgeExtension (Ψ : ℚ → ℝ) (s : ℚ) : ℝ :=
  if s ≤ 1 then Ψ s - Ψ 1 else -(Ψ s⁻¹ - Ψ 1)

theorem edgeExtension_capped {s : ℚ} (hs : Factor true s) :
    edgeExtension Ψ s = Ψ s - Ψ 1 := ite_eq_left (hs.2 rfl)

private theorem capped_denominator {x : ℚ} (hx : 0 < x) :
    ∃ d, Factor true d ∧ Factor true (x*d) := by
  by_cases hx1 : x ≤ 1
  · exact ⟨1, by simp [Factor], by simp [Factor, hx, hx1]⟩
  · exact ⟨x⁻¹, ⟨inv_pos.mpr hx, fun _ => (inv_le_one₀ hx).mpr (le_of_not_ge hx1)⟩,
      by simp [mul_inv_cancel₀ hx.ne', Factor]⟩

/-- Every presentation as a quotient of capped factors gives the same extension. -/
private theorem extension_ratio (h : CycleTies k Ψ) {x d : ℚ} (hx : 0 < x)
    (hd : Factor true d) (hxd : Factor true (x*d)) : edgeExtension Ψ x = Ψ (x*d) - Ψ d := by
  unfold edgeExtension
  split
  · rename_i hx1
    linarith [cycle_capped h ⟨hx, fun _ => hx1⟩ hd]
  · rename_i hx1
    have hi : Factor true x⁻¹ := ⟨inv_pos.mpr hx, fun _ => (inv_le_one₀ hx).mpr (le_of_not_ge hx1)⟩
    have he := cycle_capped h hi hxd
    rw [inv_mul_cancel_left₀ hx.ne'] at he
    linarith

/-- The extension is a homomorphism from positive rationals to the additive reals. -/
theorem cycle_extension_mul (h : CycleTies k Ψ) {x y : ℚ} (hx : 0 < x) (hy : 0 < y) :
    edgeExtension Ψ (x*y) = edgeExtension Ψ x + edgeExtension Ψ y := by
  obtain ⟨d, hd, hxd⟩ := capped_denominator hx
  obtain ⟨e, he, hye⟩ := capped_denominator hy
  have hxy : Factor true (x*y*(d*e)) := by
    rw [mul_mul_mul_comm]
    exact Factor.mul hxd hye
  rw [extension_ratio h (mul_pos hx hy) (Factor.mul hd he) hxy, mul_mul_mul_comm,
    extension_ratio h hx hd hxd, extension_ratio h hy he hye]
  linarith [cycle_capped h hxd hye, cycle_capped h hd he]

/-- The cap is essential here: the tests impose no value on `Ψ` at factors above one. -/
theorem cycle_absorption (h : CycleTies k Ψ) {x y z : ℚ} (hv : ValidTriple true x y z) :
    Ψ (z / (x*y)) = Ψ 1 + edgeExtension Ψ z - edgeExtension Ψ x - edgeExtension Ψ y := by
  obtain ⟨hx, hy, hz, hcap⟩ := hv
  have hxy := mul_pos hx hy
  have hf : Factor true (z / (x*y)) := ⟨div_pos hz hxy, fun _ => (div_le_one hxy).mpr (hcap rfl)⟩
  have he := cycle_extension_mul h hf.1 hxy
  rw [div_mul_cancel₀ _ hxy.ne', edgeExtension_capped hf, cycle_extension_mul h hx hy] at he
  linarith

/-- Theorem E: the whole edge surcharge can be folded into one node potential. -/
theorem cycle_nodePotential (h : CycleTies k Ψ) :
    ∃ P : ℚ → ℝ, ∀ x y z, ValidTriple true x y z →
      edgeCharge Ψ x y z = (z : ℝ) + (P x + P y - P z) := by
  refine ⟨fun s => Ψ 1 - edgeExtension Ψ s, ?_⟩
  intro x y z hv
  unfold edgeCharge
  rw [cycle_absorption h hv]
  ring

end Extension

end
end JoinOrder.CostEquivalence
