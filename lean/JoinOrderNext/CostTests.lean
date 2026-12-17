import JoinOrderNext.CostSmallPlans

/-!
# Comparisons forced by small optimal-plan tests

All witnesses use the original support products and plan semantics. The edge-pair
bounds discharge optimality without assuming that tests preserve arbitrary rankings.
-/

namespace JoinOrder.CostEquivalence

open QueryGraph JoinTree SmallPlans
noncomputable section

variable {cap : Bool} {c : LocalCost} {R : Type*} [Fintype R] [DecidableEq R]

/-- When one of the two plans is optimal, equivalence of minimizers suffices for
comparison, even if the second plan is not a minimizer. -/
private theorem compare_of_min {p : Problem R} {t s : JoinTree R} (h : SameOpt c p)
    (ht : IsValidPlan p t) (hs : IsValidPlan p s)
    (hl : Lower p Finset.univ (min (COut p t) (COut p s))) :
    planCost c p t ≤ planCost c p s ↔ COut p t ≤ COut p s := by
  have low (u) (hu : IsValidPlan p u) := hl u (on_univ_iff_valid.mpr hu)
  constructor
  · intro hle
    rcases le_total (COut p t) (COut p s) with hts | hst
    · exact hts
    · have hopt : IsOptimalPlan p s :=
        ⟨hs, fun u hu => (min_eq_right hst) ▸ low u hu⟩
      exact ((h t).mp ⟨ht, fun u hu => hle.trans (((h s).mpr hopt).2 u hu)⟩).2 s hs
  · intro hle
    exact ((h t).mpr ⟨ht, fun u hu => (min_eq_left hle) ▸ low u hu⟩).2 s hs

private theorem tie_of_lower {p : Problem R} {t s : JoinTree R} {a : ℚ} (h : SameOpt c p)
    (ht : IsValidPlan p t) (hs : IsValidPlan p s) (hl : Lower p Finset.univ a)
    (het : COut p t = a) (hes : COut p s = a) : planCost c p t = planCost c p s := by
  have opt (u) (hu : IsValidPlan p u) (he : COut p u = a) : Optimal c p u :=
    (h u).mpr ⟨hu, fun v hv => he.le.trans (hl v (on_univ_iff_valid.mpr hv))⟩
  exact le_antisymm ((opt t ht het).2 s hs) ((opt s hs hes).2 t ht)

private def three (E : Finset (Finset (Fin 3))) (size : ∀ e ∈ E, e.card = 2)
    {x y t a b f : ℚ} (hx : 0 < x) (hy : 0 < y) (ht : 0 < t)
    (ha : Factor cap a) (hb : Factor cap b) (hf : Factor cap f) :
    FactorizedProblem cap (Fin 3) where
  E := E
  size := size
  b i := if i = 0 then x else if i = 1 then y else t
  f e := if e = {0, 1} then a else if e = {1, 2} then b else f
  base i := by split_ifs <;> assumption
  factor e _ := by split_ifs <;> assumption

private theorem valid₃ {q : FactorizedProblem cap (Fin 3)} (h : path₃ ⊆ q.E) :
    IsValidPlan q.problem left₃ ∧ IsValidPlan q.problem right₃ := by
  constructor <;> refine ⟨⟨by decide, by decide⟩, ?_⟩ <;>
    simp only [left₃, right₃, NoCrossProducts, leafSet_leaf, leafSet_join,
      Finset.singleton_union, and_true, true_and]
  · exact ⟨⟨1, by decide, 2, by decide, .inl ⟨by decide, h (by decide)⟩⟩,
      ⟨0, by decide, 1, by decide, .inl ⟨by decide, h (by decide)⟩⟩⟩
  · exact ⟨⟨0, by decide, 1, by decide, .inl ⟨by decide, h (by decide)⟩⟩,
      ⟨1, by decide, 2, by decide, .inl ⟨by decide, h (by decide)⟩⟩⟩

private theorem univ₃ : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by decide

private theorem out_left₃ (p : Problem (Fin 3)) :
    COut p left₃ = p.card Finset.univ + p.card {0, 1} := by
  simp [left₃, Finset.insert_union, Finset.singleton_union, univ₃]

private theorem out_right₃ (p : Problem (Fin 3)) :
    COut p right₃ = p.card Finset.univ + p.card {1, 2} := by
  simp only [right₃, COut_join, COut_leaf, leafSet_leaf, leafSet_join, Finset.singleton_union,
    univ₃, add_zero]

private theorem cost_left₃ (hs : SymmetricCost c) (p : Problem (Fin 3)) :
    planCost c p left₃ = c (p.card {0}) (p.card {1}) (p.card {0, 1}) +
      c (p.card {2}) (p.card {0, 1}) (p.card Finset.univ) := by
  simp [left₃, planCost, Finset.insert_union, Finset.singleton_union, univ₃]
  rw [hs (p.card {0, 1}), add_comm]

private theorem cost_right₃ (hs : SymmetricCost c) (p : Problem (Fin 3)) :
    planCost c p right₃ = c (p.card {2}) (p.card {1}) (p.card {1, 2}) +
      c (p.card {0}) (p.card {1, 2}) (p.card Finset.univ) := by
  simp only [right₃, planCost, leafSet_leaf, leafSet_join, Finset.singleton_union, univ₃, add_zero]
  rw [hs (p.card {1}), add_comm]

theorem rotation_of_tests (hs : SymmetricCost c) (h : Tests cap c path₃) : Rotation cap c := by
  intro x y t p q hy hx ht
  obtain ⟨hx, hp, hpx⟩ := hx
  obtain ⟨ht, hq, hqt⟩ := ht
  let Q := three path₃ (by decide) hx hy ht
    (Factor.div hp hx hpx) (Factor.div hq ht hqt) Factor.one
  have ⟨h01, h12, hall⟩ : Q.problem.card {0, 1} = p*y ∧ Q.problem.card {1, 2} = q*y ∧
      Q.problem.card Finset.univ = p*q*y := by
    rw [← univ₃]
    simp +decide [Q, three, FactorizedProblem.problem, path₃, edgesIn, Finset.filter_insert,
      Finset.filter_singleton, Finset.prod_insert]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp
  obtain ⟨hl, hr⟩ := valid₃ (q := Q) (Finset.Subset.refl _)
  have hcmp := compare_of_min (h Q rfl) hl hr (by
    rw [out_left₃, out_right₃, min_add_add_left]
    apply lower_three (by decide)
    intro e he
    change e ∈ path₃ at he
    simp only [path₃, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _)
  rw [cost_left₃ hs, cost_right₃ hs, out_left₃, out_right₃, h01, h12, hall,
    add_le_add_iff_left, mul_le_mul_iff_left₀ hy] at hcmp
  simpa +decide [FactorizedProblem.card_singleton, Q, three] using hcmp

theorem triangleTie_of_tests (hs : SymmetricCost c) (h : Tests cap c triangle) :
    TriangleTie cap c := by
  intro x y t u f hx ht hf hu
  obtain ⟨hx, hy, hu0, hxy⟩ := hx
  obtain ⟨ht, _, _, hty⟩ := ht
  let Q := three triangle (by decide) hx hy ht
    (Factor.div hu0 (mul_pos hx hy) hxy) (Factor.div hu0 (mul_pos ht hy) hty) hf
  have ⟨h01, h12, h02, hall⟩ : Q.problem.card {0, 1} = u ∧ Q.problem.card {1, 2} = u ∧
      Q.problem.card {0, 2} = x*t*f ∧ Q.problem.card Finset.univ = u*u*f/y := by
    rw [← univ₃]
    simp +decide [Q, three, FactorizedProblem.problem, triangle, edgesIn, Finset.filter_insert,
      Finset.filter_singleton, Finset.prod_insert]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp
  obtain ⟨hl, hr⟩ := valid₃ (q := Q) (by change path₃ ⊆ triangle; decide)
  have low : Lower Q.problem Finset.univ (Q.problem.card Finset.univ + u) := by
    apply lower_three (by decide)
    intro e he
    change e ∈ triangle at he
    simp only [triangle, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact h01.ge
    · exact h12.ge
    · exact hu.trans h02.ge
  have heq := tie_of_lower (h Q rfl) hl hr low (by rw [out_left₃, h01]) (by rw [out_right₃, h12])
  rw [cost_left₃ hs, cost_right₃ hs, hall, h01, h12] at heq
  simpa +decide [FactorizedProblem.card_singleton, Q, three] using heq

/-- Unit factors and bases `(1, 1, 2)` give cherry outputs `1, 2, 2` in either cap regime. -/
theorem triangle_strict (h : Tests cap c triangle) :
    ∃ (q : FactorizedProblem cap (Fin 3)) (t s : JoinTree (Fin 3)),
      IsValidPlan q.problem t ∧ IsValidPlan q.problem s ∧
      COut q.problem t < COut q.problem s ∧ planCost c q.problem t < planCost c q.problem s := by
  let Q := three (cap := cap) triangle (by decide) zero_lt_one zero_lt_one
    (show (0 : ℚ) < 2 by decide) Factor.one Factor.one Factor.one
  obtain ⟨hl, hr⟩ := valid₃ (q := Q) (by change path₃ ⊆ triangle; decide)
  have hlt : COut Q.problem left₃ < COut Q.problem right₃ := by
    rw [out_left₃, out_right₃, add_lt_add_iff_left]
    simp +decide [Q, three, FactorizedProblem.problem, triangle, edgesIn, Finset.filter_insert,
      Finset.filter_singleton, Finset.prod_insert]
  refine ⟨Q, left₃, right₃, hl, hr, hlt, ?_⟩
  apply lt_of_not_ge
  rw [compare_of_min (h Q rfl) hr hl]
  · exact hlt.not_ge
  · rw [min_eq_right hlt.le, out_left₃]
    apply lower_three (by decide)
    intro e he
    change e ∈ triangle at he
    simp only [triangle, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;>
      simp +decide [Q, three, FactorizedProblem.problem, triangle, edgesIn, Finset.filter_insert,
        Finset.filter_singleton, Finset.prod_insert]

private def four {x y w t a b d : ℚ} (hx : 0 < x) (hy : 0 < y) (hw : 0 < w) (ht : 0 < t)
    (ha : Factor cap a) (hb : Factor cap b) (hd : Factor cap d) :
    FactorizedProblem cap (Fin 4) where
  E := path₄
  size := by decide
  b i := if i = 0 then x else if i = 1 then y else if i = 2 then w else t
  f e := if e = {0, 1} then a else if e = {1, 2} then b else d
  base i := by split_ifs <;> assumption
  factor e _ := by split_ifs <;> assumption

private def left₄ : JoinTree (Fin 4) :=
  .join (.join (.join (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 3)

private def right₄ : JoinTree (Fin 4) :=
  .join (.leaf 0) (.join (.leaf 1) (.join (.leaf 2) (.leaf 3)))

private theorem valid₄ {q : FactorizedProblem cap (Fin 4)} (h : q.E = path₄) :
    IsValidPlan q.problem left₄ ∧ IsValidPlan q.problem right₄ := by
  constructor <;> refine ⟨⟨by decide, by decide⟩, ?_⟩ <;>
    simp only [left₄, right₄, NoCrossProducts, leafSet_leaf, leafSet_join, HasCrossingEdge,
      CrossAdj, FactorizedProblem.problem, h] <;> decide

private theorem univ₄ : ({0, 1, 2, 3} : Finset (Fin 4)) = Finset.univ := by decide

/-- In the order of the four chain cases and the bushy case, the nonroot outputs
are `(a,b)`, `(u,b)`, `(u,e)`, `(d,e)`, and `(a,d)` up to swapping children. -/
private theorem lower_path₄ {Q : FactorizedProblem cap (Fin 4)} (h : Q.E = path₄)
    {a b d e u : ℚ} (h01 : Q.problem.card {0, 1} = a) (h12 : Q.problem.card {1, 2} = u)
    (h23 : Q.problem.card {2, 3} = d) (h012 : Q.problem.card {0, 1, 2} = b)
    (h123 : Q.problem.card {1, 2, 3} = e) (ha : a ≤ u) (hd : d ≤ u) (hb : b ≤ d)
    (htie : a + b = d + e) :
    Lower Q.problem Finset.univ (Q.problem.card Finset.univ + (a + b)) := by
  apply lower_four (by decide)
  · intro l hl r hr hsize
    simp only [h, path₄, Finset.mem_insert, Finset.mem_singleton] at hl hr
    rcases hl with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl <;>
      try exact absurd hsize (by decide)
    · rw [show ({0, 1} ∪ {1, 2} : Finset (Fin 4)) = {0, 1, 2} by decide, h01, h012]
    · rw [show ({1, 2} ∪ {0, 1} : Finset (Fin 4)) = {0, 1, 2} by decide, h12, h012]
      exact add_le_add_left ha _
    · rw [show ({1, 2} ∪ {2, 3} : Finset (Fin 4)) = {1, 2, 3} by decide, h12, h123, htie]
      exact add_le_add_left hd _
    · rw [show ({2, 3} ∪ {1, 2} : Finset (Fin 4)) = {1, 2, 3} by decide, h23, h123, htie]
  · intro l hl r hr hsize
    simp only [h, path₄, Finset.mem_insert, Finset.mem_singleton] at hl hr
    rcases hl with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl <;>
      try exact absurd hsize (by decide)
    · rw [h01, h23]
      exact add_le_add_right hb _
    · rw [h23, h01, add_comm d]
      exact add_le_add_right hb _

theorem outsideTie_of_tests (hs : SymmetricCost c) (h : Tests cap c path₄) : OutsideTie cap c := by
  intro x y w t p u q hy hw hx ht hu hcap ha hd hb htie
  obtain ⟨hx, hp, hpx⟩ := hx
  obtain ⟨ht, hq, hqt⟩ := ht
  let Q := four hx hy hw ht (Factor.div hp hx hpx) (Factor.div hu (mul_pos hy hw) hcap)
    (Factor.div hq ht hqt)
  have ⟨h01, h12, h23, h012, h123, hall⟩ : Q.problem.card {0, 1} = p*y ∧
      Q.problem.card {1, 2} = u ∧ Q.problem.card {2, 3} = q*w ∧
      Q.problem.card {0, 1, 2} = p*u ∧ Q.problem.card {1, 2, 3} = q*u ∧
      Q.problem.card Finset.univ = p*q*u := by
    rw [← univ₄]
    simp +decide [Q, four, FactorizedProblem.problem, path₄, edgesIn, Finset.filter_insert,
      Finset.filter_singleton, Finset.prod_insert]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp
  obtain ⟨hl, hr⟩ := valid₄ (q := Q) rfl
  have low := lower_path₄ (Q := Q) rfl h01 h12 h23 h012 h123 ha hd hb htie
  have heq := tie_of_lower (h Q rfl) hl hr low (by
    simp only [left₄, COut_join, COut_leaf, leafSet_leaf, leafSet_join, Finset.singleton_union,
      Finset.insert_union, univ₄, add_zero, h01, h012, add_comm (p*u)]) (by
    simp only [right₄, COut_join, COut_leaf, leafSet_leaf, leafSet_join, Finset.singleton_union,
      univ₄, add_zero, zero_add, h23, h123, htie, add_comm (q*u)])
  simp only [left₄, right₄, planCost, leafSet_leaf, leafSet_join, Finset.singleton_union,
    Finset.insert_union, univ₄, add_zero, h01, h23, h012, h123, hall] at heq
  rw [hs (p*u), hs (Q.problem.card {2})] at heq
  simp +decide [FactorizedProblem.card_singleton, Q, four] at heq
  simpa only [add_comm, add_left_comm, add_assoc] using heq

end
end JoinOrder.CostEquivalence
