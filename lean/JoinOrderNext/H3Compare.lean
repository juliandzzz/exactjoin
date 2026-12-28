import JoinOrderNext.H3EventPrice

/-! # Charging the release and completion of each pendant job

Charge a job as private exactly when its *second* edge lies off the hub. On
a private site, later mandatory steps dominate every possible discount. For
the deferred jobs, use the actual completion order. These comparisons work
even when the two edges of one job straddle a delivery. -/

namespace JoinOrder.H3
open Finset
open scoped Classical
noncomputable section

namespace Input
variable {n : ℕ} [NeZero n] {p : Input n} {s : Sites n}
variable (h : p.Bounds) (hp : p.Products) (pr : p.Prices) (g : Run s)

include h hp g in
private theorem release {e : E n} {j : J n} {U : Finset (J n)} (hh : V.hub ∉ s e)
    (ha : V.anchor j ∈ s e) (hu : U ⊆ Completed (s e)) (hj : j ∉ U) :
    p.anchorPay (Taken s) j ≤ p.boundary (s e) * p.scale U := by
  have hpos : 0 ≤ p.price j := by linarith [(h.price j).1]
  have hpj : p.anchorPay (Taken s) j ≤ p.price j :=
    mul_le_of_le_one_right hpos (hp.upper _)
  by_cases ht : V.term j.2 ∈ s e
  · have hb := h.terminal hh ht
    exact hpj.trans (by nlinarith [h.m, (h.price j).2, hp.lb h U])
  let A := univ.filter (fun i : Fin n => V.anchor (i, j.2) ∈ s e)
  have hjA : j.1 ∈ A := mem_filter.mpr ⟨mem_univ _, ha⟩
  obtain ⟨i, hi, hmax⟩ := exists_max_image A id ⟨_, hjA⟩
  have hai : V.anchor (i, j.2) ∈ s e := (mem_filter.mp hi).2
  have hni : nextV (i, j.2) ∉ s e := by
    simp only [nextV]
    split
    next hlt =>
      intro hn
      have hle : (⟨i.val + 1, hlt⟩ : Fin n) ≤ i := hmax _ (mem_filter.mpr ⟨mem_univ _, hn⟩)
      change i.val + 1 ≤ i.val at hle
      omega
    · exact ht
  have hbi := h.tip hh hai hni
  have hle : j.1 ≤ i := hmax _ hjA
  rcases hle.eq_or_lt with he | hl
  · subst i
    have hc := hp.anti _ _ (g.privatePrior hh ha hni hu hj)
    exact mul_le_mul hbi hc (hp.nn h _) (by linarith [h.base_lb (s e)])
  · exact hpj.trans ((h.rise j (i, j.2) rfl hl).trans
      (mul_le_mul hbi (hp.lower U) (by linarith [h.tiny]) (by linarith [h.base_lb (s e)])))

include h hp pr g in
theorem anchor_lb (j : J n) :
    p.anchorPay (Taken s) j ≤ p.problem.card (s (.anchor j)) := by
  apply le_trans _ (h.card_lb hp pr _ (g.shape _).toClosed)
  exact release h hp g (g.off_anchor j) (g.self (.anchor j)).2 Subset.rfl
    (fun hj => g.not_done j (mem_filter.mp hj).2)

include h hp pr g in
theorem terminal_lb (a : Arm) :
    p.termPay (Taken s) a ≤ p.problem.card (s (.term a)) := by
  let S := s (.term a)
  have ht := g.off_term a
  have hb : p.M ≤ p.boundary S := h.terminal ht (show V.term a ∈ S from (g.self _).2)
  have hs : Completed S ⊆ onArm (Taken s) a := by
    intro k hk
    have hv : V.v k ∈ S := (mem_filter.mp hk).2
    have hkS := g.stem _ k (g.anchorV hv)
    have haS := g.stem (.term a) (last a) (g.self _).1
    exact mem_filter.mpr ⟨mem_univ _, (g.shape _).one ht _ _ hkS haS, g.off_done ht hv⟩
  exact (mul_le_mul hb (hp.anti _ _ hs) (hp.nn h _) (by linarith [h.m])).trans
    (h.card_lb hp pr S (g.shape _).toClosed)

private def reference (p : Input n) (s : Sites n) (j : J n) : ℚ :=
  if Taken s j then p.anchorPay (Taken s) j
  else p.scale (univ.filter fun k => Taken s k = true ∨ vt s k < vt s j)

include h hp g in
private theorem job_reference {e : E n} {j : J n} (he : e = .u j ∨ e = .v j) :
    reference p s j ≤ p.boundary (s e) * p.scale ((Completed (s e)).erase j) := by
  unfold reference
  split
  next ht =>
    have hh : V.hub ∉ s (.v j) := by simpa [Taken] using ht
    have hs : s (.u j) ⊆ s e ∧ s e ⊆ s (.v j) := by
      rcases he with rfl | rfl
      · exact ⟨Subset.rfl, g.first j⟩
      · exact ⟨g.first j, Subset.rfl⟩
    apply release h hp g (fun hit => hh (hs.2 hit)) (hs.1 (g.self (.u j)).1)
    · exact erase_subset _ _
    · simp
  next =>
    have hu := hp.anti _ _ (g.completionOrder he)
    exact hu.trans (le_mul_of_one_le_left (hp.nn h _) (h.base_lb _))

include h hp pr g in
private theorem u_price (j : J n) :
    (p.c j - p.t j) * reference p s j ≤ p.problem.card (s (.u j)) := by
  let S := s (.u j)
  have hj : j ∉ Completed S := fun hmem => g.split j (mem_filter.mp hmem).2
  have h₁ := job_reference h hp g (show E.u j = E.u j ∨ E.u j = E.v j from Or.inl rfl)
  rw [erase_eq_of_notMem hj] at h₁
  rw [pr.formula S (g.shape _).toClosed, mul_comm (p.c j - p.t j)]
  exact mul_le_mul h₁ (h.opened (g.self (.u j)).2 (g.split j)) (by linarith [h.first_mult_lb j])
    (mul_nonneg (by linarith [h.base_lb S]) (hp.nn h _))

include h hp pr g in
private theorem v_price (j : J n) :
    p.t j * reference p s j ≤ p.problem.card (s (.v j)) := by
  let S := s (.v j)
  have hj : j ∈ Completed S := mem_filter.mpr ⟨mem_univ _, (g.self _).2⟩
  apply le_trans _ (h.card_lb hp pr S (g.shape _).toClosed)
  have h₁ := job_reference h hp g (show E.v j = E.u j ∨ E.v j = E.v j from Or.inr rfl)
  rw [mul_comm (p.t j)]
  have hi := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ p.t j by linarith [(h.t j).1])
  rwa [mul_assoc, scale, prod_erase_mul _ _ hj] at hi

def pairPrice (p : Input n) (s : Sites n) (j : J n) : ℚ :=
  p.problem.card (s (.u j)) + p.problem.card (s (.v j))

omit [NeZero n] in
private theorem opt_eq (p : Input n) (s : Sites n) (j : J n) :
    p.optCost (Taken s) (vt s) j = p.c j * reference p s j := by
  simp only [optCost, reference, mul_ite]

include h hp pr g in
theorem pair_lb (j : J n) : p.optCost (Taken s) (vt s) j ≤ p.pairPrice s j := by
  rw [opt_eq, pairPrice]
  linarith [u_price h hp pr g j, v_price h hp pr g j]

include h hp pr g in
/-- A deferred job opened at the hub before the last delivery loses much
more than all three baseline delivery charges combined. -/
theorem premature {j : J n} {a : Arm} (hh : V.hub ∈ s (.u j)) (ha : V.term a ∉ s (.u j)) :
    p.optCost (Taken s) (vt s) j + 11 ≤ p.pairPrice s j := by
  have hv := g.first j hh
  have ht : Taken s j = false := by simp [Taken, hv]
  have ho : p.optCost (Taken s) (vt s) j ≤ p.c j := by
    simp only [optCost, ht, Bool.false_eq_true, ↓reduceIte]
    exact mul_le_of_le_one_right (by linarith [h.c j]) (hp.upper _)
  let S := s (.u j)
  have hb : 2 ≤ p.boundary S := h.early hh ha
  have hs : (19/10 : ℚ) ≤ p.boundary S * p.scale (Completed S) := by
    nlinarith [hp.lb h (Completed S)]
  have hu : p.c j - 1 ≤ p.partialPay S := by
    linarith [(h.t j).2, h.opened (show V.u j ∈ S from (g.self _).2) (g.split j)]
  have hc : p.c j + 11 ≤ p.problem.card S := by
    rw [pr.formula _ (g.shape _).toClosed]
    nlinarith [h.c j]
  unfold pairPrice
  linarith [pr.nonneg (s (.v j))]

end Input

end
end JoinOrder.H3
