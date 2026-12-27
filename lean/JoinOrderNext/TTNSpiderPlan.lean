import JoinOrderNext.TTNSpiderPlanTrace
import JoinOrderNext.TTNSpiderGap

/-!
# Optimal cost on a pure spider and the Subset Sum decision equivalence

Every plan has a split set. For each such set, a legal rank-ordered plan realizes
the normalized formula, and even an unrestricted binary plan with that split set
cannot do better. The last join is part of the trace, with its own edge price.
-/

namespace JoinOrder.TTN.Spider.Instance

open Finset Move

variable {I : Type} [DecidableEq I] [Fintype I] (J : Instance I)

/-- Split membership literally means that the middle is attached alone. -/
def WithSplit (t : JoinTree (Vertex I)) (A : Finset I) : Prop :=
  J.network.On t univ ∧ ∃ xs, Trace t xs ∧ ∀ i, i ∈ A ↔ start i ∈ xs

/-- Normalized formula (1), with the actual sorted suffixes and all off-hub bills. -/
noncomputable def F (A : Finset I) : ℚ :=
  normalizedCost J.u J.ratings (tailFactor J.u (tips J.ratings A))
    ((↑(∑ i ∈ Aᶜ, J.B i) : ℚ) / J.Z) A

theorem split_exists {t} (h : J.network.On t univ) : ∃ A, J.WithSplit t A := by
  obtain ⟨xs, ht⟩ := J.trace_exists h.1 (by rw [h.2]; exact mem_univ _)
  exact ⟨univ.filter fun i => start i ∈ xs, h, xs, ht, by simp⟩

theorem schedule_bill (A : Finset I) :
    ((schedule J.ratings A).map J.bill).sum = ∑ i ∈ Aᶜ, J.B i := by
  simp only [schedule, List.map_append, List.map_map, List.sum_append, sum_map_toList]
  simp [Function.comp_def, bill]

theorem schedule_work (A : Finset I) :
    J.routeWork (schedule J.ratings A) = (J.Z : ℚ) * J.F A := by
  have hz : (J.Z : ℚ) ≠ 0 := by exact_mod_cast J.Z_pos.ne'
  rw [routeWork, J.schedule_bill, F, ← schedule_cost J.u J.ratings J.u_lt_one J.ratings_gt,
    mul_add, mul_div_cancel₀ _ hz]

/-- Feasibility and exact equality for every split set, including the two extreme choices. -/
theorem attain (A : Finset I) :
    ∃ t, J.WithSplit t A ∧ (J.network.work t : ℚ) = (J.Z : ℚ) * J.F A := by
  obtain ⟨t, hv, ht, hw⟩ := (J.route_iff _ _).mp (schedule_route J.ratings J.ratings_gt A)
  exact ⟨t, ⟨hv, _, ht, by simp⟩, hw.trans (J.schedule_work A)⟩

/-- Unrestricted lower bound for each fixed split set. The permutation argument also
compares with nonlegal interleavings, but its minimizer is legal by `schedule_route`. -/
theorem lower {t A} (h : J.WithSplit t A) : (J.Z : ℚ) * J.F A ≤ (J.network.work t : ℚ) := by
  obtain ⟨⟨hv, he⟩, xs, ht, ha⟩ := h
  obtain ⟨hr, hw⟩ := J.trace_work ht hv
  rw [he] at hr
  obtain ⟨S, hp⟩ := hr.perm J.ratings
  have hs : S = A := by
    ext i
    rw [ha i, ← hp.mem_iff, start_mem_schedule]
  subst S
  rw [hw, ← J.schedule_work, routeWork, routeWork, (hp.map J.bill).sum_eq]
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (cost_min J.u J.ratings J.u_pos J.u_lt_one J.ratings_gt
      (schedule_sorted J.ratings J.ratings_gt A) hp) (by positivity)) _

theorem network_tree : J.network.Tree univ := by
  obtain ⟨t, ht, _⟩ := J.attain ∅
  refine ⟨?_, t, ht.1⟩
  intro e he
  rcases J.edges_iff.mp he with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [stem, twig]

/-- The sublevel set of actual plan work is nonempty exactly when a normalized
split cost passes the same scaled threshold. -/
theorem plan_lt_iff (U : ℚ) :
    (∃ t, J.network.On t univ ∧ (J.network.work t : ℚ) < U) ↔
    ∃ A, (J.Z : ℚ) * J.F A < U := by
  constructor
  · rintro ⟨t, ht, hw⟩
    obtain ⟨A, ha⟩ := J.split_exists ht
    exact ⟨A, (J.lower ha).trans_lt hw⟩
  · rintro ⟨A, ha⟩
    obtain ⟨t, ht, hw⟩ := J.attain A
    exact ⟨t, ht.1, by rwa [hw]⟩

theorem split_lt_iff (A : Finset I) :
    (J.Z : ℚ) * J.F A < J.U ↔ (∑ i ∈ A, J.w i) = J.T := by
  have hz : 0 < (J.Z : ℚ) := by exact_mod_cast J.Z_pos
  have ht : (∑ i, J.u i) ≤ 1 / 1000 := J.sum_u ▸ J.t_le
  change (J.Z : ℚ) * J.F A < (J.Z : ℚ) * normalizedThreshold J.u J.ε J.T ↔ _
  rw [mul_lt_mul_iff_right₀ hz, F]
  refine normalizedCost_lt_iff J.ε_pos J.T_le (fun _ => rfl) ht ?_ J.inv_c_eq ?_ ?_
  · rw [J.sum_u]; exact J.gap_lt
  · intro i _
    exact suffix_bounds (fun j => (J.u_pos j).le) ht _
  · rw [J.sum_u]
    exact ⟨by positivity, J.bill_le Aᶜ⟩

/-- Exact yes/no equivalence on all binary tensor contraction plans. -/
theorem exists_plan_lt_iff :
    (∃ t, J.network.On t univ ∧ (J.network.work t : ℚ) < J.U) ↔
    ∃ A : Finset I, (∑ i ∈ A, J.w i) = J.T := by
  rw [J.plan_lt_iff]
  exact exists_congr J.split_lt_iff

end JoinOrder.TTN.Spider.Instance
