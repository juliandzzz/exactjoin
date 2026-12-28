module

public import JoinOrderNext.SubcubicTTN.Tripod

@[expose] public section

/-! `T₅`: the 190-vertex counterexample, including a direct contraction
certificate independent of the general coalescing construction. -/

namespace JoinOrder.SubcubicTTN

private theorem dyadic {h p : ℕ} (h₁ : 0 < h) (he : L 2 + 2*(h-1) = p) :
    Plan 2 (complete h) p := by
  rw [← he]
  simpa only [complete_rank] using
    register_schedule (d := 2) le_rfl (complete_holes h) (by simpa using h₁)

/-- Coalesce the two side branches before opening the two height-three limbs.
The temporary three-port result has size eight, not four. -/
theorem coalesce_six : Plan 2 (complete 6) 22 := by
  have b₃ : Plan 2 (complete 3) 18 := dyadic (by decide) rfl
  have b₄ : Plan 2 (complete 4) 20 := dyadic (by decide) rfl
  have b₅ : Plan 2 (complete 5) 22 := dyadic (by decide) rfl
  have a₂ : Plan 2 (.fork (complete 4) .hole) 20 :=
    Plan.join (c := .left .here .hole) .fork b₄
  have temp : Plan 2 (.fork .hole (.fork (complete 4) .hole)) 20 :=
    Plan.join (c := .right .hole .here) .fork a₂
  have a₁ : Plan 2 (.fork (complete 5) (.fork (complete 4) .hole)) 22 :=
    Plan.join (c := .left .here (.fork (complete 4) .hole)) temp b₅
  have v : Plan 2 (.fork (complete 3) .hole) 18 :=
    Plan.join (c := .left .here .hole) .fork b₃
  have rest : Plan 2 (.fork (complete 5) (.fork (complete 4) (.fork (complete 3) .hole))) 22 :=
    Plan.join (c := .right (complete 5) (.right (complete 4) .here)) a₁ v
  exact Plan.join (c := .right (complete 5) (.right (complete 4) (.right (complete 3) .here)))
    rest b₃

/-- Final two contractions of the closed tree, at a height-four limb. -/
theorem T5_plan : (tripod 5).Achieves 2 22 := by
  have b₄ : Plan 2 (complete 4) 20 := dyadic (by decide) rfl
  have v : Plan 2 (.fork (complete 4) .hole) 20 :=
    Plan.join (c := .left .here .hole) .fork b₄
  have rest : Plan 2 (.fork (complete 4) (complete 6)) 22 :=
    Plan.join (c := .right (complete 4) .here) v coalesce_six
  exact ⟨_, _, _, _, Same.swap.trans Same.fork, b₄, rest, rfl⟩

/-- Every leaf gives 24, whereas the unrestricted optimum is exactly 22. -/
theorem T5_refutation :
    (tripod 5).nodes = 190 ∧
    (∀ u, (tripod 5).Root u → u.rank = 6 ∧ L 2 + 2*(u.rank-1) = 24 ∧
      (tripod 5).Achieves 2 24) ∧
    (tripod 5).Achieves 2 22 ∧ (tripod 5).optimum (d := 2) le_rfl = 22 ∧
    (tripod 5).best 2 = 24 ∧ (tripod 5).optimum (d := 2) le_rfl < (tripod 5).best 2 ∧
    ((tripod 5).best 2 : ℚ) / (tripod 5).optimum (d := 2) le_rfl = 12/11 := by
  have hb : (tripod 5).best 2 = 24 := by rw [Closed.best, tripod_rank]; rfl
  have ho : (tripod 5).optimum (d := 2) le_rfl = 22 := by
    have ht : threshold 2 6 = 4 := by
      apply le_antisymm
      · rw [threshold_le_iff le_rfl]; decide
      · by_contra! h
        have := (threshold_le_iff (w := 3) le_rfl).mp (show threshold 2 6 ≤ 3 by omega)
        exact (by decide : ¬ 6 ≤ K 2 3) this
    have hl := (tripod 5).envelope (d := 2) le_rfl |>.1
    rw [tripod_rank, show 5+1 = 6 by rfl, ht] at hl
    exact le_antisymm ((tripod 5).optimum_le le_rfl T5_plan) hl
  refine ⟨rfl, ?_, T5_plan, ho, hb, by rw [ho, hb]; decide, by rw [ho, hb]; norm_num⟩
  intro u hu
  have hr := tripod_root hu
  rw [hr]
  exact ⟨rfl, rfl, hb ▸ (tripod 5).best_achieved (d := 2) le_rfl⟩

end JoinOrder.SubcubicTTN
