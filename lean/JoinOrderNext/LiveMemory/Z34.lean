import JoinOrderNext.LiveMemory.Star

/-! Exact two-point memory/work frontier on a strictly contracting three-vertex path. -/

namespace JoinOrder.LiveStar.Z34

open AlgebraComplete QueryGraph Spine

def base (i : Fin 3) : ℚ := if i = 2 then 2 else 1

def factor (e : Finset (Fin 3)) : ℚ := if 1 ∈ e then 3/4 else 1/3

def edges : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}}

def problem : Problem (Fin 3) where
  Adj i j := i = 0 ∧ j ≠ 0
  card S := max 0 ((∏ i ∈ S, base i) * ∏ e ∈ edgesIn edges S, factor e)

theorem star : IsStar problem 0 := fun _ _ => Iff.rfl

theorem edge_set : queryEdges problem = edges := by
  ext e
  rw [mem_queryEdges]
  constructor
  · rintro ⟨i, j, _, h, rfl⟩
    exact (show ∀ i j, CrossAdj problem i j → ({i, j} : Finset _) ∈ edges by
      simp only [CrossAdj, problem]; decide) i j h
  · simp only [edges, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · exact ⟨0, 1, by decide, .inl ⟨rfl, by decide⟩, rfl⟩
    · exact ⟨0, 2, by decide, .inl ⟨rfl, by decide⟩, rfl⟩

def data : Factors problem where
  base := base
  edge := factor
  floor := 0
  base_nn := by decide
  edge_nn := by intro e _; unfold factor; split <;> norm_num
  floor_nn := le_rfl
  formula := by intro S; rw [edge_set]; rfl

theorem positive : Positive data := by
  constructor
  · decide
  · intro e _; change 0 < factor e; unfold factor; split <;> norm_num

theorem strict : ∀ i j, CrossAdj problem i j → data.q i j < 1 := by
  simp only [CrossAdj, problem]
  decide +kernel

private theorem perm : (spokes (0 : Fin 3)).Perm [1, 2] := by
  apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by decide)).mpr
  simp only [Finset.mem_toList, Finset.mem_erase, Finset.mem_univ]
  decide

def first := plan (0 : Fin 3) [1, 2]
def second := plan (0 : Fin 3) [2, 1]

def pair (t : JoinTree (Fin 3)) := (LiveMem problem t, COut problem t)

theorem witness :
    IsValidPlan problem first ∧ pair first = (13/4, 5/4) ∧
    IsValidPlan problem second ∧ pair second = (11/3, 7/6) ∧
    LiveMem problem first < LiveMem problem second ∧ COut problem second < COut problem first := by
  have h₁ : pair first = (13/4, 5/4) := by decide +kernel
  have h₂ : pair second = (11/3, 7/6) := by decide +kernel
  refine ⟨plan_of_order star perm, h₁, plan_of_order star (perm.trans (List.Perm.swap ..)), h₂, ?_⟩
  change (pair first).1 < (pair second).1 ∧ (pair second).2 < (pair first).2
  rw [h₁, h₂]; norm_num

/-- There is no third plan strictly improving either point in both coordinates,
even allowing arbitrary child order and arbitrary bushy shape. -/
theorem frontier {t : JoinTree (Fin 3)} (ht : IsValidPlan problem t) :
    pair t = (13/4, 5/4) ∨ pair t = (11/3, 7/6) := by
  obtain ⟨xs, hp, hm, hw⟩ := (order_of_plan star ht).2
  have he : pair t = pair (plan 0 xs) := by unfold pair; rw [hm, hw]
  rw [he]
  rcases List.perm_pair.mp (hp.symm.trans perm) with rfl | rfl
  · exact .inl witness.2.1
  · exact .inr witness.2.2.2.1

end JoinOrder.LiveStar.Z34
