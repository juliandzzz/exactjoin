import JoinOrderNext.TTNBasic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold

/-!
# The optimal root can miss the unique centroid

On the path `2-0-1-3` every singleton expands in both bond directions. Four
natural choices of log weights give the same unique centroid, but every optimal
plan cuts `02` last. The lower certificate checks every disjoint split, not just
the three plans witnessing attainment.
-/

namespace JoinOrder.TTN.CentroidWitness

open Finset JoinTree

def path : Network (Fin 4) where
  edges := {(0, 1), (0, 2), (1, 3)}
  leg v := if v = 0 then 3 else if v = 1 then 1001 else if v = 2 then 11 else 5
  dim e := if e = (0, 2) then 2 else 3
  leg_pos := by decide
  dim_pos := by intro e; split <;> decide

/-- The actual crossing bonds at the root, independent of child order. -/
def rootCut : JoinTree (Fin 4) → Finset (Fin 4 × Fin 4)
  | .leaf _ => ∅
  | .join l r => path.cross l.leafSet r.leafSet

/-- Minimum work conditional on the specified last bond, including attainment. -/
def OptimalCut (e : Fin 4 × Fin 4) (n : ℕ) : Prop :=
  (∃ t, path.On t univ ∧ rootCut t = {e} ∧ path.work t = n) ∧
  ∀ t, path.On t univ → rootCut t = {e} → n ≤ path.work t

/-- Nontrivial proper intervals. The lower bound zero suffices on all other sets. -/
private def bound (S : Finset (Fin 4)) : ℕ :=
  if S = {0, 1} then 54054
  else if S = {0, 2} then 198
  else if S = {1, 3} then 45045
  else if S = {0, 1, 2} then 252252
  else if S = {0, 1, 3} then 135135
  else 0

private def cutBound (E : Finset (Fin 4 × Fin 4)) : ℕ :=
  if E = {(0, 2)} then 465465 else if E = {(0, 1)} then 540738 else 747747

/-- Both Bellman inequalities, checked on all ordered pairs of subsets. -/
private theorem step : ∀ A ∈ (univ : Finset (Fin 4)).powerset,
    ∀ B ∈ (univ : Finset (Fin 4)).powerset, Disjoint A B → (path.cross A B).card = 1 →
    let n := bound A + bound B + path.price A B * path.size (A ∪ B)
    bound (A ∪ B) ≤ n ∧ (A ∪ B = univ → cutBound (path.cross A B) ≤ n) := by
  decide +kernel

private theorem lower (t : JoinTree (Fin 4)) (ht : path.Valid t) :
    bound t.leafSet ≤ path.work t ∧ (t.leafSet = univ → cutBound (rootCut t) ≤ path.work t) := by
  induction t with
  | leaf v =>
    clear ht
    revert v
    decide +kernel
  | join l r ihl ihr =>
    obtain ⟨hl, hr, hd, hc⟩ := ht
    obtain ⟨hs, he⟩ := step _ (mem_powerset.mpr (subset_univ _)) _
      (mem_powerset.mpr (subset_univ _)) hd hc
    rw [leafSet_join, rootCut, Network.work]
    have h := Nat.add_le_add_right (Nat.add_le_add (ihl hl).1 (ihr hr).1)
      (path.price l.leafSet r.leafSet * path.size (l.leafSet ∪ r.leafSet))
    exact ⟨hs.trans h, fun hfull => (he hfull).trans h⟩

private theorem certify {e n} (t : JoinTree (Fin 4))
    (h : path.On t univ ∧ rootCut t = {e} ∧ path.work t = n ∧ cutBound {e} = n) :
    OptimalCut e n := by
  obtain ⟨ht, he, hw, hn⟩ := h
  refine ⟨⟨t, ht, he, hw⟩, ?_⟩
  intro u hu hu'
  rw [← hn, ← hu']
  exact (lower u hu.1).2 hu.2

theorem root_cut_costs :
    OptimalCut (0, 1) 540738 ∧ OptimalCut (0, 2) 465465 ∧ OptimalCut (1, 3) 747747 := by
  refine ⟨certify (join (join (leaf 2) (leaf 0)) (join (leaf 1) (leaf 3))) ?_,
    certify (join (leaf 2) (join (leaf 0) (join (leaf 1) (leaf 3)))) ?_,
    certify (join (join (leaf 2) (join (leaf 0) (leaf 1))) (leaf 3)) ?_⟩ <;>
    simp only [Network.On, Network.Valid] <;> decide +kernel

theorem tree : path.Tree univ := by
  obtain ⟨t, ht, _⟩ := root_cut_costs.1.1
  exact ⟨by decide +kernel, t, ht⟩

private theorem full_lower {t} (ht : path.On t univ) :
    465465 ≤ path.work t ∧ (path.work t ≤ 465465 → rootCut t = {(0, 2)}) := by
  have h := (lower t ht.1).2 ht.2
  unfold cutBound at h
  split at h
  · rename_i he
    exact ⟨h, fun _ => he⟩
  · split at h <;> omega

/-- Global optimality forces the nonincident cut, not just the cheapest chosen plan. -/
theorem best_iff (t) : path.Best t univ ↔
    path.On t univ ∧ rootCut t = {(0, 2)} ∧ path.work t = 465465 := by
  constructor
  · rintro ⟨ht, hmin⟩
    obtain ⟨u, hu, _, hw⟩ := root_cut_costs.2.1.1
    have h := (hmin u hu).trans_eq hw
    exact ⟨ht, (full_lower ht).2 h, le_antisymm h (full_lower ht).1⟩
  · rintro ⟨ht, _, hw⟩
    exact ⟨ht, fun u hu => hw.trans_le (full_lower hu).1⟩

/-- For either orientation, the multiplier of a singleton attachment is strictly above one. -/
theorem singleton_expansion : ∀ e ∈ path.edges,
    path.dim e ^ 2 < path.size {e.1} ∧ path.dim e ^ 2 < path.size {e.2} := by
  decide +kernel

/-- In a tree the branches at `v` are precisely the sets omitting `v` whose only
boundary edge meets `v`. Compare products instead of summing logarithms. -/
def Centroid (w : Fin 4 → ℚ) (v : Fin 4) : Prop :=
  ∀ A ∈ (univ : Finset (Fin 4)).powerset, v ∉ A → (path.boundary A).card = 1 →
    (∃ e ∈ path.boundary A, e.1 = v ∨ e.2 = v) →
    (∏ x ∈ A, w x) ≤ ∏ x ∈ univ \ A, w x

def opens (v : Fin 4) : ℚ := path.leg v

/-- The uniform substitute `oᵥ d^(deg(v)-2)`, including the inverse factor at leaves. -/
def uniform (d : ℕ) (v : Fin 4) : ℚ :=
  opens v * (d : ℚ) ^ (path.boundary {v}).card / (d : ℚ) ^ 2

def envelope (v : Fin 4) : ℚ :=
  (path.size {v} : ℚ) / (((path.boundary {v}).sup path.dim : ℕ) : ℚ) ^ 2

theorem centroids : ∀ w ∈ [opens, uniform 2, uniform 3, envelope],
    ∀ v, Centroid w v ↔ v = 1 := by
  simp only [Centroid, sdiff_eq_filter]
  decide +kernel

/-- None of the four unique centroids is incident to any optimal last bond. -/
theorem centroid_counterexample :
    path.Tree univ ∧ (∃ t, path.Best t univ) ∧
    ∀ w ∈ [opens, uniform 2, uniform 3, envelope], (∀ v, Centroid w v ↔ v = 1) ∧
      ∀ t, path.Best t univ → ∀ v, Centroid w v → ∀ e ∈ rootCut t, e.1 ≠ v ∧ e.2 ≠ v := by
  refine ⟨tree, path.exists_best tree.2, ?_⟩
  intro w hw
  refine ⟨centroids w hw, ?_⟩
  intro t ht v hv
  rw [((best_iff t).mp ht).2.1, (centroids w hw v).mp hv]
  decide +kernel

end JoinOrder.TTN.CentroidWitness
