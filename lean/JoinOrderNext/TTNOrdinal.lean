import JoinOrderNext.TTNBasic
import Mathlib.Basic.Real.Basic

/-!
# An ordinal obstruction on five tensors

An additive charge for each internal support, even chosen for this particular
network, cannot preserve every strict comparison of full contraction plans.
The obstruction concerns the order of plans, not just their minimizers.
-/

namespace JoinOrder.TTN

open Finset JoinTree

/-- Sum an arbitrary real table over the internal supports, including the root. -/
noncomputable def supportScore {V : Type} [DecidableEq V] (C : Finset V → ℝ) : JoinTree V → ℝ
  | .leaf _ => 0
  | .join l r => supportScore C l + supportScore C r + C (l.leafSet ∪ r.leafSet)

namespace OrdinalWitness

/-- The path `A-2-B-2-C-3-D-2-E`, with open products `(2,2,1,2,5)`. -/
def path : Network (Fin 5) where
  edges := {(0, 1), (1, 2), (2, 3), (3, 4)}
  leg v := if v = 2 then 1 else if v = 4 then 5 else 2
  dim e := if e = (2, 3) then 3 else 2
  leg_pos := by decide
  dim_pos := by intro e; split <;> decide

private def p₁ : JoinTree (Fin 5) :=
  join (leaf 0) (join (join (leaf 1) (join (leaf 2) (leaf 3))) (leaf 4))
private def q₁ : JoinTree (Fin 5) :=
  join (leaf 0) (join (leaf 1) (join (join (leaf 2) (leaf 3)) (leaf 4)))
private def p₂ : JoinTree (Fin 5) :=
  join (join (join (leaf 0) (join (leaf 1) (leaf 2))) (leaf 3)) (leaf 4)
private def q₂ : JoinTree (Fin 5) :=
  join (join (leaf 0) (join (join (leaf 1) (leaf 2)) (leaf 3))) (leaf 4)
private def p₃ : JoinTree (Fin 5) :=
  join (join (join (leaf 0) (leaf 1)) (leaf 2)) (join (leaf 3) (leaf 4))
private def q₃ : JoinTree (Fin 5) :=
  join (join (leaf 0) (leaf 1)) (join (leaf 2) (join (leaf 3) (leaf 4)))

private theorem feasible :
    path.On p₁ univ ∧ path.On q₁ univ ∧ path.On p₂ univ ∧ path.On q₂ univ ∧
    path.On p₃ univ ∧ path.On q₃ univ := by
  simp only [p₁, q₁, p₂, q₂, p₃, q₃, Network.On, Network.Valid]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private theorem bills :
    path.work p₁ = 216 ∧ path.work q₁ = 224 ∧ path.work p₂ = 176 ∧ path.work q₂ = 184 ∧
    path.work p₃ = 220 ∧ path.work q₃ = 216 := by
  decide +kernel

/-- The forced strict inequalities would give `C(BCD) < C(CDE) < C(ABC) < C(BCD)`. -/
theorem ordinal_no_go : path.Tree univ ∧
    ¬ ∃ C : Finset (Fin 5) → ℝ, ∀ p q, path.On p univ → path.On q univ →
      path.work p < path.work q → supportScore C p < supportScore C q := by
  obtain ⟨hp₁, hq₁, hp₂, hq₂, hp₃, hq₃⟩ := feasible
  refine ⟨⟨by decide +kernel, p₁, hp₁⟩, ?_⟩
  rintro ⟨C, h⟩
  obtain ⟨a, b, c, d, e, f⟩ := bills
  have h₁ := h _ _ hp₁ hq₁ (by rw [a, b]; decide)
  have h₂ := h _ _ hp₂ hq₂ (by rw [c, d]; decide)
  have h₃ := h _ _ hq₃ hp₃ (by rw [f, e]; decide)
  simp only [p₁, q₁, p₂, q₂, p₃, q₃, supportScore, leafSet_leaf, leafSet_join,
    union_assoc, zero_add, add_zero] at h₁ h₂ h₃
  linarith only [h₁, h₂, h₃]

end OrdinalWitness
end JoinOrder.TTN
