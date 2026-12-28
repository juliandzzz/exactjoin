import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith

/-!
# Normalized spider objective

The split arms are `A`; `suffix i` is the product over split tips later than `i`,
and `bill` is the total off-hub work divided by the normalization factor.
Only bounds on these last two inputs matter for the gap, independently of order.
-/

namespace JoinOrder.TTN.Spider

open Finset

variable {I : Type*} [Fintype I]

/-- Normalized work of the three rank groups and the off-hub cherries. -/
def normalizedCost (u c suffix : I → ℚ) (bill : ℚ) (A : Finset I) : ℚ :=
  let X := ∏ i ∈ A, (1 + u i)
  let R := ∏ i ∈ A, (1 - u i)
  let P := ∏ i, (1 + u i) / (1 - u i)
  (X - 1) + (P * R - X) / 2 + P * (∑ i ∈ A, u i / c i * suffix i) + bill

/-- Divide the strict decision threshold by the same normalization factor. -/
def normalizedThreshold (u : I → ℚ) (ε : ℚ) (T : ℕ) : ℚ :=
  ((∏ i, (1 + u i) / (1 - u i)) - 1) / 2 + ε ^ 2 * (1 / 4 - (T : ℚ) ^ 2 / 2)

variable {u : I → ℚ}

theorem mass_bounds (hu : ∀ i, 0 ≤ u i) (A : Finset I) :
    0 ≤ ∑ i ∈ A, u i ∧ (∑ i ∈ A, u i) ≤ ∑ i, u i :=
  ⟨sum_nonneg (fun i _ => hu i),
    sum_le_sum_of_subset_of_nonneg (subset_univ A) fun i _ _ => hu i⟩

/-- Linear approximations to both products with one-sided quadratic errors. -/
theorem first_order_products (hu : ∀ i, 0 ≤ u i) (ht : (∑ i, u i) ≤ 1 / 1000)
    (A : Finset I) :
    let s := ∑ i ∈ A, u i
    let X := ∏ i ∈ A, (1 + u i)
    let R := ∏ i ∈ A, (1 - u i)
    1 + s ≤ X ∧ X ≤ 1 + s + s ^ 2 ∧ 1 - s ≤ R ∧ R ≤ 1 - s + s ^ 2 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    dsimp only at ih ⊢
    rw [sum_insert hi, prod_insert hi, prod_insert hi]
    obtain ⟨hX, hX', hR, hR'⟩ := ih
    obtain ⟨hs, hst⟩ := mass_bounds hu A
    have h1 : 0 ≤ 1 + u i := by linarith [hu i]
    have h2 : 0 ≤ 1 - u i := by
      have hi' := single_le_sum (f := u) (fun j _ => hu j) (mem_univ i)
      linarith
    have his := mul_nonneg (hu i) hs
    have his' := mul_nonneg (hu i) (sq_nonneg (∑ j ∈ A, u j))
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith only [mul_le_mul_of_nonneg_left hX h1, his]
    · have hsmall : (∑ j ∈ A, u j) ≤ 1 := by linarith
      linarith only [mul_le_mul_of_nonneg_left hX' h1, sq_nonneg (u i),
        mul_le_mul_of_nonneg_left hsmall his]
    · linarith only [mul_le_mul_of_nonneg_left hR h2, his]
    · linarith only [mul_le_mul_of_nonneg_left hR' h2, sq_nonneg (u i), his, his']

/-- Every tip suffix is an arbitrary subset for purposes of the gap estimate. -/
theorem suffix_bounds (hu : ∀ i, 0 ≤ u i) (ht : (∑ i, u i) ≤ 1 / 1000)
    (S : Finset I) :
    1 - (∑ j, u j) ≤ (∏ i ∈ S, (1 - u i)) ∧ (∏ i ∈ S, (1 - u i)) ≤ 1 := by
  obtain ⟨_, _, hR, hR'⟩ := first_order_products hu ht S
  obtain ⟨hs, hst⟩ := mass_bounds hu S
  have hsmall : (∑ j ∈ S, u j) ≤ 1 := by linarith
  exact ⟨by linarith, by linarith [mul_le_mul_of_nonneg_left hsmall hs]⟩

end JoinOrder.TTN.Spider
