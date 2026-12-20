module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Contracting spiders: start-time lock and uniform rounding error

An arm has excess proportional to two moments of its unfinished prefixes.
After subtracting an order-independent baseline, the separator has a unique
best integer start with an inverse-polynomial penalty for every other start.
The final product bound applies *before* selecting the optimal tree.
-/

namespace JoinOrder.Wave13.Lock

open Finset

def penalty (L : ℚ) (r t : ℕ) : ℚ :=
  (1 - 1 / L) ^ t * (r - (L - 1 / 2) - t : ℚ)

/-- `unfinished` and `allSteps` are local positive step indices; the usual arm
uses `1..p-1` and `1..p`. Their shape is immaterial once the moments hold. -/
theorem arm_excess (unfinished allSteps : Finset ℕ) (u : ℕ → ℚ) (L H e ε : ℚ)
    (r t : ℕ)
    (mass : ∑ k ∈ unfinished, u k = (∑ k ∈ allSteps, (1 - 1 / L) ^ k) - e)
    (time : ∑ k ∈ unfinished, (k : ℚ) * u k =
      (∑ k ∈ allSteps, (k : ℚ) * (1 - 1 / L) ^ k) + e * (H + r - (L - 1 / 2))) :
    ε * (1 - 1 / L) ^ t * (∑ k ∈ unfinished, (H + t + k) * u k) =
      ε * (∑ k ∈ allSteps, (H + t + k) * (1 - 1 / L) ^ (t + k)) +
        ε * e * penalty L r t := by
  have expand (s : Finset ℕ) (f : ℕ → ℚ) :
      ∑ k ∈ s, (H + t + k) * f k =
        (H + t) * (∑ k ∈ s, f k) + ∑ k ∈ s, (k : ℚ) * f k := by
    simp_rw [add_mul (H + (t : ℚ))]
    rw [sum_add_distrib, mul_sum]
  have shift : ∑ k ∈ allSteps, (H + t + k) * (1 - 1 / L) ^ (t + k) =
      (1 - 1 / L) ^ t * (∑ k ∈ allSteps, (H + t + k) * (1 - 1 / L) ^ k) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    rw [pow_add]
    ring
  rw [shift, expand unfinished u, mass, time, expand allSteps (fun k => (1 - 1 / L) ^ k)]
  unfold penalty
  ring

theorem penalty_step {L : ℚ} (hL : 0 < L) (r t : ℕ) :
    penalty L r (t + 1) - penalty L r t =
      (1 - 1 / L) ^ t * ((t : ℚ) - r + 1 / 2) / L := by
  unfold penalty
  rw [pow_succ, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

private theorem base_nonneg {L : ℚ} (hL : 1 ≤ L) : 0 ≤ 1 - 1 / L :=
  sub_nonneg.mpr (div_le_one_of_le₀ hL (by linarith))

private theorem half_power {L : ℚ} (hL : 1 ≤ L) {t : ℕ} (ht : 2 * (t : ℚ) ≤ L) :
    (1 : ℚ) / 2 ≤ (1 - 1 / L) ^ t := by
  have hp : 0 < L := by linarith
  have h := one_add_mul_le_pow (show -2 ≤ -(1 / L) by linarith [base_nonneg hL]) t
  rw [← sub_eq_add_neg] at h
  apply le_trans _ h
  field_simp
  linarith

/-- Even starts beyond the job horizon cannot beat the prescribed one. -/
theorem start_gap {L : ℚ} (hL : 1 ≤ L) {r t : ℕ} (hr : 2 * (r : ℚ) ≤ L) (hne : t ≠ r) :
    penalty L r r + 1 / (4 * L) ≤ penalty L r t := by
  have hp : 0 < L := by linarith
  have qp (k : ℕ) := pow_nonneg (base_nonneg hL) k
  rcases lt_or_gt_of_ne hne with h | h
  · cases r with
    | zero => omega
    | succ r =>
      have hnear : penalty L (r + 1) (r + 1) + 1 / (4 * L) ≤ penalty L (r + 1) r := by
        have step := penalty_step hp (r + 1) r
        rw [Nat.cast_add, Nat.cast_one] at step hr
        have hl := half_power hL (t := r) (by linarith)
        field_simp at step hl ⊢
        linarith
      refine hnear.trans (Nat.decreasingInduction'
        (P := fun k => penalty L (r + 1) r ≤ penalty L (r + 1) k) ?_ (by omega : t ≤ r) le_rfl)
      intro k hk _ ih
      have diff : (k : ℚ) - ↑(r + 1) + 1 / 2 ≤ 0 := by
        have le : (k : ℚ) + 1 ≤ r := by exact_mod_cast hk
        push_cast
        linarith
      have dec := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (qp k) diff) hp.le
      rw [← penalty_step hp] at dec
      exact ih.trans (sub_nonpos.mp dec)
  · have hnear : penalty L r r + 1 / (4 * L) ≤ penalty L r (r + 1) := by
      have step := penalty_step hp r r
      have hl := half_power hL hr
      field_simp at step hl ⊢
      linarith
    refine hnear.trans ?_
    have hrt : r + 1 ≤ t := h
    clear h hne
    induction t, hrt using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have diff : 0 ≤ (k : ℚ) - r + 1 / 2 := by
        have le : (r : ℚ) ≤ k := by exact_mod_cast Nat.le_of_succ_le hk
        linarith
      have inc := div_nonneg (mul_nonneg (qp k) diff) hp.le
      rw [← penalty_step hp] at inc
      exact ih.trans (sub_nonneg.mp inc)

/-- Rounding each factor in `[0,1]` down by at most `δ` costs at most `δ`
per edge, not a relative error with a small denominator. -/
theorem product_loss {E : Type*} (s : Finset E) (f g : E → ℚ) {δ : ℚ} (hδ : 0 ≤ δ)
    (h : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ f i ∧ f i ≤ 1 ∧ f i - g i ≤ δ) :
    (∏ i ∈ s, f i) - (∏ i ∈ s, g i) ≤ s.card * δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨_, hgf, hf, he⟩ := h a (mem_insert_self ..)
    have hs := fun i hi => h i (mem_insert_of_mem hi)
    have nonneg := prod_nonneg (s := s) (f := g) fun i hi => (hs i hi).1
    have bound := prod_le_one₀ (s := s) (f := g) (fun i hi => (hs i hi).1)
      fun i hi => (hs i hi).2.1.trans (hs i hi).2.2.1
    rw [prod_insert ha, prod_insert ha, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    have ha0 := (h a (mem_insert_self ..)).1.trans hgf
    have first := (mul_le_mul_of_nonneg_left (ih hs) ha0).trans
      (mul_le_mul_of_nonneg_right hf (mul_nonneg (Nat.cast_nonneg _) hδ))
    have second := (mul_le_mul_of_nonneg_right he nonneg).trans
      (mul_le_mul_of_nonneg_left bound hδ)
    linarith

/-- The ceiling applies to all candidate trees simultaneously, so no
knowledge of the optimum on either side of rounding is necessary. -/
theorem work_loss {I E : Type*} (nodes : Finset I) (edges : I → Finset E)
    (m : I → ℚ) (f g : E → ℚ) (n : ℕ) {δ : ℚ} (hδ : 0 ≤ δ)
    (hnodes : nodes.card ≤ n)
    (hs : ∀ i ∈ nodes, 0 ≤ m i ∧ m i ≤ n ∧ (edges i).card ≤ n)
    (h : ∀ j, 0 ≤ g j ∧ g j ≤ f j ∧ f j ≤ 1 ∧ f j - g j ≤ δ) :
    (∑ i ∈ nodes, m i * ∏ j ∈ edges i, f j) - (∑ i ∈ nodes, m i * ∏ j ∈ edges i, g j) ≤
      (n : ℚ) ^ 3 * δ := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ _i ∈ nodes, (n : ℚ) * (n * δ) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hm0, hm, he⟩ := hs i hi
      rw [← mul_sub]
      have edgeBound := (product_loss (edges i) f g hδ (fun j _ => h j)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) hδ)
      exact (mul_le_mul_of_nonneg_left edgeBound hm0).trans
        (mul_le_mul_of_nonneg_right hm (mul_nonneg (Nat.cast_nonneg _) hδ))
    _ ≤ (n : ℚ) * (n * (n * δ)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnodes) (by positivity)
    _ = _ := by ring

end JoinOrder.Wave13.Lock
