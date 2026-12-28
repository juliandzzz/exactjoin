import JoinOrderNext.H3EventPrice

/-! # The entire normal family lies in the same affordable-matching window. -/

namespace JoinOrder.H3
open Finset
open scoped Classical
noncomputable section

namespace Input
variable {n : ℕ} (p : Input n)

private theorem weight_le (h : p.Bounds) : p.W ≤ p.X := by
  unfold W X
  rw [Fintype.sum_prod_type]
  apply sum_le_sum
  intro i _
  apply le_trans _ (single_le_sum (f := fun a => p.x (i, a))
    (fun a _ => show 0 ≤ p.x (i, a) by linarith [h.x (i, a)]) (mem_univ 0))
  simp only [x, ite_true, le_add_iff_nonneg_left]
  unfold L W
  positivity

theorem hub_window (h : p.Bounds) (hp : p.Products) (z : Mask n) :
    0 ≤ ∑ a, p.deliveryPay z a ∧ (∑ a, p.deliveryPay z a) ≤ 11 := by
  have hpos (a) : 0 ≤ hubPay a := by fin_cases a <;> norm_num [hubPay]
  constructor
  · exact sum_nonneg fun a _ => mul_nonneg (hpos a) (hp.nn h _)
  · calc
      _ ≤ ∑ a, hubPay a := sum_le_sum fun a _ =>
        mul_le_of_le_one_right (hpos a) (hp.upper _)
      _ = 11 := by norm_num [Fin.sum_univ_three, hubPay]

theorem direct_window (h : p.Bounds) (hp : p.Products) (z : Mask n) :
    29 * p.M / 10 ≤ p.direct z ∧ p.direct z < 4 * p.M := by
  have hm : 0 ≤ p.M := by linarith [h.m]
  have xa : 0 ≤ p.X := (show 0 ≤ p.W by unfold W; positivity).trans (p.weight_le h)
  have pa (j) : 0 ≤ p.anchorPay z j ∧ p.anchorPay z j ≤ 2 := by
    have hj : 0 ≤ p.price j := by linarith [(h.price j).1]
    exact ⟨mul_nonneg hj (hp.nn h _),
      (mul_le_of_le_one_right hj (hp.upper _)).trans (h.price j).2.le⟩
  have a₀ : 0 ≤ ∑ j, p.anchorPay z j := sum_nonneg fun j _ => (pa j).1
  have a₁ : (∑ j, p.anchorPay z j) ≤ 6 * (n : ℚ) := by
    calc
      _ ≤ ∑ _j : J n, (2:ℚ) := sum_le_sum fun j _ => (pa j).2
      _ = _ := by simp [J, Arm, Fintype.card_prod]; ring
  have b₀ : 29 * p.M / 10 ≤ ∑ a, p.termPay z a := by
    calc
      _ ≤ ∑ _a : Arm, p.M * (99 / 100) := by simp [Arm]; linarith
      _ ≤ _ := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hp.lb h _) hm
  have b₁ : (∑ a, p.termPay z a) ≤ 3 * p.M := by
    calc
      _ ≤ ∑ _a : Arm, p.M := sum_le_sum fun a _ => mul_le_of_le_one_right hm (hp.upper _)
      _ = _ := by simp [Arm]
  have opt (j) : 0 ≤ p.optionPay z j ∧ p.optionPay z j ≤ 2 * p.c j := by
    have hc : 0 ≤ p.c j := by linarith [h.c j]
    rw [mul_comm 2, optionPay]
    split
    · exact ⟨mul_nonneg hc (pa j).1, mul_le_mul_of_nonneg_left (pa j).2 hc⟩
    · exact ⟨mul_nonneg hc (hp.nn h _),
        mul_le_mul_of_nonneg_left ((hp.upper _).trans (by norm_num)) hc⟩
  have d₀ : 0 ≤ ∑ j, p.optionPay z j := sum_nonneg fun j _ => (opt j).1
  have d₁ : (∑ j, p.optionPay z j) ≤ 2 * p.C := by
    unfold C
    rw [mul_sum]
    exact sum_le_sum fun j _ => (opt j).2
  obtain ⟨c₀, c₁⟩ := p.hub_window h hp z
  unfold direct
  constructor <;> linarith [h.total]

/-- The gap estimate formulated relative to a common center. -/
def Calibrated : Prop := ∀ z,
  |p.direct z - (p.center + p.eps * (p.energy z - p.target) / 4)| < p.eps / 56

theorem cap_window (h : p.Bounds) (hp : p.Products) (cal : p.Calibrated)
    (one : p.energy (lock fun _ => true) = p.target + 2 * p.W ^ 2 / 7) :
    2 * p.M < p.cap ∧ p.cap < 4 * p.M := by
  have hw : 0 ≤ p.W := by unfold W; positivity
  have hc : 0 ≤ p.C := sum_nonneg fun j _ => by linarith [h.c j]
  have hwM : p.W ≤ p.M := by linarith [p.weight_le h, h.total, h.m, Nat.cast_nonneg (α := ℚ) n]
  have hmw : p.eps * p.W^2 ≤ 1 := by
    have hm : 0 < p.M := by linarith [h.m]
    rw [eps, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hm₂ : 1 ≤ p.M^2 := by nlinarith [h.m]
    nlinarith [sq_le_sq₀ hw hm.le |>.mpr hwM, sq_nonneg (p.M^2 - 1)]
  have he : p.eps ≤ 1 := by
    rw [eps, div_le_iff₀ (show 0 < 10000 * p.M^4 by have := h.m; positivity)]
    have : 1 ≤ p.M^4 := one_le_pow₀ (by linarith [h.m])
    linarith
  let z : Mask n := lock fun _ => true
  obtain ⟨h₁, h₂⟩ := abs_lt.mp (cal z)
  change p.energy z = _ at one
  rw [one] at h₁ h₂
  obtain ⟨hl, hu⟩ := p.direct_window h hp z
  unfold cap
  constructor
  · linarith [h.m]
  · -- The all-positive reference can have imbalance one, never smaller.
    have hw₁ : 1 ≤ p.W := by
      let i : Fin n := ⟨0, p.nonempty⟩
      exact le_trans (show (1 : ℚ) ≤ p.w i by exact_mod_cast p.pos i)
        (single_le_sum (f := fun i => (p.w i : ℚ)) (fun _ _ => by positivity) (mem_univ _))
    have hh := mul_le_mul_of_nonneg_left (show 1 ≤ p.W ^ 2 by nlinarith) h.eps.le
    linarith [h.eps]

end Input

end
end JoinOrder.H3
