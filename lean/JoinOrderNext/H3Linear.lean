import JoinOrderNext.H3Charges
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Fin

/-! # The first-order charge of a mask is its centered off-arm energy -/

namespace JoinOrder.H3.Input
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} (p : Input n)

private lemma hub_tail_sum (a : Arm) (x : ℚ) :
    (∑ b : Arm, hubPay b * (if a ≤ b then x else 0)) = hubTail a * x := by
  fin_cases a <;> norm_num [Fin.sum_univ_succ, hubPay, hubTail] <;> ring

/-- Each private switch discounts the remaining anchors on its arm, its terminal,
and all hub deliveries from that arm onward. -/
private lemma mandatory (z : Mask n) :
    (∑ j, p.mass (prior z j)) + (∑ a, p.M * p.mass (onArm z a)) +
        (∑ a, hubPay a * p.mass (hubPrior z a)) =
      ∑ j, if z j then p.x j * p.D j else 0 := by
  simp only [mass, prior, onArm, hubPrior, sum_filter, mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset Arm)), ← sum_add_distrib,
    sum_comm (s := (univ : Finset Arm)), ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  cases z j with
  | false => simp
  | true =>
    simp only [and_true, ite_true, hub_tail_sum, Fintype.sum_prod_type, ite_and]
    have tail : univ.filter (fun i : Fin n => j.1 < i) = Ioi j.1 := by ext; simp
    simp [mul_ite, ← sum_filter, tail, nsmul_eq_mul, D]
    ring

-- Split the adjusted payment at a switch into a row (later switches) and
-- a column (discounts from earlier switches). Both are indexed in key order.
private def rowCharge (z : Mask n) (j k : J n) : ℚ :=
  if z j then p.x j * ((if key j < key k then p.c k else 0) -
    (if key j < key k ∧ j.2 ≠ k.2 then p.c k else 0) / 2) else 0

private def colCharge (z : Mask n) (j k : J n) : ℚ :=
  if z k then p.c k * ((if key j < key k ∧ k.2 ≠ j.2 then p.x j else 0) / 2 +
    (if j.2 = k.2 ∧ j.1 < k.1 ∧ z j then p.x j else 0))
  else p.c k * ((if z j ∨ key k < key j then p.x j else 0) -
    (if key k < key j then p.x j else 0))

private lemma option_split (h : p.Bounds) (z : Mask n) (k : J n) :
    (if z k then p.c k * (p.d k - p.mass (prior z k))
     else -(p.c k * p.mass (unpaidPrior z k))) -
        (if z k then p.x k * p.D k else 0) + p.c k * p.xAfter k =
      (∑ j, p.rowCharge z k j) - ∑ j, p.colCharge z j k := by
  cases hz : z k with
  | false =>
    simp [rowCharge, colCharge, hz, mass, unpaidPrior, xAfter, sum_filter,
      ← mul_sum, sum_sub_distrib]
    ring
  | true =>
    have hc : p.c k ≠ 0 := by linarith [h.c k]
    simp only [rowCharge, colCharge, hz, ite_true, mass, prior, sum_filter,
      ← mul_sum, sum_add_distrib, sum_sub_distrib, ← sum_div, d, gamma, cAfter, offC, offX]
    field_simp
    ring

private lemma pair_eq (z : Mask n) (j k : J n) :
    p.rowCharge z j k - p.colCharge z j k =
      (if key j < key k ∧ j.2 ≠ k.2 then p.x j * p.c k * spin (z j) * spin (z k) else 0) / 4 -
      (if key j < key k ∧ j.2 ≠ k.2 then p.x j * p.c k else 0) / 4 := by
  unfold rowCharge colCharge
  rcases lt_trichotomy (key j) (key k) with lt | eq | gt
  · by_cases same : j.2 = k.2
    · have hi : j.1 < k.1 := by unfold key at lt; rw [same] at lt; omega
      simp [lt, lt.not_gt, same, hi, mul_ite, mul_comm]
    · cases z j <;> cases z k <;>
        simp [lt, lt.not_gt, same, Ne.symm same, spin] <;> ring
  · obtain rfl : j = k := by
      unfold key at eq
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    cases z j <;> simp
  · have hi : ¬ j.1 < k.1 := by unfold key at gt; omega
    simp [gt, gt.not_gt, hi]

/-- After centering, the entire mask dependence is one quarter of the spin energy. -/
theorem linear_eq [NeZero n] (p : Input n) (h : p.Bounds) (z : Mask n) :
    p.linear z = p.first + p.energy z / 4 := by
  have jobs := sum_congr (s₁ := univ) rfl fun k _ => p.option_split h z k
  have pairs := sum_congr (s₁ := univ) rfl fun j _ =>
    sum_congr (s₁ := univ) rfl fun k _ => p.pair_eq z j k
  simp only [sum_add_distrib, sum_sub_distrib] at jobs
  simp only [sum_sub_distrib, ← sum_div] at pairs
  rw [sum_comm (f := fun j k => p.colCharge z j k)] at pairs
  unfold linear first energy Q
  rw [sum_sub_distrib, sum_neg_distrib, sum_neg_distrib]
  linarith only [p.mandatory z, jobs, pairs]

end
end JoinOrder.H3.Input
