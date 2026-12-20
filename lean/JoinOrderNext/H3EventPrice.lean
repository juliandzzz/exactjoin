import JoinOrderNext.H3Sites
import Mathlib.Algebra.BigOperators.Fin

/-! # Lower bounds on individual edge charges

An unfinished job contributes its full first multiplier. Even a split job
can be billed at the time of its second edge after erasing itself from the
completed set. The only necessary slack is for deliveries before that time. -/

namespace JoinOrder.H3
open Finset
open scoped Classical
noncomputable section

namespace Input
variable {n : ℕ} {p : Input n}

private theorem single_factor {ι : Type} [Fintype ι] (f : ι → ℚ) (hf : ∀ i, 1 ≤ f i) (j : ι) :
    f j ≤ ∏ i, f i := by
  rw [← prod_erase_mul _ f (mem_univ j)]
  exact le_mul_of_one_le_left (by linarith [hf j]) (one_le_prod₀ fun i _ => hf i)

theorem Bounds.first_mult_lb (h : p.Bounds) (j : J n) : 49 ≤ p.c j - p.t j := by
  linarith [h.c j, (h.t j).2]

private theorem Bounds.partial (h : p.Bounds) (S : Support n) : 1 ≤ p.partialPay S := by
  refine one_le_prod₀ fun j _ => ?_
  split <;> linarith [h.first_mult_lb j]

theorem Bounds.opened (h : p.Bounds) {S : Support n} {j : J n}
    (hu : V.u j ∈ S) (hv : V.v j ∉ S) : p.c j - p.t j ≤ p.partialPay S := by
  let f (k : J n) := if V.u k ∈ S ∧ V.v k ∉ S then p.c k - p.t k else 1
  have hf : ∀ i, 1 ≤ f i := by
    intro i
    unfold f
    split <;> linarith [h.first_mult_lb i]
  have hj : f j = p.c j - p.t j := ite_eq_left ⟨hu, hv⟩
  exact hj ▸ single_factor f hf j

private def tips (p : Input n) (S : Support n) (j : J n) : ℚ :=
  if V.anchor j ∈ S ∧ nextV j ∉ S then p.price j else 1

private def ends (p : Input n) (S : Support n) (a : Arm) : ℚ :=
  if V.term a ∈ S then p.M else 1

private theorem tips_lb (h : p.Bounds) (S : Support n) (j : J n) : 1 ≤ tips p S j := by
  unfold tips
  split <;> linarith [(h.price j).1]

private theorem ends_lb (h : p.Bounds) (S : Support n) (a : Arm) : 1 ≤ ends p S a := by
  unfold ends
  split <;> linarith [h.m]

private theorem off_eq {S : Support n} (hh : V.hub ∉ S) :
    p.boundary S = (∏ j, tips p S j) * ∏ a, ends p S a := by
  simp only [boundary, tips, ends, ite_eq_right hh, one_mul]

theorem Bounds.tip (h : p.Bounds) {S : Support n} {j : J n} (hh : V.hub ∉ S)
    (ha : V.anchor j ∈ S) (hn : nextV j ∉ S) : p.price j ≤ p.boundary S := by
  rw [off_eq hh]
  have he : tips p S j = p.price j := ite_eq_left ⟨ha, hn⟩
  have hj := single_factor _ (tips_lb h S) j
  rw [he] at hj
  exact hj.trans (le_mul_of_one_le_right (by linarith [(h.price j).1])
    (one_le_prod₀ fun a _ => ends_lb h S a))

theorem Bounds.terminal (h : p.Bounds) {S : Support n} {a : Arm} (hh : V.hub ∉ S)
    (ha : V.term a ∈ S) : p.M ≤ p.boundary S := by
  rw [off_eq hh]
  have he : ends p S a = p.M := ite_eq_left ha
  have hj := single_factor _ (ends_lb h S) a
  rw [he] at hj
  exact hj.trans (le_mul_of_one_le_left (by linarith [h.m])
    (one_le_prod₀ fun i _ => tips_lb h S i))

theorem Bounds.delivered (h : p.Bounds) {S : Support n} (hh : V.hub ∈ S) :
    64 * ∏ a ∈ Delivered S, mu a ≤ p.boundary S := by
  simp only [boundary, hh, ↓reduceIte, Delivered, prod_filter]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num)
    (one_le_prod₀ fun j _ => tips_lb h S j)) (prod_nonneg fun a _ => by
      split
      · fin_cases a <;> norm_num [mu]
      · norm_num)

private theorem delivered_lb (S : Support n) :
    1 ≤ 64 * ∏ a ∈ Delivered S, mu a ∧
      ((∀ a, V.term a ∈ S) ∨ 2 ≤ 64 * ∏ a ∈ Delivered S, mu a) := by
  simp only [Delivered, prod_filter, Fin.prod_univ_three]
  by_cases a : V.term 0 ∈ S <;> by_cases b : V.term 1 ∈ S <;> by_cases c : V.term 2 ∈ S <;>
    norm_num [mu, a, b, c]
  intro d
  fin_cases d <;> assumption

theorem Bounds.base_lb (h : p.Bounds) (S : Support n) : 1 ≤ p.boundary S := by
  by_cases hh : V.hub ∈ S
  · exact (delivered_lb S).1.trans (h.delivered hh)
  rw [off_eq hh]
  exact one_le_mul_of_one_le_of_one_le (one_le_prod₀ fun j _ => tips_lb h S j)
    (one_le_prod₀ fun a _ => ends_lb h S a)

theorem Bounds.early (h : p.Bounds) {S : Support n} {a : Arm} (hh : V.hub ∈ S)
    (ha : V.term a ∉ S) : 2 ≤ p.boundary S := by
  rcases (delivered_lb S).2 with all | hb
  · exact False.elim (ha (all a))
  · exact hb.trans (h.delivered hh)

theorem Products.lb (hp : p.Products) (h : p.Bounds) (U : Finset (J n)) :
    99 / 100 ≤ p.scale U := by linarith [hp.lower U, h.tiny]

theorem Products.nn (hp : p.Products) (h : p.Bounds) (U : Finset (J n)) :
    0 ≤ p.scale U := by linarith [hp.lb h U]

variable [NeZero n]

theorem Bounds.card_lb (h : p.Bounds) (hp : p.Products) (pr : p.Prices) (S : Support n)
    (hc : Closed S) : p.boundary S * p.scale (Completed S) ≤ p.problem.card S := by
  rw [pr.formula S hc]
  exact le_mul_of_one_le_right
    (mul_nonneg (by linarith [h.base_lb S]) (hp.nn h _)) (h.partial S)

/-- Any event with an open job already costs more than all three baseline hub joins. -/
theorem Bounds.open_lb (h : p.Bounds) (hp : p.Products) (pr : p.Prices) {S : Support n}
    (hc : Closed S) {j : J n} (hu : V.u j ∈ S) (hv : V.v j ∉ S) : 11 ≤ p.problem.card S := by
  rw [pr.formula S hc]
  have hx : 49 ≤ p.partialPay S := (h.first_mult_lb j).trans (h.opened hu hv)
  have hb : (99 / 100 : ℚ) ≤ p.boundary S * p.scale (Completed S) :=
    (hp.lb h _).trans (le_mul_of_one_le_left (hp.nn h _) (h.base_lb S))
  nlinarith

end Input

end
end JoinOrder.H3
