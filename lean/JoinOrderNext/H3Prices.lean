import JoinOrderNext.H3Inventory
import Mathlib.Algebra.BigOperators.Fin

/-! # Exact prices for arbitrary supports of the three-arm reduction

Split each active edge factor between its two ends. A vertex normally contributes its
local price instead of its base, and the next step cancels that price. A missing
predecessor leaves an uncancelled base-to-price ratio. This works even on disconnected
supports, so the low-price test needs no prior shape or connectivity assumption.
-/

namespace JoinOrder.H3.Input
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ}

private lemma prod_edges (f : E n → ℚ) : (∏ e, f e) =
    (∏ j, f (.anchor j)) * (∏ a, f (.term a)) * (∏ a, f (.del a)) *
      (∏ j, f (.u j)) * ∏ j, f (.v j) := by
  rw [← Equiv.prod_comp edgeEquiv.symm f]
  simp only [Fintype.prod_sum_type, edgeEquiv, Equiv.coe_fn_symm_mk, mul_assoc]

private lemma prod_vertices (f : V n → ℚ) : (∏ v, f v) =
    f .hub * (∏ j, f (.anchor j)) * (∏ a, f (.term a)) * (∏ a, f (.seed a)) *
      (∏ j, f (.u j)) * ∏ j, f (.v j) := by
  rw [← Equiv.prod_comp vertexEquiv f, Fintype.prod_option, prod_edges]
  simp only [vertexEquiv, Equiv.coe_fn_mk, mul_assoc]

variable [NeZero n]

/-- Index the axial links first by the arriving and then by the departing vertex. -/
private lemma shift_trunk (f : V n → V n → ℚ) :
    (∏ j : J n, f (prev j) (.anchor j)) * (∏ a : Arm, f (.anchor (last a)) (.term a)) =
      (∏ a : Arm, f (.seed a) (.anchor (0, a))) * ∏ j : J n, f (.anchor j) (nextV j) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type, Fin.prod_univ_succ,
      Fin.prod_univ_castSucc (fun i : Fin (m + 1) => ∏ a : Arm,
        f (.anchor (i, a)) (nextV (i, a))), mul_assoc]
    simp [prev, nextV, last, -mul_eq_mul_left_iff]
    rfl

variable (p : Input n)

/-- Each endpoint of the seed cherry requires the other. The hub requires only itself. -/
private def required : V n → V n
  | .hub => .hub
  | .seed a => .anchor (0, a)
  | .anchor j => prev j
  | .term a => .anchor (last a)
  | .u j => .anchor j
  | .v j => .u j

private lemma closed_iff (S : Support n) : Closed S ↔ ∀ v ∈ S, required v ∈ S := by
  constructor
  · intro hs v
    cases v with
    | hub => exact id
    | anchor j => exact hs.anchor j
    | seed a => exact hs.seed a
    | term a => exact hs.term a
    | u j => exact hs.u j
    | v j => exact hs.v j
  · exact fun need => ⟨fun j => need (.anchor j), fun a => need (.term a),
      fun j => need (.u j), fun j => need (.v j), fun a => need (.seed a)⟩

private def localPrice : V n → ℚ
  | .hub => 64
  | .seed _ => 1
  | .anchor j => p.price j
  | .term _ => p.M
  | .u j => p.c j - p.t j
  | .v j => p.t j

private def penalty (S : Support n) (v : V n) : ℚ :=
  if v ∈ S ∧ required v ∉ S then p.B / p.localPrice v else 1

private def credit (S : Support n) (v : V n) : ℚ :=
  if v ∈ S ∧ required v ∈ S then p.localPrice v / p.vertexBase v else 1

/-- The first trunk edge pays for its seed; later links cancel an anchor price. -/
private def axial (S : Support n) (x y : V n) : ℚ :=
  if x ∈ S ∧ y ∈ S then (match x with
    | .seed _ => p.B⁻¹
    | _ => (p.localPrice x)⁻¹) else 1

private def debit (S : Support n) : V n → ℚ
  | .anchor j => p.axial S (.anchor j) (nextV j)
  | .term a => if V.hub ∈ S ∧ V.term a ∈ S then mu a / p.M else 1
  | .u j => if V.u j ∈ S ∧ V.v j ∈ S then (p.c j - p.t j)⁻¹ else 1
  | _ => 1

private lemma split_edges (S : Support n) :
    (∏ e : E n, if Active e S then p.factor e else 1) =
      (∏ v, p.credit S v) * ∏ v, p.debit S v := by
  let weight (e : E n) := if e.left ∈ S ∧ e.right ∈ S then p.factor e else 1
  have active (e : E n) : (if Active e S then p.factor e else 1) = weight e :=
    ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  have ha (j : J n) : weight (.anchor j) =
      p.credit S (.anchor j) * p.axial S (prev j) (.anchor j) := by
    by_cases hz : j.1.val = 0 <;>
      simp only [weight, E.left, E.right, factor, prev, hz, credit, required, vertexBase,
        localPrice, axial, ite_true, ite_false] <;>
      simp [and_comm, div_eq_mul_inv, pow_two] <;>
      split_ifs <;> simp [mul_comm, mul_assoc]
  have ht (a : Arm) : weight (.term a) =
      p.credit S (.term a) * p.axial S (.anchor (last a)) (.term a) := by
    simp [weight, E.left, E.right, factor, credit, required, vertexBase, localPrice,
      axial, and_comm, div_eq_mul_inv]
    split_ifs <;> simp [mul_comm, mul_assoc]
  have hd (a : Arm) : weight (.del a) =
      p.debit S (.term a) := by simp [weight, E.left, E.right, factor, debit]
  have hu (j : J n) : weight (.u j) =
      p.credit S (.u j) := by
    simp [weight, E.left, E.right, factor, credit, required, vertexBase, localPrice, and_comm]
  have hv (j : J n) : weight (.v j) =
      p.credit S (.v j) * p.debit S (.u j) := by
    simp [weight, E.left, E.right, factor, credit, required, vertexBase, localPrice,
      debit, and_comm, div_eq_mul_inv]
    split_ifs <;> simp [mul_comm, mul_assoc]
  have hs (a : Arm) : p.axial S (.seed a) (.anchor (0, a)) = p.credit S (.seed a) := by
    simp [axial, credit, required, vertexBase, localPrice]
  have hh : p.credit S .hub = 1 := by norm_num [credit, required, localPrice, vertexBase]
  rw [prod_edges, prod_vertices, prod_vertices]
  simp only [active, ha, ht, hd, hu, hv, prod_mul_distrib]
  have he := shift_trunk (p.axial S)
  simp only [hs] at he
  simp only [debit, hh, prod_const_one, one_mul, mul_one]
  rw [mul_mul_mul_comm (∏ j : J n, p.credit S (.anchor j)) _ _ _, he]
  ac_rfl

omit [NeZero n] in
private lemma local_bounds (h : p.Bounds) (v : V n) :
    0 < p.localPrice v ∧ p.localPrice v ≤ p.M := by
  cases v with
  | hub => simp only [localPrice]; constructor <;> linarith [h.m]
  | seed => simp only [localPrice]; constructor <;> linarith [h.m]
  | term => simp only [localPrice]; constructor <;> linarith [h.m]
  | anchor j => simp only [localPrice]; constructor <;> linarith [h.m, h.price j]
  | v j => simp only [localPrice]; constructor <;> linarith [h.m, h.t j]
  | u j =>
    have hX : 0 ≤ p.X := sum_nonneg fun k _ => le_trans (by norm_num) (h.x k)
    have hc : p.c j ≤ p.C :=
      single_le_sum (f := p.c) (fun k _ => le_trans (by norm_num) (h.c k)) (mem_univ j)
    simp only [localPrice]
    constructor <;> linarith [h.total, h.m, h.t j, h.c j, Nat.cast_nonneg (α := ℚ) n]

omit [NeZero n] in
private lemma base_pos (h : p.Bounds) : 0 < p.B := by
  have hm : 0 < p.M := by linarith [h.m]
  unfold B
  positivity

private def nominal (S : Support n) (v : V n) : ℚ :=
  if v ∈ S then p.localPrice v else 1

private lemma collect_bases (h : p.Bounds) (S : Support n) :
    (∏ v ∈ S, p.vertexBase v) * (∏ v, p.credit S v) =
      (∏ v, p.nominal S v) * ∏ v, p.penalty S v := by
  have hs : (∏ v ∈ S, p.vertexBase v) = ∏ v, if v ∈ S then p.vertexBase v else 1 := by
    rw [← prod_filter]
    simp
  rw [hs, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun v _ => ?_
  by_cases hv : v ∈ S
  · by_cases hr : required v ∈ S
    · have hb : p.vertexBase v ≠ 0 := by
        unfold vertexBase
        split
        · norm_num
        · exact (p.base_pos h).ne'
      simp [credit, nominal, penalty, hv, hr, mul_div_cancel₀ _ hb]
    · have hn : v ≠ .hub := by rintro rfl; exact hr hv
      simp [credit, nominal, penalty, hv, hr, vertexBase, hn,
        mul_div_cancel₀ _ (p.local_bounds h v).1.ne']
  · simp [credit, nominal, penalty, hv]

omit [NeZero n] in
private lemma collect_boundary (h : p.Bounds) (S : Support n) :
    (∏ v, p.nominal S v) * (∏ v, p.debit S v) =
      p.boundary S * p.scale (Completed S) * p.partialPay S := by
  have ha (j : J n) : p.nominal S (.anchor j) * p.debit S (.anchor j) =
      if V.anchor j ∈ S ∧ nextV j ∉ S then p.price j else 1 := by
    have hn : p.price j ≠ 0 := (p.local_bounds h (.anchor j)).1.ne'
    by_cases hj : V.anchor j ∈ S <;> by_cases hs : nextV j ∈ S <;>
      simp [nominal, localPrice, debit, axial, hj, hs, hn]
  have ht (a : Arm) : p.nominal S (.term a) * p.debit S (.term a) =
      if V.term a ∈ S then (if V.hub ∈ S then mu a else p.M) else 1 := by
    have hm : p.M ≠ 0 := (p.local_bounds h (.term a)).1.ne'
    by_cases ht : V.term a ∈ S <;> by_cases hh : V.hub ∈ S <;>
      simp [nominal, localPrice, debit, ht, hh, mul_div_cancel₀ _ hm]
  have hu (j : J n) : p.nominal S (.u j) * p.debit S (.u j) =
      if V.u j ∈ S ∧ V.v j ∉ S then p.c j - p.t j else 1 := by
    have hn : p.c j - p.t j ≠ 0 := (p.local_bounds h (.u j)).1.ne'
    by_cases hu : V.u j ∈ S <;> by_cases hv : V.v j ∈ S <;>
      simp [nominal, localPrice, debit, hu, hv, hn]
  rw [← prod_mul_distrib, prod_vertices]
  simp only [ha, ht, hu, boundary, scale, Completed, prod_filter, partialPay]
  simp only [nominal, localPrice, debit, mul_one, ite_self, prod_const_one]
  ac_rfl

/-- Exact factorization, without requiring the support to be cheap or closed. -/
private lemma card_eq (h : p.Bounds) (S : Support n) :
    p.problem.card S = (p.boundary S * p.scale (Completed S) * p.partialPay S) *
      ∏ v, p.penalty S v := by
  dsimp only [problem]
  rw [p.split_edges, ← mul_assoc, p.collect_bases h, mul_right_comm, p.collect_boundary h]

omit [NeZero n] in
private lemma boundary_lb (h : p.Bounds) (S : Support n) : 1 ≤ p.boundary S := by
  unfold boundary
  rw [mul_right_comm]
  apply one_le_mul_of_one_le_of_one_le
  · by_cases hh : V.hub ∈ S
    · simp only [hh, ite_true]
      have hμ (a : Arm) : 0 ≤ mu a ∧ mu a ≤ 1 := by
        unfold mu
        split_ifs <;> norm_num
      calc
        (1 : ℚ) = 64 * ∏ a : Arm, mu a := by norm_num [Fin.prod_univ_three, mu]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (prod_le_prod₀ (fun a _ => (hμ a).1) (fun a _ => by split; exact le_rfl; exact (hμ a).2))
          (by norm_num)
    · simp only [hh, ite_false, one_mul]
      apply one_le_prod₀
      intro a _
      split <;> linarith [h.m]
  · apply one_le_prod₀
    intro j _
    split
    · exact (h.price j).1.le
    · exact le_rfl

omit [NeZero n] in
private lemma normal_lb (h : p.Bounds) (hp : p.Products) (S : Support n) :
    1 / 2 ≤ p.boundary S * p.scale (Completed S) * p.partialPay S := by
  have hs : 1 / 2 ≤ p.scale (Completed S) := by linarith [hp.lower (Completed S), h.tiny]
  have hb := p.boundary_lb h S
  have hu : 1 ≤ p.partialPay S := by
    apply one_le_prod₀
    intro j _
    split <;> linarith [h.c j, h.t j]
  have h0 : 0 ≤ p.scale (Completed S) := le_trans (by norm_num) hs
  exact hs.trans ((le_mul_of_one_le_left h0 hb).trans
    (le_mul_of_one_le_right (mul_nonneg (le_trans zero_le_one hb) h0) hu))

omit [NeZero n] in
private lemma ratio_lb (h : p.Bounds) (v : V n) : 8 * p.M ≤ p.B / p.localPrice v := by
  have hm : 1 ≤ p.M := by linarith [h.m]
  have hv := p.local_bounds h v
  refine le_trans (b := p.B / p.M) ?_ (div_le_div_of_nonneg_left (p.base_pos h).le hv.1 hv.2)
  rw [le_div_iff₀ (lt_of_lt_of_le zero_lt_one hm)]
  unfold B
  nlinarith [sq_nonneg p.M, pow_le_pow_right₀ hm (show 2 ≤ 4 by decide)]

/-- The factorized physical cardinality detects non-prefix supports. On closed supports
only the frontier prices, completed switches and unfinished first steps survive. -/
theorem prices (h : p.Bounds) (hp : p.Products) : p.Prices := by
  have hpen (S : Support n) (v : V n) : 1 ≤ p.penalty S v := by
    unfold penalty
    split
    · exact le_trans (by linarith [h.m]) (p.ratio_lb h v)
    · exact le_rfl
  constructor
  · intro S
    rw [p.card_eq h]
    exact mul_nonneg (le_trans (by norm_num) (p.normal_lb h hp S))
      (le_trans zero_le_one (one_le_prod₀ fun v _ => hpen S v))
  · intro S hS
    apply (closed_iff S).mpr
    intro v hv
    by_contra hr
    have hv8 : 8 * p.M ≤ p.penalty S v := by
      simpa [penalty, hv, hr] using p.ratio_lb h v
    have hall : 8 * p.M ≤ ∏ w, p.penalty S w := by
      rw [← mul_prod_erase _ _ (mem_univ v)]
      exact hv8.trans (le_mul_of_one_le_right (le_trans zero_le_one (hpen S v))
        (one_le_prod₀ fun w _ => hpen S w))
    have hn := p.normal_lb h hp S
    apply (not_le_of_gt hS)
    rw [p.card_eq h]
    calc
      4 * p.M = 1 / 2 * (8 * p.M) := by ring
      _ ≤ _ := mul_le_mul hn hall (by linarith [h.m]) (le_trans (by norm_num) hn)
  · intro S hS
    have need := (closed_iff S).mp hS
    have he (v : V n) : p.penalty S v = 1 :=
      ite_eq_right fun h => h.2 (need v h.1)
    rw [p.card_eq h]
    simp [he]

end
end JoinOrder.H3.Input
