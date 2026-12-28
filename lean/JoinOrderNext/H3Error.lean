import JoinOrderNext.H3Charges

/-! # Uniform first-order error of the three-arm charges -/

namespace JoinOrder.H3.Input
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ}

/-- On insertion of a switch, the error increases by its scaled weight times the lost scale. -/
private theorem scale_remainder (p : Input n) (h : p.Bounds) (upper : ∀ s, p.scale s ≤ 1)
    (s : Finset (J n)) :
    0 ≤ p.scale s - (1 - p.eps * p.mass s) ∧
    p.scale s - (1 - p.eps * p.mass s) ≤ (p.eps * p.mass s)^2 / 2 := by
  induction s using Finset.induction_on with
  | empty => simp [scale, mass]
  | @insert j s hj ih =>
    have hy := mul_nonneg h.eps.le (zero_le_one.trans (h.x j))
    have hinc : p.scale (insert j s) - (1 - p.eps * p.mass (insert j s)) =
        p.scale s - (1 - p.eps * p.mass s) + p.eps * p.x j * (1 - p.scale s) := by
      simp only [scale, mass, prod_insert hj, sum_insert hj, t]
      ring
    rw [hinc]
    refine ⟨add_nonneg ih.1 (mul_nonneg hy (sub_nonneg.mpr (upper s))), ?_⟩
    have hloss : 1 - p.scale s ≤ p.eps * p.mass s := by linarith only [ih.1]
    rw [show p.mass (insert j s) = p.x j + p.mass s from sum_insert hj]
    linarith only [ih.2, mul_le_mul_of_nonneg_left hloss hy, sq_nonneg (p.eps * p.x j)]

variable [NeZero n] (p : Input n)

private theorem total_x_pos (h : p.Bounds) : 0 < p.X :=
  sum_pos (fun j _ => zero_lt_one.trans_le (h.x j)) univ_nonempty

/-- All switch products contract monotonically and have a uniform quadratic remainder. -/
theorem products (h : p.Bounds) : p.Products := by
  have ht (j : J n) : 0 ≤ p.t j := le_trans (by norm_num) (h.t j).1.le
  have upper (s : Finset (J n)) : p.scale s ≤ 1 :=
    prod_le_one₀ (fun j _ => ht j) (fun j _ => (h.t j).2.le)
  have hx (j : J n) : 0 ≤ p.x j := zero_le_one.trans (h.x j)
  have hmass (s : Finset (J n)) : p.eps * p.mass s ≤ p.eps * p.X :=
    mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (fun j _ _ => hx j)) h.eps.le
  have hr := p.scale_remainder h upper
  refine ⟨fun s => ?_, upper, fun s t hst => ?_, fun s => ⟨(hr s).1, ?_⟩⟩
  · exact (sub_le_sub_left (hmass s) 1).trans (sub_nonneg.mp (hr s).1)
  · exact prod_le_prod_of_subset_of_le_one₀ hst (fun j _ => ht j) (fun j _ _ => (h.t j).2.le)
  · have h0 : 0 ≤ p.mass s := sum_nonneg fun j _ => hx j
    have hs := (sq_le_sq₀ (mul_nonneg h.eps.le h0) (mul_pos h.eps (p.total_x_pos h)).le).mpr
      (hmass s)
    linarith only [(hr s).2, hs, sq_nonneg (p.eps * p.X)]

/-! Group charges by their constant and linear coefficients before estimating the total. -/

private def Approx (ε y a b r : ℚ) : Prop := |y - (a + ε * b)| ≤ r

private theorem Approx.add {ε y a b r y' a' b' r' : ℚ} (h : Approx ε y a b r)
    (h' : Approx ε y' a' b' r') : Approx ε (y + y') (a + a') (b + b') (r + r') := by
  unfold Approx at *
  rw [show y + y' - (a + a' + ε * (b + b')) =
    y - (a + ε * b) + (y' - (a' + ε * b')) by ring]
  exact (abs_add_le _ _).trans (add_le_add h h')

private theorem Approx.mul {ε y a b r c : ℚ} (h : Approx ε y a b r) (hc : 0 ≤ c) :
    Approx ε (c * y) (c * a) (c * b) (c * r) := by
  unfold Approx at *
  rw [show c * y - (c * a + ε * (c * b)) = c * (y - (a + ε * b)) by ring,
    abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left h hc

private theorem Approx.sum {ι : Type} [Fintype ι] {ε : ℚ} {y a b r : ι → ℚ}
    (h : ∀ i, Approx ε (y i) (a i) (b i) (r i)) :
    Approx ε (∑ i, y i) (∑ i, a i) (∑ i, b i) (∑ i, r i) := by
  unfold Approx at *
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => h i)

omit [NeZero n] in
/-- Price times scale incurs the product error and a loss on the linear price term. -/
private theorem price_error (h : p.Bounds) (hp : p.Products) (s : Finset (J n))
    (d : ℚ) (hd : 0 ≤ d) (hd' : d ≤ 2 * p.X * p.M) :
    Approx p.eps ((1 + p.eps * d) * p.scale s) 1 (d - p.mass s)
      ((1 + 2 * p.M) * (p.eps * p.X)^2) := by
  have h0 := mul_nonneg h.eps.le hd
  have hloss : 1 - p.scale s ≤ p.eps * p.X := by linarith only [hp.lower s]
  have hlo := mul_nonneg h0 (sub_nonneg.mpr (hp.upper s))
  have hprice := mul_le_mul_of_nonneg_left hd' h.eps.le
  have hhi := mul_le_mul hprice hloss (sub_nonneg.mpr (hp.upper s)) (h0.trans hprice)
  apply abs_le.mpr
  constructor <;> linarith only [hlo, hhi, (hp.error s).1, (hp.error s).2,
    sq_nonneg (p.eps * p.X)]

private theorem direct_error (h : p.Bounds) (hp : p.Products) (z : Mask n) :
    Approx p.eps (p.direct z) p.base (p.linear z)
      ((p.base + 2 * p.M * (3 * n + p.C)) * (p.eps * p.X)^2) := by
  let R := (p.eps * p.X)^2
  let T := (1 + 2 * p.M) * R
  have hm : 0 < p.M := by linarith only [h.m]
  have hx := p.total_x_pos h
  have scaleOnly (s : Finset (J n)) : Approx p.eps (p.scale s) 1 (-p.mass s) R := by
    unfold Approx
    rw [mul_neg, ← sub_eq_add_neg, abs_of_nonneg (hp.error s).1]
    exact (hp.error s).2
  have ha (j : J n) : Approx p.eps (p.anchorPay z j) 1 (p.d j - p.mass (prior z j))
      (1 * T) := by
    rw [one_mul]
    exact p.price_error h hp _ _ (h.d j).1.le (h.d j).2
  have ht (a : Arm) : Approx p.eps (p.termPay z a) p.M (-(p.M * p.mass (onArm z a)))
      (p.M * R) := by
    simpa only [termPay, mul_one, mul_neg] using (scaleOnly (onArm z a)).mul hm.le
  have hd (a : Arm) : Approx p.eps (p.deliveryPay z a) (hubPay a)
      (-(hubPay a * p.mass (hubPrior z a))) (hubPay a * R) := by
    have hh : 0 ≤ hubPay a := by unfold hubPay; split_ifs <;> norm_num
    simpa only [deliveryPay, mul_one, mul_neg] using (scaleOnly (hubPrior z a)).mul hh
  have ho (j : J n) : Approx p.eps (p.optionPay z j) (p.c j)
      (if z j then p.c j * (p.d j - p.mass (prior z j))
       else -(p.c j * p.mass (unpaidPrior z j))) (p.c j * T) := by
    have hc : 0 ≤ p.c j := le_trans (by norm_num) (h.c j)
    unfold optionPay
    split
    · simpa only [one_mul, mul_one] using (ha j).mul hc
    · have hdefer := p.price_error h hp (unpaidPrior z j) 0 le_rfl (by positivity)
      simpa only [mul_zero, add_zero, one_mul, zero_sub, mul_one, mul_neg] using hdefer.mul hc
  have hall := (((Approx.sum ha).add (Approx.sum ht)).add (Approx.sum hd)).add (Approx.sum ho)
  have hj : (∑ _ : J n, (1 : ℚ)) = 3 * n := by simp [J, Arm, Fintype.card_prod, mul_comm]
  have htM : (∑ _ : Arm, p.M) = 3 * p.M := by simp [Arm]
  have hhub : (∑ a : Arm, hubPay a) = 11 := by
    rw [show (univ : Finset Arm) = {0, 1, 2} by decide]
    norm_num [hubPay]
  simp only [← sum_mul, hj, htM, hhub] at hall
  rw [show (p.base + 2 * p.M * (3 * n + p.C)) * (p.eps * p.X)^2 =
    3 * n * T + 3 * p.M * R + 11 * R + p.C * T by unfold base T R; ring]
  exact hall

/-- The uniform remainder is below half the gap to the comparison threshold. -/
theorem error_bound (h : p.Bounds) (hp : p.Products) (z : Mask n) :
    |p.direct z - (p.base + p.eps * p.linear z)| < p.eps / 56 := by
  have hm : 1 ≤ p.M := by linarith only [h.m]
  have hm0 := zero_lt_one.trans_le hm
  have hx := p.total_x_pos h
  have hc : 0 ≤ p.C := sum_nonneg fun j _ => le_trans (by norm_num) (h.c j)
  have hxm : p.X ≤ p.M := by linarith only [h.total, hm, hc, Nat.cast_nonneg (α := ℚ) n]
  have hb : p.base ≤ 5 * p.M := by unfold base; linarith only [h.total, hm, hx]
  refine lt_of_le_of_lt (p.direct_error h hp z) ?_
  calc
    _ = p.eps^2 * p.X * (p.base * p.X + 2 * p.M * (p.X * (3 * n + p.C))) := by ring
    _ ≤ p.eps^2 * p.M * (5 * p.M * p.M + 2 * p.M * p.M) := by
      have hb0 : 0 ≤ p.base := by unfold base; positivity
      gcongr
      exact h.small
    _ = 7 * p.eps^2 * p.M^3 := by ring
    _ ≤ 7 * p.eps^2 * p.M^4 := by gcongr; norm_num
    _ = (7 / 10000) * p.eps := by unfold eps; field_simp
    _ < p.eps / 56 := by linarith only [h.eps]

end
end JoinOrder.H3.Input
