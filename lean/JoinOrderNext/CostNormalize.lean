import JoinOrderNext.CostBasic
import JoinOrderNext.CostCocycle

/-!
# Normalization from state-independent endpoint differences

Symmetry makes the defect in composing two endpoint charges independent of the
starting point. Splitting that cocycle gives edge prices. The remaining charges
compose exactly, so their differences to a common small endpoint give vertex prices.
-/

namespace JoinOrder.CostEquivalence
noncomputable section

namespace Normalization

variable {cap : Bool} {c : LocalCost} {J : ℚ → Prop} {x y f g k : ℚ}

private def U (c : LocalCost) (x y : ℚ) : ℝ := c x y (x*y)

private def charge (c : LocalCost) (f x : ℚ) : ℝ := c x 1 (f*x) - c (f*x) 1 (f*x)

private theorem charge_eq (h : ConstantDiff cap c J) (hf : Factor cap f)
    (hx : 0 < x) (hy : 0 < y) (hj : J (f*x)) :
    c x y (f*x*y) = U c (f*x) y + charge c f x := by
  have hp := mul_pos hf.1 hx
  have hx' : Step cap x (f*x) := ⟨hx, hp, fun b => mul_le_of_le_one_left hx.le (hf.2 b)⟩
  have hdiff := h x (f*x) (f*x) y 1 hx' ⟨hp, hp, fun _ => le_rfl⟩ hj hy one_pos
  rw [mul_one] at hdiff
  unfold U charge
  linear_combination hdiff

private theorem move_factor (hs : SymmetricCost c) (h : ConstantDiff cap c J)
    (hf : Factor cap f) (hx : 0 < x) (hy : 0 < y) (hjx : J (f*x)) (hjy : J (f*y)) :
    U c (f*x) y + charge c f x = U c x (f*y) + charge c f y := by
  rw [← charge_eq h hf hx hy hjx, hs, mul_right_comm, charge_eq h hf hy hx hjy]
  unfold U
  rw [hs, mul_comm (f*y)]

private def defect (c : LocalCost) (f g x : ℚ) : ℝ :=
  charge c (f*g) x - charge c f (g*x) - charge c g x

-- Transferring fg at once or in two stages compares the defects at unrelated points.
private theorem defect_swap (hs : SymmetricCost c) (h : ConstantDiff cap c J)
    (hf : Factor cap f) (hg : Factor cap g) (hx : 0 < x) (hy : 0 < y)
    (hx₁ : J (g*x)) (hx₂ : J (f*(g*x))) (hy₁ : J (f*y)) (hy₂ : J (g*(f*y))) :
    defect c f g x = defect c g f y := by
  have hfg := move_factor hs h (Factor.mul hf hg) hx hy
    (by rwa [mul_assoc]) (by rwa [mul_comm f g, mul_assoc])
  rw [mul_assoc f g x, show f*g*y = g*(f*y) by ring] at hfg
  have hfx := move_factor hs h hf (mul_pos hg.1 hx) hy hx₂ hy₁
  have hgy := move_factor hs h hg hx (mul_pos hf.1 hy) hx₁ hy₂
  unfold defect
  rw [mul_comm g f]
  linear_combination hfg - hfx - hgy

-- A single point at which three successive rescalings all land below one.
private def probe (f g k : ℚ) : ℚ := 1 / (k + g*k + f*(g*k))

private theorem probe_valid (hJ : ∀ p : ℚ, 0 < p → p < 1 → J p)
    (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) :
    0 < probe f g k ∧ J (k * probe f g k) ∧ J (g*(k * probe f g k)) ∧
      J (f*(g*(k * probe f g k))) := by
  have hgk := mul_pos hg hk
  have hfgk := mul_pos hf hgk
  have hsum : 0 < k + g*k + f*(g*k) := by positivity
  unfold probe
  rw [← mul_assoc g k, ← mul_assoc f (g*k)]
  refine ⟨one_div_pos.mpr hsum, ?_, ?_, ?_⟩ <;>
    apply hJ _ (by positivity) <;> rw [mul_one_div, div_lt_one hsum] <;> linarith

private theorem split_charge (hs : SymmetricCost c)
    (hJ : ∀ p : ℚ, 0 < p → p < 1 → J p) (h : ConstantDiff cap c J) :
    ∃ E : ℚ → ℝ, E 1 = 0 ∧ ∀ {f g x}, Factor cap f → Factor cap g →
      0 < x → J (g*x) → J (f*(g*x)) → E (f*g) = E f + E g + defect c f g x := by
  let d (f g : ℚ) := defect c g f (probe 1 g f)
  have hd {f g x} (hf : Factor cap f) (hg : Factor cap g) (hx : 0 < x)
      (hx₁ : J (g*x)) (hx₂ : J (f*(g*x))) : defect c f g x = d f g := by
    obtain ⟨hy, hy₁, hy₂, _⟩ := probe_valid hJ one_pos hg.1 hf.1
    exact defect_swap hs h hf hg hx hy hx₁ hx₂ hy₁ hy₂
  have h1 {f} (_hf : Factor cap f) : d 1 f = 0 := by simp [d, defect, charge]
  have hsymm {f g} (hf : Factor cap f) (hg : Factor cap g) : d f g = d g f := by
    obtain ⟨hy, hy₁, hy₂, _⟩ := probe_valid hJ one_pos hg.1 hf.1
    exact hd hg hf hy hy₁ hy₂
  have hassoc {f g k} (hf : Factor cap f) (hg : Factor cap g) (hk : Factor cap k) :
      d f g + d (f*g) k = d g k + d f (g*k) := by
    obtain ⟨hx, hx₁, hx₂, hx₃⟩ := probe_valid hJ hf.1 hg.1 hk.1
    rw [← hd hf hg (mul_pos hk.1 hx) hx₂ hx₃,
      ← hd (Factor.mul hf hg) hk hx hx₁ (by rwa [mul_assoc]),
      ← hd hg hk hx hx₁ hx₂,
      ← hd hf (Factor.mul hg hk) hx (by rwa [mul_assoc]) (by rwa [mul_assoc g k])]
    simp only [defect, mul_assoc]
    ring
  obtain ⟨E, hE, hsplit⟩ := split_cocycle d h1 hsymm hassoc
  refine ⟨E, hE, ?_⟩
  intro f g x hf hg hx hx₁ hx₂
  rw [hd hf hg hx hx₁ hx₂, hsplit hf hg]

private theorem ratio_factor {p : ℚ} (h : Step cap x p) : Factor cap (p/x) :=
  ⟨div_pos h.2.1 h.1, fun b => (div_le_one h.1).mpr (h.2.2 b)⟩

private def adjusted (c : LocalCost) (E : ℚ → ℝ) (x p : ℚ) : ℝ :=
  charge c (p/x) x - E (p/x)

private theorem adjusted_additive (hs : SymmetricCost c)
    (hJ : ∀ p : ℚ, 0 < p → p < 1 → J p) (h : ConstantDiff cap c J) :
    ∃ E : ℚ → ℝ, E 1 = 0 ∧ ∀ {x p q}, Step cap x p → Step cap p q → J p → J q →
      adjusted c E x q = adjusted c E x p + adjusted c E p q := by
  obtain ⟨E, hE, hsplit⟩ := split_charge hs hJ h
  refine ⟨E, hE, ?_⟩
  intro x p q hxp hpq hp hq
  have he := hsplit (ratio_factor hpq) (ratio_factor hxp) hxp.1
    (by rwa [div_mul_cancel₀ _ hxp.1.ne'])
    (by rwa [div_mul_cancel₀ _ hxp.1.ne', div_mul_cancel₀ _ hpq.1.ne'])
  unfold defect at he
  rw [div_mul_div_cancel₀ hpq.1.ne', div_mul_cancel₀ _ hxp.1.ne'] at he
  unfold adjusted
  linear_combination -he

-- Compare each start to 1 using any common small endpoint. Shrinking the endpoint
-- adds exactly the same charge to both paths, even when the cap is active.
private theorem potential_of_additive (hJ : ∀ p : ℚ, 0 < p → p < 1 → J p)
    {A : ℚ → ℚ → ℝ} (hadd : ∀ {x p q}, Step cap x p → Step cap p q → J p → J q →
      A x q = A x p + A p q) :
    ∃ P : ℚ → ℝ, ∀ {x p}, Step cap x p → J p → A x p = P x - P p := by
  let t (x : ℚ) := min x (1/2)
  let P (x : ℚ) := A x (t x) - A 1 (t x)
  have ht {x} (hx : 0 < x) : 0 < t x ∧ t x ≤ x ∧ t x < 1 :=
    ⟨lt_min hx (by norm_num), min_le_left _ _, (min_le_right _ _).trans_lt (by norm_num)⟩
  have shrink {x q} (hx : 0 < x) (hq : 0 < q) (hqx : q ≤ t x) : P x = A x q - A 1 q := by
    obtain ⟨htx, htxle, htx1⟩ := ht hx
    have htq : Step cap (t x) q := ⟨htx, hq, fun _ => hqx⟩
    have hj := hJ _ htx htx1
    have hjq := hJ _ hq (hqx.trans_lt htx1)
    have hxq := hadd ⟨hx, htx, fun _ => htxle⟩ htq hj hjq
    have h1q := hadd ⟨one_pos, htx, fun _ => htx1.le⟩ htq hj hjq
    unfold P
    linear_combination h1q - hxq
  refine ⟨P, ?_⟩
  intro x p hxp hp
  obtain ⟨htp, htp_le, htp_lt⟩ := ht hxp.2.1
  have hq := lt_min (ht hxp.1).1 htp
  have hqp := min_le_right (t x) (t p)
  have hpq : Step cap p (min (t x) (t p)) := ⟨hxp.2.1, hq, fun _ => hqp.trans htp_le⟩
  rw [shrink hxp.1 hq (min_le_left _ _), shrink hxp.2.1 hq hqp]
  linear_combination -hadd hxp hpq hp (hJ _ hq (hqp.trans_lt htp_lt))

end Normalization

open Normalization in
/-- State-independent endpoint differences can be removed by vertex and edge prices. -/
theorem normalize_of_constantDiff {cap : Bool} {c : LocalCost} {J : ℚ → Prop}
    (hs : SymmetricCost c) (hJ : ∀ p : ℚ, 0 < p → p < 1 → J p) (h : ConstantDiff cap c J) :
    ∃ P E : ℚ → ℝ, Normalized cap (normalize c P E) J := by
  obtain ⟨E, hE, hadd⟩ := adjusted_additive hs hJ h
  obtain ⟨P, hP⟩ := potential_of_additive hJ hadd
  refine ⟨P, E, ?_⟩
  intro x p y hxp hp hy
  have hc := charge_eq h (ratio_factor hxp) hxp.1 hy (by rwa [div_mul_cancel₀ _ hxp.1.ne'])
  rw [div_mul_cancel₀ _ hxp.1.ne'] at hc
  have ha := hP hxp hp
  unfold adjusted at ha
  unfold U at hc
  unfold normalize gauge
  rw [mul_div_mul_right _ _ hy.ne', div_self (mul_pos hxp.2.1 hy).ne', hE]
  linear_combination hc + ha

end
end JoinOrder.CostEquivalence
