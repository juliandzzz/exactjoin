module

public import JoinOrderNext.H2Chain
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section

/-! # Rational integration of the positive-stage slope comparison

Use a shared supporting pair at `x` to compare the increment of `g` on the
next mesh interval with that of `f` on the previous one. These shifted
increments telescope; only two endpoint slopes enter the error term. In
particular neither a finite slope set nor real continuity is needed.
-/

namespace JoinOrder.H2

/-- A common choice of upper supporting slopes at each rational parameter. -/
def OrderedSlopes (t : ℚ) (f g : ℚ → ℚ) : Prop :=
  ∀ x : ℚ, 0 ≤ x → x ≤ 1 → ∃ a b : ℚ, b ≤ t * a ∧
    (∀ y : ℚ, 0 ≤ y → y ≤ 1 → f y ≤ f x + a * (y - x)) ∧
    (∀ y : ℚ, 0 ≤ y → y ≤ 1 → g y ≤ g x + b * (y - x))

variable {t : ℚ} {f g : ℚ → ℚ}

private theorem shifted (ht : 0 ≤ t) (h : OrderedSlopes t f g) {δ : ℚ} (hd : 0 ≤ δ)
    (k : ℕ) (hk : ((k : ℚ) + 1) * δ ≤ 1) :
    g (((k : ℚ) + 1) * δ) - g δ ≤ t * (f ((k : ℚ) * δ) - f 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ] at hk ⊢
    have hp : 0 ≤ (k : ℚ) * δ := mul_nonneg (Nat.cast_nonneg _) hd
    have hx : ((k : ℚ) + 1) * δ ≤ 1 := by linarith only [hk, hd]
    obtain ⟨a, b, hab, hf, hg⟩ := h _ (by linarith only [hp, hd]) hx
    have left := hf _ hp (by linarith only [hx, hd])
    have right := hg _ (by linarith only [hp, hd]) hk
    linarith only [ih hx, right, mul_le_mul_of_nonneg_left left ht,
      mul_le_mul_of_nonneg_right hab hd]

/-- Integrate a pointwise normalized comparison of supergradients using only
rational arithmetic and the Archimedean property of the rationals. -/
theorem slope_integral (ht : 0 ≤ t) (h : OrderedSlopes t f g) :
    g 1 - g 0 ≤ t * (f 1 - f 0) := by
  obtain ⟨_, b, _, _, hg⟩ := h 0 le_rfl zero_le_one
  obtain ⟨a, _, _, hf, _⟩ := h 1 zero_le_one le_rfl
  by_contra! gap
  let D := g 1 - g 0 - t * (f 1 - f 0)
  have pos : 0 < D := sub_pos.mpr gap
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - t * a) / D)
  let δ : ℚ := 1 / ((n : ℚ) + 1)
  have den : 0 < (n : ℚ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have hd : 0 ≤ δ := (one_div_pos.mpr den).le
  have endpt : ((n : ℚ) + 1) * δ = 1 := mul_div_cancel₀ _ den.ne'
  have hnδ : 0 ≤ (n : ℚ) * δ := mul_nonneg (Nat.cast_nonneg _) hd
  have mid := shifted ht h hd n endpt.le
  rw [endpt] at mid
  have first := hg δ hd (by linarith only [endpt, hnδ])
  have last := hf _ hnδ (by linarith only [endpt, hd])
  have err : (b - t * a) * δ < D := by
    rw [show (b - t * a) * δ = (b - t * a) / ((n : ℚ) + 1) by
      unfold δ; rw [← mul_div_assoc, mul_one]]
    exact (div_lt_iff₀ den).mpr (by linarith only [(div_lt_iff₀ pos).mp hn, pos])
  have mesh : (n : ℚ) * δ - 1 = -δ := by linarith only [endpt]
  rw [mesh] at last
  unfold D at err
  linarith only [err, mid, first, mul_le_mul_of_nonneg_left last ht]

variable {d : Chain.Data} {F : Chain.Mask → ℚ}

/-- Lift the integration lemma to the four endpoints of every feasible square. -/
theorem slope_square_of_supports
    (h : ∀ ⦃A : Chain.Mask⦄ ⦃i j : ℕ⦄, i < j → i ∉ A → j ∉ A →
      d.Ideal A → d.Ideal (insert i A) → d.Ideal (insert j A) → d.Ideal (insert i (insert j A)) →
      ∃ f g : ℚ → ℚ, f 0 = F A ∧ f 1 = F (insert j A) ∧ g 0 = F (insert i A) ∧
        g 1 = F (insert i (insert j A)) ∧
        OrderedSlopes (d.t i) f g) : d.Squares F := by
  intro A i j hij ni nj ha hi hj hijA
  obtain ⟨f, g, f0, f1, g0, g1, law⟩ := h hij ni nj ha hi hj hijA
  have pos := d.pos i (Finset.mem_range.mp (hi.bound (Finset.mem_insert_self ..)))
  simpa only [f0, f1, g0, g1] using slope_integral pos.le law

/-- Finite-slope interface. The stronger lemma shows finiteness is unnecessary. -/
theorem slope_square
    (h : ∀ ⦃A : Chain.Mask⦄ ⦃i j : ℕ⦄, i < j → i ∉ A → j ∉ A →
      d.Ideal A → d.Ideal (insert i A) → d.Ideal (insert j A) → d.Ideal (insert i (insert j A)) →
      ∃ f g : ℚ → ℚ, f 0 = F A ∧ f 1 = F (insert j A) ∧ g 0 = F (insert i A) ∧
        g 1 = F (insert i (insert j A)) ∧
        ∃ S : Finset ℚ, ∀ x : ℚ, 0 ≤ x → x ≤ 1 →
          ∃ a b : ℚ, a ∈ S ∧ b ∈ S ∧ b ≤ d.t i * a ∧
            (∀ y : ℚ, 0 ≤ y → y ≤ 1 → f y ≤ f x + a * (y - x)) ∧
            (∀ y : ℚ, 0 ≤ y → y ≤ 1 → g y ≤ g x + b * (y - x))) : d.Squares F := by
  apply slope_square_of_supports
  intro A i j hij ni nj ha hi hj hijA
  obtain ⟨f, g, f0, f1, g0, g1, law⟩ := h hij ni nj ha hi hj hijA
  obtain ⟨_, slopes⟩ := law
  refine ⟨f, g, f0, f1, g0, g1, ?_⟩
  intro x hx hx1
  obtain ⟨a, b, _, _, cert⟩ := slopes x hx hx1
  exact ⟨a, b, cert⟩

/-- Lower envelopes of two arbitrary (possibly infinite) affine families. At a
tie only one pair of active lines with the right slope comparison is required. -/
theorem affine_min_square {ι κ : Type*}
    (h : ∀ ⦃A : Chain.Mask⦄ ⦃i j : ℕ⦄, i < j → i ∉ A → j ∉ A →
      d.Ideal A → d.Ideal (insert i A) → d.Ideal (insert j A) → d.Ideal (insert i (insert j A)) →
      ∃ f g : ℚ → ℚ, f 0 = F A ∧ f 1 = F (insert j A) ∧ g 0 = F (insert i A) ∧
        g 1 = F (insert i (insert j A)) ∧
        ∃ (c a : ι → ℚ) (e b : κ → ℚ),
          (∀ k y, 0 ≤ y → y ≤ 1 → f y ≤ c k + a k * y) ∧
          (∀ l y, 0 ≤ y → y ≤ 1 → g y ≤ e l + b l * y) ∧
          ∀ x : ℚ, 0 ≤ x → x ≤ 1 → ∃ k l, f x = c k + a k * x ∧
            g x = e l + b l * x ∧ b l ≤ d.t i * a k) : d.Squares F := by
  apply slope_square_of_supports
  intro A i j hij ni nj ha hi hj hijA
  obtain ⟨f, g, f0, f1, g0, g1, law⟩ := h hij ni nj ha hi hj hijA
  obtain ⟨c, a, e, b, hf, hg, active⟩ := law
  refine ⟨f, g, f0, f1, g0, g1, ?_⟩
  intro x hx hx1
  obtain ⟨k, l, fk, gl, le⟩ := active x hx hx1
  refine ⟨a k, b l, le, ?_, ?_⟩
  · intro y hy hy1
    linarith only [hf k y hy hy1, fk]
  · intro y hy hy1
    linarith only [hg l y hy hy1, gl]

/-- The affine pre-cost is modular in the deformed coordinates. -/
theorem Chain.Data.Squares.add_form (sq : d.Squares F) (g : d.Form) :
    d.Squares (fun A => F A + g (d.vertex A)) := by
  simpa using sq.residual (-g)

end JoinOrder.H2
