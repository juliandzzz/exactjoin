module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Single-step monotonicity on the positive rational quadrant

After a bilinear correction, a negative job is a minimum of two rescaled
copies of the old value. Supermodularity survives this step. The only case
where the rescalings reverse the order of the two arguments uses affine
supports in the first coordinate, not interpolation on a continuous polytope. -/

namespace JoinOrder.H2.Envelope

def Super (F : ℚ → ℚ → ℚ) : Prop :=
  ∀ ⦃x u y v⦄, 0 < x → x ≤ u → 0 < y → y ≤ v →
    F x v + F u y ≤ F x y + F u v

def Supports (F : ℚ → ℚ → ℚ) : Prop :=
  ∀ ⦃x y⦄, 0 < x → 0 < y → ∃ m, ∀ u, 0 < u → F u y ≤ F x y + m * (u - x)

variable {F : ℚ → ℚ → ℚ} {t s x u y v : ℚ}

theorem Super.flip (h : Super F) : Super (fun x y => F y x) := by
  intro x u y v hx hxu hy hyv
  exact (add_comm _ _).le.trans (h hy hyv hx hxu)

theorem Super.addMixed (h : Super F) {d : ℚ} (hd : 0 ≤ d) :
    Super (fun x y => F x y + d*x*y) := by
  intro x u y v hx hxu hy hyv
  linarith only [h hx hxu hy hyv,
    mul_nonneg (mul_nonneg hd (sub_nonneg.mpr hxu)) (sub_nonneg.mpr hyv)]

/-- A left-step minimum in coordinates with the current rank correction. -/
def stepMin (t s : ℚ) (F : ℚ → ℚ → ℚ) (x y : ℚ) : ℚ :=
  min (F (t*x) y + s*x) (F x y)

private theorem oppositeBounds (sp : Supports F) (ht : 0 < t) (ht1 : t < 1)
    (hx : 0 < x) (hxu : x ≤ u) (hy : 0 < y) (hv : 0 < v)
    (lo : F x y ≤ F (t*x) y + s*x) (hi : F (t*u) v + s*u ≤ F u v) :
    F u y + F (t*x) v ≤ F x y + F (t*u) v + s * (u-x) := by
  obtain ⟨m, hm⟩ := sp hx hy
  obtain ⟨n, hn⟩ := sp (mul_pos ht (hx.trans_le hxu)) hv
  have mlo : m * (1-t) ≤ s := by
    apply le_of_mul_le_mul_right _ hx
    linarith only [lo, hm _ (mul_pos ht hx)]
  have nhi : s ≤ n * (1-t) := by
    apply le_of_mul_le_mul_right _ (hx.trans_le hxu)
    linarith only [hi, hn _ (hx.trans_le hxu)]
  have mn : m ≤ n := le_of_mul_le_mul_right (mlo.trans nhi) (sub_pos.mpr ht1)
  have h : m - n*t ≤ s := by linarith only [mlo, mul_le_mul_of_nonneg_right mn ht.le]
  linarith only [hm _ (hx.trans_le hxu), hn _ (mul_pos ht hx),
    mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hxu)]

/-- With deferral at ties, larger own or smaller opposite cardinality
preserves deferral. -/
theorem Super.post (h : Super F) (sp : Supports F) (ht : 0 < t) (ht1 : t < 1)
    (hx : 0 < x) (hxu : x ≤ u) (hy : 0 < y) (hyv : y ≤ v)
    (lo : F x v ≤ F (t*x) v + s*x) : F u y ≤ F (t*u) y + s*u := by
  have lo' : F x y ≤ F (t*x) y + s*x := by
    linarith only [lo, h (mul_pos ht hx) (mul_le_of_le_one_left hx.le ht1.le) hy hyv]
  by_contra! hi
  linarith only [oppositeBounds sp ht ht1 hx hxu hy hy lo' hi.le, lo', hi]

theorem Super.step (h : Super F) (sp : Supports F) (ht : 0 < t) (ht1 : t < 1)
    (s : ℚ) : Super (stepMin t s F) := by
  intro x u y v hx hxu hy hyv
  unfold stepMin
  rcases le_total (F (t*x) y + s*x) (F x y) with l | l <;>
    rcases le_total (F (t*u) v + s*u) (F u v) with r | r
  · rw [min_eq_left l, min_eq_left r]
    refine (add_le_add (min_le_left _ _) (min_le_left _ _)).trans ?_
    linarith only [h (mul_pos ht hx) (mul_le_mul_of_nonneg_left hxu ht.le) hy hyv]
  · rw [min_eq_left l, min_eq_right r]
    refine (add_le_add (min_le_left _ _) (min_le_right _ _)).trans ?_
    linarith only [h (mul_pos ht hx) ((mul_le_of_le_one_left hx.le ht1.le).trans hxu) hy hyv]
  · rw [min_eq_right l, min_eq_left r]
    refine (add_le_add (min_le_left _ _) (min_le_right _ _)).trans ?_
    linarith only [oppositeBounds sp ht ht1 hx hxu hy (hy.trans_le hyv) l r]
  · rw [min_eq_right l, min_eq_right r]
    exact (add_le_add (min_le_right _ _) (min_le_right _ _)).trans (h hx hxu hy hyv)

end JoinOrder.H2.Envelope
