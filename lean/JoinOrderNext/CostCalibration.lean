import JoinOrderNext.CostBasic

/-!
# Four-path midpoint calibration and positive rational grids
-/

namespace JoinOrder.CostEquivalence

noncomputable section

variable {cap : Bool} {c : LocalCost} {H : ℚ → ℝ}

theorem SymmetricCost.normalize (h : SymmetricCost c) (P E : ℚ → ℝ) :
    SymmetricCost (CostEquivalence.normalize c P E) := by
  intro x y z
  unfold CostEquivalence.normalize gauge
  rw [h x y z, mul_comm x y, add_comm (P x)]

private theorem rotation_gauge (P E : ℚ → ℝ) {x y t p q : ℚ}
    (hy : 0 < y) (hx : Step cap x p) (ht : Step cap t q) :
    gauge P E x y (p*y) + gauge P E t (p*y) (p*q*y) =
      gauge P E t y (q*y) + gauge P E x (q*y) (p*q*y) := by
  obtain ⟨hx, hp, _⟩ := hx
  obtain ⟨ht, hq, _⟩ := ht
  unfold gauge
  rw [show p*q*y / (t * (p*y)) = q*y/(t*y) by field_simp,
    show p*q*y / (x * (q*y)) = p*y/(x*y) by field_simp]
  ring

theorem Rotation.normalize (h : Rotation cap c) (P E : ℚ → ℝ) :
    Rotation cap (CostEquivalence.normalize c P E) := by
  intro x y t p q hy hx ht
  rw [← h x y t p q hy hx ht]
  unfold CostEquivalence.normalize
  have := rotation_gauge P E hy hx ht
  constructor <;> intro ha <;> linarith

private theorem outside_gauge (P E : ℚ → ℝ) {x y w t p u q : ℚ}
    (hy : 0 < y) (hw : 0 < w) (hx : Step cap x p) (ht : Step cap t q) (hu : 0 < u) :
    gauge P E x y (p*y) + gauge P E (p*y) w (p*u) + gauge P E t (p*u) (p*q*u) =
      gauge P E t w (q*w) + gauge P E y (q*w) (q*u) + gauge P E x (q*u) (p*q*u) := by
  obtain ⟨hx, hp, _⟩ := hx
  obtain ⟨ht, hq, _⟩ := ht
  unfold gauge
  rw [show p*q*u / (t * (p*u)) = q*w/(t*w) by field_simp,
    show p*q*u / (x * (q*u)) = p*y/(x*y) by field_simp,
    show p*u / (p*y*w) = q*u/(y*(q*w)) by field_simp]
  ring

theorem OutsideTie.normalize (h : OutsideTie cap c) (P E : ℚ → ℝ) :
    OutsideTie cap (CostEquivalence.normalize c P E) := by
  intro x y w t p u q hy hw hx ht hu hc ha hb hd he
  unfold CostEquivalence.normalize
  linear_combination h x y w t p u q hy hw hx ht hu hc ha hb hd he -
    outside_gauge P E hy hw hx ht hu

/-- The diagonal may require a strict test; the midpoint probe avoids it. -/
def OffDiagonal (cap : Bool) (c : LocalCost) (H : ℚ → ℝ) : Prop :=
  ∀ x y z, ValidTriple cap x y z → (x ≠ z ∨ y ≠ z) → c x y z = H z

def Midpoint (H : ℚ → ℝ) : Prop :=
  ∀ a b : ℚ, 0 < a → 0 < b → H a + H b = 2 * H ((a+b)/2)

/-- Use `(a,b)` versus `(m,m)` with the middle cherry `u` larger than all
three values. All six charged triples of the two linear plans are off-diagonal. -/
private theorem midpoint_ordered (h : OutsideTie cap c) (ho : OffDiagonal cap c H)
    {a b : ℚ} (hb : 0 < b) (hba : b ≤ a) :
    H a + H b = 2 * H ((a+b)/2) := by
  let m := (a+b)/2
  let u := a + 1
  let y := a*u/b
  let p := b/u
  let q := m/u
  have ha := hb.trans_le hba
  have hm : 0 < m := by unfold m; positivity
  have hbm : b ≤ m := by unfold m; linarith
  have hma : m ≤ a := by unfold m; linarith
  have hua : a < u := by unfold u; linarith
  have hu := ha.trans hua
  have huy : u ≤ y := (le_div_iff₀ hb).mpr (by nlinarith)
  have hy := hu.trans_le huy
  have hp : 0 < p := div_pos hb hu
  have hq : 0 < q := div_pos hm hu
  have hpu : p*u = b := div_mul_cancel₀ _ hu.ne'
  have hqu : q*u = m := div_mul_cancel₀ _ hu.ne'
  have hpy : p*y = a := by unfold p y; field_simp
  have hp1 : p < 1 := (div_lt_iff₀ hu).mpr (by linarith)
  have hq1 : q < 1 := (div_lt_iff₀ hu).mpr (by linarith)
  have hr : 0 < p*q*u := by positivity
  have hrb : p*q*u < b := by rw [← hpu, mul_right_comm]; exact mul_lt_of_lt_one_right (by positivity) hq1
  have hrm := hrb.trans_le hbm
  have h1 : 1 ≤ u := by unfold u; linarith
  have ht := h 1 y u 1 p u q hy hu ⟨one_pos, hp, fun _ => hp1.le⟩
    ⟨one_pos, hq, fun _ => hq1.le⟩ hu (fun _ => le_mul_of_one_le_left hu.le (h1.trans huy))
    (by rw [hpy]; exact hua.le) (by rw [hqu]; exact (hma.trans hua.le))
    (by rw [hpu, hqu]; exact hbm) (by rw [hpy, hpu, hqu]; unfold m; ring)
  rw [hpy, hpu, hqu] at ht
  have hbu := hba.trans_lt hua
  have hmu := hma.trans_lt hua
  have hay := hua.trans_le huy
  have hmy := hmu.trans_le huy
  rw [ho 1 y a ⟨one_pos, hy, ha, fun _ => by simpa using hay.le⟩ (.inr hay.ne'),
      ho a u b ⟨ha, hu, hb, fun _ => hba.trans (le_mul_of_one_le_right ha.le h1)⟩ (.inr hbu.ne'),
      ho 1 b _ ⟨one_pos, hb, hr, fun _ => by simpa using hrb.le⟩ (.inr hrb.ne'),
      ho 1 u m ⟨one_pos, hu, hm, fun _ => by simpa using hmu.le⟩ (.inr hmu.ne'),
      ho y m m ⟨hy, hm, hm, fun _ => le_mul_of_one_le_left hm.le (h1.trans huy)⟩ (.inl hmy.ne'),
      ho 1 m _ ⟨one_pos, hm, hr, fun _ => by simpa using hrm.le⟩ (.inr hrm.ne')] at ht
  change H a + H b = 2 * H m
  linarith

theorem OutsideTie.midpoint (h : OutsideTie cap c) (ho : OffDiagonal cap c H) : Midpoint H := by
  intro a b ha hb
  rcases le_total b a with hba | hab
  · exact midpoint_ordered h ho hb hba
  · rw [add_comm, add_comm a b]
    exact midpoint_ordered h ho ha hab

private theorem rational_linear {F : ℚ → ℝ} (hF : ∀ a b, 0 ≤ a → 0 ≤ b → F (a+b) = F a + F b)
    (t : ℚ) (ht : 0 ≤ t) : F t = t * F 1 := by
  have h0 := hF 0 0 le_rfl le_rfl
  rw [zero_add] at h0
  have hn (n : ℕ) (x : ℚ) (hx : 0 ≤ x) : F (n*x) = n * F x := by
    induction n with
    | zero => simp; linarith
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hF _ _ (by positivity) hx, ih, Nat.cast_succ]
      ring
  have he : (t.den : ℚ)*t = (t.num.natAbs : ℚ)*1 := by
    rw [Rat.den_mul_eq_num, mul_one, ← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr ht)]
  have h := hn t.den t ht
  rw [he, hn _ _ zero_le_one] at h
  have hd : (t.den : ℝ) ≠ 0 := by exact_mod_cast t.den_ne_zero
  rw [Rat.cast_def, div_mul_eq_mul_div, eq_div_iff hd, mul_comm (F t), ← h,
    ← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr ht)]

/-- Rational subdivision uses no continuity or boundedness of the local charge. -/
theorem Midpoint.affine (h : Midpoint H) :
    ∃ a d : ℝ, ∀ x : ℚ, 0 < x → H x = a * x + d := by
  let F : ℚ → ℝ := fun t => H (1+t) - H 1
  have shift (x t : ℚ) (hx : 0 < x) (ht : 0 ≤ t) : H (x+t) - H x = F t := by
    have h₁ := h (x+t) 1 (by positivity) one_pos
    have h₂ := h x (1+t) hx (by positivity)
    rw [show x+t+1 = x+(1+t) by ring] at h₁
    unfold F
    linarith
  have hF (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) : F (a+b) = F a + F b := by
    have hs := shift (1+a) b (by positivity) hb
    unfold F at *
    rw [← add_assoc]
    linarith
  refine ⟨F 1, H 1 - F 1, fun x hx => ?_⟩
  have hs := shift x 1 hx zero_le_one
  have ht := rational_linear hF x hx.le
  change H (1+x) - H 1 = _ at ht
  rw [add_comm] at hs
  linarith

end
end JoinOrder.CostEquivalence
