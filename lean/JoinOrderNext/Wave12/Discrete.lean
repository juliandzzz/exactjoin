import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Sign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact swap signs on a discrete binary alphabet

Compare the two *finite* words `UV` and `VU`. Their time horizons agree, so common
potentials cancel. After reversing them, the first unequal digit decides every
projection at once. This avoids passing to infinite periodic addresses or assuming
that two generators with compatible ranks suffice for arbitrary words.
-/

namespace JoinOrder.Wave12.Discrete

noncomputable section

/-- `false` is letter a (one time unit), `true` is b (`d` time units). -/
def duration (d : ℕ) (b : Bool) : ℕ := if b then d else 1

/-- One exponential mode: base `q`, rank `r` on a and `r + h` on b. -/
def mode (d : ℕ) (q r h : ℝ) : List Bool → ℝ → ℝ
  | [], _ => 0
  | b :: w, u =>
    (q ^ duration d b - 1) * (r + if b then h else 0) * q ^ u +
      mode d q r h w (u + duration d b)

def delta (cost : List Bool → ℝ → ℝ) (U V : List Bool) (u : ℝ) : ℝ :=
  cost (U ++ V) u - cost (V ++ U) u

private def time (d : ℕ) : List Bool → ℝ
  | [] => 0
  | b :: w => duration d b + time d w

private theorem time_append (d : ℕ) (U V : List Bool) :
    time d (U ++ V) = time d U + time d V := by
  induction U with
  | nil => simp [time]
  | cons _ _ ih => simp only [List.cons_append, time, ih, add_assoc]

private theorem mode_append (d : ℕ) (q r h : ℝ) (U V : List Bool) (u : ℝ) :
    mode d q r h (U ++ V) u = mode d q r h U u + mode d q r h V (u + time d U) := by
  induction U generalizing u with
  | nil => simp [mode, time]
  | cons _ _ ih => simp only [List.cons_append, mode, time, ih, add_assoc]

/-- Finite address from the most significant digit; its terminal value is zero. -/
private def addr (d : ℕ) (q : ℝ) : List Bool → ℝ
  | [] => 0
  | b :: w => (addr d q w + if b then q ^ duration d b - 1 else 0) / q ^ duration d b

private theorem addr_range (d : ℕ) {q : ℝ} (hq : 1 < q) (w : List Bool) :
    0 ≤ addr d q w ∧ addr d q w < 1 := by
  induction w with
  | nil => simp [addr]
  | cons b w ih =>
    have h : 1 ≤ q ^ duration d b := one_le_pow₀ hq.le
    have hp : 0 < q ^ duration d b := zero_lt_one.trans_le h
    rw [addr]
    refine ⟨div_nonneg ?_ hp.le, (div_lt_iff₀ hp).mpr ?_⟩ <;> split <;> linarith [ih.1, ih.2]

/-- The binary separation threshold, including equality since finite codes are < 1. -/
private theorem addr_separated (d : ℕ) {q : ℝ} (hq : 1 < q)
    (hs : 1 / q + 1 / q ^ d ≤ 1) (X Y : List Bool) :
    addr d q (false :: X) < addr d q (true :: Y) := by
  have hp := zero_lt_one.trans hq
  simp only [addr, duration, Bool.false_eq_true, ite_false, ite_true, pow_one, add_zero]
  calc
    _ < 1 / q := div_lt_div_of_pos_right (addr_range d hq X).2 hp
    _ ≤ 1 - 1 / q ^ d := by linarith
    _ = (q ^ d - 1) / q ^ d := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_left (addr_range d hq Y).1)
      (pow_nonneg hp.le _)

private def layer (d : ℕ) (q : ℝ) (w : List Bool) (u : ℝ) : ℝ :=
  addr d q w * q ^ u

private theorem layer_cons (d : ℕ) {q : ℝ} (hq : 0 < q) (b : Bool) (w : List Bool) (u : ℝ) :
    layer d q (b :: w) u = layer d q w (u - duration d b) +
      if b then q ^ u - q ^ (u - (duration d b : ℝ)) else 0 := by
  simp only [layer, addr, Real.rpow_sub hq, Real.rpow_natCast]
  split <;> field_simp
  ring

private theorem mode_decompose (d : ℕ) {q : ℝ} (hq : 0 < q) (r h : ℝ) (w : List Bool) (u : ℝ) :
    mode d q r h w u = r * (q ^ (u + time d w) - q ^ u) +
      h * layer d q w.reverse (u + time d w) := by
  induction w using List.reverseRecOn with
  | nil => simp [mode, time, layer, addr]
  | append_singleton w b ih =>
    rw [mode_append, ih, time_append, List.reverse_append]
    simp only [mode, time, add_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, layer_cons d hq, ← add_assoc, add_sub_cancel_right]
    rw [Real.rpow_add hq (u + time d w), Real.rpow_natCast]
    split <;> ring

private theorem mode_delta (d : ℕ) {q : ℝ} (hq : 0 < q) (r h : ℝ) (U V : List Bool) (u : ℝ) :
    delta (mode d q r h) U V u = h *
      (layer d q (U ++ V).reverse (u + (time d U + time d V)) -
       layer d q (V ++ U).reverse (u + (time d U + time d V))) := by
  simp only [delta, mode_decompose d hq, time_append]
  rw [add_comm (time d V) (time d U)]
  ring

/-- A common leading digit only translates the state. Distinct leading digits
must separate the two projected cylinders at *every* state. -/
private theorem projection_sign (d : ℕ) (P : List Bool → ℝ → ℝ)
    (step : ∀ b X Y u, P (b :: X) u - P (b :: Y) u =
      P X (u - duration d b) - P Y (u - duration d b))
    (gap : ∀ X Y u, P (false :: X) u < P (true :: Y) u)
    (X Y : List Bool) (len : X.length = Y.length) (u v : ℝ) :
    Real.sign (P X u - P Y u) = Real.sign (P X v - P Y v) := by
  induction X generalizing Y u v with
  | nil => cases Y <;> simp_all
  | cons a X ih =>
    cases Y with
    | nil => simp at len
    | cons b Y =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      by_cases h : a = b
      · subst b
        rw [step, step]
        exact ih Y len _ _
      · cases a <;> cases b <;> try contradiction
        · rw [Real.sign_of_neg (sub_neg.mpr (gap X Y u)),
            Real.sign_of_neg (sub_neg.mpr (gap X Y v))]
        · rw [Real.sign_of_pos (sub_pos.mpr (gap Y X u)),
            Real.sign_of_pos (sub_pos.mpr (gap Y X v))]

/-! ## Shifts 1 and 2, bases 3 and 4 -/

def printed (w : List Bool) (u : ℝ) : ℝ :=
  mode 2 3 (1/2) 0 w u + mode 2 4 (1/3) 0 w u

def repaired (w : List Bool) (u : ℝ) : ℝ :=
  mode 2 3 (1/2) (1/8) w u + mode 2 4 (1/3) (1/15) w u

theorem printed_letters (u : ℝ) :
    printed [false] u = 3 ^ u + 4 ^ u ∧
    printed [true] u = 4 * 3 ^ u + 5 * 4 ^ u ∧
    printed [true] u = printed [false, false] u := by
  norm_num [printed, mode, duration, Real.rpow_add (by norm_num : (0 : ℝ) < 3),
    Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
  ring

theorem printed_delta_zero (U V : List Bool) (u : ℝ) :
    delta printed U V u = 0 := by
  have h₃ := mode_delta 2 (by norm_num : (0 : ℝ) < 3) (1/2) 0 U V u
  have h₄ := mode_delta 2 (by norm_num : (0 : ℝ) < 4) (1/3) 0 U V u
  unfold delta at *
  unfold printed
  linarith

theorem repaired_letters (u : ℝ) :
    repaired [false] u = 3 ^ u + 4 ^ u ∧
    repaired [true] u = 5 * 3 ^ u + 6 * 4 ^ u := by
  norm_num [repaired, mode, duration]

theorem repaired_swaps (u : ℝ) :
    delta repaired [false] [true] u = 2 * 3 ^ u + 3 * 4 ^ u ∧
    delta repaired [false, false] [true] u = 8 * 3 ^ u + 15 * 4 ^ u := by
  norm_num [delta, repaired, mode, duration, Real.rpow_add (by norm_num : (0 : ℝ) < 3),
    Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
  constructor <;> ring

theorem repaired_nonproportional :
    ¬ ∃ k : ℝ, ∀ u : ℝ,
      delta repaired [false, false] [true] u = k * delta repaired [false] [true] u := by
  rintro ⟨k, hk⟩
  have h₀ := hk 0
  have h₁ := hk 1
  rw [(repaired_swaps 0).1, (repaired_swaps 0).2] at h₀
  rw [(repaired_swaps 1).1, (repaired_swaps 1).2] at h₁
  norm_num at h₀ h₁
  linarith

/-- Sufficiency of the binary threshold for any two expanding modes with positive
rank gaps. Since `p ≤ q`, only the slower mode needs a separation hypothesis. -/
theorem separated_two_modes (d : ℕ) (p q r s h k : ℝ) (hp : 1 < p) (hpq : p ≤ q)
    (hs : 1 / p + 1 / p ^ d ≤ 1) (hh : 0 < h) (hk : 0 < k)
    (U V : List Bool) (u v : ℝ) :
    let price := fun w x => mode d p r h w x + mode d q s k w x
    Real.sign (delta price U V u) = Real.sign (delta price U V v) := by
  intro price
  have hp₀ := zero_lt_one.trans hp
  have hq₀ := hp₀.trans_le hpq
  have hs' : 1 / q + 1 / q ^ d ≤ 1 :=
    (add_le_add (one_div_le_one_div_of_le hp₀ hpq)
      (one_div_le_one_div_of_le (pow_pos hp₀ d) (pow_le_pow_left₀ hp₀.le hpq d))).trans hs
  let P := fun w x => h * layer d p w x + k * layer d q w x
  have hd (x : ℝ) : delta price U V x = P (U ++ V).reverse (x + (time d U + time d V)) -
      P (V ++ U).reverse (x + (time d U + time d V)) := by
    have h₁ := mode_delta d hp₀ r h U V x
    have h₂ := mode_delta d hq₀ s k U V x
    unfold delta at *
    unfold price P
    linarith only [h₁, h₂]
  rw [hd, hd]
  refine projection_sign d P ?_ ?_ _ _ (by simp [Nat.add_comm]) _ _
  · intro b X Y x
    simp only [P, layer_cons d hp₀, layer_cons d hq₀]
    ring
  · intro X Y x
    have h₁ := addr_separated d hp hs X Y
    have h₂ := addr_separated d (hp.trans_le hpq) hs' X Y
    exact add_lt_add
      (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h₁ (Real.rpow_pos_of_pos hp₀ x)) hh)
      (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h₂ (Real.rpow_pos_of_pos hq₀ x)) hk)

/-- The non-ray repair satisfies exact sign on all words, with no length bound. -/
theorem repaired_all_words (U V : List Bool) (u v : ℝ) :
    Real.sign (delta repaired U V u) = Real.sign (delta repaired U V v) :=
  separated_two_modes 2 3 4 (1/2) (1/3) (1/8) (1/15) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) U V u v

/-! ## Unit shifts, bases 3, 9 and 27, rank gaps (1, −1/4, 1) -/

def triple (w : List Bool) (u : ℝ) : ℝ :=
  mode 1 3 5 1 w u + mode 1 9 5 (-1/4) w u + mode 1 27 5 1 w u

theorem triple_letters (u : ℝ) :
    triple [false] u = 10 * 3 ^ u + 40 * 9 ^ u + 130 * 27 ^ u ∧
    triple [true] u = 12 * 3 ^ u + 38 * 9 ^ u + 156 * 27 ^ u := by
  norm_num [triple, mode, duration]

theorem triple_pos (w : List Bool) (hw : w ≠ []) (u : ℝ) : 0 < triple w u := by
  induction w generalizing u with
  | nil => contradiction
  | cons b w ih =>
    have h : 0 < triple [b] u := by
      cases b
      · rw [(triple_letters u).1]; positivity
      · rw [(triple_letters u).2]; positivity
    by_cases hnil : w = []
    · exact hnil.symm ▸ h
    · have hcons : triple (b :: w) u = triple [b] u + triple w (u + 1) := by
        cases b <;> simp [triple, mode, duration] <;> ring
      rw [hcons]
      exact add_pos h (ih hnil _)

/-- Even the letter pair reverses in the middle mode. -/
theorem triple_mode_swaps (u : ℝ) :
    delta (mode 1 3 5 1) [false] [true] u = 4 * 3 ^ u ∧
    delta (mode 1 9 5 (-1/4)) [false] [true] u = -16 * 9 ^ u ∧
    delta (mode 1 27 5 1) [false] [true] u = 676 * 27 ^ u := by
  norm_num [delta, mode, duration, Real.rpow_add (by norm_num : (0 : ℝ) < 3),
    Real.rpow_add (by norm_num : (0 : ℝ) < 9), Real.rpow_add (by norm_num : (0 : ℝ) < 27)]
  refine ⟨?_, ?_, ?_⟩ <;> ring

private def tripleProj (w : List Bool) (u : ℝ) : ℝ :=
  layer 1 3 w u - 1/4 * layer 1 9 w u + layer 1 27 w u

private theorem triple_delta (U V : List Bool) (u : ℝ) :
    delta triple U V u = tripleProj (U ++ V).reverse (u + (time 1 U + time 1 V)) -
      tripleProj (V ++ U).reverse (u + (time 1 U + time 1 V)) := by
  have h₃ := mode_delta 1 (by norm_num : (0 : ℝ) < 3) 5 1 U V u
  have h₉ := mode_delta 1 (by norm_num : (0 : ℝ) < 9) 5 (-1/4) U V u
  have h₂₇ := mode_delta 1 (by norm_num : (0 : ℝ) < 27) 5 1 U V u
  unfold delta at *
  unfold triple tripleProj
  linarith

/-- Even a full unit of adverse middle-coordinate change is harmless: the two
outer gaps already dominate it. -/
private theorem projected_gap (u : ℝ) :
    0 < 1/3 * (3 : ℝ) ^ u - 1/4 * (9 : ℝ) ^ u + 25/27 * (27 : ℝ) ^ u := by
  have scale (n : ℕ) : ((3 : ℝ) ^ n) ^ u = ((3 : ℝ) ^ u) ^ n := by
    rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num)]
  have s₂ := scale 2
  have s₃ := scale 3
  norm_num at s₂ s₃
  rw [s₂, s₃]
  let y := (3 : ℝ) ^ u
  have hy : 0 < y := by unfold y; positivity
  have h : 0 < 1/3 - 1/4 * y + 25/27 * y ^ 2 := by
    nlinarith [sq_nonneg (y - 1/2)]
  change 0 < 1/3 * y - 1/4 * y ^ 2 + 25/27 * y ^ 3
  linarith only [mul_pos hy h]

private theorem triple_separated (X Y : List Bool) (u : ℝ) :
    tripleProj (false :: X) u < tripleProj (true :: Y) u := by
  have lower {q : ℝ} (hq : 1 < q) :
      (q - 2) / q ≤ addr 1 q (true :: Y) - addr 1 q (false :: X) := by
    simp only [addr, duration, Bool.false_eq_true, ite_false, ite_true, pow_one, add_zero]
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ (zero_lt_one.trans hq).le
    linarith [(addr_range 1 hq Y).1, (addr_range 1 hq X).2]
  have h₃ := lower (by norm_num : (1 : ℝ) < 3)
  have h₂₇ := lower (by norm_num : (1 : ℝ) < 27)
  norm_num at h₃ h₂₇
  have h₉ : addr 1 9 (true :: Y) - addr 1 9 (false :: X) ≤ 1 := by
    linarith [(addr_range 1 (by norm_num : (1 : ℝ) < 9) (true :: Y)).2,
      (addr_range 1 (by norm_num : (1 : ℝ) < 9) (false :: X)).1]
  unfold tripleProj layer
  linarith only [projected_gap u, mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ (3 : ℝ) ^ u),
    mul_le_mul_of_nonneg_right h₉ (by positivity : 0 ≤ (9 : ℝ) ^ u),
    mul_le_mul_of_nonneg_right h₂₇ (by positivity : 0 ≤ (27 : ℝ) ^ u)]

theorem triple_all_words (U V : List Bool) (u v : ℝ) :
    Real.sign (delta triple U V u) = Real.sign (delta triple U V v) := by
  rw [triple_delta, triple_delta]
  refine projection_sign 1 tripleProj ?_ triple_separated _ _ (by simp [Nat.add_comm]) _ _
  intro b X Y x
  simp only [tripleProj, layer_cons 1 (by norm_num : (0 : ℝ) < 3),
    layer_cons 1 (by norm_num : (0 : ℝ) < 9), layer_cons 1 (by norm_num : (0 : ℝ) < 27)]
  ring

end

end JoinOrder.Wave12.Discrete
