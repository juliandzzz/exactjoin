module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Independent Cartesian stars: interaction and rational truncation

After normalization each cost term is a product of at most `4k` small rational
quadratics. Bound its three tails directly without real-valued logarithms or
an assumption about which schedule is optimal.
-/

namespace JoinOrder.Wave13.Perturbation

/-- Eliminate the later probe price using the rank tie. The result is bilinear
on `(1,i,tᵢ,tᵢCᵢ)` and `(1,j,tⱼ,tⱼCⱼ)` with the earlier argument first. -/
theorem interaction (i j x y Ci Cj Pj T : ℚ)
    (tie : (Pj + j) * (1 - y) = (T - j + Cj) * y) :
    Pj * (1 - x) * (1 - y) + i - i * y - j * x + (T + Ci) * x * y =
      T * y - j + i - i * y + (1 - x) * y * Cj + x * Ci * y := by
  linarith only [congrArg (fun z => (1 - x) * z) tie]

/-- Leading multiplier of the four-column Vandermonde minor. -/
theorem minor_coefficient {a : ℚ} (ha : 0 < a) :
    let b := 1 - a
    let lam := a / 2 - b ^ 2 / a
    let mu := -a / 6 - b - b / (2 * a) + b ^ 3 / a ^ 2
    lam * (lam + b / 2) - b * mu = (4 * a ^ 2 - 7 * a + 6) / 12 ∧
      0 < (4 * a ^ 2 - 7 * a + 6) / 12 := by
  dsimp only
  constructor
  · field_simp
    ring
  · nlinarith [sq_nonneg (8 * a - 7)]

/-- Values at the chosen perturbation: the two increments already include
their respective powers of ε. -/
structure Expansion where
  value : ℚ
  linear : ℚ
  quadratic : ℚ

def step (a b : ℚ) (x : Expansion) : Expansion :=
  ⟨(1 + a + b) * x.value, a + x.linear, b + a * x.linear + x.quadratic⟩

def expand : List (ℚ × ℚ) → Expansion
  | [] => ⟨1, 0, 0⟩
  | (a, b) :: xs => step a b (expand xs)

theorem expand_value (xs : List (ℚ × ℚ)) :
    (expand xs).value = (xs.map (fun p => 1 + p.1 + p.2)).prod := by
  induction xs with
  | nil => simp [expand]
  | cons p xs ih => simp [expand, step, ih]

def Tails (x : Expansion) (t : ℚ) : Prop :=
  |x.value - 1| ≤ 2 * t ∧
  |x.value - 1 - x.linear| ≤ 2 * t ^ 2 ∧
  |x.value - 1 - x.linear - x.quadratic| ≤ 2 * t ^ 3

private theorem add_bound {u v a b : ℚ} (hu : |u| ≤ a) (hv : |v| ≤ b) :
    |u + v| ≤ a + b := (abs_add_le ..).trans (add_le_add hu hv)

/-- The factor `1 + uε + (u²/2 + e)ε²` fits the coefficient budget if
`|u| ≤ B/2` and `|e| ≤ (B/2)²`, as in the draft’s integer choice of B. -/
theorem log_factor {u e B ε : ℚ} (hε : 0 ≤ ε)
    (hu : |u| ≤ B / 2) (he : |e| ≤ (B / 2) ^ 2) :
    |u * ε| ≤ 2 * (B * ε) ∧ |(u ^ 2 / 2 + e) * ε ^ 2| ≤ (B * ε) ^ 2 := by
  have hB : 0 ≤ B := by linarith [abs_nonneg u]
  have hu₂ : u ^ 2 / 2 ≤ (B / 2) ^ 2 / 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg u) hu 2
    rw [sq_abs] at h
    linarith
  constructor
  · rw [abs_mul, abs_of_nonneg hε]
    linarith [mul_le_mul_of_nonneg_right hu hε, mul_nonneg hB hε]
  · have hq : |u ^ 2 / 2 + e| ≤ B ^ 2 := by
      rw [← abs_of_nonneg (show 0 ≤ u ^ 2 / 2 by positivity)] at hu₂
      linarith [add_bound hu₂ he, sq_nonneg B]
    rw [abs_mul, abs_of_nonneg (sq_nonneg ε), mul_pow]
    exact mul_le_mul_of_nonneg_right hq (sq_nonneg ε)

private theorem mul_bound {u v a b : ℚ} (hu : |u| ≤ a) (hv : |v| ≤ b) :
    |u * v| ≤ a * b := by
  rw [abs_mul]
  exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)

private theorem tails_step {t z a b : ℚ} {x : Expansion} (ht : 0 ≤ t) (hz : 0 ≤ z)
    (small : t + 2 * z ≤ 1 / 2) (ha : |a| ≤ 2 * z) (hb : |b| ≤ z ^ 2)
    (hx : Tails x t) : Tails (step a b x) (t + 2 * z) := by
  obtain ⟨h₁, h₂, h₃⟩ := hx
  have hP : |x.value| ≤ 1 + 2 * t := by
    have h := add_bound h₁ (show |(1 : ℚ)| ≤ 1 from abs_one.le)
    rw [sub_add_cancel] at h
    linarith
  have hP₂ : |x.value| ≤ 2 := by linarith
  unfold Tails step
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [show (1 + a + b) * x.value - 1 =
        x.value - 1 + (a + b) * x.value by ring]
    refine (add_bound h₁ (mul_bound (add_bound ha hb) hP)).trans ?_
    have up := mul_le_mul_of_nonneg_left (show 1 + 2 * t ≤ 2 - 4 * z by linarith)
      (show 0 ≤ 2 * z + z ^ 2 by positivity)
    linarith [sq_nonneg z, show 0 ≤ z ^ 3 by positivity]
  · rw [show (1 + a + b) * x.value - 1 - (a + x.linear) =
        x.value - 1 - x.linear + a * (x.value - 1) + b * x.value by ring]
    refine (add_bound (add_bound h₂ (mul_bound ha h₁)) (mul_bound hb hP₂)).trans ?_
    nlinarith
  · rw [show (1 + a + b) * x.value - 1 - (a + x.linear) - (b + a * x.linear + x.quadratic) =
        x.value - 1 - x.linear - x.quadratic + a * (x.value - 1 - x.linear) +
          b * (x.value - 1) by ring]
    refine (add_bound (add_bound h₃ (mul_bound ha h₂)) (mul_bound hb h₁)).trans ?_
    linarith [show 0 ≤ t ^ 2 * z by positivity, show 0 ≤ t * z ^ 2 by positivity,
      show 0 ≤ z ^ 3 by positivity]

/-- For `z = B ε` and `length ≤ 4k` this yields `2(8kBε)^p`, `p = 1,2,3`. -/
theorem taylor (xs : List (ℚ × ℚ)) {z : ℚ} (hz : 0 ≤ z)
    (coeff : ∀ p ∈ xs, |p.1| ≤ 2 * z ∧ |p.2| ≤ z ^ 2)
    (small : 2 * xs.length * z ≤ 1 / 2) :
    Tails (expand xs) (2 * xs.length * z) := by
  induction xs with
  | nil => simp [expand, Tails]
  | cons p xs ih =>
    obtain ⟨a, b⟩ := p
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_mul] at small ⊢
    obtain ⟨ha, hb⟩ := coeff (a, b) (by simp)
    have hx := ih (fun p hp => coeff p (List.mem_cons_of_mem _ hp)) (by linarith)
    exact tails_step (by positivity) hz small ha hb hx

end JoinOrder.Wave13.Perturbation
