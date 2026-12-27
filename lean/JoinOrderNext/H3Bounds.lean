import JoinOrderNext.H3Basic

/-! # Uniform size and separation estimates for the three-arm reduction

The row scales make the numerators increase and denominators decrease. The resulting
ratio separation absorbs the suffix charges, even after discounting the next price
by the uniform factor `1 - eps * X`. -/

namespace JoinOrder.H3.Input
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ}

section
variable (p : Input n)

private theorem row_bounds (i : Fin n) :
    1 ≤ (p.w i : ℚ) ∧ 100 * (p.w i : ℚ) ≤ p.L i ∧ 100 * (p.w i : ℚ) ≤ p.K i := by
  have hw : (p.w i : ℚ) ≤ p.W :=
    single_le_sum (f := fun k => (p.w k : ℚ)) (fun _ _ => by positivity) (mem_univ i)
  have hW : 0 ≤ p.W := le_trans (by positivity) hw
  have scale (r : ℕ) : 100 * (p.w i : ℚ) ≤ 100 * p.W * 1024 ^ r :=
    (mul_le_mul_of_nonneg_left hw (by norm_num : (0 : ℚ) ≤ 100)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  exact ⟨by exact_mod_cast p.pos i, scale _, scale _⟩

private theorem slot_bounds (j : J n) :
    1 ≤ p.x j ∧ 50 ≤ p.c j ∧ p.L j.1 ≤ p.x j ∧ p.x j ≤ 4 * p.L j.1 ∧
      p.K j.1 / 2 ≤ p.c j ∧ p.c j ≤ 5 * p.K j.1 := by
  obtain ⟨hw, hL, hK⟩ := p.row_bounds j.1
  unfold x c
  split_ifs <;> (repeat' apply And.intro) <;> linarith

private theorem x_one (j : J n) : 1 ≤ p.x j := (p.slot_bounds j).1
private theorem c_fifty (j : J n) : 50 ≤ p.c j := (p.slot_bounds j).2.1
private theorem x_pos (j : J n) : 0 < p.x j := lt_of_lt_of_le zero_lt_one (p.x_one j)
private theorem c_pos (j : J n) : 0 < p.c j := lt_of_lt_of_le (by norm_num) (p.c_fifty j)
private theorem gamma_pos (j : J n) : 0 < p.gamma j := div_pos (p.x_pos j) (p.c_pos j)

private theorem gamma_row (i : Fin n) (a b : Arm) (hab : a < b) :
    p.gamma (i, a) < p.gamma (i, b) := by
  obtain ⟨hw, hL, hK⟩ := p.row_bounds i
  change Fin 3 at a b
  fin_cases a <;> fin_cases b <;> norm_num [Fin.lt_def] at hab <;>
    apply div_lt_div₀ _ _ (p.x_pos _).le (p.c_pos _) <;> norm_num [x, c] <;> linarith

private theorem gamma_jump {j k : J n} (h : j.1 < k.1) : 10 * p.gamma j < p.gamma k := by
  obtain ⟨h₁, _, _, hx, hc, _⟩ := p.slot_bounds j
  obtain ⟨_, h₂, hx', _, _, hc'⟩ := p.slot_bounds k
  have step {a b : ℕ} (hab : a < b) :
      1024 * (100 * p.W * 1024 ^ a) ≤ 100 * p.W * 1024 ^ b := by
    have hW : 0 ≤ p.W := sum_nonneg fun _ _ => by positivity
    rw [mul_comm 1024, mul_assoc, ← pow_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hab) (by positivity)
  have hL : 1024 * p.L j.1 ≤ p.L k.1 := step h
  have hK : 1024 * p.K k.1 ≤ p.K j.1 := step (by omega)
  unfold gamma
  rw [← mul_div_assoc]
  exact div_lt_div₀ (by linarith) (by linarith) (p.x_pos k).le (p.c_pos k)

private theorem gamma_rank (j k : J n) (h : key j < key k) : p.gamma j < p.gamma k := by
  rcases j with ⟨i, a⟩
  rcases k with ⟨l, b⟩
  dsimp only [key] at h
  have ha : a.val < 3 := a.isLt
  have hb : b.val < 3 := b.isLt
  by_cases hil : i = l
  · subst l
    exact p.gamma_row i a b (Fin.lt_def.mpr (by omega))
  · have jump := p.gamma_jump (j := (i, a)) (k := (l, b)) (show i < l by omega)
    linarith [p.gamma_pos (i, a)]

private theorem x_le_X (j : J n) : p.x j ≤ p.X :=
  single_le_sum (f := p.x) (fun k _ => (p.x_pos k).le) (mem_univ j)

private theorem X_nonneg : 0 ≤ p.X := sum_nonneg fun k _ => (p.x_pos k).le
private theorem C_nonneg : 0 ≤ p.C := sum_nonneg fun k _ => (p.c_pos k).le

private theorem three_n_le_X : 3 * (n : ℚ) ≤ p.X := by
  calc
    3 * (n : ℚ) = ∑ _j : J n, (1 : ℚ) := by simp [J, Arm, Fintype.card_prod, mul_comm]
    _ ≤ p.X := sum_le_sum fun j _ => p.x_one j

/-- The extra factor four in the product estimate leaves room for the suffix losses. -/
private theorem budget :
    100 ≤ p.M ∧ 3 * (n : ℚ) + p.X + p.C + 11 ≤ p.M / 2 ∧
      4 * p.X * (3 * (n : ℚ) + p.C) ≤ p.M := by
  let N : ℚ := 2 + ⌊p.X + p.C⌋₊
  have hN : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℚ) ⌊p.X + p.C⌋₊]
  have hs : p.X + p.C ≤ N := by dsimp [N]; linarith [Nat.lt_floor_add_one (p.X + p.C)]
  have h₁ : N ≤ N ^ 4 := le_self_pow₀ hN (by decide)
  have h₂ : N ^ 2 ≤ N ^ 4 := pow_le_pow_right₀ hN (by decide)
  have hx := p.X_nonneg
  have hc := p.C_nonneg
  have hn := p.three_n_le_X
  change 100 ≤ 100 * N ^ 4 ∧ _ ≤ 100 * N ^ 4 / 2 ∧ _ ≤ 100 * N ^ 4
  refine ⟨by linarith, by linarith, ?_⟩
  have hp : p.X * (3 * (n : ℚ) + p.C) ≤ N ^ 2 := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  linarith

private theorem M_pos : 0 < p.M := lt_of_lt_of_le (by norm_num) p.budget.1

private theorem X_le_M : p.X ≤ p.M := by
  have hn : (0 : ℚ) ≤ n := by positivity
  linarith [p.budget.2.1, p.M_pos, p.C_nonneg]

private theorem gamma_mass (j : J n) : 4 * p.X ≤ p.gamma j * p.M := by
  have hC : p.c j ≤ p.C := single_le_sum (f := p.c) (fun k _ => (p.c_pos k).le) (mem_univ j)
  have hn : (0 : ℚ) ≤ n := by positivity
  unfold gamma
  rw [div_mul_eq_mul_div, le_div_iff₀ (p.c_pos j)]
  calc
    _ ≤ 4 * p.X * (3 * (n : ℚ) + p.C) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith [p.X_nonneg])
    _ ≤ p.M := p.budget.2.2
    _ ≤ _ := le_mul_of_one_le_left p.M_pos.le (p.x_one j)

private theorem bounded_sum {f g : J n → ℚ} (h : ∀ k, 0 ≤ f k ∧ f k ≤ g k) :
    0 ≤ ∑ k, f k ∧ ∑ k, f k ≤ ∑ k, g k :=
  ⟨sum_nonneg fun k _ => (h k).1, sum_le_sum fun k _ => (h k).2⟩

private theorem x_loss (j : J n) :
    0 ≤ p.xAfter j + p.offX j / 2 ∧ p.xAfter j + p.offX j / 2 ≤ p.X := by
  unfold X xAfter offX
  simp only [div_eq_mul_inv, sum_mul, ← sum_add_distrib]
  apply bounded_sum
  intro k
  rw [← div_eq_mul_inv]
  split_ifs with h h'
  · exact (not_lt_of_ge h.le h'.1).elim
  all_goals constructor <;> linarith [p.x_pos k]

private theorem c_gain (j : J n) :
    0 ≤ p.cAfter j - p.offC j / 2 ∧ p.cAfter j - p.offC j / 2 ≤ p.C := by
  unfold C cAfter offC
  simp only [div_eq_mul_inv, sum_mul, ← sum_sub_distrib]
  apply bounded_sum
  intro k
  rw [← div_eq_mul_inv]
  split_ifs with h _ h'
  all_goals first | exact (h h'.1).elim | constructor <;> linarith [p.c_pos k]

private theorem d_interval (j : J n) :
    p.gamma j * p.M - p.X ≤ p.d j ∧ p.d j ≤ 2 * p.gamma j * p.M := by
  have hD : p.M ≤ p.D j ∧ p.D j + p.C ≤ 2 * p.M := by
    have hn : ((n - 1 - j.1.val : ℕ) : ℚ) ≤ (n : ℚ) := by
      exact_mod_cast (by omega : n - 1 - j.1.val ≤ n)
    have ht : 0 ≤ hubTail j.2 ∧ hubTail j.2 ≤ 11 := by unfold hubTail; split_ifs <;> norm_num
    have hr : 0 ≤ ((n - 1 - j.1.val : ℕ) : ℚ) := by positivity
    unfold D
    constructor <;> linarith [p.budget.2.1, p.X_nonneg, p.M_pos]
  obtain ⟨hx, hx'⟩ := p.x_loss j
  obtain ⟨hc, hc'⟩ := p.c_gain j
  have hlow : p.M ≤ p.D j + p.cAfter j - p.offC j / 2 := by linarith
  have hupp : p.D j + p.cAfter j - p.offC j / 2 ≤ 2 * p.M := by linarith
  unfold d
  constructor
  · linarith [mul_le_mul_of_nonneg_left hlow (p.gamma_pos j).le]
  · linarith [mul_le_mul_of_nonneg_left hupp (p.gamma_pos j).le]

private theorem eps_pos : 0 < p.eps := by
  have := p.M_pos
  unfold eps
  positivity

private theorem perturbation : p.eps * p.X < 1 / 100 ∧ p.eps * (2 * p.X * p.M) < 1 := by
  have hm : 1 ≤ p.M := by linarith [p.budget.1]
  have h₁ : p.M ≤ p.M ^ 4 := le_self_pow₀ hm (by decide)
  have h₂ : p.M ^ 2 ≤ p.M ^ 4 := pow_le_pow_right₀ hm (by decide)
  have hprod := mul_le_mul_of_nonneg_right p.X_le_M p.M_pos.le
  have hden : 0 < 10000 * p.M ^ 4 := by linarith
  unfold eps
  constructor <;> rw [one_div_mul_eq_div, div_lt_iff₀ hden] <;> linarith [p.X_le_M]

end

variable [NeZero n] (p : Input n)

private theorem d_bounds (j : J n) : 0 < p.d j ∧ p.d j ≤ 2 * p.X * p.M := by
  have hn : 0 < n := NeZero.pos n
  have hX : 0 < p.X := lt_of_lt_of_le (by positivity) p.three_n_le_X
  have hg : p.gamma j ≤ p.X :=
    (div_le_self (p.x_pos j).le (show 1 ≤ p.c j by linarith [p.c_fifty j])).trans (p.x_le_X j)
  obtain ⟨hl, hu⟩ := p.d_interval j
  exact ⟨by linarith [p.gamma_mass j], by linarith [mul_le_mul_of_nonneg_right hg p.M_pos.le]⟩

private theorem price_bounds (j : J n) : 1 < p.price j ∧ p.price j < 2 := by
  obtain ⟨hl, hu⟩ := p.d_bounds j
  unfold price
  exact ⟨by linarith [mul_pos p.eps_pos hl],
    by linarith [mul_le_mul_of_nonneg_left hu p.eps_pos.le, p.perturbation.2]⟩

private theorem price_rise (j k : J n) (h : j.1 < k.1) :
    p.price j ≤ p.price k * (1 - p.eps * p.X) := by
  have hjump := mul_lt_mul_of_pos_right (p.gamma_jump h) p.M_pos
  have hprice := mul_le_mul_of_nonneg_right (p.price_bounds k).2.le p.X_nonneg
  have hgap : p.d j ≤ p.d k - p.price k * p.X := by
    linarith [(p.d_interval j).2, (p.d_interval k).1, p.gamma_mass j, p.X_nonneg]
  calc
    p.price j ≤ 1 + p.eps * (p.d k - p.price k * p.X) :=
      add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left hgap p.eps_pos.le)
    _ = _ := by unfold price; ring

/-- The concrete integer-weight construction satisfies every separation and size bound. -/
theorem bounds : p.Bounds where
  m := p.budget.1
  x := p.x_one
  c := p.c_fifty
  total := p.budget.2.1
  small := by linarith [p.budget.2.2, p.M_pos]
  eps := p.eps_pos
  tiny := p.perturbation.1
  d := p.d_bounds
  price := p.price_bounds
  rise := fun j k _ h => p.price_rise j k h
  rank := p.gamma_rank
  t := by
    intro j
    unfold t
    constructor
    · linarith [mul_le_mul_of_nonneg_left (p.x_le_X j) p.eps_pos.le, p.perturbation.1]
    · linarith [mul_pos p.eps_pos (p.x_pos j)]

end
end JoinOrder.H3.Input
