module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.Cast.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Exact integer dimensions for the length-two spider

`M` uses the product of the `k` values instead of their lcm. Similarly `L` clears
the unreduced denominators: `c i ∣ M`, and the two products `N` and `Q` supply
the factors `M ± 2 w i`. The extra power of `M` makes the small-bill estimate
independent of lower bounds on the reduced denominators. -/

namespace JoinOrder.TTN.Spider

open Finset

/-- Positive Subset Sum in the nontrivial target range. The arithmetic does not
need a lower bound of two on the number of arms. -/
structure Instance (ι : Type*) [Fintype ι] where
  w : ι → ℕ
  T : ℕ
  w_pos : ∀ i, 0 < w i
  T_pos : 0 < T
  T_le : T ≤ ∑ i, w i

namespace Instance

variable {ι : Type*} [Fintype ι] (I : Instance ι)

def W : ℕ := ∑ i, I.w i
def k (i : ι) : ℕ := 2 * (I.W - I.T) + I.w i
def M : ℕ := 1000 * (I.W + 1)^3 * ∏ i, I.k i
def ε : ℚ := 2 / I.M
def u (i : ι) : ℚ := I.ε * I.w i
def t : ℚ := I.ε * I.W

def N : ℕ := ∏ i, (I.M + 2 * I.w i)
def Q : ℕ := ∏ i, (I.M - 2 * I.w i)
def L : ℕ := I.M^3 * I.N * I.Q

def c (i : ι) : ℕ := I.M / I.k i
def D (i : ι) : ℕ := I.L * (2 * I.w i) / (I.M + 2 * I.w i)
def d (i : ι) : ℕ := I.L * (2 * I.w i) / (I.M * I.c i)
def b (i : ι) : ℕ := I.L * (2 * I.w i) / (I.c i * (I.M - 2 * I.w i))

def B (i : ι) : ℕ := I.D i * I.c i * I.d i * I.b i
def H : ℕ := ∑ i, I.B i
def Z : ℕ := I.H * I.L * ∏ i, I.D i
def P : ℚ := ∏ i, (1 + I.u i) / (1 - I.u i)
def U : ℚ := I.Z * ((I.P - 1) / 2 + I.ε^2 * (1/4 - (I.T : ℚ)^2 / 2))

theorem W_pos : 0 < I.W := I.T_pos.trans_le I.T_le

theorem w_le_W (i : ι) : I.w i ≤ I.W :=
  single_le_sum (f := I.w) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem k_pos (i : ι) : 0 < I.k i :=
  Nat.add_pos_right _ (I.w_pos i)

theorem M_ge : 1000 * (I.W + 1)^3 ≤ I.M :=
  Nat.le_mul_of_pos_right _ (prod_pos fun i _ => I.k_pos i)

theorem M_pos : 0 < I.M := lt_of_lt_of_le (by positivity) I.M_ge

theorem ε_pos : 0 < I.ε := by
  have := I.M_pos
  unfold ε
  positivity

theorem u_pos (i : ι) : 0 < I.u i :=
  mul_pos I.ε_pos (Nat.cast_pos.mpr (I.w_pos i))

theorem t_pos : 0 < I.t :=
  mul_pos I.ε_pos (Nat.cast_pos.mpr I.W_pos)

theorem sum_u : ∑ i, I.u i = I.t := by
  simp only [u, t, W, ← mul_sum, Nat.cast_sum]

theorem u_le_t (i : ι) : I.u i ≤ I.t :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (I.w_le_W i)) I.ε_pos.le

theorem small : I.ε * (I.W : ℚ)^3 ≤ 2 / 1000 := by
  have h : 1000 * (I.W : ℚ)^3 ≤ I.M := by
    exact_mod_cast (Nat.mul_le_mul_left 1000 (Nat.pow_le_pow_left (Nat.le_succ I.W) 3)).trans I.M_ge
  have hm := I.M_pos
  unfold ε
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem t_le : I.t ≤ 1 / 1000 := by
  have h : 1000 * ((I.W : ℚ) + 1)^3 ≤ I.M := by exact_mod_cast I.M_ge
  have hm := I.M_pos
  unfold t ε
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [sq_nonneg (I.W : ℚ), show 0 ≤ (I.W : ℚ)^3 by positivity,
    show 0 ≤ (I.W : ℚ) by positivity]

theorem u_lt_one (i : ι) : I.u i < 1 :=
  lt_of_le_of_lt ((I.u_le_t i).trans I.t_le) (by norm_num)

theorem gap_lt : 12 * I.t^3 < I.ε^2 / 16 := by
  calc
    12 * I.t^3 = I.ε^2 * (12 * (I.ε * (I.W : ℚ)^3)) := by unfold t; ring
    _ < I.ε^2 * (1 / 16) :=
      mul_lt_mul_of_pos_left (by linarith [I.small]) (pow_pos I.ε_pos _)
    _ = _ := by ring

theorem k_dvd_M (i : ι) : I.k i ∣ I.M :=
  dvd_mul_of_dvd_right (dvd_prod_of_mem I.k (mem_univ i)) _

theorem c_dvd_M (i : ι) : I.c i ∣ I.M := Nat.div_dvd_of_dvd (I.k_dvd_M i)

theorem c_pos (i : ι) : 0 < I.c i :=
  Nat.div_pos (Nat.le_of_dvd I.M_pos (I.k_dvd_M i)) (I.k_pos i)

theorem inv_c_eq (i : ι) :
    1 / (I.c i : ℚ) = I.ε * ((I.W : ℚ) - I.T + I.w i / 2) := by
  have hk : (I.c i : ℚ) * I.k i = I.M := by
    exact_mod_cast Nat.div_mul_cancel (I.k_dvd_M i)
  have hT : I.T ≤ I.W := I.T_le
  have hc := I.c_pos i
  have hm := I.M_pos
  rw [k, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hT, Nat.cast_ofNat] at hk
  unfold ε
  field_simp
  linarith

theorem inv_c_le (i : ι) : 1 / (I.c i : ℚ) ≤ 3 * I.t / 2 := by
  rw [I.inv_c_eq, t, show 3 * (I.ε * I.W) / 2 = I.ε * (3 * I.W / 2) by ring]
  apply mul_le_mul_of_nonneg_left _ I.ε_pos.le
  linarith [show (I.w i : ℚ) ≤ I.W by exact_mod_cast I.w_le_W i,
    show 0 ≤ (I.T : ℚ) by positivity]

theorem c_gt_two (i : ι) : 2 < I.c i := by
  have hc := I.c_pos i
  have h : 1 / (I.c i : ℚ) < 1 / 2 := by linarith [I.inv_c_le i, I.t_le]
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)] at h
  norm_num at h
  exact_mod_cast h

theorem two_w_lt_M (i : ι) : 2 * I.w i < I.M := by
  have hm := I.M_pos
  have h := I.u_lt_one i
  rw [u, ε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity), one_mul] at h
  exact_mod_cast h

theorem N_pos : 0 < I.N :=
  prod_pos fun _ _ => Nat.add_pos_left I.M_pos _

theorem Q_pos : 0 < I.Q :=
  prod_pos fun i _ => Nat.sub_pos_of_lt (I.two_w_lt_M i)

theorem L_ge : I.M^3 ≤ I.L :=
  (Nat.le_mul_of_pos_right _ I.N_pos).trans (Nat.le_mul_of_pos_right _ I.Q_pos)

theorem L_pos : 0 < I.L := (pow_pos I.M_pos 3).trans_le I.L_ge

theorem one_add_u_eq (i : ι) :
    1 + I.u i = ((I.M + 2 * I.w i : ℕ) : ℚ) / I.M := by
  have hm := I.M_pos
  unfold u ε
  push_cast
  field_simp

theorem one_sub_u_eq (i : ι) :
    1 - I.u i = ((I.M - 2 * I.w i : ℕ) : ℚ) / I.M := by
  have hm := I.M_pos
  rw [Nat.cast_sub (I.two_w_lt_M i).le]
  unfold u ε
  push_cast
  field_simp

theorem D_eq (i : ι) : (I.D i : ℚ) = I.L * I.u i / (1 + I.u i) := by
  have h : I.M + 2 * I.w i ∣ I.N :=
    dvd_prod_of_mem (fun j => I.M + 2 * I.w j) (mem_univ i)
  have hd : I.M + 2 * I.w i ∣ I.L := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
  have hm := I.M_pos
  rw [D, Nat.cast_div_charZero (dvd_mul_of_dvd_left hd _), I.one_add_u_eq]
  unfold u ε
  push_cast
  field_simp

theorem d_eq (i : ι) : (I.d i : ℚ) = I.L * I.u i / I.c i := by
  have h : I.M * I.c i ∣ I.M^3 := by
    rw [pow_succ, sq]
    exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_refl _) (I.c_dvd_M i)) _
  have hd : I.M * I.c i ∣ I.L := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
  rw [d, Nat.cast_div_charZero (dvd_mul_of_dvd_left hd _)]
  unfold u ε
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem b_eq (i : ι) : (I.b i : ℚ) = I.L * I.u i / (I.c i * (1 - I.u i)) := by
  have h : I.M - 2 * I.w i ∣ I.Q :=
    dvd_prod_of_mem (fun j => I.M - 2 * I.w j) (mem_univ i)
  have hc : I.c i ∣ I.M^3 := (I.c_dvd_M i).trans (dvd_pow_self _ (by decide))
  have hd : I.c i * (I.M - 2 * I.w i) ∣ I.L := mul_dvd_mul (dvd_mul_of_dvd_left hc _) h
  have hm := I.M_pos
  rw [b, Nat.cast_div_charZero (dvd_mul_of_dvd_left hd _), I.one_sub_u_eq]
  unfold u ε
  push_cast
  field_simp

theorem d_gt_two (i : ι) : 2 < I.d i := by
  have hc := Nat.le_of_dvd I.M_pos (I.c_dvd_M i)
  have hm : 3 ≤ I.M := by
    have h := I.two_w_lt_M i
    have hw := I.w_pos i
    omega
  change 3 ≤ I.L * (2 * I.w i) / (I.M * I.c i)
  rw [Nat.le_div_iff_mul_le (mul_pos I.M_pos (I.c_pos i))]
  calc
    3 * (I.M * I.c i) ≤ I.M * (I.M * I.M) := Nat.mul_le_mul hm (Nat.mul_le_mul_left _ hc)
    _ = I.M^3 := by ring
    _ ≤ I.L := I.L_ge
    _ ≤ _ := Nat.le_mul_of_pos_right _ (mul_pos (by decide) (I.w_pos i))

theorem d_lt_D (i : ι) : I.d i < I.D i := by
  apply Nat.cast_lt (α := ℚ) |>.mp
  rw [I.d_eq, I.D_eq]
  have hu := I.u_pos i
  have hl := I.L_pos
  have hc : (2 : ℚ) < I.c i := by exact_mod_cast I.c_gt_two i
  exact div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith [I.u_lt_one i])

theorem d_lt_b (i : ι) : I.d i < I.b i := by
  apply Nat.cast_lt (α := ℚ) |>.mp
  rw [I.d_eq, I.b_eq]
  have hu := I.u_pos i
  have hl := I.L_pos
  have hc : 0 < (I.c i : ℚ) := Nat.cast_pos.mpr (I.c_pos i)
  apply div_lt_div_of_pos_left (by positivity) (mul_pos hc (sub_pos.mpr (I.u_lt_one i)))
  exact mul_lt_of_lt_one_right hc (sub_lt_self _ hu)

theorem d_pos (i : ι) : 0 < I.d i := lt_trans (by decide) (I.d_gt_two i)

theorem D_pos (i : ι) : 0 < I.D i := (I.d_pos i).trans (I.d_lt_D i)

theorem b_pos (i : ι) : 0 < I.b i := (I.d_pos i).trans (I.d_lt_b i)

theorem B_pos (i : ι) : 0 < I.B i :=
  mul_pos (mul_pos (mul_pos (I.D_pos i) (I.c_pos i)) (I.d_pos i)) (I.b_pos i)

theorem B_le_H (i : ι) : I.B i ≤ I.H :=
  single_le_sum (f := I.B) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem H_pos : 0 < I.H := by
  obtain ⟨i, _, _⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, I.w i ≠ 0 from I.W_pos.ne')
  exact (I.B_pos i).trans_le (I.B_le_H i)

theorem Z_pos : 0 < I.Z :=
  mul_pos (mul_pos I.H_pos I.L_pos) (prod_pos fun i _ => I.D_pos i)

/-- Each bond is strictly smaller than the product of the other local dimensions
at either endpoint, so every singleton attachment expands. -/
theorem D_lt_cd (i : ι) : I.D i < I.c i * I.d i := by
  apply Nat.cast_lt (α := ℚ) |>.mp
  rw [Nat.cast_mul, I.D_eq, I.d_eq, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (I.c_pos i).ne')]
  exact div_lt_self (mul_pos (Nat.cast_pos.mpr I.L_pos) (I.u_pos i))
    (lt_add_of_pos_right _ (I.u_pos i))

theorem d_lt_cD (i : ι) : I.d i < I.c i * I.D i :=
  (I.d_lt_D i).trans_le (Nat.le_mul_of_pos_left _ (I.c_pos i))

theorem D_lt_H (i : ι) : I.D i < I.H := by
  have h : I.D i < I.D i * I.c i :=
    lt_mul_of_one_lt_right (I.D_pos i) (lt_trans (by decide) (I.c_gt_two i))
  exact (h.trans_le ((Nat.le_mul_of_pos_right _ (I.d_pos i)).trans
    (Nat.le_mul_of_pos_right _ (I.b_pos i)))).trans_le (I.B_le_H i)

theorem D_lt_hub [DecidableEq ι] (i : ι) : I.D i < I.H * ∏ j ∈ univ.erase i, I.D j :=
  (I.D_lt_H i).trans_le (Nat.le_mul_of_pos_right _ (prod_pos fun j _ => I.D_pos j))

theorem inv_L_le : 1 / (I.L : ℚ) ≤ 2 * I.t^3 := by
  have hm := I.M_pos
  have h : 1 / (I.M : ℚ) ≤ I.t := by
    rw [t, ε, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [show (1 : ℚ) ≤ I.W by exact_mod_cast I.W_pos]
  calc
    1 / (I.L : ℚ) ≤ 1 / (I.M : ℚ)^3 :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast I.L_ge)
    _ = (1 / (I.M : ℚ))^3 := by rw [div_pow, one_pow]
    _ ≤ I.t^3 := pow_le_pow_left₀ (by positivity) h _
    _ ≤ _ := by linarith [pow_pos I.t_pos 3]

theorem bill_le (S : Finset ι) : (↑(∑ i ∈ S, I.B i) : ℚ) / I.Z ≤ 2 * I.t^3 := by
  apply le_trans _ I.inv_L_le
  have hs : ∑ i ∈ S, I.B i ≤ I.H :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have h : (∑ i ∈ S, I.B i) * I.L ≤ I.Z :=
    (Nat.mul_le_mul_right _ hs).trans (Nat.le_mul_of_pos_right _ (prod_pos fun i _ => I.D_pos i))
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr I.Z_pos) (Nat.cast_pos.mpr I.L_pos), one_mul]
  exact_mod_cast h

theorem P_eq : I.P = (I.N : ℚ) / I.Q := by
  have hm : (I.M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr I.M_pos.ne'
  unfold P N Q
  rw [Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
  apply prod_congr rfl
  intro i _
  rw [I.one_add_u_eq, I.one_sub_u_eq, div_div_div_cancel_right₀ hm]

/-- One arm already supplies the lower bound needed for strict positivity. -/
private theorem one_add_ε_le_P : 1 + I.ε ≤ I.P := by
  obtain ⟨i, _, _⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, I.w i ≠ 0 from I.W_pos.ne')
  have hu (j : ι) : 1 + I.u j ≤ (1 + I.u j) / (1 - I.u j) := by
    rw [le_div_iff₀ (sub_pos.mpr (I.u_lt_one j))]
    exact mul_le_of_le_one_right (by linarith [I.u_pos j]) (by linarith [I.u_pos j])
  have hi : I.ε ≤ I.u i :=
    le_mul_of_one_le_right I.ε_pos.le (by exact_mod_cast I.w_pos i)
  calc
    1 + I.ε ≤ 1 + I.u i := add_le_add_right hi _
    _ ≤ (1 + I.u i) / (1 - I.u i) := hu i
    _ = ∏ j ∈ ({i} : Finset ι), (1 + I.u j) / (1 - I.u j) := by rw [prod_singleton]
    _ ≤ I.P := prod_le_prod_of_subset_of_one_le₀ (subset_univ _)
      (fun j _ => by linarith [hu j, I.u_pos j]) (fun j _ _ => by linarith [hu j, I.u_pos j])

theorem U_pos : 0 < I.U := by
  have ht : (I.T : ℚ)^2 ≤ (I.W : ℚ)^3 := by
    exact_mod_cast (Nat.pow_le_pow_left I.T_le 2).trans (Nat.pow_le_pow_right I.W_pos (by decide : 2 ≤ 3))
  have h : I.ε * (I.T : ℚ)^2 < 1 :=
    lt_of_le_of_lt ((mul_le_mul_of_nonneg_left ht I.ε_pos.le).trans I.small) (by norm_num)
  apply mul_pos (Nat.cast_pos.mpr I.Z_pos)
  linarith [I.one_add_ε_le_P, mul_lt_mul_of_pos_left h I.ε_pos, sq_nonneg I.ε]

end Instance

end JoinOrder.TTN.Spider
