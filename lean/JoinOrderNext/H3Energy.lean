import JoinOrderNext.H3Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum

/-! # The three-arm quadratic energy

Regroup by ordered rows. On locked rows the six off-arm interactions cancel down
to a rank-one product. For an arbitrary mask, charge the possible loss of each
cross term to its unlocked endpoints when repairing the rows simultaneously. -/

namespace JoinOrder.H3.Input
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} (p : Input n)

private def within (z : Mask n) (i : Fin n) : ℚ :=
  p.x (i, 0) * p.c (i, 1) * spin (z (i, 0)) * spin (z (i, 1)) +
  p.x (i, 0) * p.c (i, 2) * spin (z (i, 0)) * spin (z (i, 2)) +
  p.x (i, 1) * p.c (i, 2) * spin (z (i, 1)) * spin (z (i, 2))

private def cross (z : Mask n) (i j : Fin n) : ℚ := ∑ a : Arm, ∑ b : Arm,
  if a ≠ b then p.x (i, a) * p.c (j, b) * spin (z (i, a)) * spin (z (j, b)) else 0

private lemma energy_rows (z : Mask n) :
    p.energy z = (∑ i, p.within z i) + ∑ i, ∑ j, if i < j then p.cross z i j else 0 := by
  simp only [energy, Fintype.sum_prod_type, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  calc
    _ = ∑ j : Fin n, ((if i = j then p.within z i else 0) +
          (if i < j then p.cross z i j else 0)) := by
      apply sum_congr rfl
      intro j _
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hk : ∀ a b : Arm, key (i, a) < key (j, b) := by
          intro a b; simp only [key]; omega
        simp [hk, hij, hij.ne, cross]
      · have hk : ∀ a b : Arm, key (i, a) < key (i, b) ↔ a < b := by
          intro a b; exact Nat.add_lt_add_iff_left
        simp only [hk, Fin.sum_univ_three, within]
        simp +decide
      · have hk : ∀ a b : Arm, ¬key (i, a) < key (j, b) := by
          intro a b; simp only [key]; omega
        simp [hk, hji.not_gt, hji.ne']
    _ = _ := by simp [sum_add_distrib]

private lemma within_lock (s : Signs n) (i : Fin n) :
    p.within (lock s) i = -p.x (i, 0) * p.c (i, 1) - p.x (i, 1) * p.c (i, 2) +
      p.x (i, 0) * p.c (i, 2) := by
  cases h : s i <;> simp [within, lock, spin, h] <;> ring

private lemma cross_lock (s : Signs n) (i j : Fin n) :
    p.cross (lock s) i j = 4 / 7 * ((spin (s i) * p.w i) * (spin (s j) * p.w j)) := by
  have h (b : Bool) : spin (!b) = -spin b := by cases b <;> simp [spin]
  simp only [cross, Fin.sum_univ_three, lock, x, c]
  simp +decide [h]
  ring

private lemma sq_sum (u : Fin n → ℚ) :
    (∑ i, u i) ^ 2 = (∑ i, u i ^ 2) + 2 * ∑ i, ∑ j, if i < j then u i * u j else 0 := by
  rw [sq, Fintype.sum_mul_sum]
  calc
    _ = ∑ i, ∑ j, ((if i = j then u i ^ 2 else 0) + (if i < j then u i * u j else 0) +
          (if j < i then u j * u i else 0)) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, hij.ne, hij.not_gt]
      · simp [sq]
      · simp [hji, hji.ne', hji.not_gt, mul_comm]
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
      rw [sum_comm (f := fun i j => if j < i then u j * u i else 0)]
      ring

/-- The locked subspace records precisely the square of the PARTITION imbalance. -/
theorem locked_energy (s : Signs n) :
    p.energy (lock s) = p.target + 2 * p.imbalance s ^ 2 / 7 := by
  let u := fun i => spin (s i) * (p.w i : ℚ)
  have hdiag (i : Fin n) : 2 * (p.w i : ℚ) ^ 2 / 7 = 2 / 7 * u i ^ 2 := by
    cases h : s i <;> simp [u, spin, h] <;> ring
  have hcross (i j : Fin n) : (if i < j then p.cross (lock s) i j else 0) =
      4 / 7 * (if i < j then u i * u j else 0) := by
    split <;> simp [cross_lock, u]
  rw [energy_rows, show p.imbalance s = ∑ i, u i from rfl, sq_sum]
  simp only [within_lock, hcross, target, hdiag, sum_sub_distrib, ← mul_sum]
  ring

private lemma scales (i : Fin n) :
    100 * (p.w i : ℚ) ≤ p.L i ∧ 100 * (p.w i : ℚ) ≤ p.K i := by
  have hw : (p.w i : ℚ) ≤ p.W :=
    single_le_sum (f := fun j => (p.w j : ℚ)) (by intros; positivity) (mem_univ i)
  have hW : 0 ≤ p.W := le_trans (by positivity) hw
  have h (m : ℕ) : 100 * (p.w i : ℚ) ≤ 100 * p.W * 1024 ^ m := by
    exact (mul_le_mul_of_nonneg_left hw (by norm_num : (0 : ℚ) ≤ 100)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  exact ⟨h _, h _⟩

private lemma scale_lower (i : Fin n) : 100 ≤ p.L i ∧ 100 ≤ p.K i := by
  have h : (1 : ℚ) ≤ p.w i := by exact_mod_cast p.pos i
  obtain ⟨hl, hk⟩ := p.scales i
  constructor <;> linarith

/-- Works in either order of the rows: the used exponents form a subset of a range. -/
private lemma geom_bound (s : Finset (Fin n)) (r : Fin n → ℕ) (hinj : Function.Injective r)
    (m : ℕ) (hlt : ∀ j ∈ s, r j < m) (b : ℚ) (hb : 0 ≤ b) :
    (∑ j ∈ s, b * 1024 ^ r j) * 1023 ≤ b * 1024 ^ m := by
  have sub : s.image r ⊆ range m := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (hlt _ hj)
  have h := sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ => (1024 : ℚ) ^ k)
    sub (by intros; positivity)
  rw [← mul_sum, ← sum_image (f := fun k : ℕ => (1024 : ℚ) ^ k) hinj.injOn, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hb
  linarith only [h, geom_sum_mul (1024 : ℚ) m]

private def weight (i j : Fin n) : ℚ := if i < j then p.L i * p.K j else 0

private lemma tails (i : Fin n) :
    360 * ((∑ j, p.weight i j) + ∑ j, p.weight j i) + 10 ≤ 4 / 5 * (p.L i * p.K i) := by
  have hW : 0 ≤ p.W := sum_nonneg (by intros; positivity)
  obtain ⟨hl, hk⟩ := p.scale_lower i
  have h₁ : (∑ j : Fin n with i < j, p.K j) * 1023 ≤ p.K i := by
    apply geom_bound _ (fun j : Fin n => n - 1 - j.val) _ _ _ _ (by positivity)
    · intro a b hab; dsimp at hab; omega
    · intro j hj; have := (mem_filter.mp hj).2; omega
  have h₂ : (∑ j : Fin n with j < i, p.L j) * 1023 ≤ p.L i := by
    apply geom_bound _ Fin.val Fin.val_injective _ _ _ (by positivity)
    exact fun j hj => (mem_filter.mp hj).2
  have h₃ : (10000 : ℚ) ≤ p.L i * p.K i := by
    exact (by norm_num : (10000 : ℚ) ≤ 100 * 100).trans
      (mul_le_mul hl hk (by norm_num) (by linarith))
  simp only [weight, ← sum_filter, ← mul_sum, ← sum_mul]
  linarith only [h₃, mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ p.L i),
    mul_le_mul_of_nonneg_right h₂ (by linarith : 0 ≤ p.K i)]

private lemma spin_abs (b : Bool) : |spin b| = 1 := by cases b <;> norm_num [spin]

/-- Bounding all nine terms (including the three zeros) still leaves room for both tails. -/
private lemma cross_abs (z : Mask n) (i j : Fin n) :
    |p.cross z i j| ≤ 180 * (p.L i * p.K j) := by
  have hl := (p.scales i).1
  have hk := (p.scales j).2
  have hi := Nat.cast_nonneg (α := ℚ) (p.w i)
  have hj := Nat.cast_nonneg (α := ℚ) (p.w j)
  have hli : 0 ≤ p.L i := by linarith
  have hkj : 0 ≤ p.K j := by linarith
  have hx (a : Arm) : |p.x (i, a)| ≤ 4 * p.L i := by
    simp only [x, abs_le]; split_ifs <;> constructor <;> linarith
  have hc (b : Arm) : |p.c (j, b)| ≤ 5 * p.K j := by
    simp only [c, abs_le]; split_ifs <;> constructor <;> linarith
  unfold cross
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _a : Arm, ∑ _b : Arm, (4 * p.L i) * (5 * p.K j) := by
      refine sum_le_sum fun a _ => (abs_sum_le_sum_abs _ _).trans ?_
      refine sum_le_sum fun b _ => ?_
      split_ifs
      · simp only [abs_mul, spin_abs, mul_one]
        exact mul_le_mul (hx a) (hc b) (abs_nonneg _) (by positivity)
      · rw [abs_zero]; positivity
    _ = _ := by simp only [Fin.sum_univ_three]; ring

private def aligned (z : Mask n) (i : Fin n) : Prop :=
  z (i, 1) = !(z (i, 0)) ∧ z (i, 2) = z (i, 0)

private def mark (z : Mask n) (i : Fin n) : ℚ := if aligned z i then 0 else 1

private lemma mark_nonneg (z : Mask n) (i : Fin n) : 0 ≤ mark z i := by
  unfold mark; split <;> norm_num

private lemma within_gap (s : Signs n) (z : Mask n) (i : Fin n) :
    p.within (lock s) i + mark z i * (4 / 5 * (p.L i * p.K i)) ≤ p.within z i := by
  obtain ⟨hl, hk⟩ := p.scales i
  have hw := Nat.cast_nonneg (α := ℚ) (p.w i)
  have hli : 0 ≤ p.L i := by linarith
  have hki : 0 ≤ p.K i := by linarith
  have hab : 99 / 100 * (p.L i * p.K i) ≤ p.x (i, 0) * p.c (i, 1) := by
    simp [x, c]
    linarith only [mul_le_mul_of_nonneg_left hk hli,
      mul_nonneg hw (show 0 ≤ p.K i - p.w i by linarith)]
  have hac : p.x (i, 0) * p.c (i, 2) ≤ 51 / 100 * (p.L i * p.K i) := by
    simp [x, c]
    linarith only [mul_le_mul_of_nonneg_right hl hki, mul_nonneg hli hki]
  have hbc : p.x (i, 1) * p.c (i, 2) = p.L i * p.K i := by simp [x, c]; ring
  rw [p.within_lock]
  have hpos := mul_nonneg hli hki
  cases ha : z (i, 0) <;> cases hb : z (i, 1) <;> cases hc : z (i, 2) <;>
    simp [mark, aligned, within, ha, hb, hc, spin] <;> linarith only [hab, hac, hbc, hpos]

private def firstSigns (z : Mask n) : Signs n := fun i => z (i, 0)

private lemma agree {z : Mask n} {i : Fin n} (h : aligned z i) (a : Arm) :
    lock (firstSigns z) (i, a) = z (i, a) := by
  fin_cases a <;> simp [lock, firstSigns, h.1, h.2]

private lemma cross_repair (z : Mask n) (i j : Fin n) :
    (if i < j then p.cross (lock (firstSigns z)) i j else 0) ≤
      (if i < j then p.cross z i j else 0) +
        360 * mark z i * p.weight i j + 360 * mark z j * p.weight i j := by
  by_cases hij : i < j
  · simp only [hij, weight, ite_true]
    by_cases h : aligned z i ∧ aligned z j
    · simp [cross, agree h.1, agree h.2, mark, h.1, h.2]
    have hmark : 1 ≤ mark z i + mark z j := by
      rcases not_and_or.mp h with hi | hj
      · simpa [mark, hi] using mark_nonneg z j
      · simpa [mark, hj] using mark_nonneg z i
    have h₁ := (abs_le.mp (p.cross_abs (lock (firstSigns z)) i j)).2
    have h₂ := (abs_le.mp (p.cross_abs z i j)).1
    have hprod : 0 ≤ p.L i * p.K j :=
      mul_nonneg (by linarith [(p.scale_lower i).1]) (by linarith [(p.scale_lower j).2])
    linarith only [h₁, h₂, mul_le_mul_of_nonneg_right hmark hprod]
  · simp [hij, weight]

/-- Each changed row funds its incident cross terms and retains ten units of surplus. -/
private lemma repair_gap (z : Mask n) :
    p.energy (lock (firstSigns z)) + 10 * (∑ i, mark z i) ≤ p.energy z := by
  have hrow (i : Fin n) :
      p.within (lock (firstSigns z)) i + 10 * mark z i +
        (∑ j, 360 * mark z i * p.weight i j) + (∑ j, 360 * mark z i * p.weight j i) ≤
        p.within z i := by
    rw [← mul_sum, ← mul_sum]
    linarith only [p.within_gap (firstSigns z) z i,
      mul_le_mul_of_nonneg_left (p.tails i) (mark_nonneg z i)]
  have hw := sum_le_sum (s := univ) (fun i _ => hrow i)
  have hc := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => p.cross_repair z i j))
  simp only [sum_add_distrib] at hw hc
  rw [sum_comm (f := fun i j => 360 * mark z j * p.weight i j)] at hc
  rw [energy_rows, energy_rows, mul_sum]
  linarith only [hw, hc]

/-- Any nonlocked mask has a uniform gap, independently of the signs on the other rows. -/
theorem energy_lower (z : Mask n) (h : ¬∃ s, z = lock s) : p.target + 10 ≤ p.energy z := by
  have hbad : ∃ i, ¬aligned z i := by
    by_contra! hgood
    apply h
    refine ⟨firstSigns z, ?_⟩
    funext ⟨i, a⟩
    exact (agree (hgood i) a).symm
  obtain ⟨i, hi⟩ := hbad
  have hsum : 1 ≤ ∑ j, mark z j := by
    simpa [mark, hi] using single_le_sum (f := mark z) (fun j _ => mark_nonneg z j) (mem_univ i)
  have hg := p.repair_gap z
  rw [locked_energy] at hg
  linarith only [hg, hsum, sq_nonneg (p.imbalance (firstSigns z))]

end
end JoinOrder.H3.Input
