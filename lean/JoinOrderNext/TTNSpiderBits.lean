module

public import JoinOrderNext.TTNSpiderInteger
public import Mathlib.Data.Nat.Size

@[expose] public section

/-! # Bit complexity of the spider dimensions and decision threshold

We count binary digits (`Nat.size`) of the positive input weights and target.
The output counts the hub and all four dimensions per arm, and the reduced
numerator and denominator of the strict rational threshold. The topology is
fixed by the number of arms, which is at most the input length. -/

namespace JoinOrder.TTN.Spider.Instance

open Finset

variable {ι : Type*} [Fintype ι] (I : Instance ι)

/-- A common denominator and natural numerator for the *exact* threshold. -/
def thresholdDen : ℕ := 2 * I.M^2 * I.Q

def thresholdNum : ℕ := I.Z * (I.N * I.M^2 + 2 * I.Q - I.Q * (I.M^2 + 4 * I.T^2))

theorem thresholdDen_pos : 0 < I.thresholdDen :=
  mul_pos (mul_pos (by decide) (pow_pos I.M_pos _)) I.Q_pos

theorem threshold_eq : I.U = (I.thresholdNum : ℚ) / I.thresholdDen := by
  have hm := I.M_pos
  have hq := I.Q_pos
  have hd : 0 < (I.thresholdDen : ℚ) := Nat.cast_pos.mpr I.thresholdDen_pos
  have hz : 0 < (I.Z : ℚ) := Nat.cast_pos.mpr I.Z_pos
  have heq : I.U * I.thresholdDen = (I.Z : ℚ) *
      (↑(I.N * I.M^2 + 2 * I.Q : ℕ) - ↑(I.Q * (I.M^2 + 4 * I.T^2) : ℕ)) := by
    rw [U, I.P_eq, ε, thresholdDen]
    push_cast
    field_simp
    ring
  have h₀ := mul_pos I.U_pos hd
  rw [heq] at h₀
  have hpos := pos_of_mul_pos_right h₀ hz.le
  have h : I.Q * (I.M^2 + 4 * I.T^2) ≤ I.N * I.M^2 + 2 * I.Q := by
    exact_mod_cast (sub_pos.mp hpos).le
  rw [eq_div_iff hd.ne', heq, thresholdNum, Nat.cast_mul I.Z, Nat.cast_sub h]

theorem thresholdNum_pos : 0 < I.thresholdNum := by
  have h := I.U_pos
  rw [I.threshold_eq] at h
  rw [lt_div_iff₀ (Nat.cast_pos.mpr I.thresholdDen_pos), zero_mul] at h
  exact Nat.cast_pos.mp h

/-- The extra factor of `M` in `L` also clears the threshold: `M` is even,
so `2 M² Q` divides `L` and hence `Z`. No rounding is necessary. -/
theorem thresholdDen_dvd_Z : I.thresholdDen ∣ I.Z := by
  have he : 2 ∣ I.M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 2 ∣ 1000) _) _
  have hm : 2 * I.M^2 ∣ I.M^3 := by
    rw [pow_succ' I.M 2]
    exact mul_dvd_mul he (dvd_refl _)
  have hl : I.thresholdDen ∣ I.L := mul_dvd_mul (dvd_mul_of_dvd_left hm _) (dvd_refl _)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hl _) _

def integerThreshold : ℕ := I.thresholdNum / I.thresholdDen

theorem integerThreshold_eq : (I.integerThreshold : ℚ) = I.U := by
  rw [I.threshold_eq]
  exact Nat.cast_div_charZero (dvd_mul_of_dvd_left I.thresholdDen_dvd_Z _)

theorem integerThreshold_pos : 0 < I.integerThreshold := by
  rw [← Nat.cast_pos (α := ℚ), I.integerThreshold_eq]
  exact I.U_pos

/-- Reduction to lowest terms never increases either positive component. -/
theorem threshold_reduced_le :
    I.U.num.natAbs ≤ I.thresholdNum ∧ I.U.den ≤ I.thresholdDen := by
  rw [← I.integerThreshold_eq, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast]
  exact ⟨Nat.div_le_self _ _, I.thresholdDen_pos⟩

private theorem size_mul {x y a b : ℕ} (hx : x.size ≤ a) (hy : y.size ≤ b) :
    (x * y).size ≤ a + b := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp hx) (Nat.size_le.mp hy)

private theorem size_add {x y a b : ℕ} (hx : x.size ≤ a) (hy : y.size ≤ b) :
    (x + y).size ≤ a + b + 1 := by
  have hx' : x < 2 ^ (a + b) := Nat.size_le.mp (hx.trans (Nat.le_add_right _ _))
  have hy' : y < 2 ^ (a + b) := Nat.size_le.mp (hy.trans (Nat.le_add_left _ _))
  rw [Nat.size_le, pow_succ]
  omega

private theorem size_pow {x a : ℕ} (hx : x.size ≤ a) (k : ℕ) :
    (x^k).size ≤ k * a + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul, add_right_comm]
    exact size_mul ih hx

private theorem size_prod {f : ι → ℕ} {a : ℕ} (h : ∀ i, (f i).size ≤ a) :
    (∏ i, f i).size ≤ Fintype.card ι * a + 1 := by
  suffices ∀ s : Finset ι, (∏ i ∈ s, f i).size ≤ s.card * a + 1 by simpa using this univ
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, Nat.succ_mul, add_comm (s.card * a), add_assoc]
    exact size_mul (h i) ih

private theorem size_sum (f : ι → ℕ) :
    (∑ i, f i).size ≤ (∑ i, (f i).size) + Fintype.card ι := by
  suffices ∀ s : Finset ι, (∑ i ∈ s, f i).size ≤ (∑ i ∈ s, (f i).size) + s.card by
    simpa using this univ
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, card_insert_of_notMem hi, ← add_assoc, add_assoc (f i).size]
    exact size_add le_rfl ih

/-- Number of bits in the positive input numbers (without separators). -/
def inputBits : ℕ := (∑ i, (I.w i).size) + I.T.size

/-- The four dimensions on every arm and the hub output. -/
def dimensionBits : ℕ :=
  I.H.size + ∑ i, ((I.c i).size + (I.D i).size + (I.d i).size + (I.b i).size)

/-- Include both components of the reduced rational decision threshold. -/
def outputBits : ℕ := I.dimensionBits + I.U.num.natAbs.size + I.U.den.size

/-- The common multiples, arm bills, normalization and unreduced threshold. -/
def intermediateBits : ℕ :=
  I.W.size + (∑ i, (I.k i).size) + I.M.size + I.N.size + I.Q.size + I.L.size +
    (∑ i, (I.B i).size) + I.Z.size + I.thresholdNum.size + I.thresholdDen.size

def bitBudget (n : ℕ) : ℕ := 60 * n^4 + 314 * n^3 + 798 * n^2 + 814 * n + 140

def intermediateBudget (n : ℕ) : ℕ := 66 * n^4 + 361 * n^3 + 952 * n^2 + 1067 * n + 275

theorem card_le_inputBits : Fintype.card ι ≤ I.inputBits := by
  have h : ∑ _i : ι, 1 ≤ ∑ i, (I.w i).size :=
    sum_le_sum (fun i _ => Nat.size_pos.mpr (I.w_pos i))
  exact (show Fintype.card ι ≤ ∑ i, (I.w i).size by simpa using h).trans (Nat.le_add_right _ _)

private theorem w_size_le (i : ι) : (I.w i).size ≤ I.inputBits :=
  (single_le_sum (f := fun j => (I.w j).size) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
    (Nat.le_add_right _ _)

private theorem sum_bound {f : ι → ℕ} {a : ℕ} (h : ∀ i, f i ≤ a) :
    ∑ i, f i ≤ I.inputBits * a := by
  have hle : (∑ i, f i) ≤ ∑ _i : ι, a := sum_le_sum (fun i _ => h i)
  exact hle.trans (show (∑ _i : ι, a) ≤ I.inputBits * a by
    simpa using Nat.mul_le_mul_right a I.card_le_inputBits)

private theorem prod_bound {f : ι → ℕ} {a : ℕ} (h : ∀ i, (f i).size ≤ a) :
    (∏ i, f i).size ≤ I.inputBits * a + 1 :=
  (size_prod h).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ I.card_le_inputBits) _)

/-- Both common multiples use only products over the input arms. Carry the
size estimates through the integer expression tree before collecting terms. -/
theorem bit_bounds : I.outputBits ≤ bitBudget I.inputBits ∧
    I.intermediateBits ≤ intermediateBudget I.inputBits := by
  have h₂ : Nat.size 2 ≤ 2 := by decide
  have h₁₀₀₀ : Nat.size 1000 ≤ 10 := by decide
  have hW : I.W.size ≤ 2 * I.inputBits := by
    rw [two_mul]
    exact (size_sum I.w).trans (Nat.add_le_add (Nat.le_add_right _ _) I.card_le_inputBits)
  have hk (i : ι) := size_add (size_mul h₂
    ((Nat.size_le_size (Nat.sub_le I.W I.T)).trans hW)) (I.w_size_le i)
  have hM := size_mul (size_mul h₁₀₀₀ (size_pow (size_add hW Nat.size_one.le) 3)) (I.prod_bound hk)
  have hw (i : ι) := size_mul h₂ (I.w_size_le i)
  have hN := I.prod_bound (fun i => size_add hM (hw i))
  have hQ : I.Q ≤ I.N := prod_le_prod fun i _ =>
    (Nat.sub_le I.M (2 * I.w i)).trans (Nat.le_add_right _ _)
  have hQbits := (Nat.size_le_size hQ).trans hN
  have hL := size_mul (size_mul (size_pow hM 3) hN) hQbits
  have hc (i : ι) := (Nat.size_le_size (Nat.div_le_self I.M (I.k i))).trans hM
  have hdim (i : ι) (q : ℕ) :=
    (Nat.size_le_size (Nat.div_le_self (I.L * (2 * I.w i)) q)).trans (size_mul hL (hw i))
  have hD (i : ι) := hdim i (I.M + 2 * I.w i)
  have hd (i : ι) := hdim i (I.M * I.c i)
  have hb (i : ι) := hdim i (I.c i * (I.M - 2 * I.w i))
  have hB := I.sum_bound (fun i => size_mul (size_mul (size_mul (hD i) (hc i)) (hd i)) (hb i))
  have hH := (size_sum I.B).trans (Nat.add_le_add hB I.card_le_inputBits)
  have hZ := size_mul (size_mul hH hL) (I.prod_bound hD)
  have hNum := size_mul hZ ((Nat.size_le_size (Nat.sub_le _ (I.Q * (I.M^2 + 4 * I.T^2)))).trans
    (size_add (size_mul hN (size_pow hM 2)) (size_mul h₂ hQbits)))
  have hDen := size_mul (size_mul h₂ (size_pow hM 2)) hQbits
  have hArms := I.sum_bound (fun i => Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (hc i) (hD i)) (hd i)) (hb i))
  constructor
  · have hnum := (Nat.size_le_size I.threshold_reduced_le.1).trans hNum
    have hden := (Nat.size_le_size I.threshold_reduced_le.2).trans hDen
    refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hH hArms) hnum) hden).trans_eq ?_
    unfold bitBudget
    ring
  · have h₁ := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hW (I.sum_bound hk)) hM) hN
    have h₂ := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h₁ hQbits) hL) hB
    refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h₂ hZ) hNum) hDen).trans_eq ?_
    unfold intermediateBudget
    ring

theorem outputBits_le : I.outputBits ≤ bitBudget I.inputBits := I.bit_bounds.1

/-- The same budget covers an integer-only encoding of the decision instance. -/
theorem integerOutputBits_le : I.dimensionBits + I.integerThreshold.size ≤ bitBudget I.inputBits := by
  have h := I.outputBits_le
  rw [outputBits, ← I.integerThreshold_eq, Rat.num_natCast, Int.natAbs_natCast] at h
  exact (Nat.le_add_right _ _).trans h

end JoinOrder.TTN.Spider.Instance
