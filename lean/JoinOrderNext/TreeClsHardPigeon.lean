import JoinOrder.StrongHardnessComplete

/-!
# Close ratios of powers of two and three

The dyadic mantissas of `3^i` lie in `[1, 2)`. Binning them at width `1/H` gives
a multiplicative approximation because each possible denominator is at least one.
-/

namespace JoinOrder.TreeClsHard

open Finset

private def dyadicExp (i : ℕ) : ℕ := Nat.log 2 (3 ^ i)

private def mantissa (i : ℕ) : ℚ := 3 ^ i / 2 ^ dyadicExp i

private theorem mantissa_bounds (i : ℕ) : 1 ≤ mantissa i ∧ mantissa i < 2 := by
  unfold mantissa dyadicExp
  have hp : 0 < (2 : ℚ) ^ Nat.log 2 (3 ^ i) := by positivity
  rw [one_le_div hp, div_lt_iff₀ hp, mul_comm (2 : ℚ), ← pow_succ]
  constructor
  · exact_mod_cast Nat.pow_log_le_self 2 (show (3 : ℕ) ^ i ≠ 0 by positivity)
  · exact_mod_cast Nat.lt_pow_succ_log_self Nat.one_lt_two (3 ^ i)

private theorem same_bin (H : ℕ) (hH : 1 ≤ H) :
    ∃ i j : ℕ, i < j ∧ j ≤ 2 * H ∧ ⌊mantissa i * H⌋₊ = ⌊mantissa j * H⌋₊ := by
  let bin (i : ℕ) := ⌊mantissa i * H⌋₊
  have maps : Set.MapsTo bin ↑(range (2 * H + 1)) ↑(range (2 * H)) := by
    intro i _
    obtain ⟨hl, hu⟩ := mantissa_bounds i
    apply mem_range.mpr
    apply (Nat.floor_lt (show 0 ≤ mantissa i * H by positivity)).mpr
    push_cast
    exact mul_lt_mul_of_pos_right hu (by positivity)
  have hc : (range (2 * H)).card < (range (2 * H + 1)).card := by simp
  obtain ⟨i, hi, j, hj, hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc maps
  rw [mem_range] at hi hj
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨i, j, h, Nat.le_of_lt_succ hj, heq⟩
  · exact ⟨j, i, h, Nat.le_of_lt_succ hi, heq.symm⟩

private theorem ratio_le_of_same_bin {H : ℕ} (hH : 1 ≤ H) {x y : ℚ} (hy : 1 ≤ y)
    (heq : ⌊x * H⌋₊ = ⌊y * H⌋₊) : x / y ≤ 1 + 1 / (H : ℚ) := by
  have hxy : x * H < y * H + 1 := calc
    x * H < (⌊x * H⌋₊ : ℚ) + 1 := Nat.lt_floor_add_one _
    _ ≤ y * H + 1 := by
      rw [heq]
      exact add_le_add_left (Nat.floor_le (by positivity)) _
  rw [div_le_iff₀ (by positivity : 0 < y), add_mul, one_mul, div_mul_eq_mul_div, one_mul,
    ← sub_le_iff_le_add', le_div_iff₀ (by positivity : (0 : ℚ) < H)]
  linarith only [hxy, hy]

/-- Two positive powers, one of two and one of three, with larger-to-smaller ratio
at most `1 + 1/H` and exponents bounded linearly in `H`. -/
theorem smooth_pigeonhole (H : ℕ) (hH : 1 ≤ H) :
    ∃ u v : ℕ, 1 ≤ u ∧ u ≤ 8 * H ∧ 1 ≤ v ∧ v ≤ 4 * H ∧
      ((1 < (2 : ℚ)^u / 3^v ∧ (2 : ℚ)^u / 3^v ≤ 1 + 1 / (H : ℚ)) ∨
       (1 < (3 : ℚ)^v / 2^u ∧ (3 : ℚ)^v / 2^u ≤ 1 + 1 / (H : ℚ))) := by
  obtain ⟨i, j, hij, hj, heq⟩ := same_bin H hH
  have hinc : dyadicExp i < dyadicExp j := calc
    dyadicExp i < Nat.log 2 (3 ^ i * 2) := by
      rw [Nat.log_mul_base Nat.one_lt_two (by positivity)]
      exact Nat.lt_succ_self _
    _ ≤ Nat.log 2 (3 ^ (i + 1)) := by
      rw [pow_succ]
      exact Nat.log_mono_right (Nat.mul_le_mul_left _ (by decide))
    _ ≤ dyadicExp j := Nat.log_mono_right (Nat.pow_le_pow_right (by decide) hij)
  have hbound : dyadicExp j ≤ 2 * j := calc
    dyadicExp j ≤ Nat.log 2 ((2 ^ 2) ^ j) :=
      Nat.log_mono_right (Nat.pow_le_pow_left (by decide) j)
    _ = 2 * j := by rw [← pow_mul, Nat.log_pow Nat.one_lt_two]
  let u := dyadicExp j - dyadicExp i
  let v := j - i
  have hu : 1 ≤ u := by omega
  refine ⟨u, v, hu, by omega, by omega, by omega, ?_⟩
  have hratio : mantissa j / mantissa i = (3 : ℚ)^v / 2^u := by
    unfold mantissa
    rw [div_div_div_comm]
    simp only [u, v, pow_sub₀ (3 : ℚ) (by norm_num) hij.le,
      pow_sub₀ (2 : ℚ) (by norm_num) hinc.le, div_eq_mul_inv]
  have hne : (2 : ℚ)^u ≠ 3^v := by
    suffices (2 : ℕ)^u ≠ 3^v by exact_mod_cast this
    intro h
    have hd : 2 ∣ 3^v := h ▸ dvd_pow_self 2 (Nat.ne_of_gt hu)
    exact (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hd)
  rcases lt_or_gt_of_ne hne with h | h
  · right
    refine ⟨(one_lt_div (by positivity)).mpr h, ?_⟩
    rw [← hratio]
    exact ratio_le_of_same_bin hH (mantissa_bounds i).1 heq.symm
  · left
    refine ⟨(one_lt_div (by positivity)).mpr h, ?_⟩
    rw [← inv_div, ← hratio, inv_div]
    exact ratio_le_of_same_bin hH (mantissa_bounds j).1 heq

end JoinOrder.TreeClsHard
