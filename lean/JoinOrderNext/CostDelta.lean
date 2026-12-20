import JoinOrderNext.CostBasic
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Endpoint differences from optimal path ties

A four-path tie compares any state to a common small state when the multiplier
is below one. After normalization, symmetry lets us replace the other input
by one at sufficiently small outputs. Three-path ties propagate that equality
to every state for multipliers above one.
-/

namespace JoinOrder.CostEquivalence

noncomputable section

variable {cap : Bool} {c : LocalCost}

private theorem diff_eq_of_le (h : OutsideTie cap c) {x t p y d : ℚ}
    (hx : Step cap x p) (ht : Step cap t p) (hp : p < 1)
    (hy : 0 < y) (hd : 0 < d) (hdle : d ≤ p*y) :
    c x y (p*y) - c t y (p*y) = c x d (p*d) - c t d (p*d) := by
  -- Make the total of the two left outputs at most u, with u ≥ 1 for the cap.
  let u := max 1 (p*y / (1-p))
  have hu₁ : 1 ≤ u := le_max_left ..
  have hu := zero_lt_one.trans_le hu₁
  have hsum : p*y + p*u ≤ u := by
    have hbound : p*y / (1-p) ≤ u := le_max_right ..
    rw [div_le_iff₀ (sub_pos.mpr hp), mul_sub, mul_one, mul_comm u p] at hbound
    exact le_sub_iff_add_le.mp hbound
  let q := d/u
  let w := (p*y + p*u - d)/q
  have hq : 0 < q := div_pos hd hu
  have hqu : q*u = d := div_mul_cancel₀ _ hu.ne'
  have hqw : q*w = p*y + p*u - d := mul_div_cancel₀ _ hq.ne'
  have hpu : p*u ≤ q*w := by
    rw [hqw, le_sub_iff_add_le, add_comm (p*u)]
    exact add_le_add_left hdle _
  have hpos := mul_pos hx.2.1 hu
  have hw := pos_of_mul_pos_right (hpos.trans_le hpu) hq.le
  have hcap : u ≤ y*w := by
    apply le_of_mul_le_mul_left _ hq
    rw [hqu, mul_left_comm q y w]
    calc
      d ≤ p*y := hdle
      _ = y*p := mul_comm _ _
      _ ≤ y*(q*w) := mul_le_mul_of_nonneg_left
        ((le_mul_of_one_le_right hx.2.1.le hu₁).trans hpu) hy.le
  have hleft := (le_add_of_nonneg_right hpos.le (a := p*y)).trans hsum
  have hright : q*w ≤ u := hqw.le.trans ((sub_le_self _ hd.le).trans hsum)
  have tie := fun a (ha : Step cap a p) =>
    h a y w q p u q hy hw ha ⟨hq, hq, fun _ => le_rfl⟩ hu (fun _ => hcap)
      hleft hright hpu (by rw [hqw, hqu, sub_add_cancel])
  have ex := tie x hx
  have et := tie t ht
  rw [mul_assoc p q u, hqu] at ex et
  linear_combination ex - et

theorem constantDiff_small (h : OutsideTie cap c) : ConstantDiff cap c (fun p => p < 1) := by
  intro x t p y w hx ht hp hy hw
  have hd : 0 < min (p*y) (p*w) := lt_min (mul_pos hx.2.1 hy) (mul_pos hx.2.1 hw)
  exact (diff_eq_of_le h hx ht hp hy hd (min_le_left ..)).trans
    (diff_eq_of_le h hx ht hp hw hd (min_le_right ..)).symm

private theorem eq_of_small_output (hs : SymmetricCost c)
    (h : Normalized cap c (fun p => p < 1)) {x p y : ℚ} (hx : Step cap x p)
    (hy : 0 < y) (hpx : p*y < x) (hp₁ : p*y < 1) : c x y (p*y) = c (p*y) 1 (p*y) := by
  have hpos := mul_pos hx.2.1 hy
  have hsmall := (div_lt_one hx.1).mpr hpx
  have hy' : Step cap y (p*y/x) := by
    refine ⟨hy, div_pos hpos hx.1, fun hc => (div_le_iff₀ hx.1).mpr ?_⟩
    exact (mul_le_mul_of_nonneg_right (hx.2.2 hc) hy.le).trans_eq (mul_comm x y)
  have h₁ := h y (p*y/x) x hy' hsmall hx.1
  have h₂ := h 1 (p*y/x) x ⟨zero_lt_one, hy'.2.1, fun _ => hsmall.le⟩ hsmall hx.1
  rw [div_mul_cancel₀ _ hx.1.ne'] at h₁ h₂
  rw [hs x y, h₁, ← h₂, hs 1 x]
  simpa only [mul_one] using h x (p*y) 1 ⟨hx.1, hpos, fun _ => hpx.le⟩ hp₁ zero_lt_one

/-- After normalization below one, the differences for large multipliers actually vanish. -/
theorem normalized_ne_one (hs : SymmetricCost c) (hr : Rotation cap c)
    (h : Normalized cap c (fun p => p < 1)) : Normalized cap c (fun p => p ≠ 1) := by
  intro x p y hx hp hy
  rcases lt_or_gt_of_ne hp with hp | hp
  · exact h x p y hx hp hy
  have ht : Step cap p p := ⟨hx.2.1, hx.2.1, fun _ => le_rfl⟩
  have hb : 0 < min x 1 := lt_min hx.1 zero_lt_one
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (p*y / min x 1) hp
  replace hn := (div_lt_iff₀ hb).mp hn
  induction n generalizing y with
  | zero =>
    rw [pow_zero, one_mul, lt_min_iff] at hn
    exact (eq_of_small_output hs h hx hy hn.1 hn.2).trans
      (eq_of_small_output hs h ht hy (hn.2.trans hp) hn.2).symm
  | succ n ih =>
    have hy' := div_pos hy hx.2.1
    have hcancel := mul_div_cancel₀ y hx.2.1.ne'
    have he := ih (y/p) hy' (by
      rw [hcancel]
      apply lt_of_mul_lt_mul_left _ hx.2.1.le
      rwa [pow_succ', mul_assoc p] at hn)
    have htie := le_antisymm ((hr x (y/p) p p p hy' hx ht).mpr le_rfl)
      ((hr p (y/p) x p p hy' ht hx).mpr le_rfl)
    rw [mul_assoc p p, hcancel] at htie
    rw [hcancel] at he
    rw [he] at htie
    exact (add_left_cancel htie).symm

theorem normalized_constantDiff (hs : SymmetricCost c) (hr : Rotation cap c)
    (h : Normalized cap c (fun p => p < 1)) : ConstantDiff cap c (fun p => p ≠ 1) := by
  intro x t p y w hx ht hp hy hw
  have H := normalized_ne_one hs hr h
  rw [H x p y hx hp hy, H t p y ht hp hy, H x p w hx hp hw, H t p w ht hp hw, sub_self, sub_self]

end
end JoinOrder.CostEquivalence
