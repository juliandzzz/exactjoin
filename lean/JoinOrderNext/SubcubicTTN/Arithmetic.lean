module

public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Monotone.Basic

@[expose] public section

/-!
Arithmetic of the rank envelope for closed uniform subcubic tensor trees.
The budget `w` counts units of `d` above the first branching bill `L d`.
-/

namespace JoinOrder.SubcubicTTN

def L (d : ℕ) : ℕ := d ^ 3 + d ^ 2 + d

def b (d : ℕ) : ℕ := d ^ 2 - 1

/-- Rank capacity at budget `w`. -/
def K (d w : ℕ) : ℕ := 1 + w + (w + 1 - b d) / d

/-- A port grant at the remaining budget (negative budgets saturate to zero).
Before the first jump the truncated second summand vanishes; after it,
the minimum is `b d` and each full block contributes `d + 1`. -/
def grant (d w : ℕ) : ℕ :=
  min w (b d) + ((d + 1) * ((w + 1 - b d) / d) - 1)

/-- Least budget whose rank capacity reaches `r`. -/
def threshold (d r : ℕ) : ℕ :=
  Nat.find (show ∃ w, r ≤ K d w from ⟨r, (Nat.le_add_left r 1).trans (Nat.le_add_right _ _)⟩)

variable {d w i : ℕ}

private theorem bonus_mono (hd : 2 ≤ d) {x y : ℕ} (h : x ≤ y) :
    (x + 1 - b d) / d ≤ (y + 1 - b d) / d := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr
  exact (Nat.div_mul_le_self _ _).trans (by omega)

theorem K_pos (hd : 2 ≤ d) : 0 < K d w := by
  have h := bonus_mono hd (Nat.zero_le w)
  rw [Nat.div_eq_of_lt (by omega)] at h
  unfold K
  omega

theorem K_zero (hd : 2 ≤ d) : K d 0 = 1 := by
  unfold K
  rw [Nat.div_eq_of_lt (by omega)]

theorem grant_lt (hd : 2 ≤ d) : grant d w < K d w := by
  unfold grant K
  by_cases hw : w < b d
  · rw [Nat.div_eq_of_lt (by omega), Nat.mul_zero]
    omega
  · have h := Nat.mul_div_le (w + 1 - b d) d
    have hq := Nat.zero_le ((w + 1 - b d) / d)
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem grant_mono (hd : 2 ≤ d) : Monotone (grant d) := by
  intro x y hxy
  unfold grant
  exact Nat.add_le_add (by omega) (Nat.sub_le_sub_right
    (Nat.mul_le_mul_left _ (bonus_mono hd hxy)) _)

theorem K_step (hd : 2 ≤ d) : K d w + 1 ≤ K d (w + 1) := by
  have h := bonus_mono hd (Nat.le_add_right w 1)
  unfold K
  omega

theorem grant_shift (hd : 2 ≤ d) (hw : d ≤ w) : K d (w - d) < grant d w := by
  unfold K grant
  by_cases h : w + 1 < b d + d
  · rw [Nat.div_eq_of_lt (show w - d + 1 - b d < d by omega)]
    exact Nat.lt_add_right _ (by omega)
  · -- Beyond the first jump, shifting by one block removes exactly one bonus.
    have hd0 : 0 < d := by omega
    have hq : (w + 1 - b d) / d = (w - d + 1 - b d) / d + 1 := by
      rw [← Nat.add_div_right _ hd0, show w - d + 1 - b d + d = w + 1 - b d by omega]
    have hlt := Nat.lt_mul_div_succ (w + 1 - b d) hd0
    rw [Nat.mul_add, Nat.mul_one] at hlt
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem grant_same (hd : 2 ≤ d) (hk : K d (w + 1) = K d w + 1)
    (hw : b d + d * i ≤ w) : grant d (w + 1 - d * i) = grant d (w - d * i) := by
  -- Removing full blocks preserves the jump residue of the quotient.
  have shift (t : ℕ) (ht : b d + d * i ≤ t) :
      (t + 1 - b d) / d = (t - d * i + 1 - b d) / d + i := by
    rw [← Nat.add_mul_div_left _ _ (show 0 < d by omega),
      show t - d * i + 1 - b d + d * i = t + 1 - b d by omega]
  unfold K at hk
  rw [shift w hw, shift (w + 1) (by omega)] at hk
  have hq : (w + 1 - d * i + 1 - b d) / d = (w - d * i + 1 - b d) / d := by omega
  unfold grant
  rw [hq, Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]

theorem threshold_le_iff (hd : 2 ≤ d) {r : ℕ} : threshold d r ≤ w ↔ r ≤ K d w := by
  have hK : StrictMono (K d) := strictMono_nat_of_lt_succ fun _ => K_step hd
  rw [threshold, Nat.find_le_iff]
  exact ⟨fun ⟨_, hm, hr⟩ => hr.trans (hK.monotone hm), fun hr => ⟨w, le_rfl, hr⟩⟩

theorem threshold_small (hd : 2 ≤ d) {r : ℕ} (hr : r < d ^ 2 + d) :
    threshold d r = r - 1 := by
  apply le_antisymm
  · rw [threshold_le_iff hd]
    exact (show r ≤ 1 + (r - 1) by omega).trans (Nat.le_add_right _ _)
  · have ht : r ≤ K d (threshold d r) := (threshold_le_iff hd).mp le_rfl
    by_contra h
    have hq : (threshold d r + 1 - b d) / d = 0 :=
      Nat.div_eq_of_lt (by unfold b; omega)
    rw [K, hq] at ht
    omega

theorem ratio_bound (hd : 2 ≤ d) {r : ℕ} :
    d * (L d + d * (r - 1)) ≤ (d + 1) * (L d + d * threshold d r) := by
  have ht : r ≤ K d (threshold d r) := (threshold_le_iff hd).mp le_rfl
  have hb : 1 ≤ b d := by
    have := Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) d
    unfold b
    omega
  have hq : d * ((threshold d r + 1 - b d) / d) ≤ threshold d r :=
    (Nat.mul_div_le _ _).trans (by omega)
  have hr : r - 1 ≤ threshold d r + (threshold d r + 1 - b d) / d := by
    apply Nat.sub_le_iff_le_add.mpr
    unfold K at ht
    omega
  have hscaled : d * (r - 1) ≤ (d + 1) * threshold d r := by
    have h := Nat.mul_le_mul_left d hr
    rw [Nat.mul_add] at h
    rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [Nat.mul_add, Nat.mul_add (d + 1), Nat.mul_left_comm (d + 1) d]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_left _ hscaled)

end JoinOrder.SubcubicTTN
