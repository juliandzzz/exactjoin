module

public import JoinOrderNext.SubcubicTTN.Arithmetic

@[expose] public section

/-! Budget offsets for coalescing complete binary limbs. -/

namespace JoinOrder.SubcubicTTN

variable {d h i : ℕ}

theorem threshold_large (hd : 2 ≤ d) (hh : d ^ 2 + d ≤ h) :
    b d + d - 1 ≤ threshold d h := by
  have ht : h ≤ K d (threshold d h) := (threshold_le_iff hd).mp le_rfl
  by_contra hl
  have hq : (threshold d h + 1 - b d) / d = 0 := Nat.div_eq_of_lt (by omega)
  rw [K, hq] at ht
  unfold b at hl
  omega

/-- Removing at most one block of budget loses at most one bonus rank. -/
private theorem threshold_retreat (hd : 2 ≤ d) (hi : i ≤ d) (hw : i ≤ threshold d h) :
    threshold d (h - (i + 1)) + i ≤ threshold d h := by
  have ht : h ≤ K d (threshold d h) := (threshold_le_iff hd).mp le_rfl
  have hq : (threshold d h + 1 - b d) / d ≤ (threshold d h - i + 1 - b d) / d + 1 := by
    rw [← Nat.add_div_right _ (show 0 < d by omega)]
    exact Nat.div_le_div_right (by omega)
  rw [← Nat.le_sub_iff_add_le hw, threshold_le_iff hd, Nat.sub_le_iff_le_add]
  unfold K at ht ⊢
  omega

theorem threshold_offset (hd : 2 ≤ d) (hh : d ^ 2 + d ≤ h) (hi : i ≤ d) :
    threshold d (h - i) + (i - 1) ≤ threshold d h := by
  cases i with
  | zero => simp
  | succ i =>
    have := threshold_large hd hh
    exact threshold_retreat hd (by omega : i ≤ d) (by omega)

theorem threshold_drop (hd : 2 ≤ d) (hh : d ^ 2 + d ≤ h) :
    threshold d (h - d - 1) + d ≤ threshold d h := by
  rw [Nat.sub_sub]
  apply threshold_retreat hd le_rfl
  have hw := threshold_large hd hh
  have := Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) d
  unfold b at hw
  omega

theorem threshold_two (hd : 2 ≤ d) (hh : 3 ≤ h) :
    threshold d (h - 2) + 1 ≤ threshold d h := by
  apply threshold_retreat hd (by omega : 1 ≤ d)
  have ht : h ≤ K d (threshold d h) := (threshold_le_iff hd).mp le_rfl
  apply Nat.one_le_iff_ne_zero.mpr
  intro he
  rw [he, K_zero hd] at ht
  omega

end JoinOrder.SubcubicTTN
