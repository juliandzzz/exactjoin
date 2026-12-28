module

public import JoinOrderNext.SubcubicTTN.Model
public import JoinOrderNext.SubcubicTTN.Arithmetic
public import Mathlib.Data.Nat.Basic

@[expose] public section

/-! Local memory bills for the two inputs and output of a uniform contraction. -/

namespace JoinOrder.SubcubicTTN

variable {d a c i : ℕ}

private theorem succ_le_pow (hd : 2 ≤ d) : i + 1 ≤ d ^ i :=
  Nat.le_trans Nat.lt_two_pow_self (Nat.pow_le_pow_left hd i)

private theorem adjacent_powers (hd : 2 ≤ d) (n : ℕ) :
    d ^ (n + 1) + d ^ n ≤ d ^ (n + 2) := by
  calc
    _ ≤ d ^ (n + 1) + d ^ (n + 1) :=
      Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) (Nat.le_succ n)) _
    _ = d ^ (n + 1) * 2 := (Nat.mul_two _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ hd

/-- Holding the first input pays for one grant shift per non-parent port. -/
theorem hold_bill (hd : 2 ≤ d) (ha : 1 ≤ a) : d * (d * a) ≤ d ^ (a + 1) := by
  cases a with
  | zero => omega
  | succ a =>
    rw [Nat.pow_succ', Nat.pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (succ_le_pow hd))

/-- With at least three output ports, the inputs cost at least a cube and a square. -/
private theorem port_inputs (hd : 2 ≤ d) (ha : 1 ≤ a) (hc : 3 ≤ a + c) :
    d ^ 3 + d ^ 2 ≤ d ^ (a + 1) + d ^ (c + 1) := by
  have hp : 0 < d := by omega
  by_cases h : 2 ≤ c
  · rw [Nat.add_comm (d ^ 3)]
    exact Nat.add_le_add (Nat.pow_le_pow_right hp (Nat.succ_le_succ ha))
      (Nat.pow_le_pow_right hp (Nat.succ_le_succ h))
  by_cases h' : c = 1
  · subst c
    exact Nat.add_le_add_right (Nat.pow_le_pow_right hp (by omega)) _
  · have h₄ : d ^ 4 ≤ d ^ (a + 1) := Nat.pow_le_pow_right hp (by omega)
    exact (adjacent_powers hd 2).trans (h₄.trans (Nat.le_add_right _ _))

/-- The output has a parent, a connector and at least `i + 1` other ports. -/
theorem port_bill (hd : 2 ≤ d) (ha : 1 ≤ a) (hc : i + 3 ≤ a + c) :
    L d + d * (b d + d * i) ≤ d ^ (a + 1) + d ^ (c + 1) + d ^ (a + c) := by
  have hp : 0 < d := by omega
  have inputs := port_inputs hd ha (show 3 ≤ a + c by omega)
  have output : d ^ 3 + d * (d * i) ≤ d ^ (a + c) := by
    calc
      _ ≤ d ^ 3 + d ^ 3 * i := by
        rw [← Nat.mul_assoc, ← Nat.pow_two]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by decide))) _
      _ = (i + 1) * d ^ 3 := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm i, Nat.add_comm]
      _ ≤ d ^ i * d ^ 3 := Nat.mul_le_mul_right _ (succ_le_pow hd)
      _ ≤ d ^ (a + c) := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right hp hc
  have hb : d + d * b d = d ^ 3 := by
    unfold b
    rw [Nat.mul_sub, Nat.mul_one, ← @Nat.pow_succ' d 2]
    exact Nat.add_sub_of_le (Nat.le_self_pow (by decide) d)
  unfold L
  rw [Nat.mul_add]
  omega

/-- A cubic second input forces the base bill plus the shift for the held input. -/
theorem cubic_bill (hd : 2 ≤ d) (ha : 1 ≤ a) :
    L d + d * (d * a) ≤ d ^ (a + 1) + d ^ 3 + d ^ (a + 2) := by
  have h := hold_bill hd ha
  have h₃ : d ^ 2 + d ≤ d ^ 3 := by simpa using adjacent_powers hd 1
  have ho : d ^ 3 ≤ d ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  unfold L
  omega

/-- Any first merge of a cubic input incurs at least the base bill. -/
theorem cubic_left (hd : 2 ≤ d) : L d ≤ d ^ 3 + d ^ (c + 1) + d ^ (2 + c) := by
  unfold L
  rw [Nat.add_right_comm]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.le_self_pow (by omega) _) _)
    (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))

/-- The final scalar output and both one-port inputs fit in the base bill. -/
theorem close_bill (hd : 2 ≤ d) : d + d + 1 ≤ L d := by
  unfold L
  have h₂ : d ≤ d ^ 2 := Nat.le_self_pow (by decide) _
  have h₃ : d ≤ d ^ 3 := Nat.le_self_pow (by decide) _
  omega

end JoinOrder.SubcubicTTN
