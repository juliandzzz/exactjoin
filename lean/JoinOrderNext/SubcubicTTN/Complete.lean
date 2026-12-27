module

public import JoinOrderNext.SubcubicTTN.Model

@[expose] public section

/-! Complete binary limbs with a single external bond. -/

namespace JoinOrder.SubcubicTTN

def complete : ℕ → Limb
  | 0 => .tip
  | h+1 => .fork (complete h) (complete h)

@[simp] theorem complete_holes (h : ℕ) : (complete h).holes = 0 := by
  induction h <;> simp [complete, Limb.holes, *]

@[simp] theorem complete_rank (h : ℕ) : (complete h).rank = h := by
  induction h <;> simp [complete, Limb.rank, reg, *]

theorem complete_nodes (h : ℕ) : (complete h).nodes + 1 = 2^(h+1) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [complete, Limb.nodes, Nat.pow_succ _ (h+1)]
    omega

end JoinOrder.SubcubicTTN
