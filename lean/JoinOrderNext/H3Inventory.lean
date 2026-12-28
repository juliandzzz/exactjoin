import JoinOrderNext.H3Charges
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators

/-! # Split the inventory into the five edge classes. -/

namespace JoinOrder.H3
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ}

/-- Pair the hub with `none` and the three seeds with the delivery indices. -/
def vertexEquiv : Option (E n) ≃ V n where
  toFun
    | none => .hub
    | some (.anchor j) => .anchor j
    | some (.term a) => .term a
    | some (.del a) => .seed a
    | some (.u j) => .u j
    | some (.v j) => .v j
  invFun
    | .hub => none
    | .anchor j => some (.anchor j)
    | .term a => some (.term a)
    | .seed a => some (.del a)
    | .u j => some (.u j)
    | .v j => some (.v j)
  left_inv := by rintro (_|(_|_|_|_|_)) <;> rfl
  right_inv := by rintro (_|_|_|_|_|_) <;> rfl

def edgeEquiv : E n ≃ (J n ⊕ Arm ⊕ Arm ⊕ J n ⊕ J n) where
  toFun
    | .anchor j => .inl j
    | .term a => .inr (.inl a)
    | .del a => .inr (.inr (.inl a))
    | .u j => .inr (.inr (.inr (.inl j)))
    | .v j => .inr (.inr (.inr (.inr j)))
  invFun
    | .inl j => .anchor j
    | .inr (.inl a) => .term a
    | .inr (.inr (.inl a)) => .del a
    | .inr (.inr (.inr (.inl j))) => .u j
    | .inr (.inr (.inr (.inr j))) => .v j
  left_inv := by rintro (_|_|_|_|_) <;> rfl
  right_inv := by rintro (_|_|_|_|_) <;> rfl

theorem sum_E (f : E n → ℚ) : (∑ e, f e) =
    (∑ j, f (.anchor j)) + (∑ a, f (.term a)) + (∑ a, f (.del a)) +
      ∑ j, (f (.u j) + f (.v j)) := by
  rw [← Equiv.sum_comp edgeEquiv.symm f]
  simp only [Fintype.sum_sum_type, edgeEquiv, Equiv.coe_fn_symm_mk, sum_add_distrib, add_assoc]

end
end JoinOrder.H3
