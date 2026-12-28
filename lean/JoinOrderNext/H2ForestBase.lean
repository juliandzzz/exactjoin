import JoinOrderNext.H2FlatLaws
import JoinOrderNext.H2One

/-! # One side of a cut as a gated precedence forest
Only the distinguished endpoint must have been reached when the gate fires.
A foreign list after the gate is a chain: its order must be preserved. -/

namespace JoinOrder.H2.Forest
open Cutoff
noncomputable section
variable {V : Type*}

def Side (R : V → V → Prop) (x : V) (S l r : List V) : Prop :=
  (l ++ r).Perm S ∧ (l ++ r).Pairwise (fun v u => ¬ R v u) ∧ (x ∈ S → x ∈ l)

def Gated (R : V → V → Prop) (x : V) (S : List V) (b : V → Block V)
    (g : Block V) (f w : List (Block V)) : Prop :=
  ∃ l r q, Side R x S l r ∧ Weave (r.map b) f q ∧ w = l.map b ++ g :: q

end
end JoinOrder.H2.Forest
