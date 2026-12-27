import JoinOrderNext.TreeClsMTBasic

namespace JoinOrder.TreeClsMT

open Finset JoinTree

variable {V : Type*} [DecidableEq V]

/-- Sum of nonempty prefix products of entering multipliers. -/
def Data.prefixSum (d : Data V) : List (JoinTree V) → ℚ
  | [] => 0
  | x :: xs => d.weight x * (1 + d.prefixSum xs)

/-- Rank of an attachment word; used only on nonempty words. -/
def Data.rank (d : Data V) (w : List (JoinTree V)) : ℚ :=
  if d.mul then ((w.map d.weight).prod - 1) / d.prefixSum w
  else (w.map d.weight).sum / w.length

/-- A maximal spine ends at the entire tree or at a right child. -/
def EndAt (t s : JoinTree V) : Prop :=
  t = s ∨ ∃ l, Subtree (.join l s) t

/-- A word stays within the descendant cone, or stays entirely outside it. -/
def Side (G : Rooted V) (i : V) (inward : Bool) (x : JoinTree V) : Prop :=
  if inward then x.leafSet ⊆ G.cone i else Disjoint x.leafSet (G.cone i)

/-- Structural order for the pendant cutoff. -/
def Respects (G : Rooted V) (d : Data V) (ord : V → ℕ) : Prop :=
  ∀ i ∈ G.pend, ∀ j ∈ G.pend, ord i < ord j → d.q i ≤ d.q j

def Separates (G : Rooted V) (d : Data V) (ord : V → ℕ) : Prop :=
  ∀ i ∈ G.pend, ∀ j ∈ G.pend, ord i < ord j → d.q i < d.q j

end JoinOrder.TreeClsMT
