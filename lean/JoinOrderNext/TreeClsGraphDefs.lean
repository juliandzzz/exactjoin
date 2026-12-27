module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# The one-round core, obstruction trees and topological models

An edge model uses the support of an actual path for each oriented edge. Both orientations
are allowed to choose their own path; selecting just one per unordered edge suffices.
-/

namespace JoinOrder.TreeClsGraph

open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V W : Type}

/-- A topological embedding: branch vertices and disjoint edge interiors. -/
def HasTopMinor (H : SimpleGraph V) (G : SimpleGraph W) : Prop :=
  ∃ (f : V ↪ W) (p : ∀ {u v}, H.Adj u v → G.Path (f u) (f v)),
    (∀ {u v} (h : H.Adj u v) (w : V), f w ∈ (p h).val.support → w = u ∨ w = v) ∧
    ∀ {u v x y} (h : H.Adj u v) (k : H.Adj x y) (a : W),
      a ∈ (p h).val.support → a ∈ (p k).val.support →
      a = f u ∨ a = f v ∨ s(u, v) = s(x, y)

section Core
variable [Fintype V] [DecidableEq V] (G : SimpleGraph V)

def coreVerts : Finset V :=
  if Fintype.card V ≤ 2 then ∅ else univ.filter (fun v => 2 ≤ G.degree v)

abbrev Core := ↥(coreVerts G)

def coreGraph : SimpleGraph (Core G) := G.induce (coreVerts G : Set V)

def coreSize : ℕ := (coreVerts G).card

def coreLeafCount : ℕ :=
  (univ.filter fun v : Core G => (coreGraph G).degree v = 1).card

def pendantCount (v : Core G) : ℕ :=
  (univ.filter fun w => G.Adj v.val w ∧ G.degree w = 1).card

/-- Core vertices at which a pendant multiplicity can vary. -/
def pendantBearingCoreVerts : Finset (Core G) :=
  univ.filter fun v => 0 < pendantCount G v

def pendantAnchorCount : ℕ := (pendantBearingCoreVerts G).card

end Core

/-- A subdivided star, with `false` at the middle of each arm. -/
def spider2 (m : ℕ) : SimpleGraph (Option (Fin m × Bool)) where
  Adj
    | none, none => False
    | none, some (_, b) | some (_, b), none => b = false
    | some (i, b), some (j, c) => i = j ∧ b ≠ c
  symm := by constructor; rintro (_|⟨i, b⟩) (_|⟨j, c⟩) <;> simp [eq_comm]
  loopless := by constructor; rintro (_|⟨i, b⟩) <;> simp

/-- `m` spine vertices carrying paths of length `k`, with spine at level zero. -/
def comb (m k : ℕ) : SimpleGraph (Fin m × Fin (k + 1)) where
  Adj x y := (x.2 = 0 ∧ y.2 = 0 ∧ (pathGraph m).Adj x.1 y.1) ∨
    (x.1 = y.1 ∧ (pathGraph (k + 1)).Adj x.2 y.2)
  symm := by
    constructor
    intro x y h
    rcases h with ⟨a, b, c⟩ | ⟨d, e⟩
    · exact .inl ⟨b, a, c.symm⟩
    · exact .inr ⟨d.symm, e.symm⟩
  loopless := by constructor; intro x; simp

abbrev regularComb (m : ℕ) := comb m 1
abbrev doubleComb (m : ℕ) := comb m 2

/-- A nonbacktracking spine starting with the arc `x → y`; `n` selected internal
ports have an extra neighbor, which must extend one more step for the double comb. -/
inductive CombLine [Fintype V] (G : SimpleGraph V) (deep : Bool) : ℕ → V → V → Prop
  | nil {x y} (h : G.Adj x y) : CombLine G deep 0 x y
  | skip {n x y z} (h : G.Adj x y) (hx : x ≠ z) (tail : CombLine G deep n y z) :
      CombLine G deep n x y
  | port {n x y z a} (h : G.Adj x y) (hx : x ≠ z) (ha : G.Adj y a) (hax : a ≠ x)
      (haz : a ≠ z) (ext : deep = true → 2 ≤ G.degree a) (tail : CombLine G deep n y z) :
      CombLine G deep (n + 1) x y

end
end JoinOrder.TreeClsGraph
