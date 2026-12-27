import JoinOrderNext.TreeClsMTRank

/-!
# Active masks for the rank-free maximum-touch grammar

`S` includes the terminal and dummy labels. It is the active-mask version of
`(W,J,H,τ)`: stripping the dummy and pendant labels recovers `W`. A cutoff is
implemented one pendant at a time; successive final singleton attachments are the
common tail E. Thus the tail does not need to be guessed inside each binary rule.
-/

namespace JoinOrder.TreeClsMT

open Finset JoinTree

variable {V : Type*} [DecidableEq V]

structure State (V : Type*) where
  t : V
  S : Finset V
  J : Finset V

namespace State

def W (s : State V) (G : Rooted V) := s.S \ (s.J ∪ G.pend)
def U (s : State V) (G : Rooted V) := (s.W G).erase s.t
def L (s : State V) (G : Rooted V) := s.S ∩ G.pend
def μ (s : State V) (G : Rooted V) := 2 * (s.U G).card + s.J.card + (s.L G).card

/-- The mask represented by a connected core set, dummy set, cutoff and bit. -/
def ofCut (G : Rooted V) (ord : V → ℕ) (t : V) (W J : Finset V) (H : ℕ) (τ : Bool) : State V :=
  ⟨t, W ∪ J ∪ G.pend.filter (fun v => ord v < H ∧ G.par v ∈ W ∧ (G.par v ≠ t ∨ τ)), J⟩

def initial [Fintype V] (G : Rooted V) : State V := ⟨G.root, univ, ∅⟩

structure Proper (s : State V) (G : Rooted V) : Prop where
  term : s.t ∈ s.S
  core : s.t ∉ G.pend
  sep : s.t ∉ s.J
  sub : s.J ⊆ s.S
  disj : Disjoint s.J G.pend
  isolated : ∀ i ∈ s.J, ∀ j ∈ s.S, j ∈ G.cone i → j = i

def tail (s : State V) (i : V) : State V := ⟨s.t, s.S.erase i, s.J⟩
def cx (s : State V) (G : Rooted V) (i : V) : State V :=
  ⟨i, s.S ∩ G.cone i, s.J ∩ G.cone i⟩
def cz (s : State V) (G : Rooted V) (i : V) : State V :=
  ⟨s.t, insert i (s.S \ G.cone i), insert i (s.J \ G.cone i)⟩
def px (s : State V) (G : Rooted V) (i : V) : State V :=
  ⟨G.par i, insert (G.par i) (s.S ∩ G.cone i), s.J ∩ G.cone i⟩
def pz (s : State V) (G : Rooted V) (i : V) : State V :=
  ⟨s.t, s.S \ G.cone i, s.J \ G.cone i⟩

/-- An item outside the postponed chain is required. The condition excludes exactly
a sole terminal chain: below a non-direct site its parent is such an item. -/
def Other (s : State V) (G : Rooted V) (i : V) : Prop :=
  ∃ v ∈ s.S, v ≠ s.t ∧ v ∉ G.cone i

def Entrance (s : State V) (G : Rooted V) (i : V) : Prop :=
  i ∈ s.S ∧ i ∉ G.pend ∧ s.t ∉ G.cone i ∧ G.par i ∈ s.S ∧ G.par i ∉ G.cone i ∧
  G.par i ∉ G.pend ∧ G.par i ∉ s.J

end State

/-- Rank-free replay. The order is used only for the fixed pendant cutoff. Every
port is a single leaf until the corresponding `graft`. -/
inductive Generates (G : Rooted V) (ord : V → ℕ) : State V → JoinTree V → Prop where
  | done {s : State V} (hs : s.Proper G) (he : s.S = {s.t}) : Generates G ord s (.leaf s.t)
  | dummy {s : State V} (hs : s.Proper G) (i : V) (hi : i ∈ s.J) (hp : G.par i = s.t)
      (he : s.S = {s.t,i}) : Generates G ord s (.join (.leaf s.t) (.leaf i))
  | tail {s : State V} (hs : s.Proper G) (i : V) (hi : i ∈ s.L G)
      (hp : G.par i ∈ s.S.erase i) (ho : ∀ j ∈ s.L G, ord j ≤ ord i)
      {x : JoinTree V} (hx : Generates G ord (s.tail i) x) : Generates G ord s (.join x (.leaf i))
  | collapse {s : State V} (hs : s.Proper G) (i : V) (hi : s.Entrance G i) (hr : i ∉ s.J)
      {x z : JoinTree V} (hx : Generates G ord (s.cx G i) x) (hz : Generates G ord (s.cz G i) z) :
      Generates G ord s (graft i x z)
  | postpone {s : State V} (hs : s.Proper G) (i : V) (hi : s.Entrance G i) (ho : s.Other G i)
      {x z : JoinTree V} (hx : Generates G ord (s.px G i) x) (hz : Generates G ord (s.pz G i) z) :
      Generates G ord s (graft (G.par i) z x)

theorem Generates.proper {G : Rooted V} {ord : V → ℕ} {s : State V} {t : JoinTree V}
    (h : Generates G ord s t) : s.Proper G := by cases h <;> assumption

end JoinOrder.TreeClsMT
