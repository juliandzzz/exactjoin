module

public import JoinOrderNext.SubcubicTTN.Ports
public import Mathlib.Data.Nat.Find

@[expose] public section

/-! Cut-independent closed trees. `Same` moves the marked edge across a
vertex or reverses its direction. These local rotations preserve the cyclic
order, so they change only the presentation, never the network. The cyclic
orders may be chosen arbitrarily: every incident edge is reachable. -/

namespace JoinOrder.SubcubicTTN

/-- Two presentations of a tensor tree by a marked, oriented bond. -/
inductive Same : Limb → Limb → Limb → Limb → Prop
  | refl {s t} : Same s t s t
  | swap {s t} : Same s t t s
  | path {s t} : Same (.path s) t s (.path t)
  | fork {s t u} : Same (.fork s t) u s (.fork t u)
  | symm {s t a b} : Same s t a b → Same a b s t
  | trans {s t a b x y} : Same s t a b → Same a b x y → Same s t x y

/-- Leaf roots on the first side, represented by the limb looking back
from the chosen leaf. At a fork either forward direction is possible. -/
def Side : Limb → Limb → Limb → Prop
  | .hole, _, _ => False
  | .tip, t, u => t = u
  | .path s, t, u => Side s (.path t) u
  | .fork a b, t, u => Side a (.fork b t) u ∨ Side b (.fork t a) u

variable {s t a z x y u : Limb} {k : ℕ}

theorem Same.roots (h : Same s t a z) (u : Limb) :
    (Side s t u ∨ Side t s u) ↔ (Side a z u ∨ Side z a u) := by
  induction h with
  | refl => rfl
  | swap => exact or_comm
  | path => rfl
  | fork => simp only [Side, or_left_comm, or_comm]
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem Side.cut (h : Side s t u) : Same s t .tip u := by
  induction s generalizing t with
  | hole => cases h
  | tip => change t = u at h; subst t; exact .refl
  | path s ih => exact Same.path.trans (ih h)
  | fork a b iha ihb =>
    rcases h with ha | hb
    · exact Same.fork.trans (iha ha)
    · exact Same.fork.trans (Same.swap.trans (Same.fork.trans (ihb hb)))

theorem root_iff : Same s t .tip u ↔ Side s t u ∨ Side t s u := by
  constructor
  · intro h; exact (h.roots u).mpr (.inl rfl)
  · rintro (h | h)
    · exact h.cut
    · exact Same.swap.trans h.cut

theorem Same.holes (h : Same s t a z) : s.holes + t.holes = a.holes + z.holes := by
  induction h with
  | refl | swap | path | fork => simp [Limb.holes, Nat.add_comm, Nat.add_assoc]
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem Same.nodes (h : Same s t a z) : s.nodes + t.nodes = a.nodes + z.nodes := by
  induction h with
  | refl => rfl
  | swap => exact Nat.add_comm ..
  | path | fork => simp only [Limb.nodes]; omega
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem fork_positive (x y : ℕ) : 0 < reg x y := by
  unfold reg; split <;> omega

/-- Rank zero on both sides is exactly the branch-free case. -/
theorem Same.branch (h : Same s t a z) :
    0 < s.rank + t.rank ↔ 0 < a.rank + z.rank := by
  induction h with
  | refl | path => rfl
  | swap => rw [Nat.add_comm]
  | @fork s t u =>
    simp only [Limb.rank]
    have := fork_positive s.rank t.rank
    have := fork_positive t.rank u.rank
    omega
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Carry a rank ≤ k back through a side of rank < k. -/
theorem Side.carry (h : Side s t u) (hs : s.rank < k) (ht : t.rank ≤ k) :
    u.rank ≤ k := by
  induction s generalizing t with
  | hole => cases h
  | tip => change t = u at h; subst t; exact ht
  | path _ ih => exact ih h hs ht
  | fork a b iha ihb =>
    have hab : a.rank < k ∧ b.rank < k := by
      rw [Limb.rank] at hs; unfold reg at hs; split at hs <;> omega
    rcases h with ha | hb
    · exact iha ha hab.1 (by rw [Limb.rank, reg_comm]; exact reg_le ht hab.2)
    · exact ihb hb hab.2 (reg_le ht hab.1)

theorem exists_side (hs : s.holes = 0) (t : Limb) : ∃ u, Side s t u := by
  induction s generalizing t with
  | hole => cases hs
  | tip => exact ⟨t, rfl⟩
  | path _ ih => exact ih hs _
  | fork a b iha _ =>
    have ha := (Nat.add_eq_zero_iff.mp (show a.holes + b.holes = 0 from hs)).1
    obtain ⟨u, hu⟩ := iha ha (.fork b t)
    exact ⟨u, Or.inl hu⟩

/-- Both sides of the marked edge are complete. There is at least one
trivalent vertex (paths have a different base bill). -/
structure Closed where
  left : Limb
  right : Limb
  fullLeft : left.holes = 0
  fullRight : right.holes = 0
  branch : 0 < left.rank + right.rank

namespace Closed

variable (G : Closed)

def nodes : ℕ := G.left.nodes + G.right.nodes

def Root (u : Limb) : Prop := Same G.left G.right .tip u

theorem root_spec (h : G.Root u) : u.holes = 0 ∧ 0 < u.rank := by
  have hh := Same.holes h
  have hb := (Same.branch h).mp G.branch
  simp only [G.fullLeft, G.fullRight, Limb.holes, Limb.rank] at hh hb
  omega

theorem has_rank : ∃ r, ∃ u, G.Root u ∧ u.rank = r := by
  obtain ⟨u, h⟩ := exists_side G.fullLeft G.right
  exact ⟨_, u, h.cut, rfl⟩

open Classical in
noncomputable def minRank : ℕ := Nat.find G.has_rank

theorem minRank_spec : ∃ u, G.Root u ∧ u.rank = G.minRank := by
  classical
  exact Nat.find_spec G.has_rank

theorem minRank_le (h : G.Root u) : G.minRank ≤ u.rank := by
  classical
  exact Nat.find_min' G.has_rank ⟨u, h, rfl⟩

theorem minRank_pos : 0 < G.minRank := by
  obtain ⟨u, hu, he⟩ := G.minRank_spec
  exact he ▸ (G.root_spec hu).2

/-- The last join may close *any* bond; each side is a connected,
one-port limb, and the final closed output is a scalar. -/
def Achieves (d W : ℕ) : Prop :=
  ∃ s t p q, Same G.left G.right s t ∧ Plan d s p ∧ Plan d t q ∧ W = peak d d 1 p q

end Closed

end JoinOrder.SubcubicTTN
