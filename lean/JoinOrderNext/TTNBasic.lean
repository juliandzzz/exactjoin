import JoinOrder.Model
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dense tree tensor contraction, with no outer products

An edge is stored in just one orientation; all cuts are orientation independent.
`Network.Tree` uses the recursive characterization of a tree: partition into two
trees connected by exactly one edge. The witness is also a feasible plan.
Thus a tree certificate excludes parallel edges (even in opposite orientations),
cycles and disconnected vertices without requiring a second graph encoding.
`On` does not discard external edges: their dimensions remain open at the cut.
-/

namespace JoinOrder.TTN

open Finset JoinTree

structure Network (V : Type) [DecidableEq V] where
  edges : Finset (V × V)
  leg : V → ℕ
  dim : V × V → ℕ
  leg_pos : ∀ v, 0 < leg v
  dim_pos : ∀ e, 0 < dim e

namespace Network

variable {V : Type} [DecidableEq V] (G : Network V)

def cross (A B : Finset V) : Finset (V × V) :=
  G.edges.filter fun e => (e.1 ∈ A ∧ e.2 ∈ B) ∨ (e.2 ∈ A ∧ e.1 ∈ B)

def boundary (X : Finset V) : Finset (V × V) :=
  G.edges.filter fun e => (e.1 ∈ X ∧ e.2 ∉ X) ∨ (e.2 ∈ X ∧ e.1 ∉ X)

def size (X : Finset V) : ℕ :=
  (∏ v ∈ X, G.leg v) * ∏ e ∈ G.boundary X, G.dim e

def price (A B : Finset V) : ℕ := ∏ e ∈ G.cross A B, G.dim e

def work : JoinTree V → ℕ
  | .leaf _ => 0
  | .join l r => work l + work r + G.price l.leafSet r.leafSet * G.size (l.leafSet ∪ r.leafSet)

def Valid : JoinTree V → Prop
  | .leaf _ => True
  | .join l r => Valid l ∧ Valid r ∧ Disjoint l.leafSet r.leafSet ∧
      (G.cross l.leafSet r.leafSet).card = 1

def On (t : JoinTree V) (X : Finset V) : Prop := G.Valid t ∧ t.leafSet = X

def Tree (X : Finset V) : Prop :=
  (∀ e ∈ G.edges, e.1 ∈ X ∧ e.2 ∈ X ∧ e.1 ≠ e.2) ∧ ∃ t, G.On t X

def Best (t : JoinTree V) (X : Finset V) : Prop :=
  G.On t X ∧ ∀ u, G.On u X → G.work t ≤ G.work u

theorem size_pos (X : Finset V) : 0 < G.size X :=
  Nat.mul_pos (prod_pos fun v _ => G.leg_pos v) (prod_pos fun e _ => G.dim_pos e)

theorem price_pos (A B : Finset V) : 0 < G.price A B :=
  prod_pos fun e _ => G.dim_pos e

theorem exists_best {X : Finset V} (h : ∃ t, G.On t X) : ∃ t, G.Best t X := by
  classical
  let P (n : ℕ) := ∃ t, G.On t X ∧ G.work t = n
  have hp : ∃ n, P n := h.elim fun t ht => ⟨_, t, ht, rfl⟩
  obtain ⟨t, ht, he⟩ := Nat.find_spec hp
  exact ⟨t, ht, fun u hu => he.le.trans (Nat.find_min' hp ⟨u, hu, rfl⟩)⟩

theorem cross_comm (A B : Finset V) : G.cross A B = G.cross B A := by
  ext e
  simp only [cross, mem_filter]
  tauto

theorem cross_union (A B C : Finset V) :
    G.cross (A ∪ B) C = G.cross A C ∪ G.cross B C := by
  ext e
  simp only [cross, mem_filter, mem_union]
  tauto

theorem price_comm (A B : Finset V) : G.price A B = G.price B A := by
  unfold price
  rw [G.cross_comm A B]

theorem size_mul {A B : Finset V} (h : Disjoint A B) :
    G.size A * G.size B = G.price A B ^ 2 * G.size (A ∪ B) := by
  have aux : (∏ e ∈ G.boundary A, G.dim e) * (∏ e ∈ G.boundary B, G.dim e) =
      (∏ e ∈ G.cross A B, G.dim e) ^ 2 * ∏ e ∈ G.boundary (A ∪ B), G.dim e := by
    simp only [boundary, cross, prod_filter, sq, ← prod_mul_distrib]
    refine prod_congr rfl fun e _ => ?_
    have h₁ : e.1 ∈ A → e.1 ∉ B := fun ha => Finset.disjoint_left.mp h ha
    have h₂ : e.2 ∈ A → e.2 ∉ B := fun ha => Finset.disjoint_left.mp h ha
    by_cases h₃ : e.1 ∈ A <;> by_cases h₄ : e.2 ∈ A <;>
      by_cases h₅ : e.1 ∈ B <;> by_cases h₆ : e.2 ∈ B <;> simp_all
  unfold size price
  rw [prod_union h, mul_mul_mul_comm, aux]
  ring

theorem price_eq {A B : Finset V} {e : V × V} (h : G.cross A B = {e}) :
    G.price A B = G.dim e := by simp [price, h]

/-- Both work dictionaries agree *exactly*, including the division in ℕ. -/
theorem step_work {A B : Finset V} {e : V × V} (hab : Disjoint A B)
    (he : G.cross A B = {e}) :
    G.dim e * G.size (A ∪ B) = G.size A * G.size B / G.dim e := by
  rw [G.size_mul hab, G.price_eq he, sq, mul_assoc, Nat.mul_div_cancel_left _ (G.dim_pos e)]

end Network

/-- An attachment acts on (live size, accumulated work); its own internal bill
has already been paid. Coefficients and ranks use exact rational arithmetic. -/
structure Op where
  p : ℚ
  q : ℚ

namespace Op

def apply (a : Op) (state : ℚ × ℚ) : ℚ × ℚ :=
  (state.1 * a.p, state.2 + state.1 * a.q)

def seq (a b : Op) : Op := ⟨a.p * b.p, a.q + a.p * b.q⟩

def rank (a : Op) := (a.p - 1) / a.q

def attach (d q : ℚ) : Op := ⟨q / d, q⟩

theorem apply_seq (a b : Op) (s : ℚ × ℚ) :
    (a.seq b).apply s = b.apply (a.apply s) := by
  simp only [seq, apply, Prod.mk.injEq]
  constructor <;> ring

theorem rank_attach {d q : ℚ} (hd : d ≠ 0) (hq : q ≠ 0) :
    (attach d q).rank = 1 / d - 1 / q := by
  unfold rank attach
  dsimp
  field_simp

theorem swap (a b : Op) (ha : a.q ≠ 0) (hb : b.q ≠ 0) (x w : ℚ) :
    ((a.seq b).apply (x, w)).2 - ((b.seq a).apply (x, w)).2 =
      x * a.q * b.q * (a.rank - b.rank) := by
  simp only [seq, apply, rank]
  field_simp
  ring

end Op

namespace Network

variable {V : Type} [DecidableEq V] (G : Network V)

/-- The operator updates both coordinates with the actual step work. -/
theorem apply_attach {A B : Finset V} (hab : Disjoint A B) (w : ℚ) :
    (Op.attach (G.price A B) ((G.size B : ℚ) / G.price A B)).apply (G.size A, w) =
      ((G.size (A ∪ B) : ℚ), w + G.price A B * (G.size (A ∪ B) : ℚ)) := by
  have h : (G.size A : ℚ) * G.size B = (G.price A B : ℚ) ^ 2 * G.size (A ∪ B) := by
    exact_mod_cast G.size_mul hab
  have hp : (G.price A B : ℚ) ≠ 0 := by exact_mod_cast (G.price_pos A B).ne'
  simp only [Op.attach, Op.apply, Prod.mk.injEq, add_right_inj]
  constructor <;> field_simp <;> linarith

end Network
end JoinOrder.TTN
