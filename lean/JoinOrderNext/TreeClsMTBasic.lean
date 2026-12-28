import JoinOrder.Model
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring

/-!
# Rooted edge contractions and their two charge models

A cone is the closed descendant set of its entrance vertex.  The edge law below
is the cut property: deleting the entering edge leaves every other edge on one
side.  The parent of the root is itself, never a query edge.  Pendants can be any
chosen set of nonroot leaves (in the application all the original leaves).
-/

namespace JoinOrder.TreeClsMT

open Finset JoinTree

variable {V : Type*} [DecidableEq V]

structure Rooted (V : Type*) [DecidableEq V] where
  root : V
  par : V → V
  cone : V → Finset V
  pend : Finset V
  par_root : par root = root
  self : ∀ i, i ∈ cone i
  parent : ∀ i, i ≠ root → par i ∉ cone i
  cut : ∀ i v, v ≠ i → (par v ∈ cone i ↔ v ∈ cone i)
  below : ∀ {i j}, j ∈ cone i → cone j ⊆ cone i
  anti : ∀ {i j}, j ∈ cone i → i ∈ cone j → i = j
  all : ∀ v, v ∈ cone root
  leaf : ∀ i ∈ pend, cone i = {i}
  internal : root ∉ pend

/-- The vertex closest to the fixed query root, with the upper child put on the left. -/
@[simp] def apex : JoinTree V → V
  | .leaf v => v
  | .join l _ => apex l

/-- Syntax for contracting a rooted subtree. Only edge crossings are allowed. -/
inductive Oriented (G : Rooted V) : JoinTree V → Prop where
  | leaf (v : V) : Oriented G (.leaf v)
  | join {l r : JoinTree V} (hl : Oriented G l) (hr : Oriented G r)
      (hd : Disjoint l.leafSet r.leafSet) (hp : G.par (apex r) ∈ l.leafSet) :
      Oriented G (.join l r)

/-- The effective singleton task charge `q` includes the parent edge; `b` does not. -/
structure Data (V : Type*) where
  mul : Bool
  b : V → ℚ
  q : V → ℚ

namespace Data

def Positive (d : Data V) : Prop := d.mul = true → (∀ v, 0 < d.b v) ∧ (∀ v, 0 < d.q v)

def op (d : Data V) (x y : ℚ) : ℚ := if d.mul then x * y else x + y

def agg (d : Data V) (f : V → ℚ) (S : Finset V) : ℚ :=
  if d.mul then ∏ i ∈ S, f i else ∑ i ∈ S, f i

def weight (d : Data V) (t : JoinTree V) : ℚ := d.agg d.q t.leafSet

def mass (d : Data V) (t : JoinTree V) : ℚ :=
  d.op (d.b (apex t)) (d.agg d.q (t.leafSet.erase (apex t)))

@[simp] def cost (d : Data V) : JoinTree V → ℚ
  | .leaf _ => 0
  | .join l r => d.mass (.join l r) + d.cost l + d.cost r

/-- The input consumed when contracting a completed preparation into a single port. -/
def pack (d : Data V) (i : V) (x : JoinTree V) : Data V :=
  ⟨d.mul, Function.update d.b i (d.mass x), Function.update d.q i (d.weight x)⟩

end Data

def Best (G : Rooted V) (d : Data V) (t : JoinTree V) : Prop :=
  Oriented G t ∧ ∀ u, Oriented G u → apex u = apex t → u.leafSet = t.leafSet → d.cost t ≤ d.cost u

/-- Graft a prepared component at a port. -/
@[simp] def graft (i : V) (x : JoinTree V) : JoinTree V → JoinTree V
  | .leaf v => if v = i then x else .leaf v
  | .join l r => .join (graft i x l) (graft i x r)

theorem apex_mem (t : JoinTree V) : apex t ∈ t.leafSet := by
  induction t with
  | leaf => simp
  | join l r ih _ => rw [leafSet_join]; exact mem_union_left _ ih

variable {G : Rooted V} {t : JoinTree V}

theorem Oriented.closed (h : Oriented G t) {i : V} (hi : i ∈ t.leafSet)
    (hne : i ≠ apex t) : G.par i ∈ t.leafSet := by
  induction h with
  | leaf => simp_all
  | @join l r hl hr hd hp il ir =>
    rw [leafSet_join] at hi ⊢
    rcases mem_union.mp hi with h | h
    · exact mem_union_left _ (il h hne)
    · by_cases he : i = apex r
      · exact mem_union_left _ (he.symm ▸ hp)
      · exact mem_union_right _ (ir h he)

theorem Oriented.inside (h : Oriented G t) {i : V} (hi : apex t ∈ G.cone i) :
    t.leafSet ⊆ G.cone i := by
  induction h with
  | leaf => exact singleton_subset_iff.mpr hi
  | @join l r hl hr hd hp il ir =>
    rw [leafSet_join]
    refine union_subset (il hi) (ir ?_)
    by_cases he : apex r = i
    · exact he.symm ▸ G.self i
    · exact (G.cut i _ he).mp (il hi hp)

theorem Oriented.cone (h : Oriented G t) : t.leafSet ⊆ G.cone (apex t) := h.inside (G.self _)

theorem Oriented.avoids (h : Oriented G t) {i : V} (hi : i ∉ t.leafSet)
    (ha : apex t ∉ G.cone i) : Disjoint t.leafSet (G.cone i) := by
  induction h with
  | leaf => exact disjoint_singleton_left.mpr ha
  | @join l r hl hr hd hp il ir =>
    simp only [leafSet_join, mem_union, not_or] at hi
    have hdl := il hi.1 ha
    rw [leafSet_join]
    refine disjoint_union_left.mpr ⟨hdl, ir hi.2 ?_⟩
    intro h
    exact disjoint_left.mp hdl hp ((G.cut i _ (ne_of_mem_of_not_mem (apex_mem _) hi.2)).mpr h)

end JoinOrder.TreeClsMT
