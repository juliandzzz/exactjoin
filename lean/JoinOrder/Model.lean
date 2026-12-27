import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Core semantics for exact bushy join ordering

Single source of truth for `JoinTree`, `Problem`, `IsValidPlan`, `COut`,
subproblem certificates (`On`, `Lower`, `Attained`, `Legal`), and exact
support-scaling invariance (absorbing `TreeProduct`).
-/

open scoped BigOperators

universe u

namespace JoinOrder

/-! ## Join trees and structural predicates -/

/-- Ordered binary bushy join tree over an arbitrary relation type. -/
inductive JoinTree (Rel : Type u) : Type u where
  | leaf : Rel → JoinTree Rel
  | join : JoinTree Rel → JoinTree Rel → JoinTree Rel
  deriving Repr

namespace JoinTree

/-- Relabel all leaves of a tree by a function. -/
def map {R S : Type u} (f : R → S) : JoinTree R → JoinTree S
  | .leaf r => .leaf (f r)
  | .join l r => .join (map f l) (map f r)

/-- Relation leaves in left-to-right tree order. -/
def leaves {R : Type u} : JoinTree R → List R
  | .leaf r => [r]
  | .join l r => l.leaves ++ r.leaves

/-- Extensional set of relations at leaves of a subtree. -/
def leafSet {R : Type u} [DecidableEq R] (t : JoinTree R) : Finset R := t.leaves.toFinset

/-- Attach a sequence of right operands left-associatively onto a seed tree. -/
def appendSpine {R : Type u} (seed : JoinTree R) (xs : List (JoinTree R)) : JoinTree R :=
  xs.foldl .join seed

/-- Attach a sequence of singleton leaves left-associatively onto a base tree. -/
def caterpillar {R : Type u} (base : JoinTree R) (xs : List R) : JoinTree R :=
  appendSpine base (xs.map .leaf)

@[simp] theorem leaves_leaf {R : Type u} (r : R) : (JoinTree.leaf r).leaves = [r] := rfl

@[simp] theorem leaves_join {R : Type u} (l r : JoinTree R) :
    (JoinTree.join l r).leaves = l.leaves ++ r.leaves := rfl

@[simp] theorem leafSet_leaf {R : Type u} [DecidableEq R] (r : R) :
    (JoinTree.leaf r).leafSet = {r} := by simp [leafSet, leaves]

@[simp] theorem leafSet_join {R : Type u} [DecidableEq R] (l r : JoinTree R) :
    (JoinTree.join l r).leafSet = l.leafSet ∪ r.leafSet := by
  simp [leafSet, leaves]

@[simp] theorem leaves_map {R S : Type u} (f : R → S) (t : JoinTree R) :
    (map f t).leaves = t.leaves.map f := by
  induction t with
  | leaf r => rfl
  | join l r ihl ihr => simp [map, ihl, ihr]

@[simp] theorem leafSet_map {R S : Type u} [DecidableEq R] [DecidableEq S]
    (f : R → S) (t : JoinTree R) :
    (map f t).leafSet = t.leafSet.image f := by
  induction t with
  | leaf r => simp [map, leafSet, leaves]
  | join l r ihl ihr =>
      rw [show map f (JoinTree.join l r) = JoinTree.join (map f l) (map f r) by rfl]
      simp only [JoinTree.leafSet_join, ihl, ihr, Finset.image_union]

@[simp] theorem appendSpine_nil {R : Type u} (seed : JoinTree R) :
    appendSpine seed [] = seed := rfl

@[simp] theorem appendSpine_cons {R : Type u} (seed a : JoinTree R) (xs : List (JoinTree R)) :
    appendSpine seed (a :: xs) = appendSpine (.join seed a) xs := rfl

theorem appendSpine_append {R : Type u} (seed : JoinTree R) (xs ys : List (JoinTree R)) :
    appendSpine seed (xs ++ ys) = appendSpine (appendSpine seed xs) ys := by
  simp [appendSpine, List.foldl_append]

@[simp] theorem caterpillar_nil {R : Type u} (base : JoinTree R) :
    caterpillar base [] = base := rfl

@[simp] theorem caterpillar_cons {R : Type u} (base : JoinTree R) (x : R) (xs : List R) :
    caterpillar base (x :: xs) = caterpillar (.join base (.leaf x)) xs := rfl

theorem caterpillar_append {R : Type u} (base : JoinTree R) (xs ys : List R) :
    caterpillar base (xs ++ ys) = caterpillar (caterpillar base xs) ys := by
  simp [caterpillar, appendSpine_append]

theorem caterpillar_leaves {R : Type u} (base : JoinTree R) (xs : List R) :
    (caterpillar base xs).leaves = base.leaves ++ xs := by
  induction xs generalizing base with
  | nil => simp [caterpillar]
  | cons x xs ih => simp [caterpillar_cons, ih, List.append_assoc]

theorem caterpillar_leafSet {R : Type u} [DecidableEq R] (base : JoinTree R) (xs : List R) :
    (caterpillar base xs).leafSet = base.leafSet ∪ xs.toFinset := by
  simp [leafSet, caterpillar_leaves]

end JoinTree

/-- Proper or improper subtree relation on `JoinTree`. -/
inductive Subtree {Rel : Type u} : JoinTree Rel → JoinTree Rel → Prop where
  | refl (t : JoinTree Rel) : Subtree t t
  | left {s l r : JoinTree Rel} : Subtree s l → Subtree s (.join l r)
  | right {s l r : JoinTree Rel} : Subtree s r → Subtree s (.join l r)

/-- Proper subtree relation on `JoinTree`. -/
def ProperSubtree {Rel : Type u} (s : JoinTree Rel) : JoinTree Rel → Prop
  | .leaf _ => False
  | .join l r => Subtree s l ∨ Subtree s r

/-- A join tree is bushy iff some internal join combines two nonleaf subtrees. -/
def IsBushy {Rel : Type u} : JoinTree Rel → Prop
  | .leaf _ => False
  | .join l r => ((∃ a b, l = .join a b) ∧ (∃ c d, r = .join c d)) ∨ IsBushy l ∨ IsBushy r

/-- A full plan uses each relation in the finite universe exactly once. -/
def IsFullPlan {R : Type u} [Fintype R] [DecidableEq R] (t : JoinTree R) : Prop :=
  t.leaves.Nodup ∧ t.leafSet = Finset.univ

/-- Disjointness of the leaf sets follows from uniqueness in an appended list. -/
theorem disjoint_toFinset_of_nodup_append {R : Type u} [DecidableEq R]
    (l r : List R) (h : (l ++ r).Nodup) : Disjoint l.toFinset r.toFinset := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have hcons : a ∉ l ++ r ∧ (l ++ r).Nodup := by simpa [List.nodup_cons] using h
      have hrest := ih hcons.2
      apply Finset.disjoint_left.mpr
      intro x hxL hxR
      simp only [List.mem_toFinset, List.mem_cons] at hxL
      rcases hxL with rfl | hxl
      · exact hcons.1 (List.mem_append_right _ (List.mem_toFinset.mp hxR))
      · exact (Finset.disjoint_left.mp hrest) (List.mem_toFinset.mpr hxl) hxR

/-- The two child subtrees of a duplicate-free join have disjoint relation sets. -/
theorem children_leafSets_disjoint {R : Type u} [DecidableEq R]
    (l r : JoinTree R) (h : (JoinTree.join l r).leaves.Nodup) :
    Disjoint l.leafSet r.leafSet :=
  disjoint_toFinset_of_nodup_append l.leaves r.leaves h

theorem subtree_nodup {R : Type u} {s t : JoinTree R} (hs : Subtree s t)
    (hn : t.leaves.Nodup) : s.leaves.Nodup := by
  induction hs with
  | refl => exact hn
  | left _ ih => exact ih (List.nodup_append.mp hn).1
  | right _ ih => exact ih (List.nodup_append.mp hn).2.1

/-! ## Problem contract and `C_out` objective -/

/-- Source problem: finite relations, an adjacency predicate, and exact subset costs.
    Crossing semantics symmetrizes `Adj` below, so no symmetry law is assumed here. -/
structure Problem (Rel : Type u) [Fintype Rel] [DecidableEq Rel] where
  Adj : Rel → Rel → Prop
  card : Finset Rel → Rat

/-- The undirected query edge notion; adjacency is accepted in either orientation. -/
def CrossAdj {Rel : Type u} [Fintype Rel] [DecidableEq Rel]
    (p : Problem Rel) (x y : Rel) : Prop := p.Adj x y ∨ p.Adj y x

/-- At least one edge crosses between two relation sets. -/
def HasCrossingEdge {Rel : Type u} [Fintype Rel] [DecidableEq Rel]
    (p : Problem Rel) (L R : Finset Rel) : Prop :=
  ∃ x ∈ L, ∃ y ∈ R, CrossAdj p x y

/-- Every internal join has a crossing query edge, recursively. -/
def NoCrossProducts {Rel : Type u} [Fintype Rel] [DecidableEq Rel]
    (p : Problem Rel) : JoinTree Rel → Prop
  | .leaf _ => True
  | .join l r =>
      HasCrossingEdge p l.leafSet r.leafSet ∧ NoCrossProducts p l ∧ NoCrossProducts p r

/-- Valid plans are full plans with no cross products. -/
def IsValidPlan {Rel : Type u} [Fintype Rel] [DecidableEq Rel]
    (p : Problem Rel) (t : JoinTree Rel) : Prop :=
  IsFullPlan t ∧ NoCrossProducts p t

/-- The general `C_out` objective: charge the result cardinality at every join. -/
def COut {Rel : Type u} [Fintype Rel] [DecidableEq Rel]
    (p : Problem Rel) : JoinTree Rel → Rat
  | .leaf _ => 0
  | .join l r => p.card ((JoinTree.join l r).leafSet) + COut p l + COut p r

@[simp] theorem COut_leaf {Rel : Type u} [Fintype Rel] [DecidableEq Rel]
    (p : Problem Rel) (r : Rel) : COut p (.leaf r) = 0 := rfl

@[simp] theorem COut_join {Rel : Type u} [Fintype Rel] [DecidableEq Rel]
    (p : Problem Rel) (l r : JoinTree Rel) :
    COut p (.join l r) = p.card (l.leafSet ∪ r.leafSet) + COut p l + COut p r := by
  simp [COut]

/-- Root charge paid by a support `X`: zero on singletons, `p.card X` otherwise. -/
def rootCharge {Rel : Type u} [Fintype Rel] [DecidableEq Rel]
    (p : Problem Rel) (X : Finset Rel) : Rat :=
  if X.card = 1 then 0 else p.card X

/-- Proper (root-excluding) cost of a join tree: `COut` minus the root charge. -/
def properCost {Rel : Type u} [Fintype Rel] [DecidableEq Rel]
    (p : Problem Rel) (t : JoinTree Rel) : Rat :=
  COut p t - rootCharge p t.leafSet

@[simp] theorem rootCharge_singleton {Rel : Type u} [Fintype Rel] [DecidableEq Rel]
    (p : Problem Rel) (a : Rel) : rootCharge p {a} = 0 := by
  simp [rootCharge]

theorem rootCharge_of_two_le {Rel : Type u} [Fintype Rel] [DecidableEq Rel]
    (p : Problem Rel) {X : Finset Rel} (h : 2 ≤ X.card) : rootCharge p X = p.card X := by
  simp [rootCharge, show X.card ≠ 1 by omega]

/-- An attained optimum value over valid source plans. -/
def IsOptimumValue {Rel : Type u} [Fintype Rel] [DecidableEq Rel]
    (p : Problem Rel) (z : Rat) : Prop :=
  (∃ t, IsValidPlan p t ∧ COut p t = z) ∧
    ∀ t, IsValidPlan p t → z ≤ COut p t

/-- A plan is optimal when it is valid and no valid source plan is cheaper. -/
def IsOptimalPlan {Rel : Type u} [Fintype Rel] [DecidableEq Rel]
    (p : Problem Rel) (t : JoinTree Rel) : Prop :=
  IsValidPlan p t ∧ ∀ t', IsValidPlan p t' → COut p t ≤ COut p t'

/-! ## Subproblem predicates and monotonicity -/

section Subproblem

variable {Rel : Type u} [Fintype Rel] [DecidableEq Rel]

/-- A valid cross-product-free join tree over exact support `S`. -/
def On (p : Problem Rel) (S : Finset Rel) (t : JoinTree Rel) : Prop :=
  t.leafSet = S ∧ t.leaves.Nodup ∧ NoCrossProducts p t

/-- `b` is a certified lower bound on `COut` for every valid tree on `S`. -/
def Lower (p : Problem Rel) (S : Finset Rel) (b : Rat) : Prop :=
  ∀ t, On p S t → b ≤ COut p t

/-- `z` is the exact attained optimum value on support `S`. -/
def Attained (p : Problem Rel) (S : Finset Rel) (z : Rat) : Prop :=
  (∃ t, On p S t ∧ COut p t = z) ∧ Lower p S z

/-- `(L, R)` is a legal connected bipartition of `S`. -/
def Legal (p : Problem Rel) (S L R : Finset Rel) : Prop :=
  L ∪ R = S ∧ Disjoint L R ∧ HasCrossingEdge p L R ∧
    (∃ l, On p L l) ∧ (∃ r, On p R r)

/-- Contextual lower certificate: the cap is proved only for plans admitted by `accept`. -/
def RestrictedLower (p : Problem Rel) (S : Finset Rel)
    (accept : JoinTree Rel → Prop) (cap : Rat) : Prop :=
  ∀ t, On p S t → accept t → cap ≤ COut p t

theorem on_univ_iff_valid {p : Problem Rel} {t : JoinTree Rel} :
    On p Finset.univ t ↔ IsValidPlan p t :=
  ⟨fun h => ⟨⟨h.2.1, h.1⟩, h.2.2⟩, fun h => ⟨h.1.2, h.1.1, h.2⟩⟩

theorem joinChildren {p : Problem Rel} {T : Finset Rel} {l r : JoinTree Rel}
    (ht : On p T (.join l r)) :
    On p l.leafSet l ∧ On p r.leafSet r ∧ Legal p T l.leafSet r.leafSet := by
  have hn : (l.leaves ++ r.leaves).Nodup := ht.2.1
  have hl : On p l.leafSet l := ⟨rfl, (List.nodup_append.mp hn).1, ht.2.2.2.1⟩
  have hr : On p r.leafSet r := ⟨rfl, (List.nodup_append.mp hn).2.1, ht.2.2.2.2⟩
  exact ⟨hl, hr, (JoinTree.leafSet_join l r).symm.trans ht.1,
    children_leafSets_disjoint l r ht.2.1, ht.2.2.1, ⟨l, hl⟩, ⟨r, hr⟩⟩

theorem legalCard {p : Problem Rel} {T L R : Finset Rel} (hc : Legal p T L R) :
    T.card = L.card + R.card ∧ 0 < L.card ∧ 0 < R.card := by
  obtain ⟨u, hu, v, hv, _⟩ := hc.2.2.1
  exact ⟨hc.1 ▸ Finset.card_union_of_disjoint hc.2.1,
    Finset.card_pos.mpr ⟨u, hu⟩, Finset.card_pos.mpr ⟨v, hv⟩⟩

theorem costNonneg (p : Problem Rel) (hcard : ∀ X, 0 ≤ p.card X) (t : JoinTree Rel) :
    0 ≤ COut p t := by
  induction t with
  | leaf _ => simp
  | join l r il ir => rw [COut_join]; exact add_nonneg (add_nonneg (hcard _) il) ir

theorem subtree_noCrossProducts {p : Problem Rel} {s t : JoinTree Rel}
    (hs : Subtree s t) (ht : NoCrossProducts p t) : NoCrossProducts p s := by
  induction hs with
  | refl => exact ht
  | left _ ih => exact ih ht.2.1
  | right _ ih => exact ih ht.2.2

theorem subtree_cost_le {p : Problem Rel} (hcard : ∀ X, 0 ≤ p.card X)
    {s t : JoinTree Rel} (hs : Subtree s t) : COut p s ≤ COut p t := by
  induction hs with
  | refl => exact le_rfl
  | @left l r _ ih =>
      rw [COut_join]
      linarith [hcard (l.leafSet ∪ r.leafSet), costNonneg p hcard r]
  | @right l r _ ih =>
      rw [COut_join]
      linarith [hcard (l.leafSet ∪ r.leafSet), costNonneg p hcard l]

theorem properSubtree_cost_add_root_le {p : Problem Rel} (hcard : ∀ X, 0 ≤ p.card X)
    {s t : JoinTree Rel} (hs : ProperSubtree s t) :
    p.card t.leafSet + COut p s ≤ COut p t := by
  cases t with
  | leaf _ => cases hs
  | join l r =>
      rw [JoinTree.leafSet_join, COut_join]
      rcases hs with hsl | hsr
      · linarith [subtree_cost_le hcard hsl, costNonneg p hcard r]
      · linarith [subtree_cost_le hcard hsr, costNonneg p hcard l]

end Subproblem

/-! ## Exact support-scaling invariance -/

/-- Selecting per-vertex states commutes with extracting a fixed denominator scale. -/
theorem selectedVertexProduct {R : Type*} [DecidableEq R]
    (V S : Finset R) (hSV : S ⊆ V) (t : R) (ht : t ∈ S) (d b q : R → Rat) :
    (∏ v ∈ V, d v * (if v ∈ S then if v = t then b v else q v else 1)) =
      (∏ v ∈ V, d v) * (b t * ∏ v ∈ S.erase t, q v) := by
  let f : R → Rat := fun v => if v = t then b v else q v
  rw [Finset.prod_mul_distrib]
  congr 1
  calc
    (∏ v ∈ V, if v ∈ S then f v else 1) = ∏ v ∈ S, f v := by
      symm
      calc
        (∏ v ∈ S, f v) = ∏ v ∈ S, if v ∈ S then f v else 1 :=
          Finset.prod_congr rfl (fun v hv => (ite_eq_left hv).symm)
        _ = _ := Finset.prod_subset hSV (fun _ _ hv => ite_eq_right hv)
    _ = f t * ∏ v ∈ S.erase t, f v := (Finset.mul_prod_erase S f ht).symm
    _ = _ := by
      have h : (∏ v ∈ S.erase t, f v) = ∏ v ∈ S.erase t, q v :=
        Finset.prod_congr rfl fun v hv => ite_eq_right (Finset.ne_of_mem_erase hv)
      simpa [f] using congrArg (b t * ·) h

/-- A support predicate holding at all internal join nodes of a `JoinTree`. -/
def JoinSupports {R : Type*} [DecidableEq R] (good : Finset R → Prop) : JoinTree R → Prop
  | .leaf _ => True
  | .join l r => good (l.leafSet ∪ r.leafSet) ∧ JoinSupports good l ∧ JoinSupports good r

/-- Uniform positive scaling multiplies `COut` by the exact scale factor. -/
theorem scaledCOut {R : Type*} [DecidableEq R] [Fintype R]
    (p q : Problem R) (good : Finset R → Prop) (scale : Rat)
    (hcard : ∀ S, good S → q.card S = scale * p.card S) (t : JoinTree R)
    (ht : JoinSupports good t) : COut q t = scale * COut p t := by
  induction t with
  | leaf _ => simp
  | join l r ihl ihr =>
      obtain ⟨hlr, hl, hr⟩ := ht
      simp only [COut_join, hcard _ hlr, ihl hl, ihr hr, mul_add]

/-- Positive scaling preserves strict order and equality of `COut`. -/
theorem scaledCOutOrder {R : Type*} [DecidableEq R] [Fintype R]
    (p q : Problem R) (good : Finset R → Prop) (scale : Rat) (hscale : 0 < scale)
    (hcard : ∀ S, good S → q.card S = scale * p.card S)
    (t u : JoinTree R) (ht : JoinSupports good t) (hu : JoinSupports good u) :
    (COut q t < COut q u ↔ COut p t < COut p u) ∧
    (COut q t = COut q u ↔ COut p t = COut p u) := by
  rw [scaledCOut p q good scale hcard t ht, scaledCOut p q good scale hcard u hu]
  exact ⟨mul_lt_mul_iff_right₀ hscale, ⟨mul_left_cancel₀ (ne_of_gt hscale), congrArg (scale * ·)⟩⟩

/-- Positive scaling commutes with nonnegative floor clamping. -/
theorem floorScale (scale raw floor : Rat) (hscale : 0 ≤ scale) :
    max (scale * raw) (scale * floor) = scale * max raw floor :=
  (mul_max_of_nonneg raw floor hscale).symm

/-- Exact optimality `IsOptimalPlan` is invariant under positive cardinality scaling. -/
theorem scaledIsOptimalPlan {R : Type*} [DecidableEq R] [Fintype R]
    (p q : Problem R) (hadj : q.Adj = p.Adj) (good : Finset R → Prop) (scale : Rat)
    (hscale : 0 < scale)
    (hcard : ∀ S, good S → q.card S = scale * p.card S)
    (hgood : ∀ u, IsValidPlan p u → JoinSupports good u)
    (t : JoinTree R) :
    IsOptimalPlan q t ↔ IsOptimalPlan p t := by
  have hvalid : ∀ u, IsValidPlan q u ↔ IsValidPlan p u := by
    intro u
    have hnc : ∀ x, NoCrossProducts q x ↔ NoCrossProducts p x := by
      intro x; induction x with
      | leaf _ => rfl
      | join l r ihl ihr => simp only [NoCrossProducts, HasCrossingEdge, CrossAdj, hadj, ihl, ihr]
    simp only [IsValidPlan, hnc]
  constructor
  · intro ⟨hqt, hmin⟩
    have hpt : IsValidPlan p t := (hvalid t).mp hqt
    refine ⟨hpt, fun u hpu => ?_⟩
    have hle := hmin u ((hvalid u).mpr hpu)
    rw [scaledCOut p q good scale hcard t (hgood t hpt),
        scaledCOut p q good scale hcard u (hgood u hpu)] at hle
    exact (mul_le_mul_iff_right₀ hscale).mp hle
  · intro ⟨hpt, hmin⟩
    refine ⟨(hvalid t).mpr hpt, fun u hqu => ?_⟩
    have hpu : IsValidPlan p u := (hvalid u).mp hqu
    rw [scaledCOut p q good scale hcard t (hgood t hpt),
        scaledCOut p q good scale hcard u (hgood u hpu)]
    exact (mul_le_mul_iff_right₀ hscale).mpr (hmin u hpu)

end JoinOrder
