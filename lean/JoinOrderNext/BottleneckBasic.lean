import JoinOrder.SmoothedBounds
import JoinOrder.ExcessPrefix

/-! Root-inclusive bottlenecks. The empty maximum is zero for products but bottom
for signed logarithms: in particular negative thresholds do not test leaves. -/

namespace JoinOrder.Bottleneck

open Finset QueryGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Maximum internal price for a nonnegative cardinality model. -/
def BottleneckCost (p : Problem V) : JoinTree V → ℚ
  | .leaf _ => 0
  | .join l r => max (p.card (l.leafSet ∪ r.leafSet))
      (max (BottleneckCost p l) (BottleneckCost p r))

/-- The maximum signed log charge; singletons are never charged. -/
def LogBottleneckCost (w : Finset V → ℤ) : JoinTree V → WithBot ℤ
  | .leaf _ => ⊥
  | .join l r => max (w (l.leafSet ∪ r.leafSet) : WithBot ℤ)
      (max (LogBottleneckCost w l) (LogBottleneckCost w r))

def Within (w : Finset V → ℤ) (B : ℤ) : JoinTree V → Prop
  | .leaf _ => True
  | .join l r => w (JoinTree.join l r).leafSet ≤ B ∧ Within w B l ∧ Within w B r

omit [Fintype V] in
theorem within_iff (w : Finset V → ℤ) (B : ℤ) (t : JoinTree V) :
    Within w B t ↔ LogBottleneckCost w t ≤ B := by
  induction t with
  | leaf => simp [Within, LogBottleneckCost]
  | join l r il ir => simp [Within, LogBottleneckCost, il, ir]

omit [Fintype V] in
theorem within_iff_subtree (w : Finset V → ℤ) (B : ℤ) (t : JoinTree V) :
    Within w B t ↔ ∀ l r, Subtree (.join l r) t → w (JoinTree.join l r).leafSet ≤ B := by
  induction t with
  | leaf => exact ⟨fun _ _ _ h => (by cases h), fun _ => trivial⟩
  | join a b ia ib =>
    rw [Within, ia, ib]
    constructor
    · rintro ⟨hab,ha,hb⟩ l r h
      cases h with
      | refl => exact hab
      | left h => exact ha _ _ h
      | right h => exact hb _ _ h
    · intro h
      exact ⟨h a b (.refl _), fun l r e => h l r (.left e), fun l r e => h l r (.right e)⟩

omit [Fintype V] in
theorem not_within_gap {w : Finset V → ℤ} {B : ℤ} {t : JoinTree V} (h : ¬Within w B t) :
    ∃ l r, Subtree (.join l r) t ∧ B + 1 ≤ w (JoinTree.join l r).leafSet := by
  rw [within_iff_subtree] at h
  push Not at h
  obtain ⟨l,r,hs,hb⟩ := h
  exact ⟨l,r,hs,by omega⟩

/-- Vertex and edge exponents in the canonical graph representation. -/
noncomputable def logWeight (p : Problem V) (α : V → ℤ) (β : Finset V → ℤ)
    (S : Finset V) : ℤ :=
  ∑ v ∈ S, α v + ∑ e ∈ edgesIn (queryEdges p) S, β e

theorem product_dyadic {A : Type*} (S : Finset A) (f : A → ℤ) :
    (∏ x ∈ S, (2:ℚ) ^ f x) = 2 ^ ∑ x ∈ S, f x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [prod_insert hx, sum_insert hx, ih, zpow_add₀ (by norm_num : (2:ℚ) ≠ 0)]

theorem logWeight_price (p : Problem V) (α : V → ℤ) (β : Finset V → ℤ) (S : Finset V) :
    (∏ v ∈ S, (2:ℚ) ^ α v) * (∏ e ∈ edgesIn (queryEdges p) S, (2:ℚ) ^ β e) =
      2 ^ logWeight p α β S := by
  rw [product_dyadic, product_dyadic, logWeight, zpow_add₀ (by norm_num : (2:ℚ) ≠ 0)]

theorem dyadic_iff (p : Problem V) (w : Finset V → ℤ)
    (h : ∀ S, p.card S = (2:ℚ) ^ w S) (B : ℤ) (t : JoinTree V) :
    BottleneckCost p t ≤ (2:ℚ)^B ↔ Within w B t := by
  induction t with
  | leaf => simp [BottleneckCost, Within, (zpow_pos (by norm_num : (0:ℚ) < 2) B).le]
  | join l r il ir =>
    simp only [BottleneckCost, max_le_iff, Within, il, ir, JoinTree.leafSet_join, h,
      zpow_le_zpow_iff_right₀ (by norm_num : (1:ℚ) < 2)]


open ExcessPrefix in
omit [Fintype V] in
theorem within_iff_supports (w : Finset V → ℤ) (B : ℤ) (t : JoinTree V) :
    Within w B t ↔ ∀ S ∈ internalSupports t, w S ≤ B := by
  induction t with
  | leaf => simp [Within,internalSupports]
  | join l r il ir =>
    simp only [Within,internalSupports,List.mem_append,List.mem_singleton,
      JoinTree.leafSet_join,il,ir]
    grind

end JoinOrder.Bottleneck
