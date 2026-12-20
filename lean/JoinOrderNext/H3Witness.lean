import JoinOrderNext.H3WitnessData

/-! # Bellman certificate for the fixed-order obstruction

Rows are **lower** bounds on arbitrary plans, not winners of a search restricted
to a prescribed order. Closing the rows under all disjoint crossing merges proves
coverage by structural induction. A merge can be omitted exactly when its lower
bound already reaches 332, since every charge is nonnegative.
-/

namespace JoinOrder.H3.Witness

open Finset QueryGraph TreeClsHard.FinMask
open scoped Classical
noncomputable section

private structure Row where
  support : ℕ
  bits : Bits
  count : ℕ
  lower : ℚ

/-- Support mask, three private bits (A, B, C), cherry count, cost lower bound. -/
private def row (s b h : ℕ) (c : ℚ) : Row :=
  ⟨s, (b.testBit 2, b.testBit 1, b.testBit 0), h, c⟩

/-- Start at singletons, keep the least cost below 332 per (support, bits, count).
Only closure, not minimality of intermediate entries, is needed for soundness. -/
private def rows : List Row :=
  [row 1 0b000 0 0, row 2 0b000 0 0, row 4 0b000 0 0,
   row 6 0b000 1 142, row 7 0b000 1 262, row 8 0b000 0 0,
   row 14 0b100 1 213, row 15 0b000 1 322, row 15 0b100 1 273,
   row 16 0b000 0 0, row 32 0b000 0 0, row 48 0b000 1 24,
   row 55 0b000 2 306, row 63 0b000 2 316, row 63 0b100 2 307,
   row 64 0b000 0 0, row 112 0b010 1 36, row 113 0b010 1 196,
   row 119 0b000 2 316, row 119 0b010 2 308, row 127 0b000 2 321,
   row 127 0b010 2 313, row 127 0b100 2 312, row 127 0b110 2 314,
   row 128 0b000 0 0, row 256 0b000 0 0, row 384 0b000 1 10,
   row 391 0b000 2 320, row 399 0b100 2 307, row 439 0b000 3 324,
   row 447 0b000 3 328, row 447 0b100 3 321, row 497 0b010 2 270,
   row 503 0b000 3 328, row 503 0b010 3 322, row 511 0b000 3 330,
   row 511 0b010 3 324, row 511 0b100 3 323, row 511 0b110 3 326,
   row 512 0b000 0 0, row 896 0b001 1 15, row 903 0b001 2 301,
   row 911 0b001 2 313, row 911 0b100 2 319, row 911 0b101 2 300,
   row 951 0b000 3 328, row 951 0b001 3 325, row 959 0b000 3 330,
   row 959 0b001 3 327, row 959 0b100 3 323, row 959 0b101 3 324,
   row 1009 0b010 2 302, row 1009 0b011 2 243, row 1015 0b000 3 330,
   row 1015 0b001 3 327, row 1015 0b010 3 324, row 1015 0b011 3 325,
   row 1023 0b000 3 331, row 1023 0b001 3 328, row 1023 0b010 3 325,
   row 1023 0b011 3 326, row 1023 0b100 3 324, row 1023 0b101 3 325,
   row 1023 0b110 3 327, row 1023 0b111 3 330]

private def Covers (s : ℕ) (b : Bits) (h : ℕ) (c : ℚ) : Prop :=
  ∃ r ∈ rows, r.support = s ∧ r.bits = b ∧ r.count = h ∧ r.lower ≤ c

private instance (s b h c) : Decidable (Covers s b h c) := by
  unfold Covers; infer_instance

private def Crosses (s t : ℕ) : Prop :=
  ∃ v : Node, v ≠ 0 ∧ ((s.testBit v.val ∧ t.testBit (parent v).val) ∨
    (t.testBit v.val ∧ s.testBit (parent v).val))

private instance (s t) : Decidable (Crosses s t) := by
  unfold Crosses; infer_instance

private theorem crosses {L R : Finset Node} (h : HasCrossingEdge problem L R) :
    Crosses (mask L) (mask R) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  simp only [Crosses, at_mask]
  rcases hxy with ⟨hne, rfl⟩ | ⟨hne, rfl⟩
  · exact ⟨x, hne, Or.inl ⟨hx, hy⟩⟩
  · exact ⟨y, hne, Or.inr ⟨hy, hx⟩⟩

private def mergedCount (i j : ℕ) : ℕ := i + j + if i = 0 ∧ j = 0 then 1 else 0

private theorem leafRows : ∀ v : Node, Covers (bit v) (false, false, false) 0 0 := by
  decide +kernel

private theorem mergeRows : ∀ x ∈ rows, ∀ y ∈ rows,
    x.support &&& y.support = 0 → Crosses x.support y.support →
    let s := x.support ||| y.support
    let c := charge s + x.lower + y.lower
    c < 332 → Covers s (mergeBits s x.bits y.bits) (mergedCount x.count y.count) c := by
  decide +kernel

private theorem fullRows : ∀ r ∈ rows, r.support = mask (univ : Finset Node) →
    r.count = 3 ∧ price r.bits ≤ r.lower := by
  decide +kernel

private theorem coverage (t : JoinTree Node) (hn : t.leaves.Nodup)
    (hc : NoCrossProducts problem t) (hcost : COut problem t < 332) :
    Covers (mask t.leafSet) (choices t) (cherries t).length (COut problem t) := by
  induction t with
  | leaf v =>
    rw [JoinTree.leafSet_leaf, mask_singleton]
    exact leafRows v
  | join l r ihl ihr =>
    have hd := mask_disjoint (children_leafSets_disjoint l r hn)
    obtain ⟨hl, hr, _⟩ := List.nodup_append.mp hn
    obtain ⟨he, hcl, hcr⟩ := hc
    rw [COut_join] at hcost ⊢
    have hn0 := nonneg (l.leafSet ∪ r.leafSet)
    obtain ⟨x, hx, xs, xb, xh, xc⟩ := ihl hl hcl (by linarith [costNonneg problem nonneg r])
    obtain ⟨y, hy, ys, yb, yh, yc⟩ := ihr hr hcr (by linarith [costNonneg problem nonneg l])
    have hstep := mergeRows x hx y hy
    rw [xs, ys, xb, yb, xh, yh, ← mask_union] at hstep
    have hle := add_le_add (add_le_add (le_refl (problem.card (l.leafSet ∪ r.leafSet))) xc) yc
    obtain ⟨w, hw, ws, wb, wh, wc⟩ := hstep hd (crosses he) (hle.trans_lt hcost)
    rw [choices, JoinTree.leafSet_join, cherryLength_join hl hr]
    refine ⟨w, hw, ws, wb, ?_, wc.trans hle⟩
    simpa only [mergedCount, List.length_eq_zero_iff, cherries_eq_nil_iff,
      leafSet_card_eq_one_iff_leaf hl, leafSet_card_eq_one_iff_leaf hr] using wh

/-- No delivery order or cherry constraint is imposed on the competing plan. -/
theorem cheap_plan (t : JoinTree Node) (ht : IsValidPlan problem t) (hc : COut problem t < 332) :
    (cherries t).length = 3 ∧ price (choices t) ≤ COut problem t := by
  obtain ⟨r, hr, hs, hb, hh, hle⟩ := coverage t ht.1.1 ht.2 hc
  rw [ht.1.2] at hs
  obtain ⟨hc3, hp⟩ := fullRows r hr hs
  rw [← hh, ← hb]
  exact ⟨hc3, hp.trans hle⟩

theorem lower (t : JoinTree Node) (ht : IsValidPlan problem t) :
    price (choices t) ≤ COut problem t := by
  rcases lt_or_ge (COut problem t) 332 with h | h
  · exact (cheap_plan t ht h).2
  · obtain ⟨_, _, _, _, hprice⟩ := replay (choices t)
    exact hprice.le.trans h

theorem optimum : IsOptimumValue problem 324 := by
  obtain ⟨ht, _, _, hprice, _⟩ := replay (true, false, false)
  refine ⟨⟨_, ht, hprice⟩, fun t hvalid => ?_⟩
  have hmin : ∀ b, 324 ≤ price b := by decide +kernel
  exact (hmin _).trans (lower t hvalid)

def mixedAB (f : Bits → ℚ) (c : Bool) : ℚ :=
  f (false, false, c) + f (true, true, c) - f (false, true, c) - f (true, false, c)

def mixedAC (f : Bits → ℚ) (b : Bool) : ℚ :=
  f (false, b, false) + f (true, b, true) - f (false, b, true) - f (true, b, false)

def mixedBC (f : Bits → ℚ) (a : Bool) : ℚ :=
  f (a, false, false) + f (a, true, true) - f (a, false, true) - f (a, true, false)

/-- Each marginal is negative with the other two bits off, positive with both on. -/
def Live (f : Bits → ℚ) : Prop :=
  f (true, false, false) < f (false, false, false) ∧ f (false, true, true) < f (true, true, true) ∧
  f (false, true, false) < f (false, false, false) ∧ f (true, false, true) < f (true, true, true) ∧
  f (false, false, true) < f (false, false, false) ∧ f (true, true, false) < f (true, true, true)

/-- Independently exchange the two labels of each binary coordinate. -/
def relabel (flips : Bits) (f : Bits → ℚ) (b : Bits) : ℚ :=
  f (flips.1 ^^ b.1, flips.2.1 ^^ b.2.1, flips.2.2 ^^ b.2.2)

/-- The mask price is attained in the same delivery order for every mask. Its
lower bound holds against arbitrary orders. At least one strictly positive mixed
difference survives every independent relabeling on both slices of one pair. -/
theorem Z35_h3_fixed_order_frustration :
    graph.IsTree ∧ (∀ v, graph.degree v ≤ 3) ∧ problem.card univ = 1 ∧
    XPComplete.hD problem 332 = 3 ∧
    (∀ z, IsValidPlan problem (plan z) ∧ choices (plan z) = z ∧
      (cherries (plan z)).length = 3 ∧ COut problem (plan z) = price z ∧ price z < 332) ∧
    (∀ t, IsValidPlan problem t → price (choices t) ≤ COut problem t) ∧
    (∀ t, IsValidPlan problem t → COut problem t < 332 → (cherries t).length = 3) ∧
    IsOptimumValue problem 324 ∧ Live price ∧
    (mixedAB price false = 9 ∧ mixedAB price true = 7) ∧
    (mixedAC price false = 4 ∧ mixedAC price true = 2) ∧
    (mixedBC price false = 4 ∧ mixedBC price true = 2) ∧
    ∀ flips, (∀ s, 0 < mixedAB (relabel flips price) s) ∨
      (∀ s, 0 < mixedAC (relabel flips price) s) ∨ (∀ s, 0 < mixedBC (relabel flips price) s) := by
  refine ⟨tree, subcubic, startup.1, budget, replay, lower, fun t ht hc => (cheap_plan t ht hc).1,
    optimum, ?_⟩
  unfold Live
  decide +kernel

end
end JoinOrder.H3.Witness
