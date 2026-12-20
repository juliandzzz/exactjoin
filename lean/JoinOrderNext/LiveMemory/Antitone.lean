import JoinOrder.QueryGraph
import JoinOrderNext.LiveMemory.Core

/-!
# Simultaneous left-deep domination for antitone cardinalities

Start with the child of smaller output cardinality. Traverse the other child recursively, entering
each split on the side touched by a crossing edge from the current prefix. Its old
join bill covers both new local bills, and its output pays for the new intermediate
prefix. No tree assumption on the query graph is needed.
-/

namespace JoinOrder

open Finset JoinTree

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- A connected support is witnessed by a valid subplan; this includes singletons. -/
def AntitoneOnConnected (p : Problem R) : Prop :=
  ∀ ⦃A B : Finset R⦄, (∃ a, On p A a) → (∃ b, On p B b) → A ⊆ B → p.card B ≤ p.card A

namespace AntitoneOnConnected

variable {p : Problem R} {A B S : Finset R} {a l r : JoinTree R}

private theorem joinOn (ha : On p A a) (hl : On p B l)
    (hd : Disjoint A B) (he : HasCrossingEdge p A B) : On p (A ∪ B) (.join a l) :=
  QueryGraph.glue ⟨rfl, hd, he, ⟨a, ha⟩, ⟨l, hl⟩⟩ ha hl

private theorem swapOn (ht : On p S (.join l r)) : On p S (.join r l) := by
  obtain ⟨hl, hr, hu, hd, ⟨x, hx, y, hy, hxy⟩, hL, hR⟩ := joinChildren ht
  exact QueryGraph.glue ⟨(union_comm _ _).trans hu, hd.symm, ⟨y, hy, x, hx, hxy.symm⟩, hR, hL⟩ hr hl

private theorem swapCost (p : Problem R) (l r : JoinTree R) :
    COut p (.join l r) = COut p (.join r l) := by
  rw [COut_join, COut_join, union_comm, add_right_comm]

private theorem bill_le (p : Problem R) (l r : JoinTree R) :
    p.card l.leafSet + p.card r.leafSet + p.card (l.leafSet ∪ r.leafSet) ≤
      LiveMem p (.join l r) := by
  rw [LiveMem]
  exact le_max_left ..

/-- Append all of `b` as singletons. Only the two child peaks and the local bill
need to fit `H`, not the cost of holding one child while computing the other. -/
private def Appendable (p : Problem R) (b : JoinTree R) : Prop :=
  ∀ {A B : Finset R} {a : JoinTree R} {H : ℚ},
    On p A a → On p B b → Disjoint A B → HasCrossingEdge p A B →
    p.card A ≤ p.card B → LiveMem p a ≤ H → LiveMem p b ≤ H →
    p.card A + p.card B + p.card (A ∪ B) ≤ H →
    ∃ xs, On p (A ∪ B) (caterpillar a xs) ∧ LiveMem p (caterpillar a xs) ≤ H ∧
      COut p (caterpillar a xs) ≤ p.card (A ∪ B) + COut p a + COut p b

private theorem appendFirst (hc : AntitoneOnConnected p) (hn : ∀ X, 0 ≤ p.card X)
    (il : Appendable p l) (ir : Appendable p r) {H : ℚ}
    (ha : On p A a) (hb : On p B (.join l r)) (hd : Disjoint A B)
    (he : HasCrossingEdge p A l.leafSet) (hab : p.card A ≤ p.card B)
    (hwa : LiveMem p a ≤ H) (hwb : LiveMem p (.join l r) ≤ H) :
    ∃ xs, On p (A ∪ B) (caterpillar a xs) ∧ LiveMem p (caterpillar a xs) ≤ H ∧
      COut p (caterpillar a xs) ≤ p.card (A ∪ B) + COut p a + COut p (.join l r) := by
  obtain ⟨hl, hr, rfl, hlr, ⟨u, hu, v, hv, huv⟩, _, _⟩ := joinChildren hb
  obtain ⟨hdl, hdr⟩ := disjoint_union_right.mp hd
  have hbl := hc ⟨l, hl⟩ ⟨_, hb⟩ subset_union_left
  have hbr := hc ⟨r, hr⟩ ⟨_, hb⟩ subset_union_right
  have hbill := (bill_le p l r).trans hwb
  have hprefix := hc ⟨_, ha⟩ ⟨_, joinOn ha hl hdl he⟩ subset_union_left
  obtain ⟨xs, hx, hwx, hcx⟩ := il ha hl hdl he (hab.trans hbl) hwa
    ((LiveMem_left_le p hn l r).trans hwb) (by linarith only [hbill, hbr, hab, hprefix])
  have hd₂ := disjoint_union_left.mpr ⟨hdr, hlr⟩
  have he₂ : HasCrossingEdge p (A ∪ l.leafSet) r.leafSet :=
    ⟨u, mem_union_right _ hu, v, hv, huv⟩
  have hout := hc ⟨_, hx⟩ ⟨_, joinOn hx hr hd₂ he₂⟩ subset_union_left
  obtain ⟨ys, hy, hwy, hcy⟩ := ir hx hr hd₂ he₂ (hprefix.trans (hab.trans hbr)) hwx
    ((LiveMem_right_le p hn l r).trans hwb) (by linarith only [hbill, hbl, hab, hprefix, hout])
  refine ⟨xs ++ ys, ?_⟩
  rw [caterpillar_append, ← union_assoc, COut_join]
  exact ⟨hy, hwy, by linarith only [hcx, hcy, hab, hprefix]⟩

private theorem appendable (hc : AntitoneOnConnected p) (hn : ∀ X, 0 ≤ p.card X)
    (b : JoinTree R) : Appendable p b := by
  induction b with
  | leaf i =>
    intro A B a H ha hb hd he _ hwa _ hbill
    have hi : {i} = B := (leafSet_leaf i).symm.trans hb.1
    refine ⟨[i], joinOn ha hb hd he, ?_, ?_⟩
    · rw [caterpillar_cons, caterpillar_nil, LiveMem_join_leaf p hn, ha.1, hi]
      exact max_le hwa hbill
    · rw [caterpillar_cons, caterpillar_nil, COut_join, ha.1, leafSet_leaf, hi]
  | join l r il ir =>
    intro A B a H ha hb hd he hab hwa hwb _
    obtain ⟨u, hu, v, hv, huv⟩ := he
    rw [← hb.1, leafSet_join] at hv
    rcases mem_union.mp hv with hv | hv
    · exact appendFirst hc hn il ir ha hb hd ⟨u, hu, v, hv, huv⟩ hab hwa hwb
    · rw [swapCost]
      rw [LiveMem_swap] at hwb
      exact appendFirst hc hn ir il ha (swapOn hb) hd ⟨u, hu, v, hv, huv⟩ hab hwa hwb

private def Linearizes (p : Problem R) (S : Finset R) (t : JoinTree R) : Prop :=
  ∃ i xs, On p S (caterpillar (.leaf i) xs) ∧
    LiveMem p (caterpillar (.leaf i) xs) ≤ LiveMem p t ∧
    COut p (caterpillar (.leaf i) xs) ≤ COut p t

private theorem linearizeFirst (hc : AntitoneOnConnected p) (hn : ∀ X, 0 ≤ p.card X)
    (ht : On p S (.join l r)) (hle : p.card l.leafSet ≤ p.card r.leafSet)
    (il : Linearizes p l.leafSet l) : Linearizes p S (.join l r) := by
  obtain ⟨_, hr, rfl, hd, he, _, _⟩ := joinChildren ht
  obtain ⟨i, xs, ha, hwa, hca⟩ := il
  obtain ⟨ys, hy, hwy, hcy⟩ := appendable hc hn r ha hr hd he hle
    (hwa.trans (LiveMem_left_le p hn l r)) (LiveMem_right_le p hn l r) (bill_le p l r)
  refine ⟨i, xs ++ ys, ?_⟩
  rw [caterpillar_append, COut_join]
  exact ⟨hy, hwy, hcy.trans (add_le_add (add_le_add le_rfl hca) le_rfl)⟩

private theorem linearizes (hc : AntitoneOnConnected p) (hn : ∀ X, 0 ≤ p.card X)
    {t : JoinTree R} (ht : On p S t) : Linearizes p S t := by
  induction t generalizing S with
  | leaf i => exact ⟨i, [], ht, le_rfl, le_rfl⟩
  | join l r il ir =>
    obtain ⟨hl, hr, _⟩ := joinChildren ht
    rcases le_total (p.card l.leafSet) (p.card r.leafSet) with h | h
    · exact linearizeFirst hc hn ht h (il hl)
    · unfold Linearizes
      rw [LiveMem_swap, swapCost]
      exact linearizeFirst hc hn (swapOn ht) h (ir hr)

/-- Every valid plan has a single left-deep witness no worse in both peak
live memory and root-inclusive work. Neither objective is optimized separately. -/
theorem exists_caterpillar_le (hc : AntitoneOnConnected p) (hn : ∀ X, 0 ≤ p.card X)
    {t : JoinTree R} (ht : IsValidPlan p t) :
    ∃ i xs, IsValidPlan p (caterpillar (.leaf i) xs) ∧
      LiveMem p (caterpillar (.leaf i) xs) ≤ LiveMem p t ∧
      COut p (caterpillar (.leaf i) xs) ≤ COut p t := by
  obtain ⟨i, xs, h, hw, hcost⟩ := linearizes hc hn (on_univ_iff_valid.mpr ht)
  exact ⟨i, xs, on_univ_iff_valid.mp h, hw, hcost⟩

end AntitoneOnConnected

end JoinOrder
