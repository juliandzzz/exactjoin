import JoinOrderNext.TreeCuts

/-!
# First-growth prices for plans with exactly two cherries

On an acyclic query, subtract the global connected-support price of every induced
edge from `COut`. The remaining cost splits into the two child remainders and a
nonnegative charge for the unique crossing edge. At the two-arm junction we can
spend the child remainders on the cherries and, if necessary, one first extension.
The final root charge uses neither child budget, even if the junction is the root.
-/

namespace JoinOrder.StartupDual

open QueryGraph Finset

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {p : Problem V}

private def minPrice {α : Type*} (s : Finset α) (f : α → Rat) : Rat :=
  if h : s.Nonempty then s.inf' h f else 0

private theorem minPrice_le {α : Type*} {s : Finset α} (f : α → Rat) {x : α} (hx : x ∈ s) :
    minPrice s f ≤ f x := by
  rw [minPrice, dite_eq_left (show s.Nonempty from ⟨x, hx⟩)]
  exact inf'_le f hx

/-- λ is global: the connected supersets of the edge need not lie in the current support. -/
def growthEdgePrice (p : Problem V) (e : Finset V) : Rat := by
  classical
  exact minPrice (univ.filter fun R : Finset V =>
    e ⊆ R ∧ ((queryGraph p).induce (↑R : Set V)).Connected) p.card

/-- Extra price of using an edge at a leaf-leaf join. -/
def growthDelta (p : Problem V) (e : Finset V) : Rat :=
  p.card e - growthEdgePrice p e

def growthEdgeSum (p : Problem V) (S : Finset V) : Rat :=
  ∑ e ∈ edgesIn (queryEdges p) S, growthEdgePrice p e

def growthMaxPrice (p : Problem V) (S : Finset V) : Rat :=
  let E := edgesIn (queryEdges p) S
  if h : E.Nonempty then E.sup' h (growthEdgePrice p) else 0

/-- Remainder after paying the baseline λ once for each edge. -/
def growthExcess (p : Problem V) (t : JoinTree V) : Rat :=
  COut p t - growthEdgeSum p t.leafSet

@[simp] private theorem excess_leaf (p : Problem V) (x : V) : growthExcess p (.leaf x) = 0 := by
  simp only [growthExcess, growthEdgeSum, COut_leaf, JoinTree.leafSet_leaf,
    edgesIn_singleton (E := queryEdges p) (fun _ he => (queryEdges_card he).ge),
    sum_empty, sub_zero]

/-- The root edge is absent from both child inventories. Its charge above λ is
nonnegative because the parent support is connected and contains that edge. -/
theorem growthExcess_join (hg : (queryGraph p).IsAcyclic) {l r : JoinTree V}
    (ht : On p (l.join r).leafSet (l.join r)) :
    ∃ u ∈ l.leafSet, ∃ v ∈ r.leafSet, CrossAdj p u v ∧
      Bridge (queryEdges p) l.leafSet r.leafSet {u, v} ∧
      growthEdgePrice p {u, v} ≤ p.card (l.join r).leafSet ∧
      growthExcess p (l.join r) = growthExcess p l + growthExcess p r +
        (p.card (l.join r).leafSet - growthEdgePrice p {u, v}) := by
  classical
  obtain ⟨_, _, _, hd, ⟨u, hu, v, hv, huv⟩, hl, hr⟩ := joinChildren ht
  have c : TreeCuts.Cut p l.leafSet r.leafSet u v := ⟨hl, hr, hd, hu, hv, huv⟩
  have he := c.bridge hg
  have hsub : ({u, v} : Finset V) ⊆ (l.join r).leafSet := by
    simp [insert_subset_iff, hu, hv]
  refine ⟨u, hu, v, hv, huv, he, ?_, ?_⟩
  · exact minPrice_le p.card (mem_filter.mpr ⟨mem_univ _, hsub,
      connected_support ht.2.1 ht.2.2⟩)
  · unfold growthExcess growthEdgeSum
    rw [COut_join, JoinTree.leafSet_join, he.2.2.2, sum_insert (by simp [he.2.1, he.2.2.1]),
      sum_union (edgesIn_disjoint (fun _ h => (queryEdges_card h).ge) hd)]
    ring

private def childExcess (p : Problem V) : JoinTree V → Rat
  | .leaf _ => 0
  | .join l r => growthExcess p l + growthExcess p r

private theorem childExcess_le (hg : (queryGraph p).IsAcyclic) {t : JoinTree V}
    (ht : On p t.leafSet t) : childExcess p t ≤ growthExcess p t := by
  cases t with
  | leaf x => simp [childExcess]
  | join l r =>
    obtain ⟨_, _, _, _, _, _, hle, h⟩ := growthExcess_join hg ht
    rw [childExcess, h]
    exact le_add_of_nonneg_right (sub_nonneg.mpr hle)

/-- The sum of the induced edge prices alone is valid without a cherry-count
restriction. Each split accounts for exactly one previously unpaid edge. -/
theorem growthEdgeSum_le (hg : (queryGraph p).IsAcyclic) {S : Finset V} {t : JoinTree V}
    (ht : On p S t) : growthEdgeSum p S ≤ COut p t := by
  rw [← ht.1, ← sub_nonneg]
  change 0 ≤ growthExcess p t
  induction t generalizing S with
  | leaf x => simp
  | join l r ihl ihr =>
    obtain ⟨hl, hr, _⟩ := joinChildren ht
    exact (add_nonneg (ihl hl) (ihr hr)).trans (childExcess_le hg ⟨rfl, ht.2⟩)

/-- A one-cherry arm pays δ. Unless it is the cherry itself, it also pays the
charge of its first singleton extension, with both endpoints in the arm. -/
private def ArmPaid (p : Problem V) (T a : Finset V) (z : Rat) : Prop :=
  a ∈ edgesIn (queryEdges p) T ∧ growthDelta p a ≤ z ∧
  (T = a ∨ ∃ u ∈ a, ∃ v ∈ T, v ∉ a ∧ CrossAdj p u v ∧
    growthDelta p a + (p.card (a ∪ {v}) - growthEdgePrice p {u, v}) ≤ z)

private theorem spine_paid (hg : (queryGraph p).IsAcyclic) {T : Finset V}
    (x y : V) (xs : List V)
    (ht : On p T ((JoinTree.join (.leaf x) (.leaf y)).caterpillar xs)) :
    ArmPaid p T {x, y} (growthExcess p ((JoinTree.join (.leaf x) (.leaf y)).caterpillar xs)) := by
  induction xs using List.reverseRecOn generalizing T with
  | nil =>
    simp only [JoinTree.caterpillar_nil] at ht ⊢
    obtain ⟨rfl, hnd, hnc⟩ := ht
    obtain ⟨u, hu, v, hv, _, hb, _, hz⟩ := growthExcess_join hg ⟨rfl, hnd, hnc⟩
    simp only [JoinTree.leafSet_leaf, mem_singleton] at hu hv
    subst u; subst v
    rw [hz, excess_leaf, excess_leaf, zero_add, zero_add, JoinTree.leafSet_join]
    exact ⟨hb.1, by simp [growthDelta, singleton_union], Or.inl (by simp [singleton_union])⟩
  | append_singleton xs v ih =>
    simp only [JoinTree.caterpillar_append, JoinTree.caterpillar_cons,
      JoinTree.caterpillar_nil] at ht ⊢
    obtain ⟨hl, _, hc⟩ := joinChildren ht
    obtain ⟨ha, hd, hfirst⟩ := ih hl
    obtain ⟨rfl, hnd, hnc⟩ := ht
    obtain ⟨u, hu, w, hw, huw, _, hle, hz⟩ := growthExcess_join hg ⟨rfl, hnd, hnc⟩
    simp only [JoinTree.leafSet_leaf, mem_singleton] at hw
    subst w
    rw [hz, excess_leaf, add_zero, JoinTree.leafSet_join, JoinTree.leafSet_leaf]
    rw [JoinTree.leafSet_join, JoinTree.leafSet_leaf] at hle
    refine ⟨edgesIn_mono subset_union_left ha,
      hd.trans (le_add_of_nonneg_right (sub_nonneg.mpr hle)), Or.inr ?_⟩
    rcases hfirst with heq | ⟨s, hs, t, ht, hta, hst, hpaid⟩
    · have hnot := disjoint_right.mp hc.2.1 (show v ∈ (JoinTree.leaf v).leafSet by simp)
      rw [heq] at hu hnot ⊢
      exact ⟨u, hu, v, by simp, hnot, huw, add_le_add hd le_rfl⟩
    · exact ⟨s, hs, t, mem_union_left _ ht, hta, hst,
        hpaid.trans (le_add_of_nonneg_right (sub_nonneg.mpr hle))⟩

private theorem arm_paid (hg : (queryGraph p).IsAcyclic) {T a : Finset V} {t : JoinTree V}
    (ht : On p T t) (ha : cherries t = [a]) : ArmPaid p T a (growthExcess p t) := by
  obtain ⟨x, y, xs, rfl, hs, hcost⟩ := uniqueCherry_caterpillar ht ha
  have h := spine_paid hg x y xs hs
  unfold growthExcess at h ⊢
  rw [ht.1]
  rwa [hcost, hs.1] at h

/-- All disjoint ordered pairs; there is no restriction to a cheapest partner. -/
def growthPairs (p : Problem V) (S : Finset V) : Finset (Finset V × Finset V) :=
  let E := edgesIn (queryEdges p) S
  (E ×ˢ E).filter fun ab => Disjoint ab.1 ab.2

/-- A move `(c,u,v)` extends one cherry along edge `{u,v}`. The new vertex is
outside *both* cherries, so the move cannot spend either cherry edge again. -/
def growthMoves (p : Problem V) (S a b : Finset V) : Finset (Finset V × V × V) := by
  classical
  exact univ.filter fun ⟨c, u, v⟩ =>
    (c = a ∨ c = b) ∧ u ∈ c ∧ v ∈ S ∧ v ∉ a ∪ b ∧ CrossAdj p u v

/-- The extra charge is zero for adjacent cherries, otherwise the least cost of
a first extension above its edge price. Empty minima are totalized at zero. -/
def firstGrowth (p : Problem V) (S a b : Finset V) : Rat := by
  classical
  exact if HasCrossingEdge p a b then 0 else
    minPrice (growthMoves p S a b) fun ⟨c, u, v⟩ =>
      p.card (c ∪ {v}) - growthEdgePrice p {u, v}

private theorem firstGrowth_le {S a b c : Finset V} {u v : V}
    (hne : ¬ HasCrossingEdge p a b) (hc : c = a ∨ c = b)
    (hu : u ∈ c) (hv : v ∈ S) (ha : v ∉ a) (hb : v ∉ b) (huv : CrossAdj p u v) :
    firstGrowth p S a b ≤ p.card (c ∪ {v}) - growthEdgePrice p {u, v} := by
  classical
  rw [firstGrowth, ite_eq_right hne]
  apply minPrice_le (x := (c, u, v))
  exact mem_filter.mpr ⟨mem_univ _, hc, hu, hv, by simp [ha, hb], huv⟩

/-- At the junction of two single-cherry arms, a crossing of the bare cherries
is the only way to avoid an extension. Both arms are strictly below the junction. -/
private theorem junction_paid {S L R a b : Finset V} {x y : Rat}
    (hd : Disjoint L R) (hc : HasCrossingEdge p L R) (hS : L ∪ R ⊆ S)
    (hl : ArmPaid p L a x) (hr : ArmPaid p R b y) :
    (a, b) ∈ growthPairs p S ∧
      growthDelta p a + growthDelta p b + firstGrowth p S a b ≤ x + y := by
  classical
  obtain ⟨ha, hax, hleft⟩ := hl
  obtain ⟨hb, hby, hright⟩ := hr
  have haL := (mem_filter.mp ha).2
  have hbR := (mem_filter.mp hb).2
  obtain ⟨hL, hR⟩ := union_subset_iff.mp hS
  refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨edgesIn_mono hL ha, edgesIn_mono hR hb⟩,
    hd.mono haL hbR⟩, ?_⟩
  by_cases hab : HasCrossingEdge p a b
  · rw [firstGrowth, ite_eq_left hab, add_zero]
    exact add_le_add hax hby
  rcases hleft with rfl | ⟨u, hu, v, hv, hva, huv, hz⟩
  · rcases hright with rfl | ⟨u, hu, v, hv, hvb, huv, hz⟩
    · exact (hab hc).elim
    · have hmove := firstGrowth_le hab (Or.inr rfl) hu (hR hv) (disjoint_right.mp hd hv) hvb huv
      linarith only [hax, hz, hmove]
  · have hmove := firstGrowth_le hab (Or.inl rfl) hu (hL hv) hva
      (fun h => disjoint_left.mp hd hv (hbR h)) huv
    linarith only [hby, hz, hmove]

/-- Keep the surrounding support fixed while descending past singleton joins.
This lets every first extension below the junction compete in the same minimum. -/
private theorem two_paid (hg : (queryGraph p).IsAcyclic) {S a b : Finset V} {t : JoinTree V}
    (ht : On p t.leafSet t) (hS : t.leafSet ⊆ S) (hc : cherries t = [a, b]) :
    (a, b) ∈ growthPairs p S ∧
      growthDelta p a + growthDelta p b + firstGrowth p S a b ≤ childExcess p t := by
  induction t with
  | leaf x => cases hc
  | join l r ihl ihr =>
    obtain ⟨hl, hr, _, hd, hcross, _⟩ := joinChildren ht
    rw [JoinTree.leafSet_join] at hS
    have hh : cherries l ++ cherries r = [a, b] := by
      cases l <;> cases r <;> first | exact hc | cases hc
    rcases List.append_eq_cons_iff.mp hh with ⟨hl0, hr2⟩ | ⟨as, hla, htail⟩
    · obtain ⟨hpair, hcost⟩ := ihr hr (subset_union_right.trans hS) hr2
      obtain ⟨v, rfl⟩ := (cherries_eq_nil_iff l).mp hl0
      rw [childExcess, excess_leaf, zero_add]
      exact ⟨hpair, hcost.trans (childExcess_le hg hr)⟩
    rcases List.append_eq_singleton_iff.mp htail.symm with ⟨rfl, hr1⟩ | ⟨rfl, hr0⟩
    · exact junction_paid hd hcross hS (arm_paid hg hl hla) (arm_paid hg hr hr1)
    · obtain ⟨hpair, hcost⟩ := ihl hl (subset_union_left.trans hS) hla
      obtain ⟨v, rfl⟩ := (cherries_eq_nil_iff r).mp hr0
      rw [childExcess, excess_leaf, add_zero]
      exact ⟨hpair, hcost.trans (childExcess_le hg hl)⟩

/-- Root-inclusive price for a proposed pair. Replacing the actual root edge
price by the largest induced edge price can only weaken the certificate. -/
def growthPairBound (p : Problem V) (S : Finset V) (ab : Finset V × Finset V) : Rat :=
  let (a, b) := ab
  growthEdgeSum p S + p.card S - growthMaxPrice p S +
    growthDelta p a + growthDelta p b + firstGrowth p S a b

/-- The two actual cherries pay their pair price, including the root correction. -/
theorem growthPairBound_le (hg : (queryGraph p).IsAcyclic) {S a b : Finset V} {t : JoinTree V}
    (ht : On p S t) (hc : cherries t = [a, b]) :
    (a, b) ∈ growthPairs p S ∧ growthPairBound p S (a, b) ≤ COut p t := by
  obtain ⟨rfl, hn, hnc⟩ := ht
  have h : On p t.leafSet t := ⟨rfl, hn, hnc⟩
  obtain ⟨hpair, hpaid⟩ := two_paid hg h (Subset.refl _) hc
  refine ⟨hpair, ?_⟩
  cases t with
  | leaf _ => cases hc
  | join l r =>
    obtain ⟨u, _, v, _, _, hb, _, hcost⟩ := growthExcess_join hg h
    have hm : ({u, v} : Finset V) ∈ edgesIn (queryEdges p) (l.join r).leafSet := by
      rw [JoinTree.leafSet_join]
      exact hb.1
    have hmax : growthEdgePrice p {u, v} ≤ growthMaxPrice p (l.join r).leafSet := by
      unfold growthMaxPrice
      rw [dite_eq_left (show (edgesIn (queryEdges p) (l.join r).leafSet).Nonempty from ⟨_, hm⟩)]
      exact le_sup' (growthEdgePrice p) hm
    rw [childExcess] at hpaid
    rw [growthExcess] at hcost
    unfold growthPairBound
    linarith only [hpaid, hcost, hmax]

/-- Minimum over all disjoint pairs, with value zero if there is no pair. -/
def growthBound (p : Problem V) (S : Finset V) : Rat :=
  minPrice (growthPairs p S) (growthPairBound p S)

/-- Nonadjacent first-growth certificate for class 2, not for arbitrary pairs
drawn from a plan with three or more cherries. -/
theorem growthBound_le (hg : (queryGraph p).IsAcyclic) {S : Finset V} {t : JoinTree V}
    (ht : On p S t) (hc : (cherries t).length = 2) : growthBound p S ≤ COut p t := by
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hc
  obtain ⟨hpair, hcost⟩ := growthPairBound_le hg ht hab
  exact (minPrice_le (growthPairBound p S) hpair).trans hcost

end

end JoinOrder.StartupDual
