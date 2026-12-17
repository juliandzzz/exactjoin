import JoinOrder.QueryGraph
import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Core size, edge dominance and the two-hub partition reduction

For a tree, `tree_nonLeaves_bound` applies to any vertex cover. Given the two
component estimates and their matching budget, `cyclomatic_nonLeaves` bounds
the full core after restoring the bridge and all non-tree edges. The dominance
criteria are stated for `Problem.card` on the actual unordered query edges.

`K2m.reduction_iff` compares the strict root-inclusive decision on the constructed
problem with equal-cardinality partition. `K2m.affordable_budget_two` and
`K2m.cherries_eq_two` certify the affordable and realized cherry counts.
-/

namespace JoinOrder.XPBounds

open SimpleGraph Finset QueryGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

section Trees

variable {G W : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel W.Adj]

/-- The core of a graph, including all vertices of degree at least two. -/
def nonLeaves (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  univ.filter fun v => 2 ≤ G.degree v

omit [DecidableEq V] in
@[simp] theorem mem_nonLeaves {v : V} : v ∈ nonLeaves G ↔ 2 ≤ G.degree v := by
  simp [nonLeaves]

/-- Count the *whole* complement of the cover. Each vertex there uses one
edge, and each non-leaf there uses at least one additional edge. No edge is
used at two vertices of the complement. This also handles the two-vertex tree. -/
theorem tree_nonLeaves_le_cover (hG : G.IsTree) (hn : 2 ≤ Fintype.card V)
    (A : Finset V) (hA : G.IsVertexCover ↑A) :
    (nonLeaves G).card + 1 ≤ 2 * A.card := by
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  let B := univ \ A
  have hd : (B : Set V).PairwiseDisjoint (fun x => G.incidenceFinset x) := by
    intro x hx y hy hxy
    have hnxy : ¬ G.Adj x y := fun e => (hA e).elim
      (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2
    refine Finset.disjoint_left.mpr fun e he he' => ?_
    have hem : e ∈ G.incidenceSet x ∩ G.incidenceSet y :=
      ⟨mem_incidenceFinset.mp he, mem_incidenceFinset.mp he'⟩
    rw [G.incidenceSet_inter_incidenceSet_of_not_adj hnxy hxy] at hem
    exact hem
  have hcount : B.card + (nonLeaves G \ A).card ≤ G.edgeFinset.card := by
    have hf : (B.filter fun v => 2 ≤ G.degree v) = nonLeaves G \ A := by
      ext v; simp [B, and_comm]
    calc
      _ = ∑ v ∈ B, (1 + if 2 ≤ G.degree v then 1 else 0 : ℕ) := by
        rw [sum_add_distrib, sum_boole, hf]; simp
      _ ≤ ∑ v ∈ B, (G.incidenceFinset v).card := by
        apply sum_le_sum
        intro v _
        rw [card_incidenceFinset_eq_degree]
        have := hG.connected.preconnected.degree_pos_of_nontrivial v
        split <;> omega
      _ = (B.biUnion fun x => G.incidenceFinset x).card := (card_biUnion hd).symm
      _ ≤ _ := card_le_card (biUnion_subset.mpr fun v _ => G.incidenceFinset_subset v)
  have hb : B.card + A.card = Fintype.card V := by
    simpa [B] using card_sdiff_add_card_eq_card (subset_univ A)
  have hsub := card_le_card (inter_subset_right (s₁ := nonLeaves G) (s₂ := A))
  have hedge := hG.card_edgeFinset
  have hpart := card_sdiff_add_card_inter (nonLeaves G) A
  omega

/-- Tree core bound in the subtraction form used in the XP exponent. -/
theorem tree_nonLeaves_bound (hG : G.IsTree) (hn : 3 ≤ Fintype.card V)
    (A : Finset V) (hA : G.IsVertexCover ↑A) : (nonLeaves G).card ≤ 2 * A.card - 1 := by
  have := tree_nonLeaves_le_cover hG (by omega) A hA
  omega

/-- An edge-closed property propagates from any one vertex along a walk. -/
private theorem along {α : Type*} {H : SimpleGraph α} {x y : α} {P : α → Prop}
    (hr : H.Reachable x y) (hx : P x) (step : ∀ ⦃u v⦄, H.Adj u v → P u → P v) :
    P y := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact hx
  | cons h _ ih => exact ih (step h hx)

/-- The component of `a` when the edge to `b` is cut. -/
noncomputable def side (W : SimpleGraph V) (a b : V) : Finset V := by
  classical
  exact ((W.deleteEdges {s(a, b)}).connectedComponentMk a).supp.toFinset

omit [DecidableEq V] [DecidableRel W.Adj] in
@[simp] theorem mem_side {x a b : V} :
    x ∈ side W a b ↔ (W.deleteEdges {s(a, b)}).Reachable x a := by
  classical
  simp [side, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]

omit [DecidableEq V] [DecidableRel W.Adj] in
theorem side_tree (hW : W.IsTree) (a b : V) :
    (W.induce (↑(side W a b) : Set V)).IsTree := by
  classical
  refine ⟨?_, hW.isAcyclic.induce _⟩
  have he : (↑(side W a b) : Set V) = ((W.deleteEdges {s(a, b)}).connectedComponentMk a).supp := by
    ext; simp [mem_side, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
  rw [he]
  apply Connected.mono _ (((W.deleteEdges {s(a, b)}).connectedComponentMk a).connected_toSimpleGraph)
  exact fun _ _ h => h.1

omit [DecidableRel W.Adj] in
/-- Cutting a root bridge leaves exactly two disjoint induced trees. -/
theorem bridge_split (hW : W.IsTree) {a b : V} (hab : W.Adj a b) :
    Disjoint (side W a b) (side W b a) ∧ side W a b ∪ side W b a = univ ∧
    (W.induce (↑(side W a b) : Set V)).IsTree ∧
    (W.induce (↑(side W b a) : Set V)).IsTree := by
  refine ⟨?_, ?_, side_tree hW a b, side_tree hW b a⟩
  · refine Finset.disjoint_left.mpr fun x hx hy => ?_
    rw [mem_side] at hx
    rw [mem_side, Sym2.eq_swap (a := b) (b := a)] at hy
    exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hW.isAcyclic hab)
      (hx.symm.trans hy)
  · apply eq_univ_of_forall
    intro x
    rw [mem_union, mem_side, mem_side, Sym2.eq_swap (a := b) (b := a)]
    apply along (P := fun y => (W.deleteEdges {s(a, b)}).Reachable y a ∨
      (W.deleteEdges {s(a, b)}).Reachable y b) (hW.connected a x) (.inl .rfl)
    intro y z hyz hy
    by_cases h : s(y, z) = s(a, b)
    · rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact .inr .rfl
      · exact .inl .rfl
    · have hadj : (W.deleteEdges {s(a, b)}).Adj y z := deleteEdges_adj.mpr ⟨hyz, h⟩
      have hzy := hadj.symm.reachable
      exact hy.imp (hzy.trans ·) (hzy.trans ·)

/-- The non-leaf estimate needed on each side before restoring the bridge.
Writing the minus one on the left avoids truncated subtraction when `ν = 0`. -/
def SideBound (W : SimpleGraph V) [DecidableRel W.Adj] (S : Finset V) (ν : ℕ) : Prop :=
  2 ≤ S.card → (nonLeaves (W.induce (↑S : Set V))).card + 1 ≤ 2 * ν

theorem sideBound_of_cover (hW : W.IsTree) {a b : V} {ν : ℕ}
    (hcover : ∃ A : Finset (↑(side W a b) : Set V),
      (W.induce (↑(side W a b) : Set V)).IsVertexCover ↑A ∧ A.card ≤ ν) :
    SideBound W (side W a b) ν := by
  intro hn
  obtain ⟨A, hA, hν⟩ := hcover
  apply (tree_nonLeaves_le_cover (side_tree hW a b) _ A hA).trans (Nat.mul_le_mul_left 2 hν)
  simpa using hn

omit [DecidableEq V] [DecidableRel W.Adj] in
private theorem neighbor_side {a b x y : V} (hx : x ∈ side W a b) (hxy : W.Adj x y)
    (hy : y ∉ side W a b) : x = a ∧ y = b := by
  have he : s(x, y) = s(a, b) := by
    by_contra hn
    have h : (W.deleteEdges {s(a, b)}).Adj x y := deleteEdges_adj.mpr ⟨hxy, hn⟩
    exact hy (mem_side.mpr (h.symm.reachable.trans (mem_side.mp hx)))
  exact (Sym2.eq_iff.mp he).resolve_right fun h => hy (h.2.symm ▸ mem_side.mpr .rfl)

private theorem restored_side {a b : V} {ν : ℕ} (h : SideBound W (side W a b) ν) :
    (nonLeaves W ∩ side W a b).card ≤ 2 * ν := by
  let S := side W a b
  let H := W.induce (↑S : Set V)
  by_cases hn : 2 ≤ S.card
  · have hs : nonLeaves W ∩ S ⊆ insert a ((nonLeaves H).image Subtype.val) := by
      intro x hx
      obtain ⟨hd, hxS⟩ := mem_inter.mp hx
      by_cases hxa : x = a
      · exact mem_insert.mpr (.inl hxa)
      refine mem_insert.mpr (.inr (mem_image.mpr ⟨⟨x, hxS⟩, mem_nonLeaves.mpr ?_, rfl⟩))
      rw [← card_neighborFinset_eq_degree]
      have hsub : W.neighborFinset x ⊆ (H.neighborFinset ⟨x, hxS⟩).image Subtype.val := by
        intro y hy
        have hxy := (W.mem_neighborFinset x y).mp hy
        have hyS : y ∈ S := by_contra fun hny => hxa (neighbor_side hxS hxy hny).1
        exact mem_image.mpr ⟨⟨y, hyS⟩, (H.mem_neighborFinset _ _).mpr hxy, rfl⟩
      rw [mem_nonLeaves, ← card_neighborFinset_eq_degree] at hd
      exact hd.trans ((card_le_card hsub).trans card_image_le)
    exact (card_le_card hs).trans ((card_insert_le _ _).trans
      ((Nat.add_le_add_right card_image_le 1).trans (h hn)))
  · have hempty : nonLeaves W ∩ S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hd, hxS⟩ := mem_inter.mp hx
      have hsub : W.neighborFinset x ⊆ {b} := by
        intro y hy
        have hxy := (W.mem_neighborFinset x y).mp hy
        have hny : y ∉ S := fun hyS => hxy.ne (card_le_one.mp (by omega) x hxS y hyS)
        exact mem_singleton.mpr (neighbor_side hxS hxy hny).2
      have hd1 := card_le_card hsub
      rw [card_singleton, card_neighborFinset_eq_degree] at hd1
      rw [mem_nonLeaves] at hd
      omega
    change (nonLeaves W ∩ S).card ≤ _
    simp [hempty]

/-- A singleton side contributes zero, not one, after the edge is restored. -/
theorem root_bridge_nonLeaves (hW : W.IsTree) {a b : V} (hab : W.Adj a b)
    {ν₁ ν₂ hD : ℕ} (h₁ : SideBound W (side W a b) ν₁)
    (h₂ : SideBound W (side W b a) ν₂) (hbudget : ν₁ + ν₂ ≤ hD) :
    (nonLeaves W).card ≤ 2 * hD := by
  have hu := (bridge_split hW hab).2.1
  have hc := card_union_le (nonLeaves W ∩ side W a b) (nonLeaves W ∩ side W b a)
  rw [← inter_union_distrib_left, hu, inter_univ] at hc
  have hl := restored_side h₁
  have hr := restored_side h₂
  omega

omit [DecidableEq V] in
/-- Each new non-leaf consumes at least one unit of degree increase. -/
theorem nonLeaves_add_edges (h : W ≤ G) :
    (nonLeaves G).card ≤ (nonLeaves W).card + 2 * (G.edgeFinset.card - W.edgeFinset.card) := by
  have hs : (∑ v, ((if 2 ≤ G.degree v then 1 else 0) + W.degree v)) ≤
      ∑ v, ((if 2 ≤ W.degree v then 1 else 0) + G.degree v) := by
    apply sum_le_sum
    intro v _
    have hd := degree_le_of_le (v := v) h
    split <;> split <;> omega
  rw [sum_add_distrib, sum_add_distrib, sum_boole, sum_boole,
    sum_degrees_eq_twice_card_edges, sum_degrees_eq_twice_card_edges] at hs
  simp only [Nat.cast_id] at hs
  unfold nonLeaves
  omega

/-- The cyclomatic parameter is the number of edges outside the spanning tree. -/
theorem cyclomatic_nonLeaves (hW : W.IsTree) (h : W ≤ G) {a b : V} (hab : W.Adj a b)
    {ν₁ ν₂ hD μ : ℕ} (h₁ : SideBound W (side W a b) ν₁)
    (h₂ : SideBound W (side W b a) ν₂) (hbudget : ν₁ + ν₂ ≤ hD)
    (hμ : G.edgeFinset.card + 1 = Fintype.card V + μ) :
    (nonLeaves G).card ≤ 2 * hD + 2 * μ := by
  have ht := root_bridge_nonLeaves hW hab h₁ h₂ hbudget
  have hc := hW.card_edgeFinset
  have hg := nonLeaves_add_edges h
  omega

end Trees

section Dominance

variable {p : Problem V}

/-- Factorization on exactly the unordered edges of the source problem. -/
structure Factors (p : Problem V) where
  base : V → ℚ
  sel : Finset V → ℚ
  floor : ℚ
  base_nn : ∀ v, 0 ≤ base v
  sel_nn : ∀ e ∈ queryEdges p, 0 ≤ sel e
  floor_nn : 0 ≤ floor
  card_eq : ∀ S, p.card S = max floor
    ((∏ x ∈ S, base x) * ∏ e ∈ edgesIn (queryEdges p) S, sel e)

/-- Exactly the factors newly activated by inserting `x`. -/
noncomputable def added (p : Problem V) (x : V) (A : Finset V) : Finset (Finset V) :=
  edgesIn (queryEdges p) (insert x A) \ edgesIn (queryEdges p) A

private theorem mem_added {x : V} {A e : Finset V} (hx : x ∉ A) :
    e ∈ added p x A ↔ ∃ y ∈ A, (queryGraph p).Adj x y ∧ e = {x, y} := by
  constructor
  · intro h
    obtain ⟨he, hn⟩ := mem_sdiff.mp h
    obtain ⟨he, hs⟩ := mem_filter.mp he
    have hnsub : ¬ e ⊆ A := fun hsub => hn (mem_filter.mpr ⟨he, hsub⟩)
    obtain ⟨a, b, hab, hcross, rfl⟩ := mem_queryEdges.mp he
    simp only [insert_subset_iff, singleton_subset_iff, mem_insert] at hs hnsub
    rcases hs with ⟨rfl | ha, rfl | hb⟩
    · exact (hab rfl).elim
    · exact ⟨b, hb, ⟨hab, hcross⟩, rfl⟩
    · exact ⟨a, ha, ⟨hab.symm, hcross.symm⟩, pair_comm ..⟩
    · exact (hnsub ⟨ha, hb⟩).elim
  · rintro ⟨y, hy, hxy, rfl⟩
    have he := mem_queryEdges.mpr ⟨x, y, hxy.1, hxy.2, rfl⟩
    simp [added, edgesIn, he, hx, hy, insert_subset_iff]

private theorem insert_increases (d : Factors p) {A : Finset V} {x : V} (hx : x ∉ A)
    (hm : 1 ≤ d.base x * ∏ e ∈ added p x A, d.sel e) : p.card A ≤ p.card (insert x A) := by
  rw [d.card_eq, d.card_eq]
  apply max_le_max le_rfl
  have hnn := prod_nonneg (s := edgesIn (queryEdges p) A) (f := d.sel)
    (fun e he => d.sel_nn e (mem_filter.mp he).1)
  have hmono := edgesIn_mono (E := queryEdges p) (subset_insert x A)
  rw [prod_insert hx, ← prod_sdiff hmono]
  apply le_trans (le_mul_of_one_le_left (mul_nonneg
    (prod_nonneg fun v _ => d.base_nn v) hnn) hm)
  unfold added
  exact le_of_eq (by ring)

/-- Grow the seed to the target, preserving an optional connectivity invariant. -/
private theorem grow {A S : Finset V} {P : Finset V → Prop} (h : A ⊆ S) (hA : P A)
    (step : ∀ B, B ⊂ S → P B → ∃ x ∈ S, x ∉ B ∧ P (insert x B) ∧
      p.card B ≤ p.card (insert x B)) : p.card A ≤ p.card S := by
  classical
  let good := S.powerset.filter fun B => P B ∧ p.card A ≤ p.card B
  have hgood : A ∈ good := mem_filter.mpr ⟨mem_powerset.mpr h, hA, le_rfl⟩
  obtain ⟨B, hB, hmax⟩ := exists_max_image good Finset.card ⟨A, hgood⟩
  obtain ⟨hs, hp, hc⟩ := mem_filter.mp hB
  by_cases he : B = S
  · exact he ▸ hc
  have hbs := mem_powerset.mp hs
  obtain ⟨x, hx, hn, hi, hle⟩ := step B (Finset.ssubset_iff_subset_ne.mpr ⟨hbs, he⟩) hp
  exact False.elim ((card_lt_card (ssubset_insert hn)).not_ge (hmax _ (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hx, hbs⟩), hi, hc.trans hle⟩)))

/-- The full incident product of clipped selectivities is a lower bound for
any partial product, including the empty one. No connectivity is required. -/
theorem clipped_monotone (d : Factors p)
    (hc : ∀ x, 1 ≤ d.base x * ∏ e ∈ (queryEdges p).filter (x ∈ ·), min 1 (d.sel e))
    {A S : Finset V} (h : A ⊆ S) : p.card A ≤ p.card S := by
  apply grow (P := fun _ => True) h trivial
  intro B hB _
  obtain ⟨x, hx, hn⟩ := exists_of_ssubset hB
  refine ⟨x, hx, hn, trivial, insert_increases d hn ((hc x).trans ?_)⟩
  apply mul_le_mul_of_nonneg_left _ (d.base_nn x)
  let I := (queryEdges p).filter (x ∈ ·)
  have hsub : added p x B ⊆ I := by
    intro e he
    have hq := (mem_filter.mp (mem_sdiff.mp he).1).1
    obtain ⟨y, _, _, rfl⟩ := (mem_added hn).mp he
    exact mem_filter.mpr ⟨hq, by simp⟩
  have hnn (e) (he : e ∈ I) : 0 ≤ min 1 (d.sel e) :=
    le_min zero_le_one (d.sel_nn e (mem_filter.mp he).1)
  rw [← prod_sdiff hsub]
  apply le_trans (mul_le_of_le_one_left (prod_nonneg fun e he => hnn e (hsub he))
    (prod_le_one₀ (fun e he => hnn e (mem_sdiff.mp he).1) (fun _ _ => min_le_left _ _)))
  exact prod_le_prod₀ (fun e he => hnn e (hsub he)) (fun _ _ => min_le_right _ _)

theorem clipped_edge_dominance (d : Factors p)
    (hc : ∀ x, 1 ≤ d.base x * ∏ e ∈ (queryEdges p).filter (x ∈ ·), min 1 (d.sel e))
    {S e : Finset V} (he : EdgeWithin p S e) : p.card e ≤ p.card S :=
  clipped_monotone d hc he.subset

omit [Fintype V] [DecidableEq V] in
private theorem frontier {G : SimpleGraph V} {A S : Finset V}
    (hS : (G.induce (↑S : Set V)).Connected) (h : A ⊂ S) (hA : A.Nonempty) :
    ∃ x ∈ S, x ∉ A ∧ ∃ y ∈ A, G.Adj x y := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨x, hx, hn⟩ := exists_of_ssubset h
  by_contra hf
  apply hn
  apply along (P := fun z : (↑S : Set V) => z.val ∈ A) (hS ⟨a, h.1 ha⟩ ⟨x, hx⟩) ha
  intro y z hyz hy
  exact by_contra fun hz => hf ⟨z.val, z.property, hz, y.val, hy, (induce_adj.mp hyz).symm⟩

/-- Along a connected extension in a tree only one incident edge is activated.
The same comparison holds after applying the floor, even if the seed is zero. -/
theorem tree_edge_dominance (d : Factors p) (ht : (queryGraph p).IsAcyclic)
    (hq : ∀ x y, (queryGraph p).Adj x y → 1 ≤ d.base x * d.sel {x, y})
    {S e : Finset V} (he : EdgeWithin p S e)
    (hs : ((queryGraph p).induce (↑S : Set V)).Connected) : p.card e ≤ p.card S := by
  have hseed : ((queryGraph p).induce (↑e : Set V)).Connected := by
    obtain ⟨a, _, b, _, hn, h, rfl⟩ := he
    rw [coe_pair]
    exact induce_pair_connected_of_adj ⟨hn, h⟩
  apply grow (P := fun A => ((queryGraph p).induce (↑A : Set V)).Connected) he.subset hseed
  intro B hB hconn
  obtain ⟨z⟩ := hconn.nonempty
  obtain ⟨x, hx, hn, y, hy, hxy⟩ := frontier hs hB ⟨z.val, z.property⟩
  have hsingle : ((queryGraph p).induce ({x} : Set V)).Connected := by
    refine { preconnected := ?_, nonempty := ⟨⟨x, rfl⟩⟩ }
    intro a b
    rw [Subsingleton.elim a b]
  refine ⟨x, hx, hn, ?_, insert_increases d hn ?_⟩
  · rw [insert_eq, coe_union, coe_singleton]
    exact connected_induce_union hsingle.preconnected hconn.preconnected rfl hy hxy
  · have hd : Disjoint ({x} : Set V) (↑B : Set V) := by simpa using hn
    have hnew : added p x B = {{x, y}} := by
      ext f
      rw [mem_added hn, mem_singleton]
      constructor
      · rintro ⟨w, hw, hxw, rfl⟩
        have hu := connected_crossing_unique ht hsingle hconn hd rfl hy hxy rfl hw hxw
        rw [hu.2]
      · rintro rfl; exact ⟨y, hy, hxy, rfl⟩
    rw [hnew, prod_singleton]
    exact hq _ _ hxy

end Dominance

namespace K2m

/-! Exact rational estimates for equal-cardinality partition. The small-error
bounds hold also at total zero; evenness is needed only for the unit gap. -/

variable {ι : Type*}

def ε (T : ℕ) : ℚ := 1 / (32 * ((T : ℚ) + 1) ^ 3)

def Q (m T : ℕ) : ℚ := 128 * m / ε T ^ 2

def M (m T : ℕ) : ℚ := (2 * Q m T) ^ (2 * m + 1)

def mass (p : ι → ℕ) (I : Finset ι) : ℚ := ∑ i ∈ I, (p i : ℚ)

def squares (p : ι → ℕ) (I : Finset ι) : ℚ := ∑ i ∈ I, (p i : ℚ) ^ 2

def factor (T : ℕ) (p : ι → ℕ) (I : Finset ι) : ℚ := ∏ i ∈ I, (1 + ε T * p i)

def quadratic (T : ℕ) (p : ι → ℕ) (I : Finset ι) : ℚ :=
  1 + ε T * mass p I + ε T ^ 2 / 2 * (mass p I ^ 2 - squares p I)

def normalizedCap [Fintype ι] (T : ℕ) (p : ι → ℕ) : ℚ :=
  2 + ε T * T + ε T ^ 2 * ((T : ℚ) ^ 2 / 4 - squares p univ / 2 + 1 / 2)

/-- The strict cap minus the unavoidable root cost. -/
def D (m T : ℕ) (p : Fin (2 * m) → ℕ) : ℚ :=
  M m T * Q m T ^ m * normalizedCap T p

theorem ε_pos (T : ℕ) : 0 < ε T := by unfold ε; positivity

private theorem ε_small (T : ℕ) : ε T ≤ 1 / 32 ∧ ε T * T ≤ 1 / 32 := by
  have h : 0 ≤ (T : ℚ) := by positivity
  have h₂ := sq_nonneg (T : ℚ)
  have h₃ : 0 ≤ (T : ℚ) ^ 3 := by positivity
  unfold ε
  constructor <;> field_simp <;> linarith

theorem cubic_budget (T : ℕ) : 2 * (ε T * T) ^ 3 < ε T ^ 2 / 16 := by
  have h : ε T * (T : ℚ) ^ 3 < 1 / 32 := by
    unfold ε
    field_simp
    linarith [sq_nonneg (T : ℚ), show 0 ≤ (T : ℚ) by positivity]
  linarith [mul_lt_mul_of_pos_left h (pow_pos (ε_pos T) 2)]

private theorem sum_sq_bound (I : Finset ι) (x : ι → ℚ) (hx : ∀ i, 0 ≤ x i) :
    (∑ i ∈ I, x i ^ 2) ≤ (∑ i ∈ I, x i) ^ 2 := by
  rw [sq (∑ i ∈ I, x i), mul_sum]
  apply sum_le_sum
  intro i hi
  rw [sq]
  exact mul_le_mul_of_nonneg_right (single_le_sum (fun j _ => hx j) hi) (hx i)

/-- The error added in one induction step is the new increment times the
old quadratic term; bounding it this way avoids division by a raw product. -/
private theorem cubic_error (I : Finset ι) (x : ι → ℚ) (hx : ∀ i, 0 ≤ x i)
    (h : ∑ i ∈ I, x i ≤ 1) :
    |(∏ i ∈ I, (1 + x i)) - (1 + (∑ i ∈ I, x i) +
      ((∑ i ∈ I, x i) ^ 2 - ∑ i ∈ I, x i ^ 2) / 2)| ≤ (∑ i ∈ I, x i) ^ 3 := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [sum_insert hi] at h
    rw [prod_insert hi, sum_insert hi, sum_insert hi]
    let S := ∑ j ∈ I, x j
    let H := ∑ j ∈ I, x j ^ 2
    let P := ∏ j ∈ I, (1 + x j)
    have hS : 0 ≤ S := sum_nonneg fun j _ => hx j
    have hS1 : S ≤ 1 := (le_add_of_nonneg_left (hx i)).trans h
    have hH : 0 ≤ H := sum_nonneg fun _ _ => sq_nonneg _
    have hdiff : 0 ≤ S ^ 2 - H := sub_nonneg.mpr (sum_sq_bound I x hx)
    have hx0 := hx i
    calc
      _ = |(1 + x i) * (P - (1 + S + (S ^ 2 - H) / 2)) + x i * ((S ^ 2 - H) / 2)| := by
        dsimp [P, S, H]; congr 1; ring
      _ ≤ |(1 + x i) * (P - (1 + S + (S ^ 2 - H) / 2))| +
          |x i * ((S ^ 2 - H) / 2)| := abs_add_le _ _
      _ ≤ (1 + x i) * S ^ 3 + x i * (S ^ 2 / 2) := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 + x i by positivity),
          abs_of_nonneg (show 0 ≤ x i * ((S ^ 2 - H) / 2) by positivity)]
        exact add_le_add (mul_le_mul_of_nonneg_left (ih hS1) (by positivity))
          (mul_le_mul_of_nonneg_left (by linarith) hx0)
      _ ≤ (x i + S) ^ 3 := by
        linarith [mul_nonneg (mul_nonneg hx0 (sq_nonneg S)) (sub_nonneg.mpr hS1),
          mul_nonneg hx0 (sq_nonneg S), mul_nonneg (sq_nonneg (x i)) hS,
          pow_nonneg hx0 3]

private theorem mass_bounds {T : ℕ} {p : ι → ℕ} {I : Finset ι} (h : ∑ i ∈ I, p i ≤ T) :
    0 ≤ mass p I ∧ mass p I ≤ T := by
  unfold mass
  exact ⟨sum_nonneg fun _ _ => Nat.cast_nonneg _, by exact_mod_cast h⟩

theorem product_remainder {T : ℕ} (p : ι → ℕ) (I : Finset ι) (h : ∑ i ∈ I, p i ≤ T) :
    |factor T p I - quadratic T p I| ≤ (ε T * T) ^ 3 := by
  have he := ε_pos T
  have hle := mul_le_mul_of_nonneg_left (mass_bounds h).2 he.le
  let x := fun i => ε T * p i
  have hs : ∑ i ∈ I, x i = ε T * mass p I := by simp [x, mass, mul_sum]
  have hq : ∑ i ∈ I, x i ^ 2 = ε T ^ 2 * squares p I := by
    simp [x, squares, mul_pow, mul_sum]
  have hsmall : ∑ i ∈ I, x i ≤ 1 := by rw [hs]; linarith [(ε_small T).2]
  have herr := cubic_error I x (fun i => by unfold x; positivity) hsmall
  rw [hs, hq] at herr
  have heq : quadratic T p I = 1 + ε T * mass p I +
      ((ε T * mass p I) ^ 2 - ε T ^ 2 * squares p I) / 2 := by unfold quadratic; ring
  rw [heq]
  exact herr.trans (pow_le_pow_left₀ (mul_nonneg he.le (mass_bounds h).1) hle 3)

private theorem squares_nonneg (p : ι → ℕ) (I : Finset ι) : 0 ≤ squares p I :=
  sum_nonneg fun _ _ => sq_nonneg _

private theorem factor_bounds {T : ℕ} (p : ι → ℕ) (I : Finset ι) (h : ∑ i ∈ I, p i ≤ T) :
    0 ≤ factor T p I ∧ factor T p I ≤ 2 := by
  have he := ε_pos T
  refine ⟨prod_nonneg fun _ _ => by positivity, ?_⟩
  have hmass := mass_bounds h
  have h1 := (mul_le_mul_of_nonneg_left hmass.2 he.le).trans (ε_small T).2
  have h2 := pow_le_pow_left₀ (mul_nonneg he.le hmass.1) h1 2
  have h3 := pow_le_pow_left₀ (mul_nonneg he.le (Nat.cast_nonneg T)) (ε_small T).2 3
  have herr := (abs_le.mp (product_remainder p I h)).2
  unfold quadratic at herr
  linarith [mul_nonneg (sq_nonneg (ε T)) (squares_nonneg p I)]

theorem normalizedCap_bounds [Fintype ι] {T : ℕ} {p : ι → ℕ} (hT : ∑ i, p i = T) :
    1 ≤ normalizedCap T p ∧ normalizedCap T p < 4 := by
  have he := ε_pos T
  have hm : mass p univ = T := by unfold mass; exact_mod_cast hT
  have hs : squares p univ ≤ (T : ℚ) ^ 2 := by
    rw [← hm]
    exact sum_sq_bound _ (fun i => (p i : ℚ)) (fun _ => by positivity)
  have h0 := mul_nonneg he.le (Nat.cast_nonneg T)
  have ht := (ε_small T).2
  have h2 := pow_le_pow_left₀ h0 ht 2
  have h3 := pow_le_pow_left₀ he.le (ε_small T).1 2
  have hlo := mul_nonneg (sq_nonneg (ε T)) (squares_nonneg p univ)
  have hhi := mul_le_mul_of_nonneg_left hs (sq_nonneg (ε T))
  unfold normalizedCap
  constructor <;> linarith [sq_nonneg (ε T), sq_nonneg (ε T * T)]

variable {m T : ℕ}

theorem four_lt_Q (hm : 2 ≤ m) (T : ℕ) : 4 < Q m T := by
  have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have he := ε_pos T
  unfold Q
  rw [lt_div_iff₀ (by positivity)]
  linarith [pow_le_pow_left₀ he.le (ε_small T).1 2]

theorem M_pos (hm : 2 ≤ m) (T : ℕ) : 0 < M m T := by
  have hq : 0 < Q m T := by linarith [four_lt_Q hm T]
  unfold M
  positivity

/-- Any star with at least `m+1` items exceeds the residual threshold. -/
theorem star_balance (hm : 2 ≤ m) {p : Fin (2 * m) → ℕ} (hT : ∑ i, p i = T) :
    D m T p < M m T * Q m T ^ (m + 1) := by
  have hq : 0 < Q m T := by linarith [four_lt_Q hm T]
  have hp := M_pos hm T
  unfold D
  rw [pow_succ, ← mul_assoc]
  exact mul_lt_mul_of_pos_left ((normalizedCap_bounds hT).2.trans (four_lt_Q hm T))
    (by positivity)

/-- A non-root support containing both hubs alone breaks the budget. -/
theorem hub_separation (hm : 2 ≤ m) {p : Fin (2 * m) → ℕ} (hT : ∑ i, p i = T) :
    M m T ^ 2 > M m T * (2 * Q m T) ^ (2 * m) ∧ M m T * (2 * Q m T) ^ (2 * m) > D m T p := by
  have hq : 1 < Q m T := by linarith [four_lt_Q hm T]
  have hp := M_pos hm T
  constructor
  · rw [sq]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by linarith : 1 < 2 * Q m T)
      (Nat.lt_succ_self _)) hp
  · apply (star_balance hm hT).trans_le
    apply mul_le_mul_of_nonneg_left _ hp.le
    exact (pow_le_pow_right₀ hq.le (by omega : m + 1 ≤ 2 * m)).trans
      (pow_le_pow_left₀ (by linarith) (by linarith) _)

/-- Every pair of hub-item edges is affordable, since each costs at most `2 M Q`. -/
theorem edge_budget (hm : 2 ≤ m) {p : Fin (2 * m) → ℕ} (hT : ∑ i, p i = T) :
    4 * M m T * Q m T < D m T p := by
  have hq : 1 < Q m T := by linarith [four_lt_Q hm T]
  have hq0 : 0 < Q m T := by linarith
  have hp := M_pos hm T
  calc
    _ = M m T * (4 * Q m T) := by ring
    _ < M m T * Q m T ^ 2 := by
      rw [sq]; exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (four_lt_Q hm T) hq0) hp
    _ ≤ M m T * Q m T ^ m := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le hm) hp.le
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (normalizedCap_bounds hT).1

/-- Normalized non-final terms of a star in the specified item order.
Term `r` has `r+1` items; the normalization is by `M Q^m`. -/
def prefixes (T : ℕ) (p : Fin (2 * m) → ℕ) (xs : List (Fin (2 * m))) : ℚ :=
  ∑ r ∈ range (m - 1), factor T p (xs.take (r + 1)).toFinset * Q m T ^ (r + 1) / Q m T ^ m

private theorem submass [Fintype ι] {p : ι → ℕ} (hT : ∑ i, p i = T) (I : Finset ι) :
    ∑ i ∈ I, p i ≤ T :=
  (sum_le_univ_sum_of_nonneg fun i => Nat.zero_le (p i)).trans_eq hT

private theorem prefix_bounds (hm : 2 ≤ m) {p : Fin (2 * m) → ℕ} (hT : ∑ i, p i = T)
    (xs : List (Fin (2 * m))) : 0 ≤ prefixes T p xs ∧ prefixes T p xs ≤ 2 * m / Q m T := by
  have hq : 1 ≤ Q m T := by linarith [four_lt_Q hm T]
  have hq0 : 0 < Q m T := by linarith
  constructor
  · exact sum_nonneg fun r _ => div_nonneg
      (mul_nonneg (factor_bounds p _ (submass hT _)).1 (by positivity)) (by positivity)
  · calc
      _ ≤ ∑ _r ∈ range (m - 1), 2 / Q m T := by
        apply sum_le_sum
        intro r hr
        have hlt := mem_range.mp hr
        rw [div_le_div_iff₀ (by positivity) hq0, mul_assoc, ← pow_succ]
        exact mul_le_mul (factor_bounds p _ (submass hT _)).2
          (pow_le_pow_right₀ hq (by omega)) (by positivity) (by norm_num)
      _ = ((m - 1 : ℕ) : ℚ) * (2 / Q m T) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ (m : ℚ) * (2 / Q m T) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.sub_le m 1) (by positivity)
      _ = _ := by ring

theorem two_star_prefix_bound (hm : 2 ≤ m) {p : Fin (2 * m) → ℕ} (hT : ∑ i, p i = T)
    (xs ys : List (Fin (2 * m))) :
    prefixes T p xs + prefixes T p ys ≤ 4 * m / Q m T ∧ 4 * m / Q m T = ε T ^ 2 / 32 := by
  have hm0 : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have he := ε_pos T
  constructor
  · exact (add_le_add (prefix_bounds hm hT xs).2 (prefix_bounds hm hT ys).2).trans_eq (by ring)
  · unfold Q
    field_simp
    ring

/-- The two quadratic approximations combine into an exact square well. -/
theorem final_products [Fintype ι] [DecidableEq ι] {p : ι → ℕ} (hT : ∑ i, p i = T)
    {I J : Finset ι} (hd : Disjoint I J) (hu : I ∪ J = univ) :
    |factor T p I + factor T p J - (normalizedCap T p +
      ε T ^ 2 * ((mass p I - T / 2) ^ 2 - 1 / 2))| < ε T ^ 2 / 16 := by
  have hm : mass p J = T - mass p I := by
    rw [eq_sub_iff_add_eq, add_comm]
    unfold mass
    rw [← sum_union hd, hu]
    exact_mod_cast hT
  have hsq : squares p univ = squares p I + squares p J := by
    unfold squares
    rw [← sum_union hd, hu]
  have hquad : normalizedCap T p + ε T ^ 2 * ((mass p I - T / 2) ^ 2 - 1 / 2) =
      quadratic T p I + quadratic T p J := by
    unfold normalizedCap quadratic
    rw [hm, hsq]
    ring
  rw [hquad, add_sub_add_comm]
  apply (abs_add_le _ _).trans_lt
  apply (add_le_add (product_remainder p I (submass hT I))
    (product_remainder p J (submass hT J))).trans_lt
  rw [← two_mul]
  exact cubic_budget T

private theorem unit_gap {p : ι → ℕ} {I : Finset ι} (heven : Even T)
    (hne : mass p I ≠ T / 2) : 1 ≤ (mass p I - T / 2) ^ 2 := by
  obtain ⟨k, hk⟩ := heven
  have hh : (T : ℚ) / 2 = k := by rw [hk, Nat.cast_add]; ring
  have hi : mass p I = (↑(∑ i ∈ I, p i) : ℚ) := by simp [mass]
  rw [hh, hi] at hne ⊢
  have hnk : ∑ i ∈ I, p i ≠ k := by exact_mod_cast hne
  rcases lt_or_gt_of_ne hnk with hl | hg
  · have h : (↑(∑ i ∈ I, p i) : ℚ) + 1 ≤ k := by exact_mod_cast (Nat.succ_le_of_lt hl)
    nlinarith
  · have h : (k : ℚ) + 1 ≤ ↑(∑ i ∈ I, p i) := by exact_mod_cast (Nat.succ_le_of_lt hg)
    nlinarith

/-- Normalized proper cost after the two hubs have been separated into
two `m`-stars: two final terms and all the earlier prefixes. -/
def normalizedCost (T : ℕ) (p : Fin (2 * m) → ℕ) (xs ys : List (Fin (2 * m))) : ℚ :=
  factor T p xs.toFinset + factor T p ys.toFinset + (prefixes T p xs + prefixes T p ys)

/-- Both strict decisions hold independently of the order within either star. -/
theorem separation (hm : 2 ≤ m) {p : Fin (2 * m) → ℕ} (hT : ∑ i, p i = T) (heven : Even T)
    {xs ys : List (Fin (2 * m))} (hd : Disjoint xs.toFinset ys.toFinset)
    (hu : xs.toFinset ∪ ys.toFinset = univ) :
    (mass p xs.toFinset = T / 2 → normalizedCost T p xs ys < normalizedCap T p) ∧
    (mass p xs.toFinset ≠ T / 2 → normalizedCap T p < normalizedCost T p xs ys) := by
  have herr := abs_lt.mp (final_products hT hd hu)
  have hpos := pow_pos (ε_pos T) 2
  unfold normalizedCost
  constructor
  · intro h
    have hp := two_star_prefix_bound hm hT xs ys
    rw [h, sub_self] at herr
    linarith [hp.1.trans_eq hp.2]
  · intro h
    have hgap := mul_le_mul_of_nonneg_left (unit_gap heven h) hpos.le
    linarith [(prefix_bounds hm hT xs).1, (prefix_bounds hm hT ys).1]

/-! ### The two-hub instance in the source semantics -/

abbrev Vertex (m : ℕ) := Bool ⊕ Fin (2 * m)

def base (T : ℕ) (p : Fin (2 * m) → ℕ) : Vertex m → ℚ
  | .inl _ => M m T
  | .inr i => Q m T * (1 + ε T * p i)

/-- The bipartite graph has one part of size two. All selectivities are one
and the nonnegative product needs no truncation at floor zero. -/
def problem (T : ℕ) (p : Fin (2 * m) → ℕ) : Problem (Vertex m) where
  Adj u v := u.isLeft ≠ v.isLeft
  card S := ∏ v ∈ S, base T p v

instance {p : Fin (2 * m) → ℕ} : DecidableRel (problem T p).Adj := fun u v =>
  inferInstanceAs (Decidable (u.isLeft ≠ v.isLeft))

def cap (T : ℕ) (p : Fin (2 * m) → ℕ) : ℚ := (problem T p).card univ + D m T p

theorem base_integral (T : ℕ) (p : Fin (2 * m) → ℕ) (v : Vertex m) :
    ∃ n : ℕ, base T p v = n := by
  let d := 32 * (T + 1) ^ 3
  have hd : (0 : ℚ) < d := by unfold d; positivity
  have he : ε T = 1 / (d : ℚ) := by simp [ε, d]
  have hq : Q m T = ↑(128 * m * d ^ 2 : ℕ) := by
    unfold Q
    rw [he]
    push_cast
    field_simp
  cases v with
  | inl a =>
    refine ⟨(2 * (128 * m * d ^ 2)) ^ (2 * m + 1), ?_⟩
    simp [base, M, hq]
  | inr i =>
    refine ⟨128 * m * d ^ 2 + 128 * m * d * p i, ?_⟩
    simp only [base, hq, he]
    push_cast
    field_simp

theorem base_ge_one (hm : 2 ≤ m) (T : ℕ) (p : Fin (2 * m) → ℕ) (v : Vertex m) :
    1 ≤ base T p v := by
  have hq := four_lt_Q hm T
  cases v with
  | inl => exact one_le_pow₀ (by linarith : 1 ≤ 2 * Q m T)
  | inr i =>
    have he := ε_pos T
    exact one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ Q m T)
      (le_add_of_nonneg_right (by positivity))

private theorem edge_charge (hm : 2 ≤ m) {p : Fin (2 * m) → ℕ} (hT : ∑ i, p i = T)
    (a : Bool) (i : Fin (2 * m)) :
    (problem T p).card {.inl a, .inr i} ≤ 2 * M m T * Q m T := by
  have hq : 0 < Q m T := by linarith [four_lt_Q hm T]
  have hp := M_pos hm T
  have hi := (factor_bounds p {i} (submass hT _)).2
  simp only [factor, prod_singleton] at hi
  simp [problem, base]
  linarith [mul_le_mul_of_nonneg_left hi (mul_nonneg hp.le hq.le)]

private theorem matching_le_two {T : ℕ} {p : Fin (2 * m) → ℕ}
    {es : List (Finset (Vertex m))} (h : AffordableMatching (problem T p) univ (cap T p) es) :
    es.length ≤ 2 := by
  have hub (e) (he : e ∈ es) : Sum.inl true ∈ e ∨ Sum.inl false ∈ e := by
    obtain ⟨x, _, y, _, _, hxy, rfl⟩ := (mem_activeEdges.mp (h.2.1 e he)).1
    cases x with
    | inl a => cases a <;> simp
    | inr i =>
      cases y with
      | inl b => cases b <;> simp
      | inr j => simp [CrossAdj, problem] at hxy
  match es with
  | [] | [_] | [_, _] => simp
  | e :: f :: g :: _ =>
    have hp := h.1
    simp only [List.pairwise_cons, List.forall_mem_cons] at hp
    have hef := Finset.disjoint_left.mp hp.1.1
    have heg := Finset.disjoint_left.mp hp.1.2.1
    have hfg := Finset.disjoint_left.mp hp.2.1.1
    have he := hub e (by simp)
    have hf := hub f (by simp)
    have hg := hub g (by simp)
    grind

/-- The maximum affordable matching has size exactly two at the stated cap. -/
theorem affordable_budget_two (hm : 2 ≤ m) {p : Fin (2 * m) → ℕ} (hT : ∑ i, p i = T) :
    (∃ es, es.length = 2 ∧ AffordableMatching (problem T p) univ (cap T p) es) ∧
    ∀ es, AffordableMatching (problem T p) univ (cap T p) es → es.length ≤ 2 := by
  refine ⟨?_, fun _ h => matching_le_two h⟩
  let i : Fin (2 * m) := ⟨0, by omega⟩
  let j : Fin (2 * m) := ⟨1, by omega⟩
  let e : Finset (Vertex m) := {.inl true, .inr i}
  let f : Finset (Vertex m) := {.inl false, .inr j}
  have he : (problem T p).card e ≤ 2 * M m T * Q m T := edge_charge hm hT _ _
  have hf : (problem T p).card f ≤ 2 * M m T * Q m T := edge_charge hm hT _ _
  have hq : 0 < Q m T := by linarith [four_lt_Q hm T]
  have hp := mul_pos (M_pos hm T) hq
  have hb := edge_budget hm hT
  refine ⟨[e, f], rfl, ?_, ?_, ?_⟩
  · have hij : i ≠ j := by simp [i, j]
    simp [e, f, hij]
  · intro g hg
    rw [mem_activeEdges]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    unfold cap
    rcases hg with rfl | rfl
    · exact ⟨⟨.inl true, mem_univ _, .inr i, mem_univ _, by simp, .inl (by simp [problem]), rfl⟩,
        by linarith⟩
    · exact ⟨⟨.inl false, mem_univ _, .inr j, mem_univ _, by simp, .inl (by simp [problem]), rfl⟩,
        by linarith⟩
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cap]
    linarith

def star (a : Bool) (xs : List (Fin (2 * m))) : JoinTree (Vertex m) :=
  JoinTree.caterpillar (.leaf (.inl a)) (xs.map Sum.inr)

def twoStars (xs ys : List (Fin (2 * m))) : JoinTree (Vertex m) :=
  .join (star true xs) (star false ys)

private theorem star_leafSet (a : Bool) (xs : List (Fin (2 * m))) :
    (star a xs).leafSet = insert (.inl a) (xs.toFinset.image Sum.inr) := by
  ext v
  simp [star, JoinTree.caterpillar_leafSet]

private theorem star_append (a : Bool) (xs : List (Fin (2 * m))) (i : Fin (2 * m)) :
    star a (xs ++ [i]) = .join (star a xs) (.leaf (.inr i)) := by
  simp [star, JoinTree.caterpillar_append]

private theorem star_valid (T : ℕ) (p : Fin (2 * m) → ℕ) (a : Bool)
    (xs : List (Fin (2 * m))) : NoCrossProducts (problem T p) (star a xs) := by
  induction xs using List.reverseRecOn with
  | nil => trivial
  | append_singleton xs i ih =>
    rw [star_append]
    exact ⟨⟨.inl a, by simp [star_leafSet], .inr i, by simp, .inl (by simp [problem])⟩, ih, trivial⟩

theorem twoStars_valid (T : ℕ) (p : Fin (2 * m) → ℕ) {xs ys : List (Fin (2 * m))}
    (hx : xs.Nodup) (hy : ys.Nodup) (hne : xs ≠ []) (hd : Disjoint xs.toFinset ys.toFinset)
    (hu : xs.toFinset ∪ ys.toFinset = univ) : IsValidPlan (problem T p) (twoStars xs ys) := by
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil xs hne
  refine ⟨⟨?_, ?_⟩, ⟨.inr i, by simp [star_leafSet, hi], .inl false, by simp [star_leafSet],
    .inr (by simp [problem])⟩, star_valid _ _ _ _, star_valid _ _ _ _⟩
  · have hinj : Function.Injective (Sum.inr : Fin (2 * m) → Vertex m) := Sum.inr_injective
    have hdis : ∀ i ∈ xs, ∀ j ∈ ys, i ≠ j := by
      intro i hi j hj hij
      subst j
      exact Finset.disjoint_left.mp hd (List.mem_toFinset.mpr hi) (List.mem_toFinset.mpr hj)
    simpa [twoStars, star, JoinTree.caterpillar_leaves, List.nodup_append, hx.map hinj,
      hy.map hinj] using hdis
  · ext v
    cases v with
    | inl a => cases a <;> simp [twoStars, star_leafSet]
    | inr i =>
      have hi : i ∈ xs.toFinset ∪ ys.toFinset := by rw [hu]; simp
      simpa [twoStars, star_leafSet] using hi

private theorem star_charge (T : ℕ) (p : Fin (2 * m) → ℕ) (a : Bool)
    {xs : List (Fin (2 * m))} (hx : xs.Nodup) :
    (problem T p).card (star a xs).leafSet = M m T * (factor T p xs.toFinset * Q m T ^ xs.length) := by
  rw [star_leafSet]
  change (∏ v ∈ insert (Sum.inl a) (xs.toFinset.image Sum.inr), base T p v) = _
  rw [prod_insert (by simp), prod_image (Sum.inr_injective.injOn)]
  simp only [base, prod_mul_distrib, prod_const, List.toFinset_card_of_nodup hx, factor]
  ring

private theorem star_sum (T : ℕ) (p : Fin (2 * m) → ℕ) (a : Bool)
    {xs : List (Fin (2 * m))} (hx : xs.Nodup) :
    COut (problem T p) (star a xs) = ∑ r ∈ range xs.length,
      M m T * (factor T p (xs.take (r + 1)).toFinset * Q m T ^ (r + 1)) := by
  induction xs using List.reverseRecOn with
  | nil => simp [star]
  | append_singleton xs i ih =>
    have hcharge := star_charge T p a hx
    rw [star_append] at hcharge ⊢
    rw [COut, hcharge, COut_leaf, add_zero, add_comm, ih (List.nodup_append.mp hx).1]
    rw [List.length_append, List.length_singleton, sum_range_succ, List.take_length_add_append]
    simp only [List.take_succ_cons, List.take_zero]
    congr 1
    apply sum_congr rfl
    intro r hr
    rw [List.take_append_of_le_length (mem_range.mp hr)]

private theorem star_cost (hm : 2 ≤ m) (T : ℕ) (p : Fin (2 * m) → ℕ) (a : Bool)
    {xs : List (Fin (2 * m))} (hx : xs.Nodup) (hl : xs.length = m) :
    COut (problem T p) (star a xs) =
      M m T * Q m T ^ m * (factor T p xs.toFinset + prefixes T p xs) := by
  have hq : 0 < Q m T := by linarith [four_lt_Q hm T]
  have hlen : m - 1 + 1 = m := by omega
  rw [star_sum T p a hx, show xs.length = m - 1 + 1 by omega, sum_range_succ, hlen,
    show xs.take m = xs by simpa only [hl] using (List.take_length (l := xs)), add_comm, mul_add]
  congr 1
  · ring
  · unfold prefixes
    rw [mul_sum]
    apply sum_congr rfl
    intro r _
    field_simp

/-- The arithmetic comparison is exactly the source `COut` comparison,
including the root, for every partition into two ordered stars of size `m`. -/
theorem twoStars_separation (hm : 2 ≤ m) {p : Fin (2 * m) → ℕ} (hT : ∑ i, p i = T)
    (heven : Even T) {xs ys : List (Fin (2 * m))} (hx : xs.Nodup) (hy : ys.Nodup)
    (hl : xs.length = m) (hr : ys.length = m) (hd : Disjoint xs.toFinset ys.toFinset)
    (hu : xs.toFinset ∪ ys.toFinset = univ) :
    IsValidPlan (problem T p) (twoStars xs ys) ∧
    (mass p xs.toFinset = T / 2 → COut (problem T p) (twoStars xs ys) < cap T p) ∧
    (mass p xs.toFinset ≠ T / 2 → cap T p < COut (problem T p) (twoStars xs ys)) := by
  have hv := twoStars_valid T p hx hy (by intro h; rw [h, List.length_nil] at hl; omega) hd hu
  have heq : COut (problem T p) (twoStars xs ys) =
      (problem T p).card univ + M m T * Q m T ^ m * normalizedCost T p xs ys := by
    have hfull := hv.1.2
    unfold twoStars at hfull ⊢
    rw [COut, hfull, star_cost hm T p _ hx hl, star_cost hm T p _ hy hr]
    unfold normalizedCost
    ring
  have hq : 0 < Q m T := by linarith [four_lt_Q hm T]
  have hpos := mul_pos (M_pos hm T) (pow_pos hq m)
  obtain ⟨yes, no⟩ := separation hm hT heven hd hu
  rw [heq]
  exact ⟨hv, fun h => add_lt_add_right (mul_lt_mul_of_pos_left (yes h) hpos) _,
    fun h => add_lt_add_right (mul_lt_mul_of_pos_left (no h) hpos) _⟩

variable {p : Fin (2 * m) → ℕ}

private theorem nonnegative (hm : 2 ≤ m) (S : Finset (Vertex m)) :
    0 ≤ (problem T p).card S :=
  zero_le_one.trans (one_le_prod₀ fun v _ => base_ge_one hm T p v)

private theorem charge_le_cost (hm : 2 ≤ m) {t : JoinTree (Vertex m)}
    (h : ∀ v, t ≠ .leaf v) : (problem T p).card t.leafSet ≤ COut (problem T p) t := by
  cases t with
  | leaf v => exact (h v rfl).elim
  | join l r =>
    rw [COut]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (costNonneg _ (nonnegative hm) l))
      (costNonneg _ (nonnegative hm) r)

/-- The two hubs cannot occur in any subtree costing less than the residual cap. -/
private theorem not_both (hm : 2 ≤ m) (hT : ∑ i, p i = T) {t : JoinTree (Vertex m)}
    (hc : COut (problem T p) t < D m T p) (ht : Sum.inl true ∈ t.leafSet)
    (hf : Sum.inl false ∈ t.leafSet) : False := by
  have hsub : ({.inl true, .inl false} : Finset (Vertex m)) ⊆ t.leafSet :=
    insert_subset_iff.mpr ⟨ht, singleton_subset_iff.mpr hf⟩
  have hcost : (problem T p).card {.inl true, .inl false} ≤ COut (problem T p) t := by
    apply le_trans _ (charge_le_cost hm ?_)
    · exact prod_le_prod_of_subset_of_one_le₀ hsub
        (fun v _ => zero_le_one.trans (base_ge_one hm T p v)) (fun v _ _ => base_ge_one hm T p v)
    · rintro v rfl
      simp at ht hf
      exact Bool.noConfusion (Sum.inl.inj (ht.trans hf.symm))
  have hM : (problem T p).card {.inl true, .inl false} = M m T ^ 2 := by simp [problem, base, sq]
  rw [hM] at hcost
  have hh := hub_separation hm hT
  exact (hh.2.trans hh.1).not_ge (hcost.trans hc.le)

private theorem item_leaf {t : JoinTree (Vertex m)} (ht : NoCrossProducts (problem T p) t)
    (h : ∀ b, Sum.inl b ∉ t.leafSet) : ∃ i, t = .leaf (.inr i) := by
  cases t with
  | leaf v =>
    cases v with
    | inl a => exact (h a (by simp)).elim
    | inr i => exact ⟨i, rfl⟩
  | join l r =>
    obtain ⟨v, hv, w, hw, hvw⟩ := ht.1
    cases v with
    | inl a => exact (h a (by simp [hv])).elim
    | inr i =>
      cases w with
      | inl b => exact (h b (by simp [hw])).elim
      | inr j => simp [CrossAdj, problem] at hvw

private def StarForm (T : ℕ) (p : Fin (2 * m) → ℕ) (a : Bool) (t : JoinTree (Vertex m)) : Prop :=
  ∃ xs, xs.Nodup ∧ t.leafSet = (star a xs).leafSet ∧
    COut (problem T p) t = COut (problem T p) (star a xs)

private theorem extend_star {t : JoinTree (Vertex m)} {a : Bool} {i : Fin (2 * m)}
    (h : StarForm T p a t) (hn : Sum.inr i ∉ t.leafSet) :
    StarForm T p a (.join t (.leaf (.inr i))) := by
  obtain ⟨xs, hx, hs, hc⟩ := h
  rw [hs] at hn
  simp [star_leafSet] at hn
  refine ⟨xs ++ [i], ?_, ?_, ?_⟩
  · simp [List.nodup_append, hx]
    exact fun j hj hji => hn (hji ▸ hj)
  · simp [star_append, hs]
  · simp [star_append, hs, hc]

/-- A valid support with one hub must grow by singleton item attachments. -/
private theorem star_form (a : Bool) {t : JoinTree (Vertex m)}
    (hn : t.leaves.Nodup) (ht : NoCrossProducts (problem T p) t)
    (ha : Sum.inl a ∈ t.leafSet) (hu : ∀ b, Sum.inl b ∈ t.leafSet → b = a) :
    StarForm T p a t := by
  induction t with
  | leaf v =>
    simp at ha
    subst v
    exact ⟨[], by simp, rfl, rfl⟩
  | join l r ihl ihr =>
    have hd := children_leafSets_disjoint l r hn
    obtain ⟨hl, hr, _⟩ := List.nodup_append.mp hn
    rw [JoinTree.leafSet_join] at ha hu
    rcases mem_union.mp ha with ha | ha
    · have h := ihl hl ht.2.1 ha (fun b hb => hu b (mem_union_left _ hb))
      obtain ⟨i, rfl⟩ := item_leaf ht.2.2 (fun b hb => Finset.disjoint_left.mp hd ha
        ((hu b (mem_union_right _ hb)) ▸ hb))
      exact extend_star h (Finset.disjoint_right.mp hd (by simp))
    · have h := ihr hr ht.2.2 ha (fun b hb => hu b (mem_union_right _ hb))
      obtain ⟨i, rfl⟩ := item_leaf ht.2.1 (fun b hb => Finset.disjoint_right.mp hd ha
        ((hu b (mem_union_left _ hb)) ▸ hb))
      have hi : Sum.inr i ∉ r.leafSet := Finset.disjoint_left.mp hd (by simp)
      obtain ⟨xs, hx, hs, hc⟩ := extend_star h hi
      refine ⟨xs, hx, ?_, ?_⟩
      · rw [← hs, JoinTree.leafSet_join, JoinTree.leafSet_join, union_comm]
      · rw [← hc, COut_join, COut_join, union_comm]
        simp

private theorem short_star (hm : 2 ≤ m) (hT : ∑ i, p i = T) {a : Bool}
    {xs : List (Fin (2 * m))} (hx : xs.Nodup)
    (hc : COut (problem T p) (star a xs) < D m T p) : xs.length ≤ m := by
  by_contra! hgt
  have hq : 1 ≤ Q m T := by linarith [four_lt_Q hm T]
  have he := ε_pos T
  have hprod : 1 ≤ factor T p xs.toFinset :=
    one_le_prod₀ fun i _ => le_add_of_nonneg_right (by positivity)
  have hcharge : (problem T p).card (star a xs).leafSet ≤ COut (problem T p) (star a xs) := by
    apply charge_le_cost hm
    intro v hv
    have hlen := congrArg (fun t => t.leaves.length) hv
    simp [star, JoinTree.caterpillar_leaves] at hlen
    rw [hlen, List.length_nil] at hgt
    omega
  rw [star_charge T p a hx] at hcharge
  have hbound : M m T * Q m T ^ (m + 1) ≤ COut (problem T p) (star a xs) := by
    apply le_trans _ hcharge
    apply mul_le_mul_of_nonneg_left _ (M_pos hm T).le
    exact (pow_le_pow_right₀ hq hgt).trans (le_mul_of_one_le_left
      (pow_nonneg (zero_le_one.trans hq) _) hprod)
  exact (star_balance hm hT).not_ge (hbound.trans hc.le)

private theorem star_child (hm : 2 ≤ m) (hT : ∑ i, p i = T) {t : JoinTree (Vertex m)}
    (hn : t.leaves.Nodup) (ht : NoCrossProducts (problem T p) t)
    (hc : COut (problem T p) t < D m T p) {a : Bool} (ha : Sum.inl a ∈ t.leafSet) :
    ∃ xs, xs.Nodup ∧ xs.length ≤ m ∧ (∀ i, Sum.inr i ∈ t.leafSet ↔ i ∈ xs.toFinset) ∧
      COut (problem T p) t = COut (problem T p) (star a xs) := by
  have hu : ∀ b, Sum.inl b ∈ t.leafSet → b = a := by
    intro b hb
    cases a <;> cases b
    · rfl
    · exact (not_both hm hT hc hb ha).elim
    · exact (not_both hm hT hc ha hb).elim
    · rfl
  obtain ⟨xs, hx, hs, he⟩ := star_form a hn ht ha hu
  exact ⟨xs, hx, short_star hm hT hx (he ▸ hc), fun i => by simp [hs, star_leafSet], he⟩

private theorem star_cost_eq (T : ℕ) (p : Fin (2 * m) → ℕ) (a b : Bool)
    {xs : List (Fin (2 * m))} (hx : xs.Nodup) :
    COut (problem T p) (star a xs) = COut (problem T p) (star b xs) := by
  rw [star_sum T p a hx, star_sum T p b hx]

private theorem item_forces_join {t : JoinTree (Vertex m)} {a : Bool}
    (ha : Sum.inl a ∈ t.leafSet) {xs : List (Fin (2 * m))} (hl : xs.length = m)
    (hm : 2 ≤ m) (hi : ∀ i, Sum.inr i ∈ t.leafSet ↔ i ∈ xs.toFinset) :
    ∃ l r, t = .join l r := by
  cases t with
  | join l r => exact ⟨l, r, rfl⟩
  | leaf v =>
    obtain ⟨i, hmem⟩ := List.exists_mem_of_ne_nil xs
      (fun h => by rw [h, List.length_nil] at hl; omega)
    have hu := (hi i).mpr (List.mem_toFinset.mpr hmem)
    simp at ha
    simp [← ha] at hu

/-- Every improving full plan is bushy and induces an equal-size, equal-sum partition. -/
theorem soundness (hm : 2 ≤ m) (hT : ∑ i, p i = T) (heven : Even T)
    {t : JoinTree (Vertex m)} (ht : IsValidPlan (problem T p) t)
    (hc : COut (problem T p) t < cap T p) :
    IsBushy t ∧ ∃ I : Finset (Fin (2 * m)), I.card = m ∧ mass p I = T / 2 := by
  have hfull := ht.1.2
  cases t with
  | leaf v =>
    have h := congrArg Finset.card hfull
    simp [Vertex] at h
    omega
  | join l r =>
    have hd := children_leafSets_disjoint l r ht.1.1
    obtain ⟨hnl, hnr, _⟩ := List.nodup_append.mp ht.1.1
    rw [COut, hfull] at hc
    unfold cap at hc
    have hcl : COut (problem T p) l < D m T p := by
      linarith [costNonneg (problem T p) (nonnegative hm) r]
    have hcr : COut (problem T p) r < D m T p := by
      linarith [costNonneg (problem T p) (nonnegative hm) l]
    have cover (v : Vertex m) : v ∈ l.leafSet ∨ v ∈ r.leafSet := by
      rw [← mem_union, ← JoinTree.leafSet_join, hfull]; exact mem_univ _
    have hh : ∃ a b, Sum.inl a ∈ l.leafSet ∧ Sum.inl b ∈ r.leafSet := by
      rcases cover (.inl true) with hl | hr <;> rcases cover (.inl false) with hl' | hr'
      · exact (not_both hm hT hcl hl hl').elim
      · exact ⟨true, false, hl, hr'⟩
      · exact ⟨false, true, hl', hr⟩
      · exact (not_both hm hT hcr hr hr').elim
    obtain ⟨a, b, ha, hb⟩ := hh
    obtain ⟨xs, hx, hxl, hxs, hcx⟩ := star_child hm hT hnl ht.2.2.1 hcl ha
    obtain ⟨ys, hy, hyl, hys, hcy⟩ := star_child hm hT hnr ht.2.2.2 hcr hb
    have hdis : Disjoint xs.toFinset ys.toFinset := Finset.disjoint_left.mpr fun i hi hj =>
      Finset.disjoint_left.mp hd ((hxs i).mpr hi) ((hys i).mpr hj)
    have hu : xs.toFinset ∪ ys.toFinset = univ := eq_univ_of_forall fun i =>
      mem_union.mpr ((cover (.inr i)).imp (hxs i).mp (hys i).mp)
    have hlen := card_union_of_disjoint hdis
    rw [hu, card_univ, Fintype.card_fin, List.toFinset_card_of_nodup hx,
      List.toFinset_card_of_nodup hy] at hlen
    have hl : xs.length = m := by omega
    have hr : ys.length = m := by omega
    refine ⟨.inl ⟨item_forces_join ha hl hm hxs, item_forces_join hb hr hm hys⟩,
      xs.toFinset, (List.toFinset_card_of_nodup hx).trans hl, ?_⟩
    by_contra hne
    obtain ⟨hv, _, hno⟩ := twoStars_separation hm hT heven hx hy hl hr hdis hu
    have hbound := hno hne
    have hvfull := hv.1.2
    unfold twoStars at hvfull hbound
    rw [COut, hvfull, ← star_cost_eq T p a true hx, ← star_cost_eq T p b false hy,
      ← hcx, ← hcy] at hbound
    exact hbound.not_ge hc.le

/-- Exact reduction from equal-cardinality partition to the strict source decision. -/
theorem reduction_iff (hm : 2 ≤ m) (hT : ∑ i, p i = T) (heven : Even T) :
    (∃ I : Finset (Fin (2 * m)), I.card = m ∧ 2 * ∑ i ∈ I, p i = T) ↔
    ∃ t, IsValidPlan (problem T p) t ∧ COut (problem T p) t < cap T p := by
  have half (I : Finset (Fin (2 * m))) : 2 * ∑ i ∈ I, p i = T ↔ mass p I = T / 2 := by
    unfold mass
    rw [eq_div_iff (by norm_num : (2 : ℚ) ≠ 0), mul_comm (∑ i ∈ I, (p i : ℚ))]
    norm_cast
  constructor
  · rintro ⟨I, hI, hsum⟩
    have hl : I.toList.length = m := by simpa using hI
    have hr : Iᶜ.toList.length = m := by
      rw [length_toList, card_compl, Fintype.card_fin, hI]; omega
    obtain ⟨hv, yes, _⟩ := twoStars_separation hm hT heven I.nodup_toList Iᶜ.nodup_toList
      hl hr (by rw [toList_toFinset, toList_toFinset]; exact disjoint_compl_right) (by simp)
    exact ⟨_, hv, yes (by simpa using (half I).mp hsum)⟩
  · rintro ⟨t, ht, hc⟩
    obtain ⟨_, I, hI, hs⟩ := soundness hm hT heven ht hc
    exact ⟨I, hI, (half I).mpr hs⟩

/-- Every improving plan realizes the entire affordable cherry budget. -/
theorem cherries_eq_two (hm : 2 ≤ m) (hT : ∑ i, p i = T) (heven : Even T)
    {t : JoinTree (Vertex m)} (ht : IsValidPlan (problem T p) t)
    (hc : COut (problem T p) t < cap T p) : (cherries t).length = 2 := by
  refine bushy_cherryCount_eq_two_of_no_affordableTriple (nonnegative hm) ?_ ?_
    (on_univ_iff_valid.mpr ht) hc (soundness hm hT heven ht hc).1
  · simp [Vertex]; omega
  · rintro ⟨es, hlen, he⟩
    have := matching_le_two he
    omega

end K2m

end JoinOrder.XPBounds
