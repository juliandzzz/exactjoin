import JoinOrder.QueryGraph
import JoinOrder.PotentialChart

/-!
# Exact plan contraction and expanding-leaf deletion

Fixed operands give a bijection between quotient plans and source plans in the
image of expansion, with a constant cost offset. Deleting expanding leaves
instead transfers lower bounds from a smaller support to the original support.
-/

namespace JoinOrder.Contraction

open QueryGraph

section FixedOperands

variable {I Rel : Type*} [Fintype I] [DecidableEq I] [Fintype Rel] [DecidableEq Rel]

/-- Substitute a prescribed source operand for every contracted leaf. -/
def expand (operand : I → JoinTree Rel) : JoinTree I → JoinTree Rel
  | .leaf i => operand i
  | .join l r => .join (expand operand l) (expand operand r)

/-- The union of the relation fibers selected by the contracted support. -/
def expandSupport (operand : I → JoinTree Rel) (S : Finset I) : Finset Rel :=
  S.biUnion fun i => (operand i).leafSet

/-- Use exact expanded costs and all query edges between the prescribed fibers. -/
def contract (p : Problem Rel) (operand : I → JoinTree Rel) : Problem I where
  Adj i j := HasCrossingEdge p (operand i).leafSet (operand j).leafSet
  card S := p.card (expandSupport operand S)

/-- The operands form a partition of the source relations and are internally legal. -/
structure LegalPartition (p : Problem Rel) (operand : I → JoinTree Rel) : Prop where
  disjoint : Pairwise fun i j => Disjoint (operand i).leafSet (operand j).leafSet
  cover : expandSupport operand Finset.univ = Finset.univ
  nodup : ∀ i, (operand i).leaves.Nodup
  noCross : ∀ i, NoCrossProducts p (operand i)

omit [Fintype I] [Fintype Rel] [DecidableEq I] [DecidableEq Rel] in
@[simp] theorem leaves_expand (operand : I → JoinTree Rel) (t : JoinTree I) :
    (expand operand t).leaves = t.leaves.flatMap (fun i => (operand i).leaves) := by
  induction t with
  | leaf i => simp [expand]
  | join l r ihl ihr => simp [expand, ihl, ihr, List.flatMap_append]

omit [Fintype I] [Fintype Rel] in
@[simp] theorem leafSet_expand (operand : I → JoinTree Rel) (t : JoinTree I) :
    (expand operand t).leafSet = expandSupport operand t.leafSet := by
  induction t with
  | leaf i => simp [expand, expandSupport]
  | join l r ihl ihr => simp [expand, expandSupport, ihl, ihr, Finset.union_biUnion]

/-- Each operand's fixed internal cost is added exactly once per leaf occurrence. -/
theorem expand_cost (p : Problem Rel) (operand : I → JoinTree Rel) (t : JoinTree I) :
    COut p (expand operand t) = COut (contract p operand) t +
      (t.leaves.map fun i => COut p (operand i)).sum := by
  induction t with
  | leaf i => simp [expand]
  | join l r ihl ihr =>
    simp only [expand, COut_join, leafSet_expand, contract, expandSupport, Finset.union_biUnion,
      JoinTree.leaves_join, List.map_append, List.sum_append, ihl, ihr]
    ring

private theorem crossing_iff (p : Problem Rel) (operand : I → JoinTree Rel) (L R : Finset I) :
    HasCrossingEdge p (expandSupport operand L) (expandSupport operand R) ↔
      HasCrossingEdge (contract p operand) L R := by
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.mp hy
    exact ⟨i, hi, j, hj, Or.inl ⟨x, hxi, y, hyj, hxy⟩⟩
  · rintro ⟨i, hi, j, hj, h | h⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := h
      exact ⟨x, Finset.mem_biUnion.mpr ⟨i, hi, hx⟩, y, Finset.mem_biUnion.mpr ⟨j, hj, hy⟩, hxy⟩
    · obtain ⟨y, hy, x, hx, hyx⟩ := h
      exact ⟨x, Finset.mem_biUnion.mpr ⟨i, hi, hx⟩, y, Finset.mem_biUnion.mpr ⟨j, hj, hy⟩, hyx.symm⟩

/-- Quotient crossings are equivalent to source crossings at every expanded node. -/
theorem expand_noCross_iff (p : Problem Rel) (operand : I → JoinTree Rel)
    (hlegal : ∀ i, NoCrossProducts p (operand i)) (t : JoinTree I) :
    NoCrossProducts p (expand operand t) ↔ NoCrossProducts (contract p operand) t := by
  induction t with
  | leaf i => simpa [expand, NoCrossProducts] using hlegal i
  | join l r ihl ihr =>
    simp only [expand, NoCrossProducts, leafSet_expand, crossing_iff, ihl, ihr]

omit [Fintype I] [Fintype Rel] [DecidableEq I] in
private theorem fiber_eq_of_mem (operand : I → JoinTree Rel)
    (hd : Pairwise fun i j => Disjoint (operand i).leafSet (operand j).leafSet)
    {i j : I} {x : Rel} (hi : x ∈ (operand i).leafSet) (hj : x ∈ (operand j).leafSet) : i = j := by
  by_contra hn
  exact Finset.disjoint_left.mp (hd hn) hi hj

omit [Fintype I] [Fintype Rel] [DecidableEq I] in
private theorem expandSupport_injective (operand : I → JoinTree Rel)
    (hd : Pairwise fun i j => Disjoint (operand i).leafSet (operand j).leafSet) :
    Function.Injective (expandSupport operand) := by
  have sub (S T : Finset I) (h : expandSupport operand S ⊆ expandSupport operand T) : S ⊆ T := by
    intro i hi
    obtain ⟨x, hx⟩ := leafSet_nonempty (operand i)
    have hm := h (Finset.mem_biUnion.mpr ⟨i, hi, hx⟩)
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hm
    exact fiber_eq_of_mem operand hd hx hxj ▸ hj
  intro S T h
  exact Finset.Subset.antisymm (sub _ _ h.le) (sub _ _ h.ge)

omit [Fintype I] [Fintype Rel] [DecidableEq I] in
private theorem expand_nodup_iff (operand : I → JoinTree Rel)
    (hd : Pairwise fun i j => Disjoint (operand i).leafSet (operand j).leafSet)
    (hn : ∀ i, (operand i).leaves.Nodup) (t : JoinTree I) :
    (expand operand t).leaves.Nodup ↔ t.leaves.Nodup := by
  rw [leaves_expand, List.nodup_flatMap]
  constructor
  · intro h
    refine h.2.imp (fun {i j} hij heq => ?_)
    subst j
    obtain ⟨x, hx⟩ := leafSet_nonempty (operand i)
    exact hij (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hx)
  · intro h
    refine ⟨fun i _ => hn i, h.imp (fun {i j} hij _ hxi hxj => ?_)⟩
    exact Finset.disjoint_left.mp (hd hij) (List.mem_toFinset.mpr hxi) (List.mem_toFinset.mpr hxj)

/-- Expansion preserves and reflects full plan validity for a legal partition. -/
theorem expand_valid_iff {p : Problem Rel} {operand : I → JoinTree Rel}
    (h : LegalPartition p operand) (t : JoinTree I) :
    IsValidPlan p (expand operand t) ↔ IsValidPlan (contract p operand) t := by
  unfold IsValidPlan IsFullPlan
  rw [expand_nodup_iff operand h.disjoint h.nodup, leafSet_expand,
    expand_noCross_iff p operand h.noCross, ← h.cover]
  exact and_congr_left (fun _ => and_congr_right (fun _ =>
    (expandSupport_injective operand h.disjoint).eq_iff))

omit [Fintype I] [Fintype Rel] in
private theorem expand_index_support_eq {operand : I → JoinTree Rel}
    (hd : Pairwise fun i j => Disjoint (operand i).leafSet (operand j).leafSet)
    {t s : JoinTree I} (he : expand operand t = expand operand s) :
    t.leafSet = s.leafSet := by
  apply expandSupport_injective operand hd
  simpa only [leafSet_expand] using congrArg JoinTree.leafSet he

omit [Fintype I] [Fintype Rel] [DecidableEq Rel] in
private theorem join_leafSet_ne_singleton {l r : JoinTree I} (h : (l.join r).leaves.Nodup)
    (i : I) : (l.join r).leafSet ≠ {i} := by
  intro hs
  have hcard : (l.join r).leafSet.card = 1 := by rw [hs, Finset.card_singleton]
  obtain ⟨v, hv⟩ := (leafSet_card_eq_one_iff_leaf h).mp hcard
  cases hv

omit [Fintype I] [Fintype Rel] in
/-- The expanded tree determines its contracted tree among nodup index plans. -/
theorem expand_inj_of_nodup {operand : I → JoinTree Rel}
    (hd : Pairwise fun i j => Disjoint (operand i).leafSet (operand j).leafSet)
    {t s : JoinTree I} (ht : t.leaves.Nodup) (hs : s.leaves.Nodup)
    (he : expand operand t = expand operand s) : t = s := by
  induction t generalizing s with
  | leaf i =>
    have hsupport := expand_index_support_eq hd he
    cases s with
    | leaf j =>
      have hij : i = j := by simpa using hsupport
      subst j
      rfl
    | join a b =>
      exact False.elim (join_leafSet_ne_singleton hs i
        (hsupport.symm.trans (JoinTree.leafSet_leaf i)))
  | join l r ihl ihr =>
    cases s with
    | leaf i =>
      exact False.elim (join_leafSet_ne_singleton ht i
        ((expand_index_support_eq hd he).trans (JoinTree.leafSet_leaf i)))
    | join a b =>
      have htl := (List.nodup_append.mp ht).1
      have htr := (List.nodup_append.mp ht).2.1
      have hsa := (List.nodup_append.mp hs).1
      have hsb := (List.nodup_append.mp hs).2.1
      change (expand operand l).join (expand operand r) = (expand operand a).join (expand operand b) at he
      obtain ⟨hl, hr⟩ := JoinTree.join.inj he
      rw [ihl htl hsa hl, ihr htr hsb hr]

/-- The quotient valid plans are in bijection with valid source trees that
    retain the specified operands under the given expansion. -/
noncomputable def validPlanEquiv {p : Problem Rel} {operand : I → JoinTree Rel}
    (h : LegalPartition p operand) :
    {t // IsValidPlan (contract p operand) t} ≃
      {s // IsValidPlan p s ∧ s ∈ Set.range (expand operand)} := by
  refine Equiv.ofBijective (fun t => ⟨expand operand t, (expand_valid_iff h t).mpr t.2, ⟨t, rfl⟩⟩) ?_
  constructor
  · intro t s he
    apply Subtype.ext
    exact expand_inj_of_nodup h.disjoint t.2.1.1 s.2.1.1 (congrArg Subtype.val he)
  · rintro ⟨s, hs, ⟨t, rfl⟩⟩
    exact ⟨⟨t, (expand_valid_iff h t).mp hs⟩, rfl⟩

/-- All valid contracted plans expand to costs offset by the same fixed sum. -/
theorem expand_valid_cost (p : Problem Rel) (operand : I → JoinTree Rel) {t : JoinTree I}
    (ht : IsValidPlan (contract p operand) t) :
    COut p (expand operand t) = COut (contract p operand) t +
      (Finset.univ.toList.map fun i => COut p (operand i)).sum := by
  have hperm : t.leaves.Perm (Finset.univ.toList : List I) := by
    apply (List.perm_ext_iff_of_nodup ht.1.1 Finset.univ.nodup_toList).mpr
    intro i
    rw [← List.mem_toFinset, ← JoinTree.leafSet, ht.1.2]
    simp
  rw [expand_cost, (hperm.map _).sum_eq]

/-- The quotient optimum corresponds exactly to the source optimum constrained
    to the image of this fixed-operand expansion. -/
theorem optimal_iff_expanded_min {p : Problem Rel} {operand : I → JoinTree Rel}
    (h : LegalPartition p operand) (t : JoinTree I) :
    IsOptimalPlan (contract p operand) t ↔
      IsValidPlan p (expand operand t) ∧
        ∀ s, IsValidPlan p (expand operand s) → COut p (expand operand t) ≤ COut p (expand operand s) := by
  constructor
  · rintro ⟨ht, hmin⟩
    refine ⟨(expand_valid_iff h t).mpr ht, fun s hs => ?_⟩
    have hs' := (expand_valid_iff h s).mp hs
    rw [expand_valid_cost p operand ht, expand_valid_cost p operand hs']
    exact add_le_add_left (hmin s hs') _
  · rintro ⟨ht, hmin⟩
    have ht' := (expand_valid_iff h t).mp ht
    refine ⟨ht', fun s hs => ?_⟩
    have hm := hmin s ((expand_valid_iff h s).mpr hs)
    rw [expand_valid_cost p operand ht', expand_valid_cost p operand hs] at hm
    exact le_of_add_le_add_right hm

end FixedOperands

section LeafDeletion

variable {Rel : Type*} [Fintype Rel] [DecidableEq Rel]

/-- Delete leaf `v` from a join tree, contracting its parent join to its sibling. -/
def deleteLeaf (v : Rel) : JoinTree Rel → Option (JoinTree Rel)
  | .leaf x => if x = v then none else some (.leaf x)
  | .join l r =>
      match deleteLeaf v l, deleteLeaf v r with
      | none, r' => r'
      | l', none => l'
      | some l', some r' => some (.join l' r')

omit [Fintype Rel] in
private theorem deleteLeaf_not_mem {v : Rel} {t : JoinTree Rel} (hv : v ∉ t.leafSet) :
    deleteLeaf v t = some t := by
  induction t with
  | leaf x =>
    have h : x ≠ v := by simpa [eq_comm] using hv
    simp [deleteLeaf, h]
  | join l r ihl ihr =>
    simp only [JoinTree.leafSet_join, Finset.mem_union, not_or] at hv
    simp [deleteLeaf, ihl hv.1, ihr hv.2]

-- Track which side is being deleted from, without changing output child order.
private def orderedJoin (flip : Bool) (l r : JoinTree Rel) : JoinTree Rel :=
  if flip then .join r l else .join l r

omit [Fintype Rel] in
@[simp] private theorem orderedJoin_leafSet (flip : Bool) (l r : JoinTree Rel) :
    (orderedJoin flip l r).leafSet = l.leafSet ∪ r.leafSet := by
  cases flip <;> simp [orderedJoin, Finset.union_comm]

@[simp] private theorem orderedJoin_cost (p : Problem Rel) (flip : Bool) (l r : JoinTree Rel) :
    COut p (orderedJoin flip l r) = p.card (l.leafSet ∪ r.leafSet) + COut p l + COut p r := by
  cases flip <;> simp [orderedJoin, Finset.union_comm, add_right_comm]

private theorem reverseCross {p : Problem Rel} {L R : Finset Rel}
    (h : HasCrossingEdge p L R) : HasCrossingEdge p R L := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  exact ⟨y, hy, x, hx, hxy.symm⟩

private theorem orderedJoin_on {p : Problem Rel} {S L R : Finset Rel} {l r : JoinTree Rel}
    (flip : Bool) (h : Legal p S L R) (hl : On p L l) (hr : On p R r) :
    On p S (orderedJoin flip l r) := by
  cases flip
  · exact glue h hl hr
  · obtain ⟨hu, hd, hc, hL, hR⟩ := h
    exact glue ⟨(Finset.union_comm _ _).trans hu, hd.symm, reverseCross hc, hR, hL⟩ hr hl

omit [Fintype Rel] in
private theorem deleteLeaf_orderedJoin (flip : Bool) {v : Rel} (l r : JoinTree Rel)
    (hr : deleteLeaf v r = some r) :
    deleteLeaf v (orderedJoin flip l r) =
      (deleteLeaf v l).elim (some r) (fun l' => some (orderedJoin flip l' r)) := by
  cases flip <;> cases h : deleteLeaf v l <;> simp [orderedJoin, deleteLeaf, h, hr]

-- Remember the surviving neighbor so an ancestor crossing cannot use the deleted vertex.
private def DeletionResult (p : Problem Rel) (v pv : Rel) (lam : Rat) (t : JoinTree Rel) : Prop :=
  ∃ t', deleteLeaf v t = some t' ∧ On p (t.leafSet.erase v) t' ∧ pv ∈ t.leafSet.erase v ∧
    p.card t.leafSet + COut p t' ≤ p.card (t.leafSet.erase v) + COut p t ∧
    COut p t' + lam ≤ COut p t

private theorem deleteLeaf_join_of_mem {p : Problem Rel} {S : Finset Rel} {v pv : Rel} {lam : Rat}
    (hcard : ∀ X, 0 ≤ p.card X)
    (huniq : ∀ u ∈ S, CrossAdj p v u → u = pv)
    (hexp : ∀ X : Finset Rel, X ⊆ S.erase v → pv ∈ X → p.card X ≤ p.card (insert v X))
    (hlam : ∀ U : Finset Rel, v ∈ U → pv ∈ U → lam ≤ p.card U)
    (flip : Bool) {l r : JoinTree Rel} (hsub : l.leafSet ∪ r.leafSet ⊆ S)
    (hl : On p l.leafSet l) (hr : On p r.leafSet r)
    (hd : Disjoint l.leafSet r.leafSet) (hc : HasCrossingEdge p l.leafSet r.leafSet)
    (hv : v ∈ l.leafSet) (ih : 2 ≤ l.leafSet.card → DeletionResult p v pv lam l) :
    DeletionResult p v pv lam (orderedJoin flip l r) := by
  have hnot := Finset.disjoint_left.mp hd hv
  have hdel := deleteLeaf_orderedJoin flip l r (deleteLeaf_not_mem hnot)
  have hvU := Finset.mem_union_left r.leafSet hv
  obtain ⟨x, hx, y, hy, hxy⟩ := hc
  have hyv (h : x = v) : y = pv := huniq y (hsub (Finset.mem_union_right _ hy)) (h ▸ hxy)
  have hexpand {X : Finset Rel} (hXS : X ⊆ S) (hvX : v ∈ X) (hpvX : pv ∈ X.erase v) :
      p.card (X.erase v) ≤ p.card X := by
    simpa only [Finset.insert_erase hvX] using hexp _ (Finset.erase_subset_erase v hXS) hpvX
  by_cases hsmall : l.leafSet.card = 1
  · obtain ⟨w, rfl⟩ := (leafSet_card_eq_one_iff_leaf hl.2.1).mp hsmall
    have hw : w = v := (Finset.mem_singleton.mp hv).symm
    subst w
    have hpv : pv ∈ r.leafSet := hyv (Finset.mem_singleton.mp hx) ▸ hy
    have he : ((JoinTree.leaf v).leafSet ∪ r.leafSet).erase v = r.leafSet := by
      simp [Finset.singleton_union, Finset.erase_insert hnot]
    have hb := hlam _ hvU (Finset.mem_union_right (JoinTree.leaf v).leafSet hpv)
    refine ⟨r, by simpa [deleteLeaf] using hdel, ?_, ?_, ?_, ?_⟩
    · simpa only [orderedJoin_leafSet, he] using hr
    · simpa only [orderedJoin_leafSet, he] using hpv
    · simp only [orderedJoin_leafSet, orderedJoin_cost, COut_leaf, he]; linarith [hcard r.leafSet]
    · simp only [orderedJoin_cost, COut_leaf]; linarith
  · have hpos := Finset.card_pos.mpr ⟨v, hv⟩
    obtain ⟨l', hdelL, hl', hpvL, hEx, hLam⟩ := ih (by omega)
    have he : (l.leafSet ∪ r.leafSet).erase v = l.leafSet.erase v ∪ r.leafSet := by
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hnot]
    have hpvU : pv ∈ (l.leafSet ∪ r.leafSet).erase v := he ▸ Finset.mem_union_left _ hpvL
    have hxv (h : x = v) : False :=
      Finset.disjoint_left.mp hd (Finset.mem_of_mem_erase hpvL) (hyv h ▸ hy)
    have hcut : Legal p ((l.leafSet ∪ r.leafSet).erase v) (l.leafSet.erase v) r.leafSet :=
      ⟨he.symm, hd.mono_left (Finset.erase_subset _ _),
        ⟨x, Finset.mem_erase.mpr ⟨hxv, hx⟩, y, hy, hxy⟩, ⟨l', hl'⟩, ⟨r, hr⟩⟩
    have hroot := hexpand hsub hvU hpvU
    have hchild := hexpand (Finset.subset_union_left.trans hsub) hv hpvL
    refine ⟨orderedJoin flip l' r, by simpa [hdelL] using hdel, ?_, ?_, ?_, ?_⟩
    · simpa only [orderedJoin_leafSet] using orderedJoin_on flip hcut hl' hr
    · simpa only [orderedJoin_leafSet] using hpvU
    · simp only [orderedJoin_leafSet, orderedJoin_cost, hl'.1, ← he]; linarith
    · simp only [orderedJoin_cost, hl'.1, ← he]; linarith

private theorem deleteLeaf_with_neighbor {p : Problem Rel} {S : Finset Rel} {v pv : Rel} {lam : Rat}
    (hcard : ∀ X, 0 ≤ p.card X)
    (huniq : ∀ u ∈ S, CrossAdj p v u → u = pv)
    (hexp : ∀ X : Finset Rel, X ⊆ S.erase v → pv ∈ X → p.card X ≤ p.card (insert v X))
    (hlam : ∀ U : Finset Rel, v ∈ U → pv ∈ U → lam ≤ p.card U)
    {t : JoinTree Rel} (hsub : t.leafSet ⊆ S) (hnd : t.leaves.Nodup) (hnc : NoCrossProducts p t)
    (hv : v ∈ t.leafSet) (hsize : 2 ≤ t.leafSet.card) : DeletionResult p v pv lam t := by
  induction t with
  | leaf w => simp at hsize
  | join l r ihl ihr =>
    obtain ⟨hl, hr, _, hd, hc, _, _⟩ := joinChildren (show On p (l.join r).leafSet (l.join r) from
      ⟨rfl, hnd, hnc⟩)
    rw [JoinTree.leafSet_join] at hsub hv
    rcases Finset.mem_union.mp hv with hvl | hvr
    · exact deleteLeaf_join_of_mem hcard huniq hexp hlam false hsub hl hr hd hc hvl
        (ihl (Finset.subset_union_left.trans hsub) hl.2.1 hl.2.2 hvl)
    · exact deleteLeaf_join_of_mem hcard huniq hexp hlam true ((Finset.union_comm l.leafSet r.leafSet) ▸ hsub)
        hr hl hd.symm (reverseCross hc) hvr
        (ihr (Finset.subset_union_right.trans hsub) hr.2.1 hr.2.2 hvr)

/-- Deleting an expanding leaf preserves validity and gives both the excess-cost
    and edge-surplus inequalities. -/
theorem deleteLeaf_spec {p : Problem Rel} {S : Finset Rel} {v pv : Rel} {lam_vp : Rat}
    (hcard : ∀ X, 0 ≤ p.card X)
    (huniq : ∀ u ∈ S, CrossAdj p v u → u = pv)
    (hexp : ∀ X : Finset Rel, X ⊆ S.erase v → pv ∈ X → p.card X ≤ p.card (insert v X))
    (hlam : ∀ U : Finset Rel, v ∈ U → pv ∈ U → lam_vp ≤ p.card U)
    {t : JoinTree Rel} (hsub : t.leafSet ⊆ S) (hnd : t.leaves.Nodup) (hnc : NoCrossProducts p t)
    (hv_mem : v ∈ t.leafSet) (hcard2 : 2 ≤ t.leafSet.card) :
    ∃ t', deleteLeaf v t = some t' ∧
      On p (t.leafSet.erase v) t' ∧
      p.card t.leafSet + COut p t' ≤ p.card (t.leafSet.erase v) + COut p t ∧
      COut p t' + lam_vp ≤ COut p t := by
  obtain ⟨t', hdel, ht', _, hEx, hLam⟩ :=
    deleteLeaf_with_neighbor hcard huniq hexp hlam hsub hnd hnc hv_mem hcard2
  exact ⟨t', hdel, ht', hEx, hLam⟩

/-- **Theorem C1 (Expanding-Leaf Excess-Cost Monotonicity)**:
    Any certified lower bound `b` on `S \ {v}` transfers unconditionally to `S` as
    `C(S) + b - C(S \ {v})`, valid even under arbitrary cardinality floors. -/
theorem expandingLeafExcessMonotone {p : Problem Rel} {S : Finset Rel} {v pv : Rel} {b : Rat}
    (hcard : ∀ X, 0 ≤ p.card X)
    (hv : v ∈ S) (hsize : 2 ≤ S.card)
    (huniq : ∀ u ∈ S, CrossAdj p v u → u = pv)
    (hexp : ∀ X : Finset Rel, X ⊆ S.erase v → pv ∈ X → p.card X ≤ p.card (insert v X))
    (hlow : Lower p (S.erase v) b) :
    Lower p S (p.card S + b - p.card (S.erase v)) := by
  intro t ht
  obtain ⟨t', _, ht'On, ht'Ex, _⟩ :=
    deleteLeaf_spec (lam_vp := 0) hcard huniq hexp (fun U _ _ => hcard U)
      (ht.1 ▸ Finset.Subset.refl S) ht.2.1 ht.2.2 (ht.1.symm ▸ hv) (ht.1.symm ▸ hsize)
  rw [ht.1] at ht'On ht'Ex
  have hbt := hlow t' ht'On
  linarith

/-- **Theorem C2 (Expanding-Leaf Edge-Surplus Monotonicity)**:
    Any certified lower bound `b` on `S \ {v}` transfers unconditionally to `S` as
    `b + λ({v, pv})`, valid even under arbitrary cardinality floors. -/
theorem expandingLeafLamMonotone {p : Problem Rel} {S : Finset Rel} {v pv : Rel} {b lam_vp : Rat}
    (hcard : ∀ X, 0 ≤ p.card X)
    (hv : v ∈ S) (hsize : 2 ≤ S.card)
    (huniq : ∀ u ∈ S, CrossAdj p v u → u = pv)
    (hexp : ∀ X : Finset Rel, X ⊆ S.erase v → pv ∈ X → p.card X ≤ p.card (insert v X))
    (hlam : ∀ U : Finset Rel, v ∈ U → pv ∈ U → lam_vp ≤ p.card U)
    (hlow : Lower p (S.erase v) b) :
    Lower p S (b + lam_vp) := by
  intro t ht
  obtain ⟨t', _, ht'On, _, ht'Lam⟩ :=
    deleteLeaf_spec hcard huniq hexp hlam
      (ht.1 ▸ Finset.Subset.refl S) ht.2.1 ht.2.2 (ht.1.symm ▸ hv) (ht.1.symm ▸ hsize)
  rw [ht.1] at ht'On
  have hbt := hlow t' ht'On
  linarith

/-- **Theorem C3 (Iterated Expanding-Kernel Telescoping)**:
    Inductive certificate that iteratively stripping a sequence of expanding leaves from `S`
    down to a kernel `K` transfers `Lower p K b` to BOTH `C(S) + b - C(K)` and `b + sum_lam`. -/
inductive ExpandingKernelTrace (p : Problem Rel) : Finset Rel → Finset Rel → Rat → Prop where
  | refl (K : Finset Rel) : ExpandingKernelTrace p K K 0
  | step {S K : Finset Rel} {v pv : Rel} {lam_vp acc : Rat}
      (hv : v ∈ S) (hsize : 2 ≤ S.card)
      (huniq : ∀ u ∈ S, CrossAdj p v u → u = pv)
      (hexp : ∀ X : Finset Rel, X ⊆ S.erase v → pv ∈ X → p.card X ≤ p.card (insert v X))
      (hlam : ∀ U : Finset Rel, v ∈ U → pv ∈ U → lam_vp ≤ p.card U)
      (hrest : ExpandingKernelTrace p (S.erase v) K acc) :
      ExpandingKernelTrace p S K (lam_vp + acc)

theorem expandingKernelLower {p : Problem Rel} {S K : Finset Rel} {b sum_lam : Rat}
    (hcard : ∀ X, 0 ≤ p.card X)
    (htrace : ExpandingKernelTrace p S K sum_lam)
    (hlow : Lower p K b) :
    Lower p S (max (p.card S + b - p.card K) (b + sum_lam)) := by
  have hboth : Lower p S (p.card S + b - p.card K) ∧ Lower p S (b + sum_lam) := by
    induction htrace with
    | refl K =>
        refine ⟨?_, ?_⟩
        · intro t ht; have := hlow t ht; linarith
        · intro t ht; have := hlow t ht; linarith
    | @step S' K v pv lam_vp acc hv hsize huniq hexp hlam _ ih =>
        obtain ⟨ihEx, ihLam⟩ := ih hlow
        refine ⟨?_, ?_⟩
        · have h1 := expandingLeafExcessMonotone hcard hv hsize huniq hexp ihEx
          intro t ht; have := h1 t ht; linarith
        · have h2 := expandingLeafLamMonotone hcard hv hsize huniq hexp hlam ihLam
          intro t ht; have := h2 t ht; linarith
  intro t ht
  exact max_le (hboth.1 t ht) (hboth.2 t ht)

end LeafDeletion

end JoinOrder.Contraction
