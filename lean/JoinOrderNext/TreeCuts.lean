import JoinOrder.AlgebraComplete

/-! # Edge-labelled cuts of connected supports

Both projection and anchored peeling use the same lifting operation:
extend a residual split to the original support, retaining its bridge. -/

namespace JoinOrder.TreeCuts

open QueryGraph JoinTree AlgebraComplete Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {p : Problem V}
  {A B H X Y S : Finset V} {u v x y : V} {d : Factors p}

/-- Repricing a fixed query does not change admissibility. -/
theorem valid_iff {q : Problem V} (ha : p.Adj = q.Adj) (t : JoinTree V) :
    IsValidPlan p t ↔ IsValidPlan q t := by
  unfold IsValidPlan
  apply and_congr Iff.rfl
  induction t with
  | leaf => simp [NoCrossProducts]
  | join l r ihl ihr => simp only [NoCrossProducts, HasCrossingEdge, CrossAdj, ha, ihl, ihr]

/-- A legal cut with a specified crossing edge. -/
structure Cut (p : Problem V) (A B : Finset V) (u v : V) : Prop where
  left : ∃ t, On p A t
  right : ∃ t, On p B t
  dis : Disjoint A B
  fst : u ∈ A
  snd : v ∈ B
  link : CrossAdj p u v

theorem Cut.symm (h : Cut p A B u v) : Cut p B A v u :=
  ⟨h.right, h.left, h.dis.symm, h.snd, h.fst, h.link.symm⟩

theorem Cut.legal (h : Cut p A B u v) : Legal p (A ∪ B) A B :=
  ⟨rfl, h.dis, ⟨_, h.fst, _, h.snd, h.link⟩, h.left, h.right⟩

theorem Cut.whole (h : Cut p A B u v) : ∃ t, On p (A ∪ B) t := by
  obtain ⟨l, hl⟩ := h.left
  obtain ⟨r, hr⟩ := h.right
  exact ⟨_, glue h.legal hl hr⟩

theorem Cut.adj (h : Cut p A B u v) : (queryGraph p).Adj u v :=
  ⟨fun e => disjoint_left.mp h.dis h.fst (e ▸ h.snd), h.link⟩

theorem Cut.unique (h : Cut p A B u v) (hg : (queryGraph p).IsAcyclic)
    (hx : x ∈ A) (hy : y ∈ B) (ha : CrossAdj p x y) : x = u ∧ y = v := by
  obtain ⟨l, rfl, nl, cl⟩ := h.left
  obtain ⟨r, rfl, nr, cr⟩ := h.right
  exact connected_crossing_unique hg (connected_support nl cl) (connected_support nr cr)
    (disjoint_coe.mpr h.dis) h.fst h.snd h.adj hx hy
    ⟨fun e => disjoint_left.mp h.dis hx (e ▸ hy), ha⟩

theorem connectedOn (h : ∃ t, On p S t) : Connected p S := by
  obtain ⟨t, rfl, hn, hc⟩ := h
  exact connected_support hn hc

/-- Grow any connected seed, keeping the intermediate supports inside the target. -/
theorem grow {P : Finset V → Prop} (ha : Connected p A) (hs : Connected p S)
    (has : A ⊆ S) (base : P A)
    (step : ∀ ⦃X : Finset V⦄ ⦃u v : V⦄, A ⊆ X → X ⊂ S → Connected p X →
      u ∈ X → v ∉ X → (queryGraph p).Adj u v → P X → P (insert v X)) : P S := by
  let good := {X | A ⊆ X ∧ X ⊆ S ∧ Connected p X ∧ P X}
  obtain ⟨X, ⟨seedSub, inside, hc, hp⟩, hmax⟩ := (Set.toFinite good).exists_maximal
    ⟨A, Subset.rfl, has, ha, base⟩
  suffices X = S from this ▸ hp
  by_contra hne
  have hlt : X ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨inside, hne⟩
  obtain ⟨⟨a, ha⟩⟩ := hc.nonempty
  obtain ⟨b, hb, hbx⟩ := exists_of_ssubset hlt
  obtain ⟨w⟩ := hs.preconnected ⟨a, inside ha⟩ ⟨b, hb⟩
  obtain ⟨d, _, hin, hout⟩ := w.exists_boundary_dart {v | v.val ∈ X} ha hbx
  have hi : X ⊆ insert d.snd.val X := subset_insert _ _
  refine hout (hmax ⟨seedSub.trans hi, insert_subset d.snd.property inside, ?_,
    step seedSub hlt hc hin hout d.adj hp⟩ hi (mem_insert_self _ _))
  rw [← union_singleton]
  unfold Connected
  rw [coe_union]
  exact SimpleGraph.connected_induce_union hc.preconnected
    (connectedOn ⟨.leaf d.snd.val, rfl, by simp, trivial⟩).preconnected hin (by simp) d.adj

private theorem addVertex (h : ∃ t, On p S t) (hx : x ∈ S) (hy : y ∉ S)
    (hxy : CrossAdj p x y) : ∃ t, On p (insert y S) t := by
  rw [← union_singleton]
  exact Cut.whole (u := x) (v := y)
    ⟨h, ⟨.leaf y, rfl, by simp, trivial⟩, disjoint_singleton_right.mpr hy, hx, by simp, hxy⟩

theorem hasPlan (h : Connected p H) : ∃ t, On p H t := by
  obtain ⟨⟨a, ha⟩⟩ := h.nonempty
  have one : ∃ t, On p {a} t := ⟨.leaf a, rfl, by simp, trivial⟩
  exact grow (P := fun S => ∃ t, On p S t) (connectedOn one) h (singleton_subset_iff.mpr ha)
    one fun _ _ _ _ _ _ hx hy hxy ht => addVertex ht hx hy hxy.2

theorem fullPlan (h : (queryGraph p).Connected) : ∃ t, On p univ t := by
  apply hasPlan
  unfold Connected
  rw [coe_univ]
  exact (SimpleGraph.induceUnivIso _).connected_iff.mpr h

theorem Cut.extend (h : Cut p X Y x y) (hc : Connected p H) (hs : X ∪ Y ⊆ H) :
    ∃ L R, L ∪ R = H ∧ Cut p L R x y ∧ X ⊆ L ∧ Y ⊆ R := by
  refine grow (P := fun S => ∃ L R, L ∪ R = S ∧ Cut p L R x y ∧ X ⊆ L ∧ Y ⊆ R)
    (connectedOn h.whole) hc hs ⟨_, _, rfl, h, Subset.rfl, Subset.rfl⟩ ?_
  rintro T a b _ _ _ ha hb hab ⟨L, R, rfl, c, hl, hr⟩
  simp only [mem_union, not_or] at ha hb
  rcases ha with ha | ha
  · exact ⟨insert b L, R, insert_union ..,
      ⟨addVertex c.left ha hb.1 hab.2, c.right, disjoint_insert_left.mpr ⟨hb.2, c.dis⟩,
        mem_insert_of_mem c.fst, c.snd, c.link⟩, hl.trans (subset_insert ..), hr⟩
  · exact ⟨L, insert b R, union_insert ..,
      ⟨c.left, addVertex c.right ha hb.2 hab.2, disjoint_insert_right.mpr ⟨hb.1, c.dis⟩,
        c.fst, mem_insert_of_mem c.snd, c.link⟩, hl, hr.trans (subset_insert ..)⟩

theorem Cut.pair (c : Cut p A B u v) : Cut p {u} {v} u v :=
  ⟨⟨.leaf _, rfl, by simp, trivial⟩, ⟨.leaf _, rfl, by simp, trivial⟩,
    by simpa using c.adj.ne, by simp, by simp, c.link⟩

theorem Cut.bridge (c : Cut p A B u v) (hg : (queryGraph p).IsAcyclic) :
    Bridge (queryEdges p) A B {u,v} := by
  obtain ⟨l, rfl, nl, cl⟩ := c.left
  obtain ⟨r, rfl, nr, cr⟩ := c.right
  have ht := glue c.legal (show On p _ l from ⟨rfl, nl, cl⟩) ⟨rfl, nr, cr⟩
  obtain ⟨⟨e, he⟩, _⟩ := treeEdgeSplit_of_isAcyclic hg ht.2.1 ht.2.2
  have mem : {u, v} ∈ edgesIn (queryEdges p) (l.leafSet ∪ r.leafSet) := mem_filter.mpr
    ⟨mem_queryEdges.mpr ⟨_, _, c.adj.ne, c.link, rfl⟩, insert_subset_iff.mpr
      ⟨mem_union_left _ c.fst, singleton_subset_iff.mpr (mem_union_right _ c.snd)⟩⟩
  rw [he.2.2.2] at mem
  have eq : {u,v} = e := by
    rcases mem_insert.mp mem with eq | hm
    · exact eq
    rcases mem_union.mp hm with hm | hm
    · exact (disjoint_left.mp c.dis ((mem_filter.mp hm).2 (by simp)) c.snd).elim
    · exact (disjoint_left.mp c.dis c.fst ((mem_filter.mp hm).2 (by simp))).elim
  exact eq.symm ▸ he

theorem Cut.product (c : Cut p A B u v) (d : Factors p) (hz : d.floor = 0)
    (hg : (queryGraph p).IsAcyclic) :
    p.card (A ∪ B) = p.card A * p.card B * d.edge {u, v} := by
  have raw (T : Finset V) : p.card T = d.raw T := by
    rw [d.card_eq, hz, max_eq_right (d.raw_nn T)]
  obtain ⟨_, hnL, hnR, he⟩ := c.bridge hg
  rw [raw, raw A, raw B]
  unfold Factors.raw
  rw [he, prod_insert (by simp [hnL, hnR]), prod_union c.dis,
    prod_union (edgesIn_disjoint (fun _ hh => (queryEdges_card hh).ge) c.dis)]
  ring

end JoinOrder.TreeCuts
