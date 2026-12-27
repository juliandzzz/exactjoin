import JoinOrderNext.BottleneckBasic
import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Rooted radius-two trees and private operands

The parent map is the input certificate of radius at most two. The problem may
encode edges in either direction. On a hub path the other child is either a
private star or a single outer leaf. This follows from `On`, not from a
restriction on the shape or the orientation of the submitted binary tree.
-/

namespace JoinOrder.Bottleneck.Radius

open Finset QueryGraph

variable {V : Type*}

/-- The vertex and undirected edge labels are arbitrary signed additive logs. -/
structure Tree (V : Type*) where
  hub : V
  parent : V → V
  depth : ∀ v, parent (parent v) = hub
  vertex : V → ℤ
  edge : Finset V → ℤ

namespace Tree

variable (d : Tree V)

@[simp] theorem fixed : d.parent d.hub = d.hub := by
  simpa only [d.depth d.hub] using d.depth (d.parent d.hub)

theorem ne_parent {x : V} (hx : x ≠ d.hub) : x ≠ d.parent x := by
  intro he
  exact hx (he.trans ((congrArg d.parent he).trans (d.depth x)))

variable [DecidableEq V]

/-- Increment on attaching a vertex to its parent, with no self-edge at the hub. -/
def inc (x : V) := d.vertex x + if x ≠ d.hub then d.edge {x, d.parent x} else 0

@[simp] theorem inc_hub : d.inc d.hub = d.vertex d.hub := by simp [inc]

def weight (S : Finset V) : ℤ :=
  ∑ x ∈ S, (d.vertex x + if x ≠ d.hub ∧ d.parent x ∈ S then d.edge {x, d.parent x} else 0)

/-- Hub-containing connected support. -/
def Closed (S : Finset V) : Prop :=
  d.hub ∈ S ∧ ∀ x ∈ S, d.parent x ∈ S

/-- Connected support away from the hub, oriented towards its nearest vertex. -/
structure Star (x : V) (S : Finset V) : Prop where
  center : x ∈ S
  away : d.hub ∉ S
  top : d.parent x ∉ S
  spokes : ∀ v ∈ S, v ≠ x → d.parent v = x

/-- The first private edge is charged even if the center by itself exceeds `B`. -/
def Start (B : ℤ) (x : V) (S : Finset V) : Prop :=
  S = {x} ∨ ∃ v ∈ S, v ≠ x ∧ d.vertex x + d.inc v ≤ B

instance (B : ℤ) (x : V) (S : Finset V) : Decidable (d.Start B x S) := by
  unfold Start
  infer_instance

variable {d} {x y : V} {S T U : Finset V} {B : ℤ}

theorem Closed.weight_eq (h : d.Closed S) : d.weight S = ∑ v ∈ S, d.inc v := by
  apply sum_congr rfl
  intro v hv
  simp only [inc, h.2 v hv, and_true]

theorem Star.weight_eq (h : d.Star x S) :
    d.weight S = d.vertex x + ∑ v ∈ S.erase x, d.inc v := by
  rw [weight, ← add_sum_erase _ _ h.center]
  simp only [h.top, and_false, ite_false, add_zero]
  congr 1
  apply sum_congr rfl
  intro v hv
  obtain ⟨hne, hv⟩ := mem_erase.mp hv
  simp only [inc, h.spokes v hv hne, h.center, and_true]

omit [DecidableEq V] in
theorem Star.restrict (h : d.Star x S) (hx : x ∈ T) (ht : T ⊆ S) : d.Star x T :=
  ⟨hx, fun hv => h.away (ht hv), fun hv => h.top (ht hv),
    fun v hv => h.spokes v (ht hv)⟩

theorem Star.outer (h : d.Star x S) (hx : d.parent x ≠ d.hub) : S = {x} := by
  ext v
  rw [mem_singleton]
  refine ⟨fun hv => ?_, fun e => e.symm ▸ h.center⟩
  by_contra hn
  exact hx (by rw [← h.spokes v hv hn, d.depth])

theorem Star.unique (h : d.Star x S) (hy : y ∈ S) (hp : d.parent y ∉ S) : y = x := by
  by_contra hn
  exact hp ((h.spokes y hy hn).symm ▸ h.center)

theorem Star.attach (h : d.Star x S) (ht : d.Closed T) (hf : d.parent x ∈ T) :
    d.Closed (S ∪ T) := by
  refine ⟨mem_union_right _ ht.1, ?_⟩
  intro v hv
  rcases mem_union.mp hv with hv | hv
  · by_cases hvx : v = x
    · exact mem_union_right _ (hvx.symm ▸ hf)
    · exact mem_union_left _ ((h.spokes v hv hvx).symm ▸ h.center)
  · exact mem_union_right _ (ht.2 v hv)

variable [Fintype V]

/-- Adjacency of distinct vertices is precisely the parent relation, symmetrized. -/
def Models (d : Tree V) (p : Problem V) : Prop :=
  ∀ x y, x ≠ y → (CrossAdj p x y ↔ d.parent x = y ∨ d.parent y = x)

variable {p : Problem V}

/-- Taking the parent map as input loses no tree instances: an actual graph
of radius at most two admits the certificate for arbitrary edge and vertex
labels. The parent edges connect every vertex to a center, so minimal
connectivity rules out any extra edge. -/
theorem exists_models (p : Problem V) (ht : (queryGraph p).IsTree)
    (hr : (queryGraph p).radius ≤ 2) (α : V → ℤ) (β : Finset V → ℤ) :
    ∃ d : Tree V, d.Models p ∧ d.vertex = α ∧ d.edge = β := by
  classical
  let G := queryGraph p
  have : Nonempty V := ht.connected.nonempty
  obtain ⟨h, hh⟩ := SimpleGraph.exists_eccent_eq_radius (G := G)
  have hpar (x : V) : ∃ y, ((x = h ∨ G.Adj h x) → y = h) ∧
      (x ≠ h → G.Adj x y) ∧ (y = h ∨ G.Adj h y) := by
    by_cases hn : x = h ∨ G.Adj h x
    · exact ⟨h, fun _ => rfl, fun hx => (hn.resolve_left hx).symm, .inl rfl⟩
    have he : G.edist h x = 2 := by
      apply le_antisymm (SimpleGraph.edist_le_eccent.trans (hh.le.trans hr))
      by_contra! hlt
      have hle : G.edist h x ≤ 1 := (ENat.lt_add_one_iff (by simp : (1 : ℕ∞) ≠ ⊤)).mp hlt
      exact hn ((SimpleGraph.edist_le_one_iff_adj_or_eq.mp hle).symm.imp_left Eq.symm)
    obtain ⟨y, hy, hx⟩ := (SimpleGraph.edist_eq_two_iff.mp he).2.2
    exact ⟨y, fun ha => (hn ha).elim, fun _ => hx, .inr hy⟩
  choose f hf using hpar
  have depth : ∀ v, f (f v) = h := fun v => (hf _).1 (hf v).2.2
  let P : SimpleGraph V := {
    Adj := fun x y => x ≠ y ∧ (f x = y ∨ f y = x)
    symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.symm⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hop (v : V) : P.Reachable v (f v) := by
    by_cases hv : v = f v
    · exact hv ▸ SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable (show P.Adj v (f v) from ⟨hv, .inl rfl⟩)
  have reach (v : V) : P.Reachable v h := by
    simpa only [depth] using (hop v).trans (hop (f v))
  have conn : P.Connected := ⟨fun v w => (reach v).trans (reach w).symm⟩
  have liftEdge (v w : V) (hne : v ≠ w) (he : f v = w) : G.Adj v w := by
    have hv : v ≠ h := fun e => hne (e.trans (((hf v).1 (.inl e)).symm.trans he))
    exact he ▸ (hf v).2.1 hv
  have sub : P ≤ G := by
    intro v w ha
    rcases ha.2 with he | he
    · exact liftEdge _ _ ha.1 he
    · exact (liftEdge _ _ (Ne.symm ha.1) he).symm
  have su : G ≤ P := (SimpleGraph.isTree_iff_minimal_connected.mp ht).le_of_le conn sub
  exact ⟨⟨h, f, depth, α, β⟩, fun x y hn =>
    ⟨fun ha => (su (show G.Adj x y from ⟨hn, ha⟩)).2,
     fun ha => (sub (show P.Adj x y from ⟨hn, ha⟩)).2⟩, rfl, rfl⟩

/-- The computable per-vertex sum counts each internal undirected edge once. -/
theorem Models.weight_eq (hp : d.Models p) (S : Finset V) :
    d.weight S = logWeight p d.vertex d.edge S := by
  rw [weight, sum_add_distrib, ← sum_filter, logWeight]
  congr 1
  apply sum_bij (fun v _ => {v, d.parent v})
  · intro v hv
    obtain ⟨hv, hn, hf⟩ := mem_filter.mp hv
    have hne := d.ne_parent hn
    refine mem_filter.mpr ⟨mem_queryEdges.mpr ⟨v, _, hne, (hp _ _ hne).mpr (.inl rfl), rfl⟩, ?_⟩
    exact insert_subset_iff.mpr ⟨hv, singleton_subset_iff.mpr hf⟩
  · intro v hv w hw he
    have ha : v ∈ ({w, d.parent w} : Finset V) := he ▸ mem_insert_self _ _
    have hb : w ∈ ({v, d.parent v} : Finset V) := he.symm ▸ mem_insert_self _ _
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with e | e
    · exact e
    rcases hb with f | f
    · exact f.symm
    exact False.elim ((mem_filter.mp hv).2.1 (e.trans ((congrArg d.parent f).trans (d.depth v))))
  · intro e he
    obtain ⟨hm, hs⟩ := mem_filter.mp he
    obtain ⟨v, w, hn, ha, rfl⟩ := mem_queryEdges.mp hm
    have hv := hs (mem_insert_self _ _)
    have hw := hs (mem_insert_of_mem (mem_singleton_self _))
    rcases (hp _ _ hn).mp ha with he | he
    · have h : v ≠ d.hub := by rintro rfl; exact hn (d.fixed.symm.trans he)
      exact ⟨v, mem_filter.mpr ⟨hv, h, he.symm ▸ hw⟩, by rw [he]⟩
    · have h : w ≠ d.hub := by rintro rfl; exact hn (he.symm.trans d.fixed)
      exact ⟨w, mem_filter.mpr ⟨hw, h, he.symm ▸ hv⟩, by rw [he, pair_comm]⟩
  · intros; rfl

def Realized (d : Tree V) (p : Problem V) (B : ℤ) (S : Finset V) : Prop :=
  ∃ t, On p S t ∧ Within d.weight B t

theorem singleton (x : V) : d.Realized p B {x} :=
  ⟨.leaf x, ⟨by simp, by simp, trivial⟩, trivial⟩

theorem Realized.cap (h : d.Realized p B S) (hne : S ≠ {x}) (hx : x ∈ S) :
    d.weight S ≤ B := by
  obtain ⟨t, ⟨rfl, _⟩, ht⟩ := h
  cases t with
  | leaf v =>
    simp only [JoinTree.leafSet_leaf, mem_singleton] at hx
    exact (hne (by simp [hx])).elim
  | join => exact ht.1

theorem Models.join_on (hp : d.Models p) {l r : JoinTree V} (hs : On p S l) (ht : On p T r)
    (hd : Disjoint S T) (hx : x ∈ S) (hf : d.parent x ∈ T) : On p (S ∪ T) (.join l r) := by
  obtain ⟨rfl, hl, nl⟩ := hs
  obtain ⟨rfl, hr, nr⟩ := ht
  have hne : x ≠ d.parent x := fun e => disjoint_left.mp hd hx (e.symm ▸ hf)
  refine ⟨by simp, List.nodup_append.mpr ⟨hl, hr, ?_⟩,
    ⟨⟨x, hx, _, hf, (hp _ _ hne).mpr (.inl rfl)⟩, nl, nr⟩⟩
  rintro a ha _ hb rfl
  exact disjoint_left.mp hd (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)

theorem Models.combine (hp : d.Models p) (hs : d.Realized p B S) (ht : d.Realized p B T)
    (hd : Disjoint S T) (hx : x ∈ S) (hf : d.parent x ∈ T) (hc : d.weight (S ∪ T) ≤ B) :
    d.Realized p B (S ∪ T) := by
  obtain ⟨l, hl, wl⟩ := hs
  obtain ⟨r, hr, wr⟩ := ht
  have hj := hp.join_on hl hr hd hx hf
  exact ⟨.join l r, hj, by rw [hj.1]; exact hc, wl, wr⟩

/-- Fill the interval by singleton appends; each new vertex is already exposed. -/
private theorem fill (hp : d.Models p) (hs : d.Realized p B S) (hst : S ⊆ T)
    (hf : ∀ v ∈ T, v ∉ S → d.parent v ∈ S)
    (hc : ∀ Y, S ⊂ Y → Y ⊆ T → d.weight Y ≤ B) : d.Realized p B T := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h : T ⊆ S
    · exact Subset.antisymm h hst ▸ hs
    obtain ⟨v, hv, hn⟩ := Set.not_subset.mp h
    change v ∈ T at hv
    have hst' : S ⊆ T.erase v := by
      intro w hw
      exact mem_erase.mpr ⟨by rintro rfl; contradiction, hst hw⟩
    have hr := ih _ (erase_ssubset hv) hst'
      (fun x hx => hf x (mem_of_mem_erase hx))
      (fun Y hY ht => hc Y hY (ht.trans (erase_subset _ _)))
    have he : {v} ∪ T.erase v = T := by simp [hv]
    have hcap : d.weight ({v} ∪ T.erase v) ≤ B := by rw [he]; exact hc T ⟨hst, h⟩ Subset.rfl
    simpa only [he] using hp.combine (singleton v) hr (by simp) (mem_singleton_self v)
      (hst' (hf v hv hn)) hcap

/-- Between two affordable endpoints, do the negative increments first. -/
theorem Models.fill_signed (hp : d.Models p) (hs : d.Realized p B S) (hst : S ⊆ T)
    (hf : ∀ v ∈ T, v ∉ S → d.parent v ∈ S) (hsB : d.weight S ≤ B) (htB : d.weight T ≤ B)
    (k : ℤ) (he : ∀ Y, S ⊆ Y → Y ⊆ T → d.weight Y = k + ∑ v ∈ Y, d.inc v) :
    d.Realized p B T := by
  let M := S ∪ T.filter (fun v => d.inc v < 0)
  have hsm : S ⊆ M := subset_union_left
  have hmt : M ⊆ T := union_subset hst (filter_subset _ _)
  rw [he S Subset.rfl hst] at hsB
  rw [he T hst Subset.rfl] at htB
  have hm : d.Realized p B M := by
    apply fill hp hs hsm (fun v hv => hf v (hmt hv))
    intro Y hY hy
    rw [he Y hY.1 (hy.trans hmt)]
    apply le_trans _ hsB
    apply add_le_add_right
    apply sum_le_sum_of_subset_of_nonpos hY.1
    intro v hv hn
    exact (mem_filter.mp ((mem_union.mp (hy hv)).resolve_left hn)).2.le
  apply fill hp hm hmt (fun v hv hn => hsm (hf v hv (fun h => hn (hsm h))))
  intro Y hY hy
  rw [he Y (hsm.trans hY.1) hy]
  apply le_trans _ htB
  apply add_le_add_right
  apply sum_le_sum_of_subset_of_nonneg hy
  intro v hv hn
  exact le_of_not_gt fun h => hn (hY.1 (mem_union_right _ (mem_filter.mpr ⟨hv, h⟩)))

theorem Models.realize_star (hp : d.Models p) (h : d.Star x S) (hs : d.Start B x S)
    (hc : S ≠ {x} → d.weight S ≤ B) : d.Realized p B S := by
  rcases hs with rfl | ⟨v, hv, hn, hb⟩
  · exact singleton x
  have hst : ({v, x} : Finset V) ⊆ S :=
    insert_subset_iff.mpr ⟨hv, singleton_subset_iff.mpr h.center⟩
  have hwt : d.weight {v, x} ≤ B := by
    rw [(h.restrict (show x ∈ ({v,x} : Finset V) by simp) hst).weight_eq]
    simpa [hn] using hb
  have hs : d.Realized p B {v, x} := by
    simpa using hp.combine (singleton v) (singleton x) (by simp [hn]) (mem_singleton_self v)
      (by simp [h.spokes v hv hn]) (by simpa using hwt)
  have hnS : S ≠ {x} := fun e => hn (mem_singleton.mp (e ▸ hv))
  apply hp.fill_signed hs hst _ hwt (hc hnS) (d.vertex x - d.inc x)
  · intro Y hY hy
    have hx : x ∈ Y := hY (by simp)
    rw [(h.restrict hx hy).weight_eq, ← add_sum_erase _ _ hx]
    omega
  · intro w hw hw'
    rw [h.spokes w hw (by rintro rfl; exact hw' (by simp))]
    simp

/-- Induction invariant for arbitrary plans. Off the hub, a nonsingleton plan
must have started at a feasible private edge. -/
def Normal (d : Tree V) (B : ℤ) (C : Finset V → Prop) (S : Finset V) : Prop :=
  (d.Closed S ∧ C S) ∨ ∃ x, d.Star x S ∧ d.Start B x S

variable {C : Finset V → Prop}

omit [Fintype V] in
theorem Normal.below (h : d.Normal B C S) (hx : x ∈ S) (hf : d.parent x ∉ S) :
    d.Star x S ∧ d.Start B x S := by
  rcases h with ⟨h, _⟩ | ⟨u, hu, hs⟩
  · exact (hf (h.2 _ hx)).elim
  · rwa [hu.unique hx hf, and_iff_right hu]

omit [Fintype V] in
private theorem attach (step : ∀ {x S T}, d.Star x S → d.Start B x S → d.Closed T → C T →
    d.parent x ∈ T → Disjoint S T → d.weight (S ∪ T) ≤ B → C (S ∪ T))
    (hs : d.Normal B C S) (ht : d.Normal B C T) (hx : x ∈ S) (hf : d.parent x ∈ T)
    (hd : Disjoint S T) (hc : d.weight (S ∪ T) ≤ B) : d.Normal B C (S ∪ T) := by
  obtain ⟨h, hs⟩ := hs.below hx (disjoint_right.mp hd hf)
  rcases ht with ⟨ht, ht'⟩ | ⟨u, hu, hstart⟩
  · exact .inl ⟨h.attach ht hf, step h hs ht ht' hf hd hc⟩
  · have he : d.parent x = u := hu.unique hf (by rw [d.depth]; exact hu.away)
    have hun : u ≠ d.hub := fun e => hu.away (e ▸ hu.center)
    have hn : x ≠ u := fun e => disjoint_left.mp hd hx (e.symm ▸ hu.center)
    have hup : d.parent u = d.hub := by rw [← he, d.depth]
    have haw : d.hub ∉ S ∪ T := by simp [h.away, hu.away]
    have hst : d.Star u (S ∪ T) := by
      refine ⟨mem_union_right _ hu.center, haw, by rw [hup]; exact haw, ?_⟩
      intro v hv hvu
      rcases mem_union.mp hv with hv | hv
      · rw [h.outer (he ▸ hun), mem_singleton] at hv
        exact hv ▸ he
      · exact hu.spokes v hv hvu
    refine .inr ⟨u, hst, .inr ?_⟩
    rcases hstart with rfl | ⟨v, hv, hne, hb⟩
    · refine ⟨x, mem_union_left _ hx, hn, ?_⟩
      rw [hst.weight_eq, h.outer (he ▸ hun)] at hc
      simpa [hn] using hc
    · exact ⟨v, mem_union_right _ hv, hne, hb⟩

/-- Structural induction down the hub path, admitting both join orientations,
all private subtrees, and arbitrary interleavings of exposed leaves. -/
theorem Models.hub_induction (hp : d.Models p) (h : d.Realized p B U) (base : C {d.hub})
    (step : ∀ {x S T}, d.Star x S → d.Start B x S → d.Closed T → C T →
      d.parent x ∈ T → Disjoint S T → d.weight (S ∪ T) ≤ B → C (S ∪ T)) :
    d.Normal B C U := by
  obtain ⟨t, ⟨rfl, hn, nc⟩, hw⟩ := h
  induction t with
  | leaf x =>
    rw [JoinTree.leafSet_leaf]
    by_cases hx : x = d.hub
    · subst x; exact .inl ⟨by simp [Closed], base⟩
    · exact .inr ⟨x, ⟨by simp, by simp [Ne.symm hx], by simp [(d.ne_parent hx).symm],
        by simp⟩, .inl rfl⟩
  | join l r il ir =>
    obtain ⟨⟨x, hx, y, hy, ha⟩, hl, hr⟩ := nc
    obtain ⟨hc, wl, wr⟩ := hw
    have hd := children_leafSets_disjoint l r hn
    obtain ⟨nl, nr, _⟩ := List.nodup_append.mp hn
    rw [JoinTree.leafSet_join] at hc ⊢
    have hne : x ≠ y := fun e => disjoint_left.mp hd hx (e.symm ▸ hy)
    rcases (hp _ _ hne).mp ha with he | he
    · exact attach step (il wl nl hl) (ir wr nr hr) hx (he.symm ▸ hy) hd hc
    · rw [union_comm] at hc ⊢
      exact attach step (ir wr nr hr) (il wl nl hl) hy (he.symm ▸ hx) hd.symm hc

theorem Models.classify (hp : d.Models p) (h : d.Realized p B S) :
    d.Normal B (fun _ => True) S :=
  hp.hub_induction h trivial (by intros; trivial)

/-- A private star is feasible precisely when one edge can start it and the
endpoint fits. No sign condition or singleton bound is needed. -/
theorem Models.star_iff (hp : d.Models p) (h : d.Star x S) :
    d.Realized p B S ↔ d.Start B x S ∧ (S ≠ {x} → d.weight S ≤ B) :=
  ⟨fun hs => ⟨((hp.classify hs).below h.center h.top).2, fun hn => hs.cap hn h.center⟩,
   fun hs => hp.realize_star h hs.1 hs.2⟩

end Tree

end JoinOrder.Bottleneck.Radius
