import JoinOrderNext.TreeClsMTCore
import JoinOrderNext.TreeClsMTState

/-!
# The dummy budget of a proper oriented state

The state masks live in `V`, whereas the core graph forgets pendants entirely.
Every active nonterminal has its parent in `W`: neither an isolated dummy nor
a pendant can be this parent. Ascending these edges connects `W` to the terminal.
-/

namespace JoinOrder.TreeClsMT

open Finset JoinTree

variable {V : Type*} [DecidableEq V] {G : Rooted V} {s : State V} {t : JoinTree V}

abbrev Rooted.CoreV (G : Rooted V) := {v : V // v ∉ G.pend}

/-- The undirected parent graph on nonpendants, without the root self-loop. -/
def Rooted.coreGraph (G : Rooted V) : SimpleGraph G.CoreV where
  Adj i j := (G.par i.val = j.val ∨ G.par j.val = i.val) ∧ i.val ≠ j.val
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

instance (G : Rooted V) : DecidableRel G.coreGraph.Adj := by
  intro i j
  change Decidable ((G.par i.val = j.val ∨ G.par j.val = i.val) ∧ i.val ≠ j.val)
  infer_instance

/-- Leaf-count hypothesis on the *core*, not the full parent graph. -/
structure CoreBound [Fintype V] (G : Rooted V) (c : ℕ) : Prop where
  tree : G.coreGraph.IsTree
  two_le : 2 ≤ c
  leaves : (univ.filter fun v => G.coreGraph.degree v = 1).card ≤ c

def State.coreW (s : State V) (G : Rooted V) : Finset G.CoreV :=
  (s.W G).subtype fun v => v ∉ G.pend

def State.coreJ (s : State V) (G : Rooted V) : Finset G.CoreV :=
  s.J.subtype fun v => v ∉ G.pend

theorem State.Proper.card_coreJ (hs : s.Proper G) : (s.coreJ G).card = s.J.card := by
  rw [State.coreJ, card_subtype, filter_true_of_mem]
  exact fun _ hj => disjoint_left.mp hs.disj hj

private theorem parent_step (hs : s.Proper G) (ht : Oriented G t) (ha : apex t = s.t)
    (hl : t.leafSet = s.S) {i : G.CoreV} (hi : i.val ∈ s.S) (hne : i.val ≠ s.t) :
    ∃ p ∈ s.coreW G, p.val = G.par i.val ∧ G.coreGraph.Adj p i ∧
      (G.cone i.val).card < (G.cone p.val).card := by
  have hleaf : i.val ∈ t.leafSet := hl.symm ▸ hi
  have hroot : i.val ≠ G.root := by
    intro h
    apply hne
    rw [← ha]
    exact G.anti (by rw [h]; exact G.all _) (ht.cone hleaf)
  have hout := G.parent i.val hroot
  have hdiff := ne_of_mem_of_not_mem (G.self i.val) hout
  have hchild := (G.cut (G.par i.val) i.val hdiff).mp (G.self _)
  have hp : G.par i.val ∈ s.S := hl ▸ ht.closed hleaf (by rwa [ha])
  have hreal : G.par i.val ∉ s.J := fun hj => hdiff (hs.isolated _ hj _ hi hchild)
  have hcore : G.par i.val ∉ G.pend := by
    intro h
    rw [G.leaf _ h] at hchild
    exact hdiff (mem_singleton.mp hchild)
  refine ⟨⟨G.par i.val, hcore⟩, mem_subtype.mpr ?_, rfl, ⟨Or.inr rfl, hdiff.symm⟩, ?_⟩
  · exact mem_sdiff.mpr ⟨hp, fun h => (mem_union.mp h).elim hreal hcore⟩
  · exact card_lt_card ⟨G.below hchild, fun h => hout (h (G.self _))⟩

/-- Ascend from an unreachable vertex with largest cone. Its parent would be an
unreachable core vertex with a strictly larger cone. -/
theorem State.Proper.core_connected (hs : s.Proper G) (ht : Oriented G t) (ha : apex t = s.t)
    (hl : t.leafSet = s.S) : Core.Connected G.coreGraph (s.coreW G) := by
  classical
  let A := (s.coreW G : Set G.CoreV)
  let H := G.coreGraph.induce A
  have hterm : s.t ∈ s.W G :=
    mem_sdiff.mpr ⟨hs.term, fun h => (mem_union.mp h).elim hs.sep hs.core⟩
  let z : A := ⟨⟨s.t, hs.core⟩, mem_subtype.mpr hterm⟩
  refine (SimpleGraph.connected_iff_exists_forall_reachable H).mpr ⟨z, ?_⟩
  intro w
  by_contra hn
  let bad := univ.filter fun v : A => ¬H.Reachable z v
  obtain ⟨x, hx, hmax⟩ := bad.exists_max_image (fun v => (G.cone v.val.val).card)
    ⟨w, mem_filter.mpr ⟨mem_univ _, hn⟩⟩
  have hun : ¬H.Reachable z x := (mem_filter.mp hx).2
  have hne : x.val.val ≠ s.t := fun h =>
    hun ((show z = x from Subtype.ext (Subtype.ext h.symm)) ▸ SimpleGraph.Reachable.rfl)
  have hmem : x.val.val ∈ s.W G := mem_subtype.mp x.property
  obtain ⟨p, hp, _, he, hlt⟩ := parent_step hs ht ha hl (i := x.val) (mem_sdiff.mp hmem).1 hne
  let y : A := ⟨p, hp⟩
  have hedge : H.Adj y x := he
  have hy : y ∈ bad :=
    mem_filter.mpr ⟨mem_univ _, fun h => hun (h.trans hedge.reachable)⟩
  exact hlt.not_ge (hmax y hy)

variable [Fintype V] {c : ℕ}

/-- A dummy is the outside child of an actual crossing, not merely an adjacent label. -/
theorem State.Proper.dummy_boundary (hs : s.Proper G) (ht : Oriented G t) (ha : apex t = s.t)
    (hl : t.leafSet = s.S) {j : G.CoreV} (hj : j ∈ s.coreJ G) :
    ∃ p : G.CoreV, p.val = G.par j.val ∧ (p, j) ∈ Core.boundary G.coreGraph (s.coreW G) := by
  have hJ : j.val ∈ s.J := mem_subtype.mp hj
  obtain ⟨p, hp, he, hadj, _⟩ := parent_step hs ht ha hl (i := j) (hs.sub hJ)
    (ne_of_mem_of_not_mem hJ hs.sep)
  refine ⟨p, he, Core.mem_boundary.mpr ⟨hp, ?_, hadj⟩⟩
  intro hw
  have hmem : j.val ∈ s.W G := mem_subtype.mp hw
  exact (mem_sdiff.mp hmem).2 (mem_union_left _ hJ)

/-- Every proper state realized by an oriented join tree has at most `c` dummy ports. -/
theorem CoreBound.card_J (h : CoreBound G c) (hs : s.Proper G) (ht : Oriented G t)
    (ha : apex t = s.t) (hl : t.leafSet = s.S) : s.J.card ≤ c := by
  rw [← hs.card_coreJ]
  apply Core.card_J_le h.tree h.two_le h.leaves (hs.core_connected ht ha hl)
  intro j hj
  obtain ⟨p, _, hb⟩ := hs.dummy_boundary ht ha hl hj
  obtain ⟨hp, hout, hadj⟩ := Core.mem_boundary.mp hb
  exact ⟨hout, p, hp, hadj⟩

end JoinOrder.TreeClsMT
