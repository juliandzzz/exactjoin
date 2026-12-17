module

public import JoinOrderNext.TreeClsGraphMinor

@[expose] public section

/-!
# Structure of the one-round core

A path between retained vertices stays in the core. Each surviving arm at a vertex
extends by one edge in the original graph; uniqueness of tree paths keeps these
extensions disjoint. A leaf of the core must have lost at least one pendant neighbor.
-/

namespace JoinOrder.TreeClsGraph

open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem mem_coreVerts_iff {v : V} :
    v ∈ coreVerts G ↔ 2 < Fintype.card V ∧ 2 ≤ G.degree v := by
  unfold coreVerts
  split <;> simp_all [not_le]

@[simp] theorem coreVerts_eq_empty_of_card_le_two (h : Fintype.card V ≤ 2) :
    coreVerts G = ∅ := by
  simp [coreVerts, h]

theorem coreLeafCount_eq_zero_of_coreSize_le_one (h : coreSize G ≤ 1) :
    coreLeafCount G = 0 := by
  have : Subsingleton (Core G) := Fintype.card_le_one_iff_subsingleton.mp (by
    simpa [Core, coreSize] using h)
  simp [coreLeafCount]

theorem coreGraph_isTree [DecidableEq V] (ht : G.IsTree) (h : (coreVerts G).Nonempty) :
    (coreGraph G).IsTree := by
  refine ⟨(connected_iff _).mpr ⟨?_, h.to_subtype⟩, ht.isAcyclic.induce _⟩
  intro u v
  obtain ⟨p, hp⟩ := ht.connected.exists_isPath u.val v.val
  refine ⟨p.induce (coreVerts G : Set V) ?_⟩
  intro z hz
  by_cases hu : u.val = z
  · exact hu ▸ u.property
  by_cases hv : z = v.val
  · exact hv.symm ▸ v.property
  obtain ⟨q, r, rfl⟩ := Walk.mem_support_iff_exists_append.mp hz
  have hq : ¬ q.Nil := Walk.not_nil_of_ne hu
  have hr : ¬ r.Nil := Walk.not_nil_of_ne hv
  refine mem_coreVerts_iff.mpr ⟨(mem_coreVerts_iff.mp u.property).1, ?_⟩
  refine one_lt_card.mpr ⟨q.penultimate, (G.mem_neighborFinset _ _).mpr (q.adj_penultimate hq).symm,
    r.snd, (G.mem_neighborFinset _ _).mpr (r.adj_snd hr), ?_⟩
  exact hp.ne_of_mem_support_of_append (r.adj_snd hr).ne.symm
    (q.getVert_mem_support (q.length - 1)) (r.getVert_mem_support 1)

theorem pendantCount_pos_of_coreLeaf {v : Core G} (hv : (coreGraph G).degree v = 1) :
    0 < pendantCount G v := by
  obtain ⟨hcard, hdeg⟩ := mem_coreVerts_iff.mp v.property
  obtain ⟨u, _, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
  obtain ⟨w, hw, hne⟩ := exists_mem_ne (s := G.neighborFinset v.val) hdeg u.val
  have hadj := (G.mem_neighborFinset _ _).mp hw
  have hsmall : ¬ 2 ≤ G.degree w := by
    intro htwo
    have hmem : w ∈ coreVerts G := mem_coreVerts_iff.mpr ⟨hcard, htwo⟩
    exact hne (congrArg Subtype.val (hu ⟨w, hmem⟩ hadj))
  have hpos := hadj.degree_pos_right
  exact card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hadj, by omega⟩⟩

theorem coreLeafCount_le_pendantAnchorCount (G : SimpleGraph V) :
    coreLeafCount G ≤ pendantAnchorCount G := by
  apply card_le_card
  intro v hv
  exact mem_filter.mpr ⟨mem_univ _, pendantCount_pos_of_coreLeaf (mem_filter.mp hv).2⟩

theorem coreDegree_lt (ht : G.IsTree) {s : ℕ} (h : ¬ HasTopMinor (spider2 s) G)
    (v : Core G) : (coreGraph G).degree v < s := by
  by_contra! hs
  apply h
  obtain ⟨pick⟩ : Nonempty (Fin s ↪ (coreGraph G).neighborSet v) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa only [Fintype.card_fin, card_neighborSet_eq_degree] using hs)
  let a : Fin s → V := fun i => (pick i).val.val
  have ainj : Function.Injective a := fun _ _ e => pick.injective (Subtype.ext (Subtype.ext e))
  have ha (i) : G.Adj v.val (a i) := (pick i).property
  have extend (i) : ∃ w, G.Adj (a i) w ∧ w ≠ v.val := by
    have hd : 2 ≤ G.degree (a i) := (mem_coreVerts_iff.mp (pick i).val.property).2
    obtain ⟨w, hw, hne⟩ := exists_mem_ne (s := G.neighborFinset (a i)) hd v.val
    exact ⟨w, (G.mem_neighborFinset _ _).mp hw, hne⟩
  choose b hb hne using extend
  have arm (i) {z : V} (hz : G.Adj (a i) z) (hne : z ≠ v.val) :
      (Walk.cons (ha i) hz.toWalk).IsPath :=
    hz.isPath_toWalk.cons (by simp [Adj.toWalk, (ha i).ne, hne.symm])
  have sep (i j) : b i ≠ a j := by
    intro e
    have hv : G.Adj v.val (b i) := e.symm ▸ ha j
    have eq := ht.isAcyclic.eq_snd_of_adj_start (arm i (hb i) (hne i)) hv (Walk.end_mem_support _)
    exact (hb i).ne eq.symm
  have binj : Function.Injective b := by
    intro i j e
    have hz : G.Adj (a j) (b i) := e.symm ▸ hb j
    have eq := (ht.existsUnique_path v.val (b i)).unique
      (arm i (hb i) (hne i)) (arm j hz (hne i))
    exact ainj (congrArg Walk.snd eq)
  let f : Option (Fin s × Bool) → V
    | none => v.val
    | some (i, false) => a i
    | some (i, true) => b i
  refine HasTopMinor.of_injective f ?_ ?_
  · have ne (i) := (ha i).ne
    rintro (_ | ⟨i, _ | _⟩) (_ | ⟨j, _ | _⟩) <;>
      simp [f, ainj.eq_iff, binj.eq_iff, ne, hne, sep, Ne.symm (ne _), Ne.symm (hne _),
        Ne.symm (sep _ _)]
  · rintro (_ | ⟨i, _ | _⟩) (_ | ⟨j, _ | _⟩) h <;> simp [spider2] at h <;> subst_vars
    · exact ha j
    · exact (ha i).symm
    · exact hb j
    · exact (hb j).symm

end
end JoinOrder.TreeClsGraph
