import JoinOrderNext.TreeClsMTState

namespace JoinOrder.TreeClsMT.State

open Finset JoinTree

variable {V : Type*} [DecidableEq V] {G : Rooted V} {s : State V} {i : V}

theorem proper_initial [Fintype V] (G : Rooted V) : (initial G).Proper G := by
  refine ⟨mem_univ _, G.internal, notMem_empty _, empty_subset _, disjoint_empty_left _, ?_⟩
  simp [initial]

namespace Proper

theorem tail (hs : s.Proper G) (hi : i ∈ s.L G) : (s.tail i).Proper G := by
  obtain ⟨_,hip⟩ := mem_inter.mp hi
  have hne := ne_of_mem_of_not_mem hip hs.core
  refine ⟨mem_erase.mpr ⟨hne.symm, hs.term⟩, hs.core, hs.sep, ?_, hs.disj, ?_⟩
  · exact fun j hj => mem_erase.mpr ⟨ne_of_mem_of_not_mem hj (disjoint_left.mp hs.disj.symm hip), hs.sub hj⟩
  · exact fun j hj v hv => hs.isolated j hj v (mem_of_mem_erase hv)

theorem cx (hs : s.Proper G) (hi : s.Entrance G i) (hr : i ∉ s.J) : (s.cx G i).Proper G := by
  exact ⟨mem_inter.mpr ⟨hi.1,G.self i⟩, hi.2.1, fun h => hr (mem_inter.mp h).1,
    inter_subset_inter_right hs.sub, disjoint_of_subset_left inter_subset_left hs.disj,
    fun j hj v hv => hs.isolated j (mem_inter.mp hj).1 v (mem_inter.mp hv).1⟩

theorem cz (hs : s.Proper G) (hi : s.Entrance G i) : (s.cz G i).Proper G := by
  rcases hi with ⟨hi, hip, ht, _⟩
  have hti := ne_of_mem_of_not_mem (G.self i) ht
  refine ⟨mem_insert_of_mem (mem_sdiff.mpr ⟨hs.term, ht⟩), hs.core, ?_,
    insert_subset_insert _ (sdiff_subset_sdiff hs.sub (Subset.refl _)), ?_, ?_⟩
  · simp [State.cz, hti.symm, hs.sep]
  · exact disjoint_insert_left.mpr ⟨hip, disjoint_of_subset_left sdiff_subset hs.disj⟩
  · intro j hj v hv h
    rcases mem_insert.mp hj with rfl | hj
    · exact (mem_insert.mp hv).resolve_right (fun hh => (mem_sdiff.mp hh).2 h)
    · apply hs.isolated _ (mem_sdiff.mp hj).1 _ _ h
      rcases mem_insert.mp hv with rfl | hv
      · exact hi
      · exact (mem_sdiff.mp hv).1

theorem px (hs : s.Proper G) (hi : s.Entrance G i) : (s.px G i).Proper G := by
  rcases hi with ⟨_, _, _, hp, _, hpc, hpj⟩
  refine ⟨mem_insert_self _ _, hpc, fun h => hpj (mem_inter.mp h).1, ?_,
    disjoint_of_subset_left inter_subset_left hs.disj, ?_⟩
  · exact fun v hv => mem_insert_of_mem (inter_subset_inter_right hs.sub hv)
  · intro j hj v hv
    apply hs.isolated _ (mem_inter.mp hj).1
    rcases mem_insert.mp hv with rfl | hv
    · exact hp
    · exact (mem_inter.mp hv).1

theorem pz (hs : s.Proper G) (hi : s.Entrance G i) : (s.pz G i).Proper G := by
  exact ⟨mem_sdiff.mpr ⟨hs.term, hi.2.2.1⟩, hs.core, fun h => hs.sep (mem_sdiff.mp h).1,
    sdiff_subset_sdiff hs.sub (Subset.refl _), disjoint_of_subset_left sdiff_subset hs.disj,
    fun j hj v hv => hs.isolated j (mem_sdiff.mp hj).1 v (mem_sdiff.mp hv).1⟩

theorem nonzero (hs : s.Proper G) : 0 < s.S.card := card_pos.mpr ⟨_,hs.term⟩

theorem count_c (_hs : s.Proper G) (hi : s.Entrance G i) :
    ((s.cx G i).S.card - 1) + ((s.cz G i).S.card - 1) = s.S.card - 1 := by
  have h := card_inter_add_card_sdiff s.S (G.cone i)
  have hn := card_pos.mpr (show (s.S ∩ G.cone i).Nonempty from ⟨i, mem_inter.mpr ⟨hi.1, G.self i⟩⟩)
  simp only [State.cx, State.cz, card_insert_of_notMem (show i ∉ s.S \ G.cone i by simp [G.self])]
  omega

theorem count_p (hs : s.Proper G) (hi : s.Entrance G i) :
    ((s.px G i).S.card - 1) + ((s.pz G i).S.card - 1) = s.S.card - 1 := by
  have h := card_inter_add_card_sdiff s.S (G.cone i)
  have hn := (hs.pz hi).nonzero
  simp only [State.pz] at hn
  simp only [State.px, State.pz, card_insert_of_notMem
    (show G.par i ∉ s.S ∩ G.cone i by simp [hi.2.2.2.2.1])]
  omega

theorem measure (hs : s.Proper G) : s.μ G + 1 = s.S.card + (s.U G).card := by
  have h := card_inter_add_card_sdiff s.S (s.J ∪ G.pend)
  have h1 : s.S ∩ (s.J ∪ G.pend) = s.J ∪ s.L G := by
    rw [inter_union_distrib_left, inter_eq_right.mpr hs.sub]; rfl
  have h2 : Disjoint s.J (s.L G) := disjoint_of_subset_right inter_subset_right hs.disj
  have ht : s.t ∈ s.W G := mem_sdiff.mpr ⟨hs.term, by simp [hs.sep,hs.core]⟩
  rw [h1, card_union_of_disjoint h2] at h
  change _ + (s.W G).card = _ at h
  have h3 : (s.U G).card + 1 = (s.W G).card := card_erase_add_one ht
  unfold μ
  omega

theorem measure_le [Fintype V] (hs : s.Proper G) : s.μ G ≤ 2 * Fintype.card V - 2 := by
  have h := hs.measure
  have hU : s.U G ⊆ s.S.erase s.t := fun v hv =>
    mem_erase.mpr ⟨(mem_erase.mp hv).1, (mem_sdiff.mp (mem_erase.mp hv).2).1⟩
  have h1 := card_le_card hU
  have h2 := card_erase_add_one hs.term
  have h3 := card_le_univ s.S
  omega

private theorem smaller {r : State V} (hs : s.Proper G) (hr : r.Proper G)
    (hu : r.U G ⊆ s.U G) (h : r.S.card < s.S.card) : r.μ G < s.μ G := by
  have h1 := hs.measure
  have h2 := hr.measure
  have h3 := card_le_card hu
  omega

theorem lt_tail (hs : s.Proper G) (hi : i ∈ s.L G) : (s.tail i).μ G < s.μ G := by
  apply hs.smaller (hs.tail hi)
  · simp only [U, W, State.tail, subset_iff, mem_erase, mem_sdiff]; grind
  · exact card_erase_lt_of_mem (mem_inter.mp hi).1

theorem lt_cx (hs : s.Proper G) (hi : s.Entrance G i) (hr : i ∉ s.J) :
    (s.cx G i).μ G < s.μ G := by
  have ht := hi.2.2.1
  apply hs.smaller (hs.cx hi hr)
  · simp only [U, W, State.cx, subset_iff, mem_erase, mem_sdiff, mem_inter, mem_union]; grind
  · apply card_lt_card
    exact ⟨inter_subset_left, fun h => ht (mem_inter.mp (h hs.term)).2⟩

theorem lt_cz (hs : s.Proper G) (hi : s.Entrance G i) (hr : i ∉ s.J) :
    (s.cz G i).μ G < s.μ G := by
  have h1 := hs.measure
  have h2 := (hs.cz hi).measure
  have h3 : (s.cz G i).S ⊆ s.S := insert_subset hi.1 sdiff_subset
  have h4 : (s.cz G i).U G ⊂ s.U G := by
    have hi0 := G.self i
    rcases hi with ⟨ha,hb,hc,_⟩
    simp only [ssubset_def, U, W, State.cz, subset_iff, mem_erase, mem_sdiff, mem_insert, mem_union]
    grind
  have h5 := card_lt_card h4
  have h6 := card_le_card h3
  omega

theorem lt_px (hs : s.Proper G) (hi : s.Entrance G i) (ho : s.Other G i) :
    (s.px G i).μ G < s.μ G := by
  have ht := hi.2.2.1
  apply hs.smaller (hs.px hi)
  · simp only [U, W, State.px, subset_iff, mem_erase, mem_sdiff, mem_inter, mem_union, mem_insert]; grind
  · have h := hs.count_p hi
    obtain ⟨v,hv,hne,hout⟩ := ho
    have hp : v ∈ (s.pz G i).S := mem_sdiff.mpr ⟨hv,hout⟩
    have hn := card_pos.mpr (show ((s.pz G i).S.erase s.t).Nonempty from ⟨v, mem_erase.mpr ⟨hne,hp⟩⟩)
    have hc := card_erase_add_one (hs.pz hi).term
    change ((s.pz G i).S.erase s.t).card + 1 = _ at hc
    omega

theorem lt_pz (hs : s.Proper G) (hi : s.Entrance G i) : (s.pz G i).μ G < s.μ G := by
  apply hs.smaller (hs.pz hi)
  · simp only [U, W, State.pz, subset_iff, mem_erase, mem_sdiff, mem_union]; grind
  · apply card_lt_card
    exact ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hi.1)).2 (G.self _)⟩

end Proper

end JoinOrder.TreeClsMT.State
