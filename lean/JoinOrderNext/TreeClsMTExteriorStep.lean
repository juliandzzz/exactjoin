import JoinOrderNext.TreeClsMTExterior

/-!
# Transport of physical port supports across grammar steps

First restrict the family to the surviving labels. Collapse and postponement
also replace one port by a spliced preparation. Disjointness follows at the
label level: the preparation uses none of the other surviving labels.
-/

namespace JoinOrder.TreeClsMT.Exterior

open Finset JoinTree

variable {V : Type*} [DecidableEq V] {G : Rooted V} {s : State V}
  {f : V → JoinTree V} {i : V} {t : JoinTree V}

private theorem restrict (hf : Exterior G s f) {q : State V} (hsub : q.S ⊆ s.S)
    (ht : ∀ j ∈ q.S, j ≠ q.t → j ≠ s.t) (hd : ∀ j ∈ q.S, j ∈ s.J → j ∈ q.J) :
    Exterior G q f where
  orient j hj := hf.orient j (hsub hj)
  anchor j hj := hf.anchor j (hsub hj)
  rooted j hj hn := hf.rooted j (hsub hj) (ht j hj hn)
  disj j hj k hk := hf.disj j (hsub hj) k (hsub hk)
  fresh j hj hn h := hf.fresh j (hsub hj) (ht j hj hn) (fun hJ => h (hd j hj hJ))

theorem tail (hf : Exterior G s f) (i : V) : Exterior G (s.tail i) f :=
  hf.restrict (erase_subset i s.S) (fun _ _ h => h) (fun _ _ h => h)

theorem cx (hf : Exterior G s f) (hi : s.Entrance G i) (_hr : i ∉ s.J) :
    Exterior G (s.cx G i) f :=
  hf.restrict inter_subset_left
    (fun _ hj _ => ne_of_mem_of_not_mem (mem_inter.mp hj).2 hi.2.2.1)
    (fun _ hj hJ => mem_inter.mpr ⟨hJ, (mem_inter.mp hj).2⟩)

theorem pz (hf : Exterior G s f) (i : V) : Exterior G (s.pz G i) f :=
  hf.restrict sdiff_subset (fun _ _ h => h)
    (fun _ hj hJ => mem_sdiff.mpr ⟨hJ, (mem_sdiff.mp hj).2⟩)

private theorem splice_disjoint (hf : Exterior G s f) (ht : t.leafSet ⊆ s.S)
    {j : V} (hj : j ∈ s.S) (hn : j ∉ t.leafSet) : Disjoint (splice f t).leafSet (f j).leafSet := by
  rw [disjoint_left]
  intro v hv
  obtain ⟨k, hk, hvk⟩ := mem_splice.mp hv
  exact disjoint_left.mp (hf.disj k (ht hk) j hj (ne_of_mem_of_not_mem hk hn)) hvk

/-- Replace a terminal or a dummy while keeping all other supports fixed. -/
private theorem put (hf : Exterior G s f) (ho : Oriented G t) (ha : i ∈ t.leafSet)
    (hp : i ≠ s.t → i ∈ s.J ∧ apex t = i)
    (hd : ∀ j ∈ s.S, j ≠ i → Disjoint t.leafSet (f j).leafSet) :
    Exterior G s (Function.update f i t) := by
  constructor
  · intro j hj
    by_cases he : j = i
    · subst j; rw [Function.update_self]; exact ho
    rw [Function.update_of_ne he]
    exact hf.orient j hj
  · intro j hj
    by_cases he : j = i
    · subst j; rw [Function.update_self]; exact ha
    rw [Function.update_of_ne he]
    exact hf.anchor j hj
  · intro j hj hn
    by_cases he : j = i
    · subst j; rw [Function.update_self]; exact (hp hn).2
    rw [Function.update_of_ne he]
    exact hf.rooted j hj hn
  · intro j hj k hk hn
    by_cases he : j = i
    · subst j
      rw [Function.update_self, Function.update_of_ne hn.symm]
      exact hd k hk hn.symm
    rw [Function.update_of_ne he]
    by_cases he' : k = i
    · subst k; rw [Function.update_self]; exact (hd j hj he).symm
    rw [Function.update_of_ne he']
    exact hf.disj j hj k hk hn
  · intro j hj hn hJ
    have he : j ≠ i := by rintro rfl; exact hJ (hp hn).1
    rw [Function.update_of_ne he]
    exact hf.fresh j hj hn hJ

/-- Collapse: the completed cone becomes the new dummy at its entrance. -/
theorem cz (hf : Exterior G s f) (hi : s.Entrance G i) (hr : i ∉ s.J)
    (ht : Oriented G t) (ha : apex t = (s.cx G i).t) (hl : t.leafSet = (s.cx G i).S) :
    Exterior G (s.cz G i) (Function.update f i (splice f t)) := by
  have he : Exterior G (s.cz G i) f := by
    refine hf.restrict (insert_subset hi.1 sdiff_subset) (fun _ _ h => h) ?_
    intro j hj hJ
    rcases mem_insert.mp hj with rfl | hj
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hJ, (mem_sdiff.mp hj).2⟩)
  refine he.put ((hf.cx hi hr).oriented_splice ht ha hl) ?_ ?_ ?_
  · refine mem_splice.mpr ⟨i, ?_, hf.anchor _ hi.1⟩
    rw [hl]
    exact mem_inter.mpr ⟨hi.1, G.self i⟩
  · intro hn
    refine ⟨mem_insert_self _ _, ?_⟩
    rw [splice_apex, ha]
    exact hf.rooted i hi.1 hn
  · intro j hj hn
    have h := mem_sdiff.mp ((mem_insert.mp hj).resolve_left hn)
    apply hf.splice_disjoint (hl.subset.trans inter_subset_left) h.1
    rw [hl]
    exact fun hm => h.2 (mem_inter.mp hm).2

/-- Postponement: the completed exterior becomes the terminal at the parent. -/
theorem px (hf : Exterior G s f) (hi : s.Entrance G i)
    (ht : Oriented G t) (ha : apex t = (s.pz G i).t) (hl : t.leafSet = (s.pz G i).S) :
    Exterior G (s.px G i) (Function.update f (G.par i) (splice f t)) := by
  obtain ⟨_, _, hterm, hpar, hout, _, hreal⟩ := hi
  have he : Exterior G (s.px G i) f := by
    refine hf.restrict (insert_subset hpar inter_subset_left) ?_ ?_
    · intro j hj hn
      exact ne_of_mem_of_not_mem (mem_inter.mp ((mem_insert.mp hj).resolve_left hn)).2 hterm
    · intro j hj hJ
      have hn := ne_of_mem_of_not_mem hJ hreal
      exact mem_inter.mpr ⟨hJ, (mem_inter.mp ((mem_insert.mp hj).resolve_left hn)).2⟩
  refine he.put ((hf.pz i).oriented_splice ht ha hl) ?_ ?_ ?_
  · refine mem_splice.mpr ⟨G.par i, ?_, hf.anchor _ hpar⟩
    rw [hl]
    exact mem_sdiff.mpr ⟨hpar, hout⟩
  · exact fun hn => (hn rfl).elim
  · intro j hj hn
    have h := mem_inter.mp ((mem_insert.mp hj).resolve_left hn)
    apply hf.splice_disjoint (hl.subset.trans sdiff_subset) h.1
    rw [hl]
    exact fun hm => (mem_sdiff.mp hm).2 h.2

end JoinOrder.TreeClsMT.Exterior
