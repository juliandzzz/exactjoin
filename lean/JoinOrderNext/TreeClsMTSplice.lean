import JoinOrderNext.TreeClsMTExterior

/-!
# Multiplicative charges of spliced exterior supports

The terminal component contributes its mass or its full weight. Every other
component contributes the same entering factors to either product; separating
the dummy ports leaves exactly the fixed multiplier of the compiled state.
-/

namespace JoinOrder.TreeClsMT

open Finset JoinTree

variable {V : Type*} [DecidableEq V] {G : Rooted V} {s : State V}
  {d : Data V} {f : V → JoinTree V} {t : JoinTree V}

private theorem Exterior.splice_partition (hf : Exterior G s f) (hd : d.mul = true)
    (hs : s.Proper G) (hl : t.leafSet = s.S) :
    ∃ R : Finset V, (splice f t).leafSet = (f s.t).leafSet ∪ R ∧ Disjoint (f s.t).leafSet R ∧
      ∏ v ∈ R, d.q v = FPTAS.factor d s * ∏ j ∈ s.J, portValue d s f j := by
  let F := fun j => (f j).leafSet
  refine ⟨(s.S.erase s.t).biUnion F, ?_, ?_, ?_⟩
  · have h : (splice f t).leafSet = s.S.biUnion F := by
      ext v
      rw [mem_splice, hl, mem_biUnion]
    rw [← insert_erase hs.term, biUnion_insert] at h
    exact h
  · rw [disjoint_biUnion_right]
    intro j hj
    obtain ⟨hne, hj⟩ := mem_erase.mp hj
    exact hf.disj _ hs.term _ hj (Ne.symm hne)
  · have hpair : (↑(s.S.erase s.t) : Set V).PairwiseDisjoint F := by
      intro i hi j hj hij
      exact hf.disj _ (mem_erase.mp hi).2 _ (mem_erase.mp hj).2 hij
    have hsub : s.J ⊆ s.S.erase s.t := fun j hj =>
      mem_erase.mpr ⟨ne_of_mem_of_not_mem hj hs.sep, hs.sub hj⟩
    rw [prod_biUnion hpair, ← prod_sdiff hsub]
    refine congrArg₂ (· * ·) (prod_congr rfl ?_) (prod_congr rfl ?_)
    · intro j hj
      obtain ⟨hj, hn⟩ := mem_sdiff.mp hj
      obtain ⟨hne, hj⟩ := mem_erase.mp hj
      simp [F, hf.fresh j hj hne hn]
    · intro j hj
      simp only [portValue, ite_eq_right (ne_of_mem_of_not_mem hj hs.sep), Data.weight,
        Data.agg, hd, ↓reduceIte, F]

theorem Exterior.mass_splice (hf : Exterior G s f) (hd : d.mul = true) (hs : s.Proper G)
    (_ht : Oriented G t) (ha : apex t = s.t) (hl : t.leafSet = s.S) :
    d.mass (splice f t) = FPTAS.factor d s * ∏ j ∈ FPTAS.ports s, portValue d s f j := by
  obtain ⟨R, he, hdis, hprod⟩ := hf.splice_partition hd hs hl
  have hn := disjoint_left.mp hdis (apex_mem (f s.t))
  rw [FPTAS.ports, prod_insert hs.sep, show portValue d s f s.t = d.mass (f s.t) by simp [portValue]]
  simp only [Data.mass, Data.op, Data.agg, hd, ↓reduceIte, splice_apex, ha, he,
    erase_union_distrib, erase_eq_of_notMem hn, prod_union (hdis.mono_left (erase_subset _ _)), hprod]
  ac_rfl

theorem Exterior.weight_splice (hf : Exterior G s f) (hd : d.mul = true) (hs : s.Proper G)
    (_ht : Oriented G t) (_ha : apex t = s.t) (hl : t.leafSet = s.S) :
    d.weight (splice f t) = d.weight (f s.t) * FPTAS.factor d s *
      ∏ j ∈ s.J, portValue d s f j := by
  obtain ⟨R, he, hdis, hprod⟩ := hf.splice_partition hd hs hl
  simp only [Data.weight, Data.agg, hd, ↓reduceIte, he, prod_union hdis, hprod, mul_assoc]

end JoinOrder.TreeClsMT
