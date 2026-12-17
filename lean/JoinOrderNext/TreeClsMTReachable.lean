import JoinOrderNext.TreeClsMTQuery
import JoinOrderNext.TreeClsMTSplice
import JoinOrderNext.TreeClsMTExteriorStep

namespace JoinOrder.TreeClsMT

open Finset JoinTree

variable {V : Type*} [DecidableEq V] {G : Rooted V} {s : State V} {i : V}

open FPTAS

variable {ord : V → ℕ} {d : Data V} {u : V → ℚ} {t : JoinTree V}

private theorem weight_leaf (hd : d.mul = true) (i : V) : d.weight (.leaf i) = d.q i := by
  simp [Data.weight,Data.agg,hd]

private theorem mass_leaf (hd : d.mul = true) (i : V) : d.mass (.leaf i) = d.b i := by
  simp [Data.mass,Data.op,Data.agg,hd]

private theorem cx_support (h : Supported G d s u) (hs : s.Proper G) (hd : d.mul = true)
    (hi : s.Entrance G i) (hr : i ∉ s.J) :
    Supported G d (s.cx G i) (evalMap (replace i (d.b i) ∅) u) := by
  obtain ⟨f,hf,hu⟩ := h
  have hne := ne_of_mem_of_not_mem (G.self i) hi.2.2.1
  refine ⟨f,hf.cx hi hr,?_⟩
  intro j hj
  rcases mem_insert.mp hj with rfl | hj
  · simp [State.cx, portValue,hf.fresh _ hi.1 hne hr,mass_leaf hd]
  · have hm := (mem_inter.mp hj).1
    have hn := ne_of_mem_of_not_mem hm hr
    have hnt := ne_of_mem_of_not_mem hm hs.sep
    rw [evalMap_replace_ne hn,hu _ (mem_insert_of_mem hm)]
    simp [portValue,State.cx,hn,hnt]

private theorem cz_support (h : Supported G d s u) (hs : s.Proper G) (hd : d.mul = true)
    (hi : s.Entrance G i) (hr : i ∉ s.J) (hx : Generates G ord (s.cx G i) t) :
    Supported G d (s.cz G i) (evalMap (replace i (d.q i * factor d (s.cx G i)) (s.cx G i).J) u) := by
  obtain ⟨f,hf,hu⟩ := h
  obtain ⟨ht,ha,hl⟩ := hx.sound
  have hne := ne_of_mem_of_not_mem (G.self i) hi.2.2.1
  refine ⟨_,hf.cz hi hr ht ha hl,?_⟩
  intro j hj
  by_cases hn : j = i
  · subst j
    have hw := (hf.cx hi hr).weight_splice hd hx.proper ht ha hl
    have he : (∏ j ∈ (s.cx G i).J, portValue d (s.cx G i) f j) = ∏ j ∈ (s.cx G i).J, u j := by
      refine prod_congr rfl ?_
      intro j hj
      have hj₁ := (mem_inter.mp hj).1
      rw [hu _ (mem_insert_of_mem hj₁)]
      simp [portValue,State.cx,ne_of_mem_of_not_mem hj₁ hr,ne_of_mem_of_not_mem hj₁ hs.sep]
    rw [he] at hw
    simp only [portValue,evalMap_replace,Function.update_self]
    rw [ite_eq_right (show i ≠ (s.cz G i).t from hne),hw]
    change _ = d.weight (f i) * _ * _
    rw [hf.fresh _ hi.1 hne hr,weight_leaf hd]
  · have hmem : j ∈ ports s := by
      simp only [ports,State.cz,mem_insert,mem_sdiff] at hj ⊢
      grind
    rw [evalMap_replace_ne hn,hu _ hmem]
    simp [portValue,State.cz,hn]

private theorem px_support (h : Supported G d s u) (hs : s.Proper G) (hd : d.mul = true)
    (hi : s.Entrance G i) (hz : Generates G ord (s.pz G i) t) :
    Supported G d (s.px G i) (evalMap (replace (G.par i) (factor d (s.pz G i)) (ports (s.pz G i))) u) := by
  obtain ⟨f,hf,hu⟩ := h
  obtain ⟨ht,ha,hl⟩ := hz.sound
  refine ⟨_,hf.px hi ht ha hl,?_⟩
  intro j hj
  by_cases hn : j = G.par i
  · subst j
    have hw := (hf.pz i).mass_splice hd hz.proper ht ha hl
    have he : (∏ j ∈ ports (s.pz G i), portValue d (s.pz G i) f j) = ∏ j ∈ ports (s.pz G i), u j := by
      refine prod_congr rfl ?_
      intro j hj
      have hm : j ∈ ports s := by
        simp only [ports,State.pz,mem_insert,mem_sdiff] at hj ⊢
        grind
      exact (hu j hm).symm
    simp only [portValue,State.px,ite_true,evalMap_replace,Function.update_self]
    exact (hw.trans (congrArg (_ * ·) he)).symm
  · have hm : j ∈ s.J := (mem_inter.mp ((mem_insert.mp hj).resolve_left hn)).1
    rw [evalMap_replace_ne hn,hu _ (mem_insert_of_mem hm)]
    simp [portValue,State.px,hn,ne_of_mem_of_not_mem hm hs.sep]

/-- The arithmetic inputs of every true query are products on pairwise disjoint,
connected physical supports. This includes the coalesced C dummy and P terminal. -/
theorem Query.supported [Fintype V] (h : Query G ord d s u) (hd : d.mul = true) : Supported G d s u := by
  induction h with
  | root =>
    refine ⟨JoinTree.leaf,⟨fun i _ => .leaf i, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp
    · simp
    · simp
    · simp
    · simp [ports,State.initial,portValue,mass_leaf hd]
  | tail _ _ _ _ _ ih =>
    obtain ⟨f,hf,hu⟩ := ih
    exact ⟨f,hf.tail _,hu⟩
  | cx prev hi hr _ _ ih => exact cx_support ih prev.proper hd hi hr
  | cz prev hi hr hx _ ih => exact cz_support ih prev.proper hd hi hr hx
  | pz _ _ _ _ _ ih =>
    obtain ⟨f,hf,hu⟩ := ih
    refine ⟨f,hf.pz _,fun j hj => hu j ?_⟩
    simp only [ports,State.pz,mem_insert,mem_sdiff] at hj ⊢
    grind
  | px prev hi _ _ hz ih => exact px_support ih prev.proper hd hi hz

end JoinOrder.TreeClsMT
