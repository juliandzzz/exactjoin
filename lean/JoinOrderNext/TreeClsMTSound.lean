import JoinOrderNext.TreeClsMTMeasure
import JoinOrderNext.TreeClsMTGraft

namespace JoinOrder.TreeClsMT

open Finset JoinTree

variable {V : Type*} [DecidableEq V] {G : Rooted V} {s : State V} {i : V}

variable {ord : V → ℕ} {t x z : JoinTree V}

/-- The contexts on either side of a C split intersect exactly at the new port. -/
theorem support_c (hi : s.Entrance G i)
    (hx : x.leafSet = (s.cx G i).S) (hz : z.leafSet = (s.cz G i).S) :
    i ∈ z.leafSet ∧ i ∈ x.leafSet ∧ Disjoint (z.leafSet.erase i) x.leafSet ∧
      x.leafSet ∪ z.leafSet = s.S := by
  have h := hi.1
  have h0 := G.self i
  rw [hx, hz]
  refine ⟨mem_insert_self _ _, mem_inter.mpr ⟨h,h0⟩, ?_, ?_⟩
  · simp only [disjoint_left, State.cx, State.cz, mem_erase, mem_sdiff, mem_insert, mem_inter]; grind
  · ext v; simp only [State.cx, State.cz, mem_union, mem_sdiff, mem_insert, mem_inter]; grind

/-- In P, the first result is the terminal of the second call. -/
theorem support_p (hi : s.Entrance G i)
    (hx : x.leafSet = (s.px G i).S) (hz : z.leafSet = (s.pz G i).S) :
    G.par i ∈ x.leafSet ∧ G.par i ∈ z.leafSet ∧ Disjoint (x.leafSet.erase (G.par i)) z.leafSet ∧
      z.leafSet ∪ x.leafSet = s.S := by
  rcases hi with ⟨_,_,_,hp,hpo,_⟩
  rw [hx, hz]
  refine ⟨mem_insert_self _ _, mem_sdiff.mpr ⟨hp,hpo⟩, ?_, ?_⟩
  · simp only [disjoint_left, State.px, State.pz, mem_erase, mem_sdiff, mem_insert, mem_inter]; grind
  · ext v; simp only [State.px, State.pz, mem_union, mem_sdiff, mem_insert, mem_inter]; grind

theorem Generates.sound (h : Generates G ord s t) :
    Oriented G t ∧ apex t = s.t ∧ t.leafSet = s.S := by
  induction h with
  | done _ he => exact ⟨.leaf _, rfl, (leafSet_leaf _).trans he.symm⟩
  | @dummy s hs i hi hp he =>
    have hn := ne_of_mem_of_not_mem hi hs.sep
    exact ⟨.join (.leaf _) (.leaf _) (by simp [Ne.symm hn]) (by simp [hp]), rfl, by simp [he]⟩
  | @tail s hs i hi hp ho x hx ih =>
    obtain ⟨ho,ha,hl⟩ := ih
    change x.leafSet = s.S.erase i at hl
    refine ⟨.join ho (.leaf _) (by simp [hl]) (by simpa [hl] using hp), ha, ?_⟩
    rw [leafSet_join, hl, leafSet_leaf, union_comm, singleton_union, insert_erase (mem_inter.mp hi).1]
  | @collapse s _ i hi _ x z _ _ ihx ihz =>
    obtain ⟨hz,hx,hd,hu⟩ := support_c hi ihx.2.2 ihz.2.2
    exact ⟨ihx.1.graft ihz.1 hz hx hd (.inl ihx.2.1), (apex_graft_c z ihx.2.1).trans ihz.2.1,
      (leafSet_graft hz hx).trans hu⟩
  | @postpone s _ i hi _ x z _ _ ihx ihz =>
    obtain ⟨hx,hz,hd,hu⟩ := support_p hi ihx.2.2 ihz.2.2
    exact ⟨ihz.1.graft ihx.1 hx hz hd (.inr ihx.2.1), (apex_graft_p z ihx.2.1).trans ihz.2.1,
      (leafSet_graft hx hz).trans hu⟩

/-- Both signs and both models have the same graft law. -/
theorem collapse_cost (d : Data V) (hi : s.Entrance G i)
    (hx : Generates G ord (s.cx G i) x) (hz : Generates G ord (s.cz G i) z) :
    d.cost (graft i x z) = d.cost x + (d.pack i x).cost z := by
  obtain ⟨hz₁,hx₁,hd,_⟩ := support_c hi hx.sound.2.2 hz.sound.2.2
  exact d.cost_graft hz.sound.1 hz₁ hx₁ hd

theorem postpone_cost (d : Data V) (hi : s.Entrance G i)
    (hx : Generates G ord (s.px G i) x) (hz : Generates G ord (s.pz G i) z) :
    d.cost (graft (G.par i) z x) = d.cost z + (d.pack (G.par i) z).cost x := by
  obtain ⟨hx₁,hz₁,hd,_⟩ := support_p hi hx.sound.2.2 hz.sound.2.2
  exact d.cost_graft hx.sound.1 hx₁ hz₁ hd

end JoinOrder.TreeClsMT
