module

public import JoinOrderNext.TreeClsGraphDefs

@[expose] public section

/-!
# Composition of topological minors

Replace each step of a walk by the corresponding model path. Erasing loops can only
shrink support, so we track intersections before erasure.
-/

namespace JoinOrder.TreeClsGraph.HasTopMinor

open SimpleGraph
open scoped Classical

variable {V W Z : Type} {H : SimpleGraph V}

/-- A subgraph copy is a topological model with single-edge paths. -/
theorem of_injective {G : SimpleGraph W} (f : V → W) (hf : Function.Injective f)
    (h : ∀ {u v}, H.Adj u v → G.Adj (f u) (f v)) : HasTopMinor H G := by
  refine ⟨⟨f, hf⟩, fun d => ⟨(h d).toWalk, (h d).isPath_toWalk⟩, ?_, ?_⟩
  · intro u v d w hw
    change f w ∈ (h d).toWalk.support at hw
    simpa [Adj.support_toWalk, hf.eq_iff] using hw
  · intro u v x y d _ a ha _
    change a ∈ (h d).toWalk.support at ha
    have : a = f u ∨ a = f v := by simpa [Adj.support_toWalk] using ha
    exact this.imp_right Or.inl

theorem refl (H : SimpleGraph V) : HasTopMinor H H :=
  of_injective id Function.injective_id fun d => d

theorem of_iso {G : SimpleGraph W} (e : H ≃g G) : HasTopMinor H G :=
  of_injective e e.injective fun d => e.map_adj_iff.mpr d

variable {K : SimpleGraph W} {G : SimpleGraph Z}

private def liftWalk (g : W ↪ Z) (q : ∀ {i j}, K.Adj i j → G.Path (g i) (g j)) :
    {x y : W} → K.Walk x y → G.Walk (g x) (g y)
  | _, _, .nil => .nil
  | _, _, .cons d p => (q d).val.append (liftWalk g q p)

/-- The terminal vertex accounts for the empty walk. All other support comes from
an edge of the original walk, in the orientation in which it was traversed. -/
private theorem mem_liftWalk (g : W ↪ Z) (q : ∀ {i j}, K.Adj i j → G.Path (g i) (g j))
    {x y : W} (p : K.Walk x y) {a : Z} (ha : a ∈ (liftWalk g q p).support) :
    a = g y ∨ ∃ i j, ∃ d : K.Adj i j, s(i, j) ∈ p.edges ∧ a ∈ (q d).val.support := by
  induction p with
  | nil => exact .inl (by simpa [liftWalk] using ha)
  | cons d p ih =>
    rw [liftWalk, Walk.mem_support_append_iff] at ha
    rcases ha with hd | hp
    · exact .inr ⟨_, _, d, List.mem_cons_self, hd⟩
    rcases ih hp with he | ⟨i, j, e, hm, he⟩
    · exact .inl he
    · exact .inr ⟨i, j, e, List.mem_cons_of_mem _ hm, he⟩

/-- Topological minor models compose, with no finiteness assumption. -/
theorem trans (h : HasTopMinor H K) (k : HasTopMinor K G) : HasTopMinor H G := by
  obtain ⟨f, p, pBranch, pMeet⟩ := h
  obtain ⟨g, q, qBranch, qMeet⟩ := k
  have pull {i j : W} (r : K.Walk i j) (w : W)
      (hw : g w ∈ (liftWalk g q r).support) : w ∈ r.support := by
    rcases mem_liftWalk g q r hw with he | ⟨_, _, d, hd, hw⟩
    · exact g.injective he ▸ r.end_mem_support
    · exact Walk.mem_support_of_mem_edges hd (Sym2.mem_iff.mpr (qBranch d w hw))
  refine ⟨f.trans g, fun d => (liftWalk g q (p d).val).toPath, ?_, ?_⟩
  · intro u v d w hw
    exact pBranch d w (pull _ (f w) (Walk.support_toPath_subset_support _ hw))
  intro u v x y d e a hdPath hePath
  by_cases he : s(u, v) = s(x, y)
  · exact .inr (.inr he)
  have hdWalk := (liftWalk g q (p d).val).support_toPath_subset_support hdPath
  have heWalk := (liftWalk g q (p e).val).support_toPath_subset_support hePath
  have common (w : W) (hd : w ∈ (p d).val.support) (hk : w ∈ (p e).val.support) :
      w ∈ s(f u, f v) ∧ w ∈ s(f x, f y) :=
    ⟨Sym2.mem_iff.mpr ((or_assoc.mpr (pMeet d e w hd hk)).resolve_right he),
      Sym2.mem_iff.mpr ((or_assoc.mpr (pMeet e d w hk hd)).resolve_right (Ne.symm he))⟩
  by_cases ha : ∃ w, a = g w
  · obtain ⟨w, rfl⟩ := ha
    have hw := (common w (pull _ w hdWalk) (pull _ w heWalk)).1
    exact (Sym2.mem_iff.mp hw).imp (congrArg g) (fun h => .inl (congrArg g h))
  -- Outside the second branch set, an intersection forces a common intermediate
  -- edge. Its distinct ends would both be common branch vertices of d and e.
  push Not at ha
  obtain ⟨i, j, b, hb, hab⟩ := (mem_liftWalk g q _ hdWalk).resolve_left (ha _)
  obtain ⟨l, m, c, hc, hac⟩ := (mem_liftWalk g q _ heWalk).resolve_left (ha _)
  have hbc := ((qMeet b c a hab hac).resolve_left (ha i)).resolve_left (ha j)
  rw [← hbc] at hc
  have hi := common i ((p d).val.fst_mem_support_of_mem_edges hb)
    ((p e).val.fst_mem_support_of_mem_edges hc)
  have hj := common j ((p d).val.snd_mem_support_of_mem_edges hb)
    ((p e).val.snd_mem_support_of_mem_edges hc)
  exact .inr (.inr (Sym2.map.injective f.injective
    (Sym2.eq_of_ne_mem b.ne hi.1 hj.1 hi.2 hj.2)))

end JoinOrder.TreeClsGraph.HasTopMinor
