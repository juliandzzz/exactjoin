import JoinOrderNext.TreeClsMTTouch
import JoinOrderNext.TreeClsMTGap
import JoinOrderNext.TreeClsMTMeasure

namespace JoinOrder.TreeClsMT

open Finset JoinTree

variable {V : Type*} [DecidableEq V] {G : Rooted V} {s : State V} {i : V}

variable {d : Data V} {t : JoinTree V}

/-- A completed nonterminal real cone, including the case of a one-vertex cone. -/
def CollapseAt (G : Rooted V) (s : State V) (t : JoinTree V) : Prop :=
  ∃ x, EndAt t x ∧ s.Entrance G (apex x) ∧ apex x ∉ s.J ∧
    t.leafSet ∩ G.cone (apex x) = x.leafSet

/-- A touch ending at a proper preparation either gives a C split or can be moved
to a strictly higher spine at no loss in rank. `gap_rank` is the two-sided pivot
exchange across *all* intervening exterior tasks. This obviates re-normalizing any
queues after a restriction. -/
theorem lift_touch {a : JoinTree V} {U : List (JoinTree V)}
    (hd : d.Positive) (hb : Best G d t) (hs : s.Proper G)
    (ha : apex t = s.t) (hl : t.leafSet = s.S) (hc : ¬ CollapseAt G s t)
    (h : Touch G t a U) :
    ∃ z R, t = appendSpine z R ∧ Touch G t z R ∧ d.rank U ≤ d.rank R := by
  by_cases he : appendSpine a U = t
  · exact ⟨a,U,he.symm,h,le_rfl⟩
  have hsub := h.1.subtree
  have ho := hb.1.of_subtree hsub
  have hg := card_spine ho h.2.1
  have hm : (appendSpine a U).leafSet ≠ t.leafSet ∩ G.cone (apex (appendSpine a U)) := by
    intro hm
    have hi := support_subtree hsub (apex_mem _)
    obtain ⟨hp,hj⟩ := h.1.large_real hb.1 hs hl hg
    have hn := h.1.ne_apex hb.1 he
    exact hc ⟨_,h.1,entrance_of_mem hs hb.1 ha hl (hl ▸ hi) (ha ▸ hn) hp,hj,hm.symm⟩
  obtain ⟨W,y,L,hw,heq,hout,hside,hend,hlt⟩ := locate hb.1 h.1 hm
  rw [head_spine] at heq hout hside
  have hmem : apex a ∈ W.leafSet := support_subtree hw (support_subtree (seed_subtree _ _) (apex_mem a))
  have hbw := hb.subtree hend.subtree
  obtain ⟨Y,R,e,hy,hin,_,hr,_⟩ := runs hd hbw (List.cons_ne_nil _ _) (.inr hmem) hside
  have hyb : Best G d (appendSpine W Y) := by
    rw [e, appendSpine_append] at hbw
    exact hbw.subtree (seed_subtree _ _)
  have hgap := gap_rank hd h.2.1 hy hw heq hout hin hyb
  have hnew : Touch G t W (y :: L) := ⟨hend, List.cons_ne_nil _ _, .inl (hg.trans hlt)⟩
  obtain ⟨z,R,hez,ht,hrz⟩ := lift_touch hd hb hs ha hl hc hnew
  exact ⟨z,R,hez,ht,hgap.trans (hr.trans hrz)⟩
termination_by t.leafSet.card - a.leafSet.card
decreasing_by
  have hlt₁ := spine_grows ho h.2.1
  have hle := card_le_card (support_subtree hsub)
  omega

/-- Last maximum touch at a terminal. The search starts with an arbitrary active
pendant. Choosing the highest one forces a pendant result to be a legal cutoff. -/
theorem terminal_touch (hd : d.Positive) (hb : Best G d t) (hs : s.Proper G)
    (ha : apex t = s.t) (hl : t.leafSet = s.S) (hc : ¬ CollapseAt G s t)
    (hi : i ∈ s.L G) :
    ∃ a r R, t = appendSpine a (r :: R) ∧ (∀ x ∈ r :: R, Side G (apex r) true x) ∧
      d.rank [.leaf i] ≤ d.rank (r :: R) ∧ (1 < a.leafSet.card ∨ apex r ∈ G.pend) := by
  obtain ⟨hm,hp⟩ := mem_inter.mp hi
  have hn := ne_of_mem_of_not_mem hp hs.core
  obtain ⟨a,U,h,hr⟩ := start_touch hd hb (hl.symm ▸ hm) hp (ha.symm ▸ hn)
  obtain ⟨z,R,e,hz,hrz⟩ := lift_touch hd hb hs ha hl hc h
  obtain ⟨a,r,R,e,hside,hr₁,he⟩ := last_run hd hb e hz.2.1 hz.2.2
  exact ⟨a,r,R,e,hside,hr.trans (hrz.trans hr₁),he⟩

end JoinOrder.TreeClsMT
