import Mathlib.Data.Finset.Max
import JoinOrderNext.TreeClsMTLift
import JoinOrderNext.TreeClsMTSound
import JoinOrderNext.TreeClsMTPostpone

namespace JoinOrder.TreeClsMT

open Finset JoinTree

variable {V : Type*} [DecidableEq V] {G : Rooted V} {s : State V} {i : V}

variable {ord : V → ℕ} {d : Data V} {t a r : JoinTree V} {R : List (JoinTree V)}

theorem Data.Positive.pack (hd : d.Positive) (i : V) (x : JoinTree V) : (d.pack i x).Positive := by
  intro hm
  change d.mul = true at hm
  obtain ⟨hb,hq⟩ := hd hm
  have hagg (S : Finset V) : 0 < d.agg d.q S := by
    simp only [Data.agg, hm, ite_true]
    exact prod_pos fun v _ => hq v
  have hm₀ : 0 < d.mass x := by
    simp only [Data.mass, Data.op, hm, ite_true]
    exact mul_pos (hb _) (hagg _)
  constructor <;> intro j <;> by_cases he : j = i
  · subst j; simpa [Data.pack] using hm₀
  · simpa [Data.pack, he] using hb j
  · subst j; simpa [Data.pack, Data.weight] using hagg x.leafSet
  · simpa [Data.pack, he] using hq j

theorem Separates.pack (ho : Separates G d ord) (hi : i ∉ G.pend) (x : JoinTree V) :
    Separates G (d.pack i x) ord := by
  intro u hu v hv huv
  simpa [Data.pack, ne_of_mem_of_not_mem hu hi, ne_of_mem_of_not_mem hv hi] using ho u hu v hv huv

private def Smaller (G : Rooted V) (ord : V → ℕ) (s : State V) : Prop :=
  ∀ {s₁ : State V} {d₁ : Data V} {t₁ : JoinTree V}, s₁.μ G < s.μ G → s₁.Proper G →
    d₁.Positive → Separates G d₁ ord → Best G d₁ t₁ → apex t₁ = s₁.t → t₁.leafSet = s₁.S →
    Generates G ord s₁ t₁

private theorem use_c (ih : Smaller G ord s) (hs : s.Proper G) (hd : d.Positive)
    (ho : Separates G d ord) (hb : Best G d t) (ha : apex t = s.t) (hl : t.leafSet = s.S)
    (hc : CollapseAt G s t) : Generates G ord s t := by
  obtain ⟨x,he,hi,hr,heq⟩ := hc
  obtain ⟨z,hz,hg,hz₁,hz₂⟩ := exists_graft_c he.subtree hb.1 rfl heq
  have hx₁ : x.leafSet = (s.cx G (apex x)).S := by rw [← heq, hl]; rfl
  have hz₃ : z.leafSet = (s.cz G (apex x)).S := by
    rw [hz₁, hl, hx₁]
    ext; simp only [State.cx, State.cz, mem_insert, mem_sdiff, mem_inter]; grind
  obtain ⟨hzi,hxi,hdisj,_⟩ := support_c hi hx₁ hz₃
  have hx := hb.1.of_subtree he.subtree
  rw [hg] at hb ⊢
  obtain ⟨hbx,hbz⟩ := hb.split_graft hx hz hzi hxi hdisj (.inl rfl)
  exact .collapse hs _ hi hr
    (ih (hs.lt_cx hi hr) (hs.cx hi hr) hd ho hbx rfl hx₁)
    (ih (hs.lt_cz hi hr) (hs.cz hi) (hd.pack _ x) (ho.pack hi.2.1 x) hbz (hz₂.trans ha) hz₃)

private theorem use_p (ih : Smaller G ord s) (hs : s.Proper G) (hd : d.Positive)
    (ho : Separates G d ord) (hb : Best G d (appendSpine a (r :: R)))
    (ha : apex (appendSpine a (r :: R)) = s.t) (hl : (appendSpine a (r :: R)).leafSet = s.S)
    (hside : ∀ x ∈ r :: R, Side G (apex r) true x) (hp : apex r ∉ G.pend)
    (hg : 1 < a.leafSet.card) : Generates G ord s (appendSpine a (r :: R)) := by
  obtain ⟨x,hx,he,hxl,hxa,hal⟩ := exists_graft_p hb.1 rfl hside
  have hseed := seed_subtree (.join a r) R
  have hor := hb.1.of_subtree hseed
  have hm : apex r ∈ s.S := hl ▸ support_subtree hseed (by simp [apex_mem])
  rw [head_spine] at ha
  have hn : apex r ≠ s.t := by
    rw [← ha]
    cases hor with
    | join _ _ hdis _ => exact ne_of_mem_of_not_mem (apex_mem r) (disjoint_left.mp hdis (apex_mem a))
  have hi := entrance_of_mem hs hb.1 ((head_spine _ _).trans ha) hl hm hn hp
  rw [hl] at hxl hal
  have hoth : s.Other G (apex r) := by
    by_contra hn
    have hi₀ : a.leafSet ⊆ {s.t} := by
      rw [hal]
      intro v hv
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hv
      exact mem_singleton.mpr (by_contra fun h => hn ⟨v,h₁,h,h₂⟩)
    have hc := card_le_card hi₀
    simp at hc
    omega
  obtain ⟨hxi,hzi,hdisj,_⟩ := support_p hi hxl hal
  have hz := hb.1.of_subtree (seed_subtree a (r :: R))
  rw [he] at hb ⊢
  obtain ⟨hbz,hbx⟩ := hb.split_graft hz hx hxi hzi hdisj (.inr hxa)
  exact .postpone hs _ hi hoth
    (ih (hs.lt_px hi hoth) (hs.px hi) (hd.pack _ a) (ho.pack hi.2.2.2.2.2.1 a) hbx hxa hxl)
    (ih (hs.lt_pz hi) (hs.pz hi) hd ho hbz ha hal)

private theorem use_tail (ih : Smaller G ord s) (hs : s.Proper G) (hd : d.Positive)
    (ho : Separates G d ord) (hb : Best G d (.join a (.leaf i)))
    (ha : apex a = s.t) (hl : (JoinTree.join a (.leaf i)).leafSet = s.S)
    (hp : i ∈ G.pend) (hmax : ∀ j ∈ s.L G, ord j ≤ ord i) :
    Generates G ord s (.join a (.leaf i)) := by
  have hi : i ∈ s.L G := mem_inter.mpr ⟨by rw [← hl]; simp,hp⟩
  have hba := hb.left
  obtain _ | ⟨_,_,hdj,hpar⟩ := hb.1
  have hnot : i ∉ a.leafSet := disjoint_left.mp hdj.symm (by simp)
  have he : a.leafSet = s.S.erase i := by
    rw [← hl]
    ext v; simp; grind
  exact .tail hs _ hi (he ▸ hpar) hmax (ih (hs.lt_tail hi) (hs.tail hi) hd ho hba ha he)

private theorem when_pendants (ih : Smaller G ord s) (hs : s.Proper G) (hd : d.Positive)
    (ho : Separates G d ord) (hb : Best G d t) (ha : apex t = s.t) (hl : t.leafSet = s.S)
    (hc : ¬ CollapseAt G s t) (hne : (s.L G).Nonempty) : Generates G ord s t := by
  obtain ⟨i,hi,hmax⟩ := exists_max_image (s.L G) ord hne
  obtain ⟨a,r,R,he,hside,hr,hg⟩ := terminal_touch hd hb hs ha hl hc hi
  subst t
  by_cases hp : apex r ∈ G.pend
  · obtain ⟨her,heR⟩ := pendant_spine hb.1 rfl hp hside
    generalize hx : apex r = j at her hp
    subst R r
    refine use_tail ih hs hd ho hb ha hl hp ?_
    intro v hv
    apply (hmax v hv).trans
    by_contra! hlt
    exact (singleton_rank_lt hd (ho j hp i (mem_inter.mp hi).2 hlt)).not_ge hr
  · exact use_p ih hs hd ho hb ha hl hside hp (hg.resolve_right hp)

private theorem when_no_pendants (ih : Smaller G ord s) (hs : s.Proper G) (hd : d.Positive)
    (ho : Separates G d ord) (hb : Best G d t) (ha : apex t = s.t) (hl : t.leafSet = s.S)
    (hc : ¬ CollapseAt G s t) (hne : ¬ (s.L G).Nonempty) : Generates G ord s t := by
  cases t with
  | leaf v =>
    change v = s.t at ha
    subst v
    exact .done hs (by rw [← hl]; simp)
  | join a r =>
    have hside : ∀ x ∈ [r], Side G (apex r) true x := by
      simpa using show Side G (apex r) true r from hb.right.1.cone
    have hi : apex r ∈ s.S := by rw [← hl]; simp [apex_mem]
    have hp : apex r ∉ G.pend := fun h => hne ⟨_,mem_inter.mpr ⟨hi,h⟩⟩
    by_cases h : 1 < a.leafSet.card
    · exact use_p (R := []) ih hs hd ho hb ha hl hside hp h
    have hx : EndAt (.join a r) r := .inr ⟨a, .refl _⟩
    have he : apex r ≠ s.t := by
      rw [← ha]
      obtain _ | ⟨_,_,hd,_⟩ := hb.1
      exact ne_of_mem_of_not_mem (apex_mem r) (disjoint_left.mp hd (apex_mem a))
    have hi₁ := entrance_of_mem hs hb.1 ha hl hi he hp
    have hj : apex r ∈ s.J := by
      by_contra hj
      apply hc
      refine ⟨r,hx,hi₁,hj,?_⟩
      have hout := terminal_outside hb.1 (hl.symm ▸ hi) (ha.symm ▸ he)
      obtain _ | ⟨ho,hr,hd,_⟩ := hb.1
      have hu := ho.avoids (disjoint_left.mp hd.symm (apex_mem r)) hout
      rw [leafSet_join, union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp hu,
        empty_union, inter_eq_left.mpr hr.cone]
    have hr : r = .leaf (apex r) := by
      apply leaf_of_unique hb.right.1
      exact fun v hv => hs.isolated _ hj v (hl ▸ support_subtree hx.subtree hv) (hb.right.1.cone hv)
    have hac : a = .leaf s.t := by
      rw [← ha]
      apply leaf_of_unique hb.left.1
      exact fun v hv => card_le_one.mp (le_of_not_gt h) _ hv _ (apex_mem a)
    have heq : G.par (apex r) = s.t := by
      obtain _ | ⟨_,_,_,hp⟩ := hb.1
      rw [hac, leafSet_leaf] at hp
      exact mem_singleton.mp hp
    generalize hri : apex r = i at hr hj heq
    subst a r
    exact .dummy hs i hj heq (by rw [← hl]; simp)

/-- Completeness before minimization. Each optimum on the *separated* instance,
with upper child placed first, replays verbatim. This statement remains true at
all contracted states, not just at the initial full support. -/
theorem complete {s : State V} {d : Data V} {t : JoinTree V}
    (hs : s.Proper G) (hd : d.Positive) (ho : Separates G d ord)
    (hb : Best G d t) (ha : apex t = s.t) (hl : t.leafSet = s.S) : Generates G ord s t := by
  induction s using (measure fun s : State V => s.μ G).wf.induction generalizing d t with
  | h s ih =>
    have smaller : Smaller G ord s := fun {_ _ _} h hs hd ho hb ha hl => ih _ h hs hd ho hb ha hl
    by_cases hc : CollapseAt G s t
    · exact use_c smaller hs hd ho hb ha hl hc
    by_cases hn : (s.L G).Nonempty
    · exact when_pendants smaller hs hd ho hb ha hl hc hn
    · exact when_no_pendants smaller hs hd ho hb ha hl hc hn

end JoinOrder.TreeClsMT
