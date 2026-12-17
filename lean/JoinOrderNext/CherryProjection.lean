import JoinOrderNext.CherryHub

/-! # Projecting a hub expansion and grafting a hub plan

Price each tree net of `M` per leaf. This makes the offset additive at joins:
a pure core plan is worth `-M`, and grafting one in place of the hub leaf is neutral.
-/

namespace JoinOrder.CherryUniqueness

open Finset QueryGraph StrongHardnessComplete
noncomputable section
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]
variable {u : ThreePartitionInstance} {W : SimpleGraph A} {o : A}

/-- Delete all core leaves other than `o` and suppress each resulting unary join. -/
def project (u : ThreePartitionInstance) (o : A) :
    JoinTree (HubV A u) → Option (JoinTree (SpiderV u.n))
  | .leaf (.inl a) => if a = o then some (.leaf (.inl 0)) else none
  | .leaf (.inr v) => some (.leaf (.inr v))
  | .join l r => match project u o l, project u o r with
    | none, s | s, none => s
    | some a, some b => some (.join a b)

/-- Replace the unique spider port leaf with the supplied core plan. -/
def graft (u : ThreePartitionInstance) (b : JoinTree (HubV A u)) :
    JoinTree (SpiderV u.n) → JoinTree (HubV A u)
  | .leaf (.inl _) => b
  | .leaf (.inr v) => .leaf (.inr v)
  | .join l r => .join (graft u b l) (graft u b r)

private def net (u : ThreePartitionInstance) {V : Type} [Fintype V] [DecidableEq V]
    (p : Problem V) (t : JoinTree V) : ℚ := COut p t - t.leafSet.card * (M u : ℚ)

private lemma net_join (u : ThreePartitionInstance) {V : Type} [Fintype V] [DecidableEq V]
    {p : Problem V} {l r : JoinTree V} (h : On p (JoinTree.join l r).leafSet (.join l r)) :
    net u p (.join l r) = p.card (JoinTree.join l r).leafSet + net u p l + net u p r := by
  have hd := (joinChildren h).2.2.2.1
  simp only [net, COut_join, JoinTree.leafSet_join, card_union_of_disjoint hd, Nat.cast_add]
  ring

private lemma net_pure (hc : CardLaw u W o) {t : JoinTree (HubV A u)}
    (ht : On (expanded u W o) t.leafSet t) (hs : t.leafSet ⊆ core A u) :
    net u (expanded u W o) t = -(M u : ℚ) := by
  induction t with
  | leaf => simp [net]
  | join l r ihl ihr =>
    obtain ⟨hl, hr, _⟩ := joinChildren ht
    rw [net_join u ht, hc.pure ht hs]
    rw [JoinTree.leafSet_join, union_subset_iff] at hs
    rw [ihl hl hs.1, ihr hr hs.2]
    ring

private lemma net_univ {t : JoinTree (HubV A u)} {s : JoinTree (SpiderV u.n)}
    (ht : t.leafSet = univ) (hs : s.leafSet = univ) (o : A) (δ : ℚ) :
    net u (expanded u W o) t - net u (spiderProblem u) s - δ =
      COut (expanded u W o) t - (COut (spiderProblem u) s +
        ((Fintype.card A - 1 : ℕ) : ℚ) * (M u : ℚ) + δ) := by
  have hp : 1 ≤ Fintype.card A := Fintype.card_pos_iff.mpr ⟨o⟩
  simp only [net, ht, hs, card_univ, HubV, SpiderV, V, Fintype.card_sum, Fintype.card_fin,
    Nat.cast_add, Nat.cast_sub hp, Nat.cast_one]
  ring

private lemma embed_cross (W : SimpleGraph A) (o : A) (i j : SpiderV u.n) :
    CrossAdj (expanded u W o) (embed u o i) (embed u o j) ↔ CrossAdj (spiderProblem u) i j := by
  change hubAdj u W o _ _ ∨ hubAdj u W o _ _ ↔
    edge (fun _ => 0) i j ∨ edge (fun _ => 0) j i
  rcases i with ⟨i⟩ | ⟨e, b⟩ <;> rcases j with ⟨j⟩ | ⟨d, c⟩ <;>
    simp [hubAdj, embed, edge, Fin.eq_zero]

/-- An edge that is not internal to the core has both endpoints in the embedded spider. -/
private lemma edge_split {L R : Finset (HubV A u)}
    (hx : HasCrossingEdge (expanded u W o) L R) :
    ((L ∩ core A u).Nonempty ∧ (R ∩ core A u).Nonempty) ∨
    HasCrossingEdge (spiderProblem u) (traceSet u o L) (traceSet u o R) := by
  obtain ⟨x, hx, y, hy, h⟩ := hx
  have liftEdge (i j : SpiderV u.n) (hi : embed u o i = x) (hj : embed u o j = y) :
      HasCrossingEdge (spiderProblem u) (traceSet u o L) (traceSet u o R) := by
    subst x y
    exact ⟨i, mem_trace.mpr hx, j, mem_trace.mpr hy, (embed_cross W o i j).mp h⟩
  rcases x with a | ⟨e, b⟩ <;> rcases y with d | ⟨f, c⟩
  · exact .inl ⟨⟨_, mem_inter.mpr ⟨hx, by simp [core]⟩⟩, ⟨_, mem_inter.mpr ⟨hy, by simp [core]⟩⟩⟩
  · have ha : a = o := (h.resolve_right id).1
    exact .inr (liftEdge (.inl 0) (.inr (f, c)) (congrArg Sum.inl ha.symm) rfl)
  · have hd : d = o := (h.resolve_left id).1
    exact .inr (liftEdge (.inr (e, b)) (.inl 0) rfl (congrArg Sum.inl hd.symm))
  · exact .inr (liftEdge (.inr (e, b)) (.inr (f, c)) rfl rfl)

/-- The extra unit is due exactly when the current nonempty core portion has not
appeared intact. This is local to the current subtree, not the final core. -/
private def gap (t : JoinTree (HubV A u)) : ℚ :=
  if t.leafSet ∩ core A u = ∅ ∨ HasSupport t (t.leafSet ∩ core A u) then 0 else 1

private lemma gap_pure {t : JoinTree (HubV A u)} (h : t.leafSet ⊆ core A u) : gap t = 0 := by
  unfold gap
  exact ite_eq_left (.inr ⟨t, .refl _, (inter_eq_left.mpr h).symm⟩)

private lemma gap_merge {l r : JoinTree (HubV A u)}
    (h : l.leafSet ∩ core A u = ∅ ∨ r.leafSet ∩ core A u = ∅) :
    gap (.join l r) ≤ gap l + gap r := by
  have inherit_gap (p q : Prop) [Decidable p] [Decidable q] (h : q → p) :
      (if p then (0 : ℚ) else 1) ≤ (if q then 0 else 1) := by
    by_cases hq : q
    · simp [hq, h hq]
    · simp only [ite_eq_right hq]; split <;> norm_num
  unfold gap
  simp only [JoinTree.leafSet_join, union_inter_distrib_right]
  rcases h with h | h
  · rw [h, empty_union, ite_eq_left (Or.inl rfl), zero_add]
    apply inherit_gap
    exact Or.imp_right fun ⟨s, hs, he⟩ => ⟨s, .right hs, he⟩
  · rw [h, union_empty, ite_eq_left (Or.inl rfl), add_zero]
    apply inherit_gap
    exact Or.imp_right fun ⟨s, hs, he⟩ => ⟨s, .left hs, he⟩

private structure Kept (u : ThreePartitionInstance) (W : SimpleGraph A) (o : A)
    (t : JoinTree (HubV A u)) (s : JoinTree (SpiderV u.n)) : Prop where
  plan : On (spiderProblem u) (traceSet u o t.leafSet) s
  port : (t.leafSet ∩ core A u).Nonempty → Sum.inl o ∈ t.leafSet
  bound : net u (spiderProblem u) s + gap t ≤ net u (expanded u W o) t

private lemma merge_kept (hc : CardLaw u W o) {l r : JoinTree (HubV A u)}
    {a b : JoinTree (SpiderV u.n)}
    (ht : On (expanded u W o) (JoinTree.join l r).leafSet (.join l r))
    (hl : Kept u W o l a) (hr : Kept u W o r b) : Kept u W o (.join l r) (.join a b) := by
  obtain ⟨_, _, _, hd, hx, _⟩ := joinChildren ht
  have hnot : ¬((l.leafSet ∩ core A u).Nonempty ∧ (r.leafSet ∩ core A u).Nonempty) :=
    fun h => disjoint_left.mp hd (hl.port h.1) (hr.port h.2)
  have hd0 : Disjoint (traceSet u o l.leafSet) (traceSet u o r.leafSet) := by
    exact disjoint_left.mpr fun _ h h' => disjoint_left.mp hd (mem_trace.mp h) (mem_trace.mp h')
  have hplan : On (spiderProblem u) (traceSet u o (JoinTree.join l r).leafSet) (.join a b) := by
    rw [JoinTree.leafSet_join, trace_union]
    exact glue ⟨rfl, hd0, (edge_split hx).resolve_left hnot, ⟨a, hl.plan⟩, ⟨b, hr.plan⟩⟩
      hl.plan hr.plan
  refine ⟨hplan, ?_, ?_⟩
  · rw [JoinTree.leafSet_join, union_inter_distrib_right, union_nonempty, mem_union]
    exact Or.imp hl.port hr.port
  · have hg := gap_merge (l := l) (r := r) (by simpa only [← not_nonempty_iff_eq_empty,
      not_and_or] using hnot)
    have hne := hplan.1 ▸ leafSet_nonempty (JoinTree.join a b)
    rw [net_join u ht, hc.retained ht hne, net_join u (p := spiderProblem u)
      (l := a) (r := b) ⟨rfl, hplan.2⟩, hplan.1]
    linarith only [hl.bound, hr.bound, hg]

/-- When one branch vanishes, its `-M` is recovered at the suppressed join.
A mixed join pays the extra unit irrespective of the surviving child's gap. -/
private lemma suppress (hc : CardLaw u W o) {l r t : JoinTree (HubV A u)}
    {s : JoinTree (SpiderV u.n)} (ht : On (expanded u W o) t.leafSet t)
    (hside : t = .join l r ∨ t = .join r l)
    (hl : On (expanded u W o) l.leafSet l) (he : traceSet u o l.leafSet = ∅)
    (hr : Kept u W o r s) : Kept u W o t s := by
  have ⟨hu, hx, hn⟩ : t.leafSet = l.leafSet ∪ r.leafSet ∧
      HasCrossingEdge (expanded u W o) l.leafSet r.leafSet ∧
      net u (expanded u W o) t = (expanded u W o).card t.leafSet +
        net u (expanded u W o) l + net u (expanded u W o) r := by
    rcases hside with rfl | rfl
    · exact ⟨JoinTree.leafSet_join _ _, ht.2.2.1, net_join u ht⟩
    · obtain ⟨x, hxr, y, hyl, hxy⟩ := ht.2.2.1
      exact ⟨(JoinTree.leafSet_join _ _).trans (union_comm _ _),
        ⟨y, hyl, x, hxr, hxy.symm⟩, (net_join u ht).trans (add_right_comm _ _ _)⟩
  have hport : Sum.inl o ∈ t.leafSet := by
    rw [hu]
    apply mem_union_right
    apply hr.port
    rcases edge_split hx with h | ⟨x, hx, _⟩
    · exact h.2
    · simp [he] at hx
  refine ⟨by rw [hu, trace_union, he, empty_union]; exact hr.plan, fun _ => hport, ?_⟩
  have hprice : (M u : ℚ) + gap t ≤ (expanded u W o).card t.leafSet := by
    by_cases hp : t.leafSet ⊆ core A u
    · rw [hc.pure ht hp, gap_pure hp, add_zero]
    · have hgap : gap t ≤ 1 := by unfold gap; split <;> norm_num
      exact (add_le_add_right hgap _).trans (hc.mixed ht hport hp)
  have hgap : 0 ≤ gap r := by unfold gap; split <;> norm_num
  rw [hn, net_pure hc hl (trace_nil he).1]
  linarith only [hprice, hr.bound, hgap]

private lemma project_aux (hc : CardLaw u W o) {t : JoinTree (HubV A u)}
    (ht : On (expanded u W o) t.leafSet t) :
    match project u o t with
    | none => traceSet u o t.leafSet = ∅
    | some s => Kept u W o t s := by
  induction t with
  | leaf x =>
    rcases x with a | v
    · by_cases ha : a = o
      · subst a
        rw [project, ite_eq_left rfl]
        refine ⟨⟨?_, by simp, trivial⟩, fun _ => by simp, ?_⟩
        · ext (i | w) <;> simp [mem_trace, embed, Fin.eq_zero]
        · rw [gap_pure (by simp [core])]; simp [net]
      · rw [project, ite_eq_right ha]
        ext (i | w) <;> simp [mem_trace, embed, Ne.symm ha]
    · rw [project]
      refine ⟨⟨?_, by simp, trivial⟩, ?_, ?_⟩
      · ext (i | w) <;> simp [mem_trace, embed]
      · simp [core]
      · simp [net, gap, core]
  | join l r ihl ihr =>
    obtain ⟨hl, hr, _⟩ := joinChildren ht
    specialize ihl hl
    specialize ihr hr
    rw [project]
    cases h₁ : project u o l <;> rw [h₁] at ihl <;>
      cases h₂ : project u o r <;> rw [h₂] at ihr
    · change traceSet u o (JoinTree.join l r).leafSet = ∅
      rw [JoinTree.leafSet_join, trace_union, ihl, ihr, empty_union]
    · exact suppress hc ht (Or.inl rfl) hl ihl ihr
    · exact suppress hc ht (Or.inr rfl) hr ihr ihl
    · exact merge_kept hc ht ihl ihr

/-- Projection saves at least the hub expansion offset, with at least one
additional unit saved if the complete core never occurred as a subtree. -/
theorem project_lower (hc : CardLaw u W o) {t : JoinTree (HubV A u)}
    (ht : IsValidPlan (expanded u W o) t) :
    ∃ s, project u o t = some s ∧ IsValidPlan (spiderProblem u) s ∧
      COut (expanded u W o) t ≥ COut (spiderProblem u) s +
        ((Fintype.card A - 1 : ℕ) : ℚ) * (M u : ℚ) + (if HasSupport t (core A u) then 0 else 1) := by
  have h := project_aux hc (t := t) ⟨rfl, ht.1.1, ht.2⟩
  cases hp : project u o t <;> rw [hp] at h
  · exact ((trace_nil h).2 (ht.1.2.symm ▸ mem_univ _)).elim
  · rename_i s
    change Kept u W o t s at h
    have hplan : On (spiderProblem u) univ s := by
      simpa [ht.1.2, traceSet] using h.plan
    refine ⟨s, rfl, on_univ_iff_valid.mp hplan, ?_⟩
    have hg : gap t = (if HasSupport t (core A u) then 0 else 1) := by
      have hne : (core A u).Nonempty := ⟨Sum.inl o, by simp [core]⟩
      simp [gap, ht.1.2, hne.ne_empty]
    have hb := h.bound
    rw [← hg, ge_iff_le, ← sub_nonneg, ← net_univ (W := W) ht.1.2 hplan.1 o]
    linarith only [hb]

/-- Lift support by taking the full fiber over each original vertex. -/
private def fiber (A : Type) [Fintype A] (u : ThreePartitionInstance) (S : Finset (SpiderV u.n)) :
    Finset (HubV A u) := univ.filter fun v => collapse u v ∈ S

private lemma graft_join {b : JoinTree (HubV A u)} {l r : JoinTree (SpiderV u.n)}
    (ht : On (spiderProblem u) (JoinTree.join l r).leafSet (.join l r))
    (hl : On (expanded u W o) (fiber A u l.leafSet) (graft u b l))
    (hr : On (expanded u W o) (fiber A u r.leafSet) (graft u b r)) :
    On (expanded u W o) (fiber A u (JoinTree.join l r).leafSet) (graft u b (.join l r)) := by
  obtain ⟨_, _, _, hd, ⟨i, hi, j, hj, hx⟩, _⟩ := joinChildren ht
  refine glue ⟨?_, ?_, ?_, ⟨_, hl⟩, ⟨_, hr⟩⟩ hl hr
  · ext v; simp [fiber]
  · exact disjoint_left.mpr fun _ h h' => disjoint_left.mp hd
      (mem_filter.mp h).2 (mem_filter.mp h').2
  · exact ⟨embed u o i, by simp [fiber, collapse_embed, hi],
      embed u o j, by simp [fiber, collapse_embed, hj], (embed_cross W o i j).mpr hx⟩

private lemma graft_aux (hc : CardLaw u W o) {b : JoinTree (HubV A u)}
    (hb : On (expanded u W o) (core A u) b) {s : JoinTree (SpiderV u.n)}
    (hs : On (spiderProblem u) s.leafSet s) :
    On (expanded u W o) (fiber A u s.leafSet) (graft u b s) ∧
    (Sum.inl 0 ∈ s.leafSet → Subtree b (graft u b s)) ∧
    net u (expanded u W o) (graft u b s) = net u (spiderProblem u) s := by
  induction s with
  | leaf x =>
    rcases x with i | v
    · have h : fiber A u {Sum.inl i} = core A u := by
        ext (a | w) <;> simp [fiber, collapse, core, Fin.eq_zero]
      rw [JoinTree.leafSet_leaf, h, graft]
      refine ⟨hb, fun _ => .refl _, ?_⟩
      rw [net_pure hc (t := b) ⟨rfl, hb.2⟩ hb.1.subset]
      simp [net]
    · have h : fiber A u {Sum.inr v} = {Sum.inr v} := by
        ext (a | w) <;> simp [fiber, collapse]
      rw [JoinTree.leafSet_leaf, h, graft]
      exact ⟨⟨by simp, by simp, trivial⟩, by simp, by simp [net]⟩
  | join l r ihl ihr =>
    obtain ⟨hl, hr, _⟩ := joinChildren hs
    obtain ⟨hl', hbl, hnl⟩ := ihl hl
    obtain ⟨hr', hbr, hnr⟩ := ihr hr
    have hplan := graft_join hs hl' hr'
    refine ⟨hplan, ?_, ?_⟩
    · rw [JoinTree.leafSet_join, mem_union, graft]
      exact fun h => h.elim (fun h => .left (hbl h)) (fun h => .right (hbr h))
    · have htrace : traceSet u o (graft u b (.join l r)).leafSet = (JoinTree.join l r).leafSet := by
        rw [hplan.1]
        ext v; simp [mem_trace, fiber, collapse_embed]
      have hret := hc.retained (t := graft u b (.join l r)) ⟨rfl, hplan.2⟩
        (by rw [htrace]; exact leafSet_nonempty _)
      rw [htrace, graft] at hret
      rw [graft, net_join u (p := expanded u W o) (l := graft u b l) (r := graft u b r)
        ⟨rfl, hplan.2⟩, net_join u hs, hret, hnl, hnr]

/-- Any valid internal plan may replace the spider hub with the same exact cost shift. -/
theorem lift_exact (hc : CardLaw u W o) {b : JoinTree (HubV A u)}
    (hb : On (expanded u W o) (core A u) b) {s : JoinTree (SpiderV u.n)}
    (hs : IsValidPlan (spiderProblem u) s) :
    IsValidPlan (expanded u W o) (graft u b s) ∧ HasSupport (graft u b s) (core A u) ∧
    COut (expanded u W o) (graft u b s) = COut (spiderProblem u) s +
      ((Fintype.card A - 1 : ℕ) : ℚ) * (M u : ℚ) := by
  obtain ⟨hp, ht, hn⟩ := graft_aux hc hb (s := s) ⟨rfl, hs.1.1, hs.2⟩
  have hplan : On (expanded u W o) univ (graft u b s) := by simpa [hs.1.2, fiber] using hp
  refine ⟨on_univ_iff_valid.mp hplan, ⟨b, ht (by simp [hs.1.2]), hb.1⟩, ?_⟩
  have he := net_univ (W := W) hplan.1 hs.1.2 o 0
  rw [hn, sub_self, sub_zero, add_zero] at he
  exact sub_eq_zero.mp he.symm

end
end JoinOrder.CherryUniqueness
