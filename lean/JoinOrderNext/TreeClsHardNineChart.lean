import JoinOrderNext.TreeClsHardNineBase

/-! Bellman lower bounds for every valid plan, including all exact cherry counts.
Rows carry both a support mask and its neighborhood union. The certificate is checked
for closure from the leaves under *all* disjoint crossing pairs, not just edge cuts. -/

namespace JoinOrder.TreeClsHard.Nine

open QueryGraph FinMask

private structure Row where
  m : ℕ
  neighbors : ℕ
  scores : List Score

private def rows : List Row := [
  ⟨1, 274, [⟨0, 0⟩]⟩,
  ⟨2, 45, [⟨0, 0⟩]⟩,
  ⟨3, 319, [⟨1, 32⟩]⟩,
  ⟨4, 66, [⟨0, 0⟩]⟩,
  ⟨6, 111, [⟨1, 4096⟩]⟩,
  ⟨7, 383, [⟨1, 288⟩]⟩,
  ⟨8, 130, [⟨0, 0⟩]⟩,
  ⟨10, 175, [⟨1, 256⟩]⟩,
  ⟨11, 447, [⟨1, 48⟩]⟩,
  ⟨14, 239, [⟨1, 2304⟩]⟩,
  ⟨15, 511, [⟨1, 176⟩]⟩,
  ⟨16, 1, [⟨0, 0⟩]⟩,
  ⟨17, 275, [⟨1, 64⟩]⟩,
  ⟨19, 319, [⟨1, 64⟩]⟩,
  ⟨23, 383, [⟨1, 320⟩, ⟨2, 4416⟩]⟩,
  ⟨27, 447, [⟨1, 64⟩, ⟨2, 336⟩]⟩,
  ⟨31, 511, [⟨1, 192⟩, ⟨2, 464⟩]⟩,
  ⟨32, 2, [⟨0, 0⟩]⟩,
  ⟨34, 47, [⟨1, 512⟩]⟩,
  ⟨35, 319, [⟨1, 64⟩]⟩,
  ⟨38, 111, [⟨1, 4608⟩]⟩,
  ⟨39, 383, [⟨1, 320⟩]⟩,
  ⟨42, 175, [⟨1, 512⟩]⟩,
  ⟨43, 447, [⟨1, 64⟩]⟩,
  ⟨46, 239, [⟨1, 2560⟩]⟩,
  ⟨47, 511, [⟨1, 192⟩]⟩,
  ⟨51, 319, [⟨1, 96⟩, ⟨2, 608⟩]⟩,
  ⟨55, 383, [⟨1, 352⟩, ⟨2, 864⟩]⟩,
  ⟨59, 447, [⟨1, 80⟩, ⟨2, 352⟩]⟩,
  ⟨63, 511, [⟨1, 208⟩, ⟨2, 480⟩]⟩,
  ⟨64, 4, [⟨0, 0⟩]⟩,
  ⟨68, 70, [⟨1, 128⟩]⟩,
  ⟨70, 111, [⟨1, 1152⟩]⟩,
  ⟨71, 383, [⟨1, 352⟩, ⟨2, 224⟩]⟩,
  ⟨78, 239, [⟨1, 1664⟩, ⟨2, 896⟩]⟩,
  ⟨79, 511, [⟨1, 208⟩, ⟨2, 208⟩]⟩,
  ⟨87, 383, [⟨1, 384⟩, ⟨2, 256⟩]⟩,
  ⟨95, 511, [⟨1, 224⟩, ⟨2, 224⟩, ⟨3, 496⟩]⟩,
  ⟨102, 111, [⟨1, 2176⟩, ⟨2, 1664⟩]⟩,
  ⟨103, 383, [⟨1, 384⟩, ⟨2, 256⟩]⟩,
  ⟨110, 239, [⟨1, 2176⟩, ⟨2, 1152⟩]⟩,
  ⟨111, 511, [⟨1, 224⟩, ⟨2, 224⟩]⟩,
  ⟨119, 383, [⟨1, 416⟩, ⟨2, 288⟩, ⟨3, 800⟩]⟩,
  ⟨127, 511, [⟨1, 240⟩, ⟨2, 240⟩, ⟨3, 512⟩]⟩,
  ⟨128, 8, [⟨0, 0⟩]⟩,
  ⟨136, 138, [⟨1, 32⟩]⟩,
  ⟨138, 175, [⟨1, 160⟩]⟩,
  ⟨139, 447, [⟨1, 56⟩, ⟨2, 72⟩]⟩,
  ⟨142, 239, [⟨1, 1184⟩, ⟨2, 5152⟩]⟩,
  ⟨143, 511, [⟨1, 120⟩, ⟨2, 136⟩]⟩,
  ⟨155, 447, [⟨1, 64⟩, ⟨2, 80⟩]⟩,
  ⟨159, 511, [⟨1, 128⟩, ⟨2, 144⟩, ⟨3, 4512⟩]⟩,
  ⟨170, 175, [⟨1, 288⟩, ⟨2, 672⟩]⟩,
  ⟨171, 447, [⟨1, 64⟩, ⟨2, 80⟩]⟩,
  ⟨174, 239, [⟨1, 1312⟩, ⟨2, 1696⟩]⟩,
  ⟨175, 511, [⟨1, 128⟩, ⟨2, 144⟩]⟩,
  ⟨187, 447, [⟨1, 72⟩, ⟨2, 88⟩, ⟨3, 648⟩]⟩,
  ⟨191, 511, [⟨1, 136⟩, ⟨2, 152⟩, ⟨3, 712⟩]⟩,
  ⟨206, 239, [⟨1, 1440⟩, ⟨2, 544⟩]⟩,
  ⟨207, 511, [⟨1, 136⟩, ⟨2, 152⟩, ⟨3, 216⟩]⟩,
  ⟨223, 511, [⟨1, 144⟩, ⟨2, 160⟩, ⟨3, 224⟩]⟩,
  ⟨238, 239, [⟨1, 1568⟩, ⟨2, 672⟩, ⟨3, 1056⟩]⟩,
  ⟨239, 511, [⟨1, 144⟩, ⟨2, 160⟩, ⟨3, 224⟩]⟩,
  ⟨255, 511, [⟨1, 152⟩, ⟨2, 168⟩, ⟨3, 232⟩, ⟨4, 792⟩]⟩,
  ⟨256, 1, [⟨0, 0⟩]⟩,
  ⟨257, 275, [⟨1, 8⟩]⟩,
  ⟨259, 319, [⟨1, 12⟩]⟩,
  ⟨263, 383, [⟨1, 44⟩, ⟨2, 4136⟩]⟩,
  ⟨267, 447, [⟨1, 14⟩, ⟨2, 266⟩]⟩,
  ⟨271, 511, [⟨1, 30⟩, ⟨2, 282⟩]⟩,
  ⟨273, 275, [⟨1, 16⟩]⟩,
  ⟨275, 319, [⟨1, 16⟩]⟩,
  ⟨279, 383, [⟨1, 48⟩, ⟨2, 4144⟩]⟩,
  ⟨283, 447, [⟨1, 16⟩, ⟨2, 268⟩]⟩,
  ⟨287, 511, [⟨1, 32⟩, ⟨2, 284⟩]⟩,
  ⟨291, 319, [⟨1, 16⟩, ⟨2, 524⟩]⟩,
  ⟨295, 383, [⟨1, 48⟩, ⟨2, 556⟩]⟩,
  ⟨299, 447, [⟨1, 16⟩, ⟨2, 268⟩]⟩,
  ⟨303, 511, [⟨1, 32⟩, ⟨2, 284⟩]⟩,
  ⟨307, 319, [⟨1, 20⟩, ⟨2, 528⟩]⟩,
  ⟨311, 383, [⟨1, 52⟩, ⟨2, 560⟩]⟩,
  ⟨315, 447, [⟨1, 18⟩, ⟨2, 270⟩]⟩,
  ⟨319, 511, [⟨1, 34⟩, ⟨2, 286⟩]⟩,
  ⟨327, 383, [⟨1, 52⟩, ⟨2, 148⟩]⟩,
  ⟨335, 511, [⟨1, 34⟩, ⟨2, 146⟩, ⟨3, 398⟩]⟩,
  ⟨343, 383, [⟨1, 56⟩, ⟨2, 152⟩]⟩,
  ⟨351, 511, [⟨1, 36⟩, ⟨2, 148⟩, ⟨3, 400⟩]⟩,
  ⟨359, 383, [⟨1, 56⟩, ⟨2, 152⟩, ⟨3, 660⟩]⟩,
  ⟨367, 511, [⟨1, 36⟩, ⟨2, 148⟩, ⟨3, 400⟩]⟩,
  ⟨375, 383, [⟨1, 60⟩, ⟨2, 156⟩, ⟨3, 664⟩]⟩,
  ⟨383, 511, [⟨1, 38⟩, ⟨2, 150⟩, ⟨3, 402⟩]⟩,
  ⟨395, 447, [⟨1, 15⟩, ⟨2, 45⟩]⟩,
  ⟨399, 511, [⟨1, 23⟩, ⟨2, 53⟩, ⟨3, 4176⟩]⟩,
  ⟨411, 447, [⟨1, 16⟩, ⟨2, 46⟩]⟩,
  ⟨415, 511, [⟨1, 24⟩, ⟨2, 54⟩, ⟨3, 4184⟩]⟩,
  ⟨427, 447, [⟨1, 16⟩, ⟨2, 46⟩, ⟨3, 557⟩]⟩,
  ⟨431, 511, [⟨1, 24⟩, ⟨2, 54⟩, ⟨3, 565⟩]⟩,
  ⟨443, 447, [⟨1, 17⟩, ⟨2, 47⟩, ⟨3, 558⟩]⟩,
  ⟨447, 511, [⟨1, 25⟩, ⟨2, 55⟩, ⟨3, 566⟩]⟩,
  ⟨463, 511, [⟨1, 25⟩, ⟨2, 55⟩, ⟨3, 175⟩]⟩,
  ⟨479, 511, [⟨1, 26⟩, ⟨2, 56⟩, ⟨3, 176⟩]⟩,
  ⟨495, 511, [⟨1, 26⟩, ⟨2, 56⟩, ⟨3, 176⟩, ⟨4, 687⟩]⟩,
  ⟨511, 511, [⟨1, 27⟩, ⟨2, 57⟩, ⟨3, 177⟩, ⟨4, 688⟩]⟩
]

private instance (x y : V) : Decidable (CrossAdj problem x y) := by
  unfold CrossAdj; infer_instance

private def seed (v : V) (r : Row) : Bool :=
  r.m == bit v && single r.m && covers r.scores ⟨0, 0⟩ &&
    (List.finRange 9).all fun w => decide (CrossAdj problem v w → r.neighbors.testBit w.val = true)

private def closed (l r : Row) : Bool :=
  if l.m &&& r.m = 0 ∧ l.neighbors &&& r.m ≠ 0 then
    rows.any fun t => t.m == (l.m ||| r.m) && t.neighbors == (l.neighbors ||| r.neighbors) &&
      !single t.m && l.scores.all fun x => r.scores.all fun y =>
        covers t.scores ((x.plus y).plus (merge l.m r.m))
  else true

private theorem seeded : ∀ v, rows.any (seed v) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem closure : (rows.all fun l => rows.all (closed l)) = true := by
  decide +kernel

private theorem rootCheck : (rows.all fun r =>
    if r.m = 511 then r.scores.all fun x =>
      decide (27 ≤ x.c ∧ (x.h = 4 → 688 ≤ x.c))
    else true) = true := by decide +kernel

private def tracks (r : Row) (t : JoinTree V) : Prop :=
  r.m = mask t.leafSet ∧ single r.m = (profile t).singleton ∧
  (∀ v ∈ t.leafSet, ∀ w, CrossAdj problem v w → r.neighbors.testBit w.val = true) ∧
  ∃ x ∈ r.scores, x.h = (profile t).cherries ∧ (x.c : ℚ) ≤ 64 * COut problem t

private theorem crossing {l r : Row} {s t : JoinTree V} (hs : tracks l s) (ht : tracks r t)
    (he : HasCrossingEdge problem s.leafSet t.leafSet) : l.neighbors &&& r.m ≠ 0 := by
  obtain ⟨v,hv,w,hw,hvw⟩ := he
  intro h
  have hb := congrArg (fun m => m.testBit w.val) h
  simp [Nat.testBit_and, hs.2.2.1 v hv w hvw, ht.1, (at_mask t.leafSet w).mpr hw] at hb

private theorem planBound (t : JoinTree V) (hn : t.leaves.Nodup) (hc : NoCrossProducts problem t) :
    ∃ r ∈ rows, tracks r t := by
  induction t with
  | leaf v =>
    obtain ⟨r, hr, h⟩ := List.any_eq_true.mp (seeded v)
    simp only [seed, Bool.and_eq_true, beq_iff_eq, covers_iff, List.all_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨hm,hs⟩,x,hx,hch,hc⟩,hw⟩ := h
    refine ⟨r, hr, by simpa [mask_singleton] using hm, hs, ?_, x, hx, hch, ?_⟩
    · intro u hu w hwu
      simp only [JoinTree.leafSet_leaf, Finset.mem_singleton] at hu
      exact hw w (List.mem_finRange w) (hu ▸ hwu)
    · simp [Nat.eq_zero_of_le_zero hc]
  | join s t leftIH rightIH =>
    have hd := children_leafSets_disjoint s t hn
    rw [JoinTree.leaves_join, List.nodup_append] at hn
    obtain ⟨he,hcs,hct⟩ := hc
    obtain ⟨l,hl,hsl⟩ := leftIH hn.1 hcs
    obtain ⟨r,hr,htr⟩ := rightIH hn.2.1 hct
    have ok := List.all_eq_true.mp (List.all_eq_true.mp closure l hl) r hr
    have hd' : l.m &&& r.m = 0 := by rw [hsl.1, htr.1]; exact mask_disjoint hd
    rw [closed, ite_eq_left ⟨hd', crossing hsl htr he⟩] at ok
    obtain ⟨u,hu,h⟩ := List.any_eq_true.mp ok
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true, covers_iff] at h
    obtain ⟨⟨⟨hm,hb⟩,hs⟩,hk⟩ := h
    obtain ⟨x,hx,hxh,hxc⟩ := hsl.2.2.2
    obtain ⟨y,hy,hyh,hyc⟩ := htr.2.2.2
    obtain ⟨z,hz,hzh,hzc⟩ := hk x hx y hy
    refine ⟨u, hu, ?_, hs, ?_, z, hz, ?_, ?_⟩
    · rw [JoinTree.leafSet_join, mask_union, hm, hsl.1, htr.1]
    · intro v hv w hvw
      rw [hb, Nat.testBit_or, Bool.or_eq_true]
      rcases Finset.mem_union.mp (JoinTree.leafSet_join s t ▸ hv) with hv | hv
      · exact .inl (hsl.2.2.1 v hv w hvw)
      · exact .inr (htr.2.2.1 v hv w hvw)
    · simp only [hzh, Score.plus, merge, hxh, hyh, hsl.2.1, htr.2.1, profile, Profile.join]
    · change z.c ≤ x.c + y.c + charge (l.m ||| r.m) at hzc
      rw [hsl.1, htr.1, ← mask_union] at hzc
      have hzc' : (z.c : ℚ) ≤ x.c + (y.c : ℚ) + (charge (mask (s.leafSet ∪ t.leafSet)) : ℚ) := by
        exact_mod_cast hzc
      rw [charge_eq] at hzc'
      rw [COut_join]
      linarith

theorem single_profile (t : JoinTree V) (hn : t.leaves.Nodup) (hc : NoCrossProducts problem t) :
    single (mask t.leafSet) = (profile t).singleton := by
  obtain ⟨r, _, h⟩ := planBound t hn hc
  rw [← h.1, h.2.1]

theorem all_plans (t : JoinTree V) (hv : IsValidPlan problem t) :
    27 / 64 ≤ COut problem t ∧ ((cherries t).length = 4 → 43 / 4 ≤ COut problem t) := by
  obtain ⟨r,hr,h⟩ := planBound t hv.1.1 hv.2
  have hm : r.m = 511 := by rw [h.1, hv.1.2]; decide +kernel
  obtain ⟨x,hx,hch,hcost⟩ := h.2.2.2
  rw [profile_cherries] at hch
  have hr' := List.all_eq_true.mp rootCheck r hr
  rw [ite_eq_left hm] at hr'
  obtain ⟨hc,hh⟩ := of_decide_eq_true (List.all_eq_true.mp hr' x hx)
  constructor
  · have : (27 : ℚ) ≤ x.c := by exact_mod_cast hc
    linarith
  · intro h4
    have : (688 : ℚ) ≤ x.c := by exact_mod_cast hh (hch.trans h4)
    linarith

theorem unrestricted_optimum : IsOptimumValue problem (27 / 64) :=
  ⟨⟨optimum, optimum_facts.1, optimum_facts.2.2⟩, fun t h => (all_plans t h).1⟩

theorem four_optimum : IsValidPlan problem witness ∧ (cherries witness).length = 4 ∧
    COut problem witness = 43 / 4 ∧
    ∀ t, IsValidPlan problem t → (cherries t).length = 4 → 43 / 4 ≤ COut problem t :=
  ⟨witness_facts.1, witness_facts.2.1, witness_facts.2.2.1, fun t h => (all_plans t h).2⟩

end JoinOrder.TreeClsHard.Nine
