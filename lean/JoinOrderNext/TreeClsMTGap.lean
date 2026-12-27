import JoinOrderNext.TreeClsMTRank

/-!
# Rank across an exterior gap

Along a path with a fixed hole, each exterior join contributes a positive
slope in the incoming word parameter. A right turn uses the weight (including
the entering edge) of the changed component, not its mass. The two possible
moves across the path bound the endpoint ranks by the same quotient.
-/

namespace JoinOrder.TreeClsMT

open Finset JoinTree

variable {V : Type*} [DecidableEq V] {G : Rooted V} {d : Data V}
variable {a s t W : JoinTree V} {U Y : List (JoinTree V)}

namespace Gap

private def neutral (d : Data V) : ℚ := if d.mul then 1 else 0

private def slope (d : Data V) (b : ℚ) : ℚ := if d.mul then b else 1

private theorem weight_pos (hd : d.Positive) (hm : d.mul = true) (t : JoinTree V) :
    0 < d.weight t := by
  simp only [Data.weight, Data.agg, hm, ite_true]
  exact Finset.prod_pos fun i _ => (hd hm).2 i

private theorem slope_pos (hd : d.Positive) (t : JoinTree V) : 0 < slope d (d.mass t) := by
  cases hm : d.mul with
  | false => simp [slope, hm]
  | true =>
    simp only [slope, Data.mass, Data.op, Data.agg, hm, ite_true]
    exact mul_pos ((hd hm).1 _) (Finset.prod_pos fun i _ => (hd hm).2 i)

omit [DecidableEq V] in
private theorem op_assoc (d : Data V) (x y z : ℚ) :
    d.op (d.op x y) z = d.op x (d.op y z) := by
  cases hm : d.mul <;> simp [Data.op, hm, mul_assoc, add_assoc]

omit [DecidableEq V] in
private theorem op_right_comm (d : Data V) (x y z : ℚ) :
    d.op (d.op x y) z = d.op (d.op x z) y := by
  cases hm : d.mul <;> simp [Data.op, hm, mul_right_comm, add_right_comm]

private theorem agg_union (d : Data V) {S T : Finset V} (h : Disjoint S T) :
    d.agg d.q (S ∪ T) = d.op (d.agg d.q S) (d.agg d.q T) := by
  simp only [Data.agg, Data.op, prod_union h, sum_union h]
  cases d.mul <;> rfl

private theorem join_mass (d : Data V) {l r : JoinTree V} (h : Disjoint l.leafSet r.leafSet) :
    d.mass (join l r) = d.op (d.mass l) (d.weight r) := by
  have ha := disjoint_left.mp h (apex_mem l)
  unfold Data.mass Data.weight
  rw [apex, leafSet_join, erase_union_distrib, erase_eq_of_notMem ha,
    agg_union d (h.mono_left (erase_subset _ _)), op_assoc]

private theorem join_weight (d : Data V) {l r : JoinTree V} (h : Disjoint l.leafSet r.leafSet) :
    d.weight (join l r) = d.op (d.weight l) (d.weight r) := by
  rw [Data.weight, leafSet_join, agg_union d h]; rfl

private structure Shift (d : Data V) (a t : JoinTree V) (v : ℚ) : Prop where
  mass : d.mass t = d.op (d.mass a) v
  weight : d.weight t = d.op (d.weight a) v

private theorem Shift.left {v : ℚ} (h : Shift d a t v) {r : JoinTree V}
    (ha : Disjoint a.leafSet r.leafSet) (ht : Disjoint t.leafSet r.leafSet) :
    Shift d (join a r) (join t r) v := by
  constructor
  · rw [join_mass d ht, join_mass d ha, h.mass, op_right_comm]
  · rw [join_weight d ht, join_weight d ha, h.weight, op_right_comm]

private theorem Shift.right {v : ℚ} (h : Shift d a t v) {l : JoinTree V}
    (ha : Disjoint l.leafSet a.leafSet) (ht : Disjoint l.leafSet t.leafSet) :
    Shift d (join l a) (join l t) v := by
  constructor
  · rw [join_mass d ht, join_mass d ha, h.weight, op_assoc]
  · rw [join_weight d ht, join_weight d ha, h.weight, op_assoc]

private theorem Shift.delta {v : ℚ} (h : Shift d a t v) :
    d.mass t - d.mass a = slope d (d.mass a) * (v - neutral d) := by
  rw [h.mass]
  cases hm : d.mul <;> simp [Data.op, slope, neutral, hm]
  ring

/-- The same oriented context can take any replacement with the same apex.
Its support outside the hole and its cost slope are independent of that replacement. -/
private structure Exterior (G : Rooted V) (d : Data V) (a s W : JoinTree V)
    (f : JoinTree V → JoinTree V) (E : Finset V) (k : ℚ) : Prop where
  atHole : f s = W
  outside : Disjoint E (G.cone (apex a))
  nonneg : 0 ≤ k
  pos : apex W ∉ G.cone (apex a) → 0 < k
  plug : ∀ {t}, Oriented G t → apex t = apex a →
    Oriented G (f t) ∧ apex (f t) = apex W ∧ (f t).leafSet = t.leafSet ∪ E
  change : ∀ {t v}, Oriented G t → apex t = apex a → Shift d a t v →
    Shift d (f a) (f t) v ∧
    d.cost (f t) - d.cost (f a) = d.cost t - d.cost a + k * (v - neutral d)

private theorem Exterior.support {f E k} (H : Exterior G d a s W f E k)
    (hs : Oriented G s) (hap : apex s = apex a) : W.leafSet = s.leafSet ∪ E := by
  rw [← H.atHole]
  exact (H.plug hs hap).2.2

private theorem children {l r : JoinTree V} (h : Oriented G (join l r)) :
    Oriented G l ∧ Oriented G r ∧ Disjoint l.leafSet r.leafSet ∧ G.par (apex r) ∈ l.leafSet := by
  cases h with
  | join hl hr hd hp => exact ⟨hl, hr, hd, hp⟩

private theorem off_path {l r : JoinTree V} {E : Finset V}
    (h : ∀ v ∈ l.leafSet ∪ r.leafSet, v ∈ G.cone (apex a) → v ∈ s.leafSet)
    (hd : Disjoint l.leafSet r.leafSet) (he : l.leafSet = s.leafSet ∪ E) :
    Disjoint r.leafSet (G.cone (apex a)) ∧ Disjoint E r.leafSet := by
  rw [he, disjoint_union_left] at hd
  exact ⟨disjoint_left.mpr fun _ hr hc =>
    disjoint_right.mp hd.1 hr (h _ (mem_union_right _ hr) hc), hd.2⟩

private theorem exterior (hd : d.Positive) (ha : Oriented G a) (hs : Oriented G s)
    (hap : apex s = apex a) (sub : Subtree s W) (hw : Oriented G W)
    (hc : ∀ v ∈ W.leafSet, v ∈ G.cone (apex a) → v ∈ s.leafSet) :
    ∃ f E k, Exterior G d a s W f E k := by
  induction sub with
  | refl =>
    refine ⟨id, ∅, 0, rfl, disjoint_empty_left _, le_rfl, ?_, ?_, ?_⟩
    · exact fun h => (h (hap.symm ▸ G.self _)).elim
    · exact fun ht he => ⟨ht, he.trans hap.symm, (union_empty _).symm⟩
    · exact fun _ _ ht => ⟨ht, by simp⟩
  | @left l r _ ih =>
    obtain ⟨hl, hr, hdis, hp⟩ := children hw
    rw [leafSet_join] at hc
    obtain ⟨f, E, k, H⟩ := ih hl fun v hv => hc v (mem_union_left _ hv)
    have he := H.support hs hap
    obtain ⟨hout, hext⟩ := off_path (l := l) (r := r) hc hdis he
    have hpE : G.par (apex r) ∈ E := by
      rw [he, mem_union] at hp
      have hn := disjoint_left.mp hout (apex_mem r)
      have hne := (ne_of_mem_of_not_mem (G.self _) hn).symm
      have hpar := mt (G.cut _ _ hne).mp hn
      exact hp.resolve_left fun hm => hpar (hs.inside (hap.symm ▸ G.self _) hm)
    have dis : ∀ {t}, Oriented G t → apex t = apex a → Disjoint (f t).leafSet r.leafSet := by
      intro t ht heq
      rw [(H.plug ht heq).2.2, disjoint_union_left]
      exact ⟨hout.symm.mono_left (ht.inside (heq.symm ▸ G.self _)), hext⟩
    have hk := add_pos_of_nonneg_of_pos H.nonneg (slope_pos hd (join (f a) r))
    refine ⟨fun t => join (f t) r, E ∪ r.leafSet, _, congrArg (join · r) H.atHole,
      disjoint_union_left.mpr ⟨H.outside, hout⟩, hk.le, fun _ => hk, ?_, ?_⟩
    · intro t ht heq
      obtain ⟨ho, hapex, hset⟩ := H.plug ht heq
      refine ⟨.join ho hr (dis ht heq) ?_, hapex, ?_⟩
      · rw [hset]; exact mem_union_right _ hpE
      · rw [leafSet_join, hset, union_assoc]
    · intro t v ht heq hv
      obtain ⟨shift, cost⟩ := H.change ht heq hv
      have next := shift.left (dis ha rfl) (dis ht heq)
      refine ⟨next, ?_⟩
      simp only [Data.cost]
      linarith only [cost, next.delta]
  | @right l r _ ih =>
    obtain ⟨hl, hr, hdis, hp⟩ := children hw
    rw [leafSet_join] at hc
    obtain ⟨f, E, k, H⟩ := ih hr fun v hv => hc v (mem_union_right _ hv)
    have he := H.support hs hap
    rw [union_comm] at hc
    obtain ⟨hout, hext⟩ := off_path (l := r) (r := l) hc hdis.symm he
    have dis : ∀ {t}, Oriented G t → apex t = apex a → Disjoint l.leafSet (f t).leafSet := by
      intro t ht heq
      rw [(H.plug ht heq).2.2, disjoint_union_right]
      exact ⟨hout.mono_right (ht.inside (heq.symm ▸ G.self _)), hext.symm⟩
    have hk := add_pos_of_nonneg_of_pos H.nonneg (slope_pos hd (join l (f a)))
    refine ⟨fun t => join l (f t), E ∪ l.leafSet, _, congrArg (join l) H.atHole,
      disjoint_union_left.mpr ⟨H.outside, hout⟩, hk.le, fun _ => hk, ?_, ?_⟩
    · intro t ht heq
      obtain ⟨ho, hapex, hset⟩ := H.plug ht heq
      refine ⟨.join hl ho (dis ht heq) ?_, rfl, ?_⟩
      · rw [hapex]; exact hp
      · rw [leafSet_join, hset, union_comm l.leafSet, union_assoc]
    · intro t v ht heq hv
      obtain ⟨shift, cost⟩ := H.change ht heq hv
      have next := shift.right (dis ha rfl) (dis ht heq)
      refine ⟨next, ?_⟩
      simp only [Data.cost]
      linarith only [cost, next.delta]

omit [DecidableEq V] in
private theorem spine_apex (t : JoinTree V) (w : List (JoinTree V)) :
    apex (appendSpine t w) = apex t := by
  induction w generalizing t with
  | nil => rfl
  | cons x xs ih => rw [appendSpine_cons, ih, apex]

private theorem spine_base (ht : Oriented G (appendSpine t U)) : Oriented G t := by
  induction U generalizing t with
  | nil => exact ht
  | cons x xs ih => exact (children (ih (t := join t x) ht)).1

private theorem subtree_base (h : Subtree s W) (hw : Oriented G W) : Oriented G s := by
  induction h with
  | refl => exact hw
  | left _ ih => exact ih (children hw).1
  | right _ ih => exact ih (children hw).2.1

private theorem spine_inside (ht : Oriented G (appendSpine t U)) :
    ∀ x ∈ U, Side G (apex t) true x := by
  induction U generalizing t with
  | nil => simp
  | cons x xs ih =>
    rw [appendSpine_cons] at ht
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · have h := (spine_base ht).cone
      rw [leafSet_join] at h
      exact fun _ hv => h (mem_union_right _ hv)
    · exact ih ht y hy

private theorem spine_union {a b : JoinTree V} {E : Finset V}
    (he : b.leafSet = a.leafSet ∪ E) (w : List (JoinTree V)) :
    (appendSpine b w).leafSet = (appendSpine a w).leafSet ∪ E := by
  induction w generalizing a b with
  | nil => exact he
  | cons x xs ih =>
    rw [appendSpine_cons, appendSpine_cons]
    apply ih
    rw [leafSet_join, leafSet_join, he, union_right_comm]

/-- Exterior vertices cannot supply any attachment edge for this word. -/
private theorem transport {b : JoinTree V} {E : Finset V}
    (ha : Oriented G a) (hb : Oriented G b) (he : b.leafSet = a.leafSet ∪ E)
    (hout : Disjoint E (G.cone (apex a))) (hw : ∀ x ∈ U, Side G (apex a) true x) :
    Oriented G (appendSpine b U) ↔ Oriented G (appendSpine a U) := by
  induction U generalizing a b with
  | nil => exact iff_of_true hb ha
  | cons x xs ih =>
    have hx : x.leafSet ⊆ G.cone (apex a) := hw x List.mem_cons_self
    have hset : (join b x).leafSet = (join a x).leafSet ∪ E := by
      rw [leafSet_join, leafSet_join, he, union_right_comm]
    have step : Oriented G (join b x) ↔ Oriented G (join a x) := by
      constructor
      · intro h
        obtain ⟨_, ho, hd, hp⟩ := children h
        rw [he, disjoint_union_left] at hd
        rw [he, mem_union] at hp
        have hn := ne_of_mem_of_not_mem (apex_mem x) (disjoint_left.mp hd.1 (apex_mem a))
        have hc := (G.cut _ _ hn).mpr (hx (apex_mem x))
        exact .join ha ho hd.1 (hp.resolve_right (disjoint_right.mp hout hc))
      · intro h
        obtain ⟨_, ho, hd, hp⟩ := children h
        refine .join hb ho ?_ ?_
        · rw [he, disjoint_union_left]; exact ⟨hd, hout.mono_right hx⟩
        · rw [he]; exact mem_union_left _ hp
    rw [appendSpine_cons, appendSpine_cons]
    have rest : ∀ y ∈ xs, Side G (apex (join a x)) true y :=
      fun y hy => hw y (List.mem_cons_of_mem _ hy)
    constructor
    · intro h
      have joined := spine_base h
      exact (ih (step.mp joined) joined hset hout rest).mp h
    · intro h
      have joined := spine_base h
      exact (ih joined (step.mpr joined) hset hout rest).mpr h

private def amount (d : Data V) (w : List (JoinTree V)) : ℚ :=
  if d.mul then (w.map d.weight).prod else (w.map d.weight).sum

private def scale (d : Data V) (w : List (JoinTree V)) : ℚ :=
  if d.mul then d.prefixSum w else w.length

private theorem amount_pos (hd : d.Positive) (hm : d.mul = true) (w : List (JoinTree V)) :
    0 < amount d w := by
  simp only [amount, hm, ite_true]
  induction w with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons]
    exact mul_pos (weight_pos hd hm _) ih

private theorem scale_pos (hd : d.Positive) (hw : U ≠ []) : 0 < scale d U := by
  cases hm : d.mul with
  | false => simpa [scale, hm] using (List.length_pos_iff.mpr hw)
  | true =>
    simp only [scale, hm, ite_true]
    induction U with
    | nil => exact (hw rfl).elim
    | cons x xs ih =>
      rw [Data.prefixSum]
      refine mul_pos (weight_pos hd hm x) (add_pos_of_pos_of_nonneg zero_lt_one ?_)
      by_cases he : xs = []
      · rw [he, Data.prefixSum]
      · exact (ih he).le

private theorem spine_shift (d : Data V) (h : Oriented G (appendSpine t U)) :
    Shift d t (appendSpine t U) (amount d U) := by
  induction U generalizing t with
  | nil =>
    constructor <;> cases hm : d.mul <;> simp [amount, Data.op, hm]
  | cons x xs ih =>
    rw [appendSpine_cons] at h ⊢
    have hd := (children (spine_base h)).2.2.1
    have he : amount d (x :: xs) = d.op (d.weight x) (amount d xs) := by
      cases hm : d.mul <;> simp [amount, Data.op, hm]
    constructor
    · rw [(ih h).mass, join_mass d hd, op_assoc, he]
    · rw [(ih h).weight, join_weight d hd, op_assoc, he]

/-- Subtracting two executions cancels all preparations and additive intercepts. -/
private theorem spine_cost (d : Data V) (ha : Oriented G (appendSpine a U))
    (ht : Oriented G (appendSpine t U)) :
    d.cost (appendSpine a U) - d.cost (appendSpine t U) =
      d.cost a - d.cost t + (d.mass a - d.mass t) * scale d U := by
  induction U generalizing a t with
  | nil => simp [scale, Data.prefixSum]
  | cons x xs ih =>
    simp only [appendSpine_cons] at ha ht ⊢
    have disA := (children (spine_base ha)).2.2.1
    have disT := (children (spine_base ht)).2.2.1
    rw [ih ha ht, Data.cost, Data.cost, join_mass d disA, join_mass d disT]
    cases hm : d.mul <;> simp [Data.op, scale, Data.prefixSum, hm] <;> ring

private theorem rank_eq (d : Data V) (w : List (JoinTree V)) :
    d.rank w = (amount d w - neutral d) / scale d w := by
  cases hm : d.mul <;> simp [Data.rank, amount, scale, neutral, hm]

private theorem between (hd : d.Positive) (hU : U ≠ []) (hY : Y ≠ [])
    {k b z : ℚ} (hk : 0 < k)
    (hu : k * (amount d U - neutral d) ≤ (b - z) * scale d U)
    (hy : (d.op b (amount d U) - d.op z (amount d U)) * scale d Y ≤
      k * (d.op (amount d U) (amount d Y) - amount d U)) :
    d.rank U ≤ d.rank Y := by
  have hr : (b - z) * scale d Y ≤ k * (amount d Y - neutral d) := by
    cases hm : d.mul with
    | false =>
      simp only [Data.op, neutral, hm, Bool.false_eq_true, ite_false] at hy ⊢
      linarith only [hy]
    | true =>
      apply (mul_le_mul_iff_right₀ (amount_pos hd hm U)).mp
      simp only [Data.op, neutral, hm, ite_true] at hy ⊢
      linarith only [hy]
  rw [rank_eq, rank_eq]
  apply le_trans (b := (b - z) / k)
  · apply (div_le_div_iff₀ (scale_pos hd hU) hk).mpr
    rwa [mul_comm _ k]
  · apply (div_le_div_iff₀ hk (scale_pos hd hY)).mpr
    rwa [mul_comm _ k]

end Gap

open Gap in
/-- In a best plan the word before an exterior gap has rank at most that of the inward word
after it. The gap may turn either way on the path from the inner spine to `W`. -/
theorem gap_rank (hd : d.Positive) (hU : U ≠ []) (hY : Y ≠ [])
    (sub : Subtree (appendSpine a U) W)
    (hc : W.leafSet ∩ G.cone (apex a) = (appendSpine a U).leafSet)
    (hout : apex W ∉ G.cone (apex a)) (hin : ∀ y ∈ Y, Side G (apex a) true y)
    (best : Best G d (appendSpine W Y)) : d.rank U ≤ d.rank Y := by
  let s := appendSpine a U
  have hw := spine_base best.1
  have hs : Oriented G s := subtree_base sub hw
  have ha := spine_base hs
  have hap : apex s = apex a := spine_apex a U
  obtain ⟨f, E, k, H⟩ := exterior hd ha hs hap sub hw fun v hv hi =>
    hc ▸ mem_inter.mpr ⟨hv, hi⟩
  have he := H.support hs hap
  have su := spine_shift d hs
  obtain ⟨sw, dw⟩ := H.change hs hap su
  rw [H.atHole] at sw dw
  have hy : ∀ y ∈ Y, Side G (apex s) true y := hap.symm ▸ hin
  have hE : Disjoint E (G.cone (apex s)) := hap.symm ▸ H.outside
  have hsy := (transport hs hw he hE hy).mp best.1
  apply between hd hU hY (H.pos hout) (b := d.mass (f a)) (z := d.mass a)
  · -- Move U after the gap. This keeps the mass seen by Y unchanged.
    obtain ⟨hf, hfa, hfe⟩ := H.plug ha rfl
    have hfu := (transport ha hf hfe H.outside (spine_inside hs)).mpr hs
    have hfeu := spine_union hfe U
    have hfuy := (transport hs hfu hfeu hE hy).mpr hsy
    have cmp := best.2 _ hfuy (by rw [spine_apex, spine_apex, spine_apex, hfa])
      ((spine_union hfeu Y).trans (spine_union he Y).symm)
    have dy := spine_cost d best.1 hfuy
    rw [sw.mass, (spine_shift d hfu).mass, sub_self, zero_mul] at dy
    linarith only [cmp, dy, dw, spine_cost d hfu hs]
  · -- Move Y before the gap, keeping the exterior context fixed.
    have ht := (spine_apex s Y).trans hap
    obtain ⟨hf, hfa, hfe⟩ := H.plug hsy ht
    have cmp := best.2 _ hf (hfa.trans (spine_apex W Y).symm)
      (hfe.trans (spine_union he Y).symm)
    have sy := spine_shift d hsy
    have sty : Shift d a (appendSpine s Y) (d.op (amount d U) (amount d Y)) := by
      constructor
      · rw [sy.mass, su.mass, op_assoc]
      · rw [sy.weight, su.weight, op_assoc]
    have dt := (H.change hsy ht sty).2
    have dy := spine_cost d best.1 hsy
    rw [sw.mass, su.mass] at dy
    linarith only [cmp, dt, dy, dw]

end JoinOrder.TreeClsMT
