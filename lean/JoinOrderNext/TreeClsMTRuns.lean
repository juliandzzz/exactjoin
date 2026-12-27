import JoinOrderNext.TreeClsMTRank

/-!
# Ranks of maximal runs on an optimal spine

Cut the task word into alternating runs inside and outside a cone. Once its
entrance has been acquired, consecutive runs can be exchanged. Comparing the
costs gives nondecreasing run ranks, hence a bound on the first run by the
rank of the entire word. Both models use the same positive-weight argument.
-/

namespace JoinOrder.TreeClsMT

open Finset JoinTree

variable {α : Type*} [DecidableEq α] {d : Data α} {G : Rooted α} {i : α}
    {a x : JoinTree α} {U V w : List (JoinTree α)}

private theorem weight_pos (hd : d.Positive) (hm : d.mul = true) (x : JoinTree α) :
    0 < d.weight x := by
  simp only [Data.weight, Data.agg, hm, ite_true]
  exact prod_pos fun v _ => (hd hm).2 v

private theorem word_prod_pos (hd : d.Positive) (hm : d.mul = true) (w : List (JoinTree α)) :
    0 < (w.map d.weight).prod := by
  induction w with
  | nil => exact zero_lt_one
  | cons x w ih => exact mul_pos (weight_pos hd hm x) ih

private theorem prefix_pos (hd : d.Positive) (hm : d.mul = true) (hw : w ≠ []) :
    0 < d.prefixSum w := by
  induction w with
  | nil => contradiction
  | cons x w ih =>
    have h : 0 ≤ d.prefixSum w := by
      by_cases he : w = []
      · simp [he, Data.prefixSum]
      · exact (ih he).le
    exact mul_pos (weight_pos hd hm x) (add_pos_of_pos_of_nonneg zero_lt_one h)

private theorem prefix_append (d : Data α) (U V : List (JoinTree α)) :
    d.prefixSum (U ++ V) = d.prefixSum U + (U.map d.weight).prod * d.prefixSum V := by
  induction U with
  | nil => simp [Data.prefixSum]
  | cons x U ih =>
    simp only [List.cons_append, Data.prefixSum, ih, List.map_cons, List.prod_cons]
    ring

private theorem rank_mean (hd : d.Positive) (hU : U ≠ []) (hV : V ≠ []) :
    ∃ p q : ℚ, 0 < p ∧ 0 < q ∧
      d.rank (U ++ V) * (p + q) = d.rank U * p + d.rank V * q := by
  cases hm : d.mul with
  | false =>
    have hp : (0 : ℚ) < U.length := Nat.cast_pos.mpr (List.length_pos_of_ne_nil hU)
    have hq : (0 : ℚ) < V.length := Nat.cast_pos.mpr (List.length_pos_of_ne_nil hV)
    refine ⟨_, _, hp, hq, ?_⟩
    simp only [Data.rank, hm, Bool.false_eq_true, ite_false, List.length_append, Nat.cast_add,
      List.map_append, List.sum_append, div_mul_cancel₀ _ (add_pos hp hq).ne',
      div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hq.ne']
  | true =>
    have hp := prefix_pos hd hm hU
    have hv := prefix_pos hd hm hV
    have hq := mul_pos (word_prod_pos hd hm U) hv
    refine ⟨_, _, hp, hq, ?_⟩
    simp only [Data.rank, hm, ite_true, prefix_append, List.map_append, List.prod_append,
      div_mul_cancel₀ _ (add_pos hp hq).ne', div_mul_cancel₀ _ hp.ne']
    rw [mul_left_comm, div_mul_cancel₀ _ hv.ne']
    ring

private theorem mean_bounds {x y z p q : ℚ} (hp : 0 < p) (hq : 0 < q)
    (he : z * (p + q) = x * p + y * q) (h : x ≤ y) : z ≤ y ∧ x ≤ z := by
  constructor <;> apply (mul_le_mul_iff_left₀ (add_pos hp hq)).mp
  · linarith only [he, mul_le_mul_of_nonneg_right h hp.le]
  · linarith only [he, mul_le_mul_of_nonneg_right h hq.le]

/-- Concatenation lies between the ranks of the two nonempty words. -/
theorem rank_suffix (hd : d.Positive) (hU : U ≠ []) (hV : V ≠ []) (h : d.rank U ≤ d.rank V) :
    d.rank (U ++ V) ≤ d.rank V ∧ d.rank U ≤ d.rank (U ++ V) := by
  obtain ⟨_, _, hp, hq, he⟩ := rank_mean hd hU hV
  exact mean_bounds hp hq he h

/-- The same bounds when the left word has weakly higher rank. -/
theorem rank_suffix_rev (hd : d.Positive) (hU : U ≠ []) (hV : V ≠ []) (h : d.rank V ≤ d.rank U) :
    d.rank V ≤ d.rank (U ++ V) ∧ d.rank (U ++ V) ≤ d.rank U := by
  obtain ⟨p, q, hp, hq, he⟩ := rank_mean hd hU hV
  rw [add_comm p q, add_comm (d.rank U * p)] at he
  exact (mean_bounds hq hp he h).symm

private theorem spine_mem {v : α} : v ∈ (appendSpine a w).leafSet ↔
    v ∈ a.leafSet ∨ ∃ y ∈ w, v ∈ y.leafSet := by
  induction w generalizing a with
  | nil => simp
  | cons y w ih => simp [ih, or_assoc]

omit [DecidableEq α] in
private theorem spine_apex (a : JoinTree α) (w : List (JoinTree α)) :
    apex (appendSpine a w) = apex a := by
  induction w generalizing a with
  | nil => rfl
  | cons y w ih => exact ih (.join a y)

private theorem spine_base (h : Oriented G (appendSpine a w)) : Oriented G a := by
  induction w generalizing a with
  | nil => exact h
  | cons y w ih =>
    cases ih (a := .join a y) h with
    | join ha _ _ _ => exact ha

private theorem spine_task (h : Oriented G (appendSpine a w)) (hx : x ∈ w) :
    Oriented G x ∧ Disjoint a.leafSet x.leafSet := by
  induction w generalizing a with
  | nil => contradiction
  | cons y w ih =>
    rw [appendSpine_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · cases spine_base h with
      | join _ hy hdis _ => exact ⟨hy, hdis⟩
    · obtain ⟨ho, hdis⟩ := ih h hx
      rw [leafSet_join] at hdis
      exact ⟨ho, (disjoint_union_left.mp hdis).1⟩

/-- After the entrance is present, no task can straddle the cut. -/
theorem sides_of_mem (h : Oriented G (appendSpine a w)) (hi : i ∈ a.leafSet) :
    ∀ x ∈ w, Side G i true x ∨ Side G i false x := by
  intro x hx
  obtain ⟨ho, hdis⟩ := spine_task h hx
  by_cases ha : apex x ∈ G.cone i
  · exact .inl (ho.inside ha)
  · exact .inr (ho.avoids (disjoint_left.mp hdis hi) ha)

/-- If the first task enters the cone at its apex, it supplies the entrance
for the rest of the spine. -/
theorem sides_of_head (h : Oriented G (appendSpine a w)) (hw : w ≠ [])
    (hi : apex (w.head hw) = i) : ∀ x ∈ w, Side G i true x ∨ Side G i false x := by
  cases w with
  | nil => contradiction
  | cons y w =>
    change apex y = i at hi
    subst i
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inl (spine_task h (List.mem_cons_self ..)).1.cone
    · rw [appendSpine_cons] at h
      exact sides_of_mem h (by rw [leafSet_join]; exact mem_union_right _ (apex_mem y)) x hx

private theorem best_base (h : Best G d (appendSpine a w)) : Best G d a := by
  induction w generalizing a with
  | nil => exact h
  | cons y w ih =>
    obtain ⟨ho, hmin⟩ := ih (a := .join a y) h
    cases ho with
    | join ha hy hdis hp =>
      refine ⟨ha, fun b hb he hs => ?_⟩
      have hby : Oriented G (.join b y) :=
        .join hb hy (by rwa [hs]) (by rwa [hs])
      have hle := hmin _ hby he (by simp only [leafSet_join, hs])
      have hm : d.mass (.join b y) = d.mass (.join a y) := by
        simp only [Data.mass, apex, leafSet_join, he, hs]
      simpa only [Data.cost, hm, add_le_add_iff_right, add_le_add_iff_left] using hle

/-- Change the seed without losing any already available attachment point. -/
private theorem reseed {b : JoinTree α} (h : Oriented G (appendSpine a w)) (hb : Oriented G b)
    (hd : ∀ y ∈ w, Disjoint b.leafSet y.leafSet)
    (hp : ∀ y ∈ w, G.par (apex y) ∈ a.leafSet → G.par (apex y) ∈ b.leafSet) :
    Oriented G (appendSpine b w) := by
  induction w generalizing a b with
  | nil => exact hb
  | cons x w ih =>
    rw [appendSpine_cons] at h ⊢
    cases spine_base h with
    | join _ hx _ hxpar =>
      have hbx := Oriented.join hb hx (hd x (by simp)) (hp x (by simp) hxpar)
      apply ih h hbx
      · intro y hy
        have ha := (spine_task h hy).2
        rw [leafSet_join] at ha ⊢
        exact disjoint_union_left.mpr ⟨hd y (List.mem_cons_of_mem _ hy),
          (disjoint_union_left.mp ha).2⟩
      · intro y hy hpar
        rw [leafSet_join, mem_union] at hpar ⊢
        exact hpar.imp_left (hp y (List.mem_cons_of_mem _ hy))

private theorem opposite {b : Bool} {y : JoinTree α} (hx : Side G i b x)
    (hy : Side G i (!b) y) : Disjoint x.leafSet y.leafSet := by
  cases b
  · exact disjoint_of_subset_right hy hx
  · exact (disjoint_of_subset_right hx hy).symm

private theorem swap_runs {b : Bool}
    (h : Oriented G (appendSpine (appendSpine a U) V))
    (hi : i ∈ (appendSpine a U).leafSet)
    (hu : ∀ x ∈ U, Side G i b x) (hv : ∀ y ∈ V, Side G i (!b) y) :
    Oriented G (appendSpine (appendSpine a V) U) := by
  have hU := spine_base h
  have hV : Oriented G (appendSpine a V) := by
    apply reseed h (spine_base hU)
    · intro y hy
      exact disjoint_of_subset_left (fun _ hz => spine_mem.mpr (.inl hz)) (spine_task h hy).2
    · intro y hy hpar
      rcases spine_mem.mp hpar with ha | ⟨x, hx, hp⟩
      · exact ha
      -- Only the entering edge could cross the cut, and its endpoint is already present.
      have hne := ne_of_mem_of_not_mem (apex_mem y) (disjoint_left.mp (spine_task h hy).2 hi)
      have hcut := G.cut i _ hne
      specialize hu x hx
      specialize hv y hy
      cases b
      · exact (disjoint_left.mp hu hp (hcut.mpr (hv (apex_mem y)))).elim
      · exact (disjoint_left.mp hv (apex_mem y) (hcut.mp (hu hp))).elim
  apply reseed hU hV
  · intro x hx
    apply disjoint_left.mpr
    intro v hmem
    rcases spine_mem.mp hmem with ha | ⟨y, hy, hvy⟩
    · exact disjoint_left.mp (spine_task hU hx).2 ha
    · exact disjoint_left.mp (opposite (hu x hx) (hv y hy)).symm hvy
  · exact fun _ _ hp => spine_mem.mpr (.inl hp)

private theorem mass_join (d : Data α) (h : Oriented G (.join a x)) :
    d.mass (.join a x) = d.op (d.mass a) (d.weight x) := by
  cases h with
  | join _ _ hdis _ =>
    have hnot := disjoint_left.mp hdis (apex_mem a)
    have hs := disjoint_of_subset_left (erase_subset (apex a) _) hdis
    unfold Data.mass Data.weight
    rw [apex, leafSet_join, erase_union_distrib, erase_eq_of_notMem hnot]
    cases hm : d.mul <;> simp [Data.op, Data.agg, hm, prod_union hs, sum_union hs,
      mul_assoc, add_assoc]

private theorem spine_mass (d : Data α) (h : Oriented G (appendSpine a w)) :
    d.mass (appendSpine a w) = if d.mul then d.mass a * (w.map d.weight).prod
      else d.mass a + (w.map d.weight).sum := by
  induction w generalizing a with
  | nil => simp
  | cons x w ih =>
    rw [appendSpine_cons] at h ⊢
    rw [ih h, mass_join d (spine_base h)]
    cases hm : d.mul <;> simp [Data.op, hm, mul_assoc, add_assoc]

/-- Taking the difference between two seeds cancels all preparation costs
and the seed-independent part of every prefix charge. -/
private theorem cost_diff (d : Data α) {b : JoinTree α}
    (ha : Oriented G (appendSpine a w)) (hb : Oriented G (appendSpine b w)) :
    d.cost (appendSpine a w) - d.cost (appendSpine b w) =
      d.cost a - d.cost b + (d.mass a - d.mass b) *
        (if d.mul then d.prefixSum w else (w.length : ℚ)) := by
  induction w generalizing a b with
  | nil => simp [Data.prefixSum]
  | cons x w ih =>
    simp only [appendSpine_cons] at ha hb ⊢
    rw [ih ha hb, Data.cost, Data.cost, mass_join d (spine_base ha), mass_join d (spine_base hb)]
    cases hm : d.mul <;> simp [Data.op, Data.prefixSum, hm] <;> ring

private theorem exchange (hd : d.Positive) (hU : U ≠ []) (hV : V ≠ [])
    (h : Best G d (appendSpine (appendSpine a U) V))
    (hs : Oriented G (appendSpine (appendSpine a V) U)) : d.rank U ≤ d.rank V := by
  have hle := h.2 _ hs (by simp only [spine_apex]) (by
    ext v
    simp only [spine_mem, or_assoc, or_left_comm, or_comm])
  have h₁ := cost_diff d h.1 (spine_base hs)
  have h₂ := cost_diff d hs (spine_base h.1)
  rw [spine_mass d (spine_base h.1)] at h₁
  rw [spine_mass d (spine_base hs)] at h₂
  cases hm : d.mul with
  | false =>
    simp only [Data.rank, hm, Bool.false_eq_true, ite_false] at h₁ h₂ ⊢
    apply (div_le_div_iff₀ (Nat.cast_pos.mpr (List.length_pos_of_ne_nil hU))
      (Nat.cast_pos.mpr (List.length_pos_of_ne_nil hV))).mpr
    linarith only [hle, h₁, h₂]
  | true =>
    have hz : 0 < d.mass a := by
      simp only [Data.mass, Data.op, Data.agg, hm, ite_true]
      exact mul_pos ((hd hm).1 _) (prod_pos fun v _ => (hd hm).2 v)
    simp only [Data.rank, hm, ite_true] at h₁ h₂ ⊢
    apply (div_le_div_iff₀ (prefix_pos hd hm hU) (prefix_pos hd hm hV)).mpr
    apply (mul_le_mul_iff_right₀ hz).mp
    linarith only [hle, h₁, h₂]

private theorem split_run {b : Bool} (hw : w ≠ [])
    (hall : ∀ x ∈ w, Side G i true x ∨ Side G i false x)
    (hfirst : Side G i b (w.head hw)) :
    ∃ U R, w = U ++ R ∧ U ≠ [] ∧ (∀ x ∈ U, Side G i b x) ∧
      (∀ hR : R ≠ [], Side G i (!b) (R.head hR)) := by
  classical
  let p := fun x => decide (Side G i b x)
  have he := List.takeWhile_append_dropWhile (l := w) (p := p)
  refine ⟨_, _, he.symm, ?_, ?_, ?_⟩
  · have hp : p (w.head hw) = true := decide_eq_true hfirst
    rw [← List.cons_head_tail hw, List.takeWhile_cons_of_pos hp]
    exact List.cons_ne_nil _ _
  · intro x hx
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_takeWhile (p := p) (l := w)) x hx)
  · intro hR
    have hmem : (w.dropWhile p).head hR ∈ w := by
      simpa only [he] using List.mem_append_right (w.takeWhile p) (List.head_mem hR)
    have hn : ¬ Side G i b ((w.dropWhile p).head hR) := by
      simpa only [p, decide_eq_false_iff_not] using List.head_dropWhile_not p hR
    cases b
    · exact (hall _ hmem).resolve_right hn
    · exact (hall _ hmem).resolve_left hn

private theorem runs_aux {a : JoinTree α} {w : List (JoinTree α)} {b : Bool}
    (hd : d.Positive) (h : Best G d (appendSpine a w))
    (hw : w ≠ []) (hi : apex (w.head hw) = i ∨ i ∈ a.leafSet)
    (hfirst : Side G i b (w.head hw)) :
    ∃ U R, w = U ++ R ∧ U ≠ [] ∧ (∀ x ∈ U, Side G i b x) ∧
      (∀ hR : R ≠ [], Side G i (!b) (R.head hR)) ∧ d.rank U ≤ d.rank w ∧
      (R ≠ [] → d.rank U ≤ d.rank R ∧ d.rank w ≤ d.rank R) := by
  have hall := hi.elim (sides_of_head h.1 hw) (sides_of_mem h.1)
  obtain ⟨U, R, rfl, hU, hu, hr⟩ := split_run hw hall hfirst
  refine ⟨U, R, rfl, hU, hu, hr, ?_⟩
  by_cases hR : R = []
  · simp [hR]
  have hmem : i ∈ (appendSpine a U).leafSet := by
    apply spine_mem.mpr
    rcases hi with hi | hi
    · rw [List.head_append_of_ne_nil hU] at hi
      exact .inr ⟨_, List.head_mem hU, hi ▸ apex_mem _⟩
    · exact .inl hi
  rw [appendSpine_append] at h
  obtain ⟨V, S, he, hV, hv, _, hVR, _⟩ := runs_aux hd h hR (.inr hmem) (hr hR)
  rw [he, appendSpine_append] at h
  have hUV := best_base h
  have hUR := (exchange hd hU hV hUV (swap_runs hUV.1 hmem hu hv)).trans hVR
  obtain ⟨hWR, hUW⟩ := rank_suffix hd hU hR hUR
  exact ⟨hUW, fun _ => ⟨hUR, hWR⟩⟩
termination_by w.length
decreasing_by
  subst w
  rw [List.length_append]
  exact Nat.lt_add_of_pos_left (List.length_pos_of_ne_nil hU)

/-- The maximal initial run inside the cone has rank at most the whole word.
If the run is proper, the remaining word starts outside and has rank at least
both. The entrance is acquired either by the first task or by the seed. -/
theorem runs (hd : d.Positive) (h : Best G d (appendSpine a w)) (hw : w ≠ [])
    (hi : apex (w.head hw) = i ∨ i ∈ a.leafSet) (hfirst : Side G i true (w.head hw)) :
    ∃ U R, w = U ++ R ∧ U ≠ [] ∧ (∀ x ∈ U, Side G i true x) ∧
      (∀ hR : R ≠ [], Side G i false (R.head hR)) ∧ d.rank U ≤ d.rank w ∧
      (R ≠ [] → d.rank U ≤ d.rank R ∧ d.rank w ≤ d.rank R) :=
  runs_aux hd h hw hi hfirst

end JoinOrder.TreeClsMT
