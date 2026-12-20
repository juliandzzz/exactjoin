import JoinOrderNext.H2Native

/-!
# Replacing zero factors without changing any strict plan comparison

Scale by the product `D` of all input denominators. Each support then has
integer price: an active factor contributes its numerator, an inactive one
its denominator. A changed product has a zero among its active factors, so
its new scaled price is at most `delta * H`. One such error per internal
join still leaves a strict margin below one unit of the integer grid.
-/

namespace JoinOrder.H2.Zero

open AlgebraComplete QueryGraph Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {p : Problem V} {t u : JoinTree V}

/-- Maximum scaled contribution with this primitive either active or inactive. -/
def cap (x : ℚ) : ℚ := max (x.den : ℚ) (x.num : ℚ)

def D (d : Factors p) : ℚ :=
  (∏ v, ((d.base v).den : ℚ)) * ∏ e ∈ queryEdges p, ((d.edge e).den : ℚ)

def H (d : Factors p) : ℚ :=
  (∏ v, cap (d.base v)) * ∏ e ∈ queryEdges p, cap (d.edge e)

/-- For nonempty inputs the denominator is exactly `2 * n * H`. -/
def delta (d : Factors p) : ℚ := 1 / (2 * max (Fintype.card V : ℚ) 1 * H d)

private theorem den_ge_one (x : ℚ) : 1 ≤ (x.den : ℚ) := by
  exact_mod_cast (show 1 ≤ x.den from x.den_pos)

private theorem prod_ge_one {ι : Type*} {s : Finset ι} {f : ι → ℚ} (h : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  simpa using prod_le_prod₀ (s := s) (f := fun _ => (1 : ℚ)) (fun _ _ => zero_le_one) h

theorem D_pos (d : Factors p) : 0 < D d := by
  exact mul_pos (prod_pos fun _ _ => zero_lt_one.trans_le (den_ge_one _))
    (prod_pos fun _ _ => zero_lt_one.trans_le (den_ge_one _))

theorem H_ge_one (d : Factors p) : 1 ≤ H d := by
  have h (x : ℚ) : 1 ≤ cap x := (den_ge_one x).trans (le_max_left _ _)
  exact one_le_mul_of_one_le_of_one_le (prod_ge_one fun _ _ => h _) (prod_ge_one fun _ _ => h _)

private theorem divisor_ge_one (d : Factors p) :
    1 ≤ 2 * max (Fintype.card V : ℚ) 1 * H d :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (le_max_right _ _)) (H_ge_one d)

theorem delta_pos (d : Factors p) : 0 < delta d :=
  one_div_pos.mpr (zero_lt_one.trans_le (divisor_ge_one d))

theorem delta_le_one (d : Factors p) : delta d ≤ 1 := by
  simpa only [delta, one_div_one] using one_div_le_one_div_of_le zero_lt_one (divisor_ge_one d)

/-- On input primitives this replaces precisely the zeros. Non-edge indices
are irrelevant to prices and are also assigned strictly positive values. -/
def fill (ε x : ℚ) : ℚ := if 0 < x then x else ε

theorem fill_eq (ε : ℚ) {x : ℚ} (hx : 0 ≤ x) : fill ε x = if x = 0 then ε else x := by
  rcases hx.eq_or_lt with h | h
  · simp [← h, fill]
  · simp [fill, h, h.ne']

private theorem fill_pos (d : Factors p) (x : ℚ) : 0 < fill (delta d) x := by
  unfold fill
  split
  · assumption
  · exact delta_pos d

/-- Adjacency is unchanged. The new problem is floor-free by construction. -/
def problem (d : Factors p) : Problem V where
  Adj := p.Adj
  card X := (∏ v ∈ X, fill (delta d) (d.base v)) *
    ∏ e ∈ edgesIn (queryEdges p) X, fill (delta d) (d.edge e)

theorem graph_eq (d : Factors p) : queryGraph (problem d) = queryGraph p := rfl

theorem edges_eq (d : Factors p) : queryEdges (problem d) = queryEdges p := by
  ext e
  rw [mem_queryEdges, mem_queryEdges]
  rfl

theorem card_pos (d : Factors p) (X : Finset V) : 0 < (problem d).card X :=
  mul_pos (prod_pos fun _ _ => fill_pos d _) (prod_pos fun _ _ => fill_pos d _)

def factors (d : Factors p) : Factors (problem d) where
  base v := fill (delta d) (d.base v)
  edge e := fill (delta d) (d.edge e)
  floor := 0
  base_nn v := (fill_pos d _).le
  edge_nn e _ := (fill_pos d _).le
  floor_nn := le_rfl
  formula X := by
    rw [edges_eq]
    exact (max_eq_right (card_pos d X).le).symm

theorem floor_eq (d : Factors p) : (factors d).floor = 0 := rfl

theorem base_pos (d : Factors p) (v : V) : 0 < (factors d).base v := fill_pos d _

theorem edge_pos (d : Factors p) (e : Finset V) : 0 < (factors d).edge e := fill_pos d _

theorem q_pos (d : Factors p) (v u : V) : 0 < (factors d).q v u :=
  mul_pos (base_pos d v) (edge_pos d _)

theorem incoming_pos (d : Factors p) (hg : (queryGraph p).IsAcyclic) {root : V → V} {v u : V}
    (h : Incoming p root v u) : 0 < (incomingOp (factors d) root v).T := by
  rw [incomingOp_eq (factors d) hg (show Incoming (problem d) root v u from h)]
  exact q_pos d _ _

theorem valid_iff (d : Factors p) (t : JoinTree V) :
    IsValidPlan (problem d) t ↔ IsValidPlan p t := by
  suffices NoCrossProducts (problem d) t ↔ NoCrossProducts p t from and_congr_right fun _ => this
  induction t with
  | leaf => rfl
  | join l r il ir => rw [NoCrossProducts, NoCrossProducts, il, ir]; rfl

/-! ## A scaled bound closed under multiplication -/

private structure Bound (ε h x y : ℚ) : Prop where
  integral : ∃ n : ℤ, x = n
  nn : 0 ≤ x
  mono : x ≤ y
  upper : y ≤ h
  change : y = x ∨ x = 0 ∧ y ≤ ε * h

private theorem Bound.mul {ε h k x y u v : ℚ} (a : Bound ε h x y) (b : Bound ε k u v) :
    Bound ε (h * k) (x * u) (y * v) := by
  have hy := a.nn.trans a.mono
  have hv := b.nn.trans b.mono
  have hh := hy.trans a.upper
  refine ⟨?_, mul_nonneg a.nn b.nn, mul_le_mul a.mono b.mono b.nn hy,
    mul_le_mul a.upper b.upper hv hh, ?_⟩
  · obtain ⟨m, hm⟩ := a.integral
    obtain ⟨n, hn⟩ := b.integral
    exact ⟨m * n, by rw [hm, hn, Int.cast_mul]⟩
  rcases a.change with ha | ⟨hx, ha⟩
  · rcases b.change with hb | ⟨hu, hb⟩
    · exact .inl (by rw [ha, hb])
    · refine .inr ⟨by rw [hu, mul_zero], ?_⟩
      rw [mul_left_comm ε h k]
      exact mul_le_mul a.upper hb hv hh
  · refine .inr ⟨by rw [hx, zero_mul], ?_⟩
    rw [← mul_assoc]
    exact mul_le_mul ha b.upper hv (hy.trans ha)

private theorem Bound.prod {ι : Type*} {s : Finset ι} {ε : ℚ} {h x y : ι → ℚ}
    (hb : ∀ i ∈ s, Bound ε (h i) (x i) (y i)) :
    Bound ε (∏ i ∈ s, h i) (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact ⟨⟨1, by simp⟩, zero_le_one, le_rfl, le_rfl, .inl rfl⟩
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (hb i (mem_insert_self _ _)).mul (ih fun j hj => hb j (mem_insert_of_mem hj))

private theorem active {x ε : ℚ} (hx : 0 ≤ x) (hε : 0 < ε) (h1 : ε ≤ 1) :
    Bound ε (cap x) (x.den * x) (x.den * fill ε x) := by
  have hd : 0 ≤ (x.den : ℚ) := zero_le_one.trans (den_ge_one x)
  by_cases h : 0 < x
  · rw [fill, ite_eq_left h, Rat.den_mul_eq_num]
    exact ⟨⟨x.num, rfl⟩, by rw [← Rat.den_mul_eq_num]; exact mul_nonneg hd hx,
      le_rfl, le_max_right _ _, .inl rfl⟩
  · have hz : (x.den : ℚ) * x = 0 := by rw [le_antisymm (le_of_not_gt h) hx, mul_zero]
    rw [fill, ite_eq_right h, hz]
    refine ⟨⟨0, by simp⟩, le_rfl, mul_nonneg hd hε.le,
      (mul_le_of_le_one_right hd h1).trans (le_max_left _ _), .inr ⟨rfl, ?_⟩⟩
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hε.le

/-- Inactive primitives still contribute their denominators to the grid. -/
private theorem support {ι : Type*} [DecidableEq ι] {S T : Finset ι} (ht : T ⊆ S)
    (f : ι → ℚ) (hf : ∀ i ∈ S, 0 ≤ f i) {ε : ℚ} (hε : 0 < ε) (h1 : ε ≤ 1) :
    Bound ε (∏ i ∈ S, cap (f i))
      ((∏ i ∈ S, ((f i).den : ℚ)) * ∏ i ∈ T, f i)
      ((∏ i ∈ S, ((f i).den : ℚ)) * ∏ i ∈ T, fill ε (f i)) := by
  have hb (i : ι) (hi : i ∈ S) : Bound ε (cap (f i))
      ((f i).den * (if i ∈ T then f i else (1 : ℚ)))
      ((f i).den * (if i ∈ T then fill ε (f i) else (1 : ℚ))) := by
    by_cases h : i ∈ T
    · rw [ite_eq_left h, ite_eq_left h]
      exact active (hf i hi) hε h1
    · rw [ite_eq_right h, ite_eq_right h, mul_one]
      exact ⟨⟨(f i).den, (Int.cast_natCast _).symm⟩, zero_le_one.trans (den_ge_one _),
        le_rfl, le_max_left _ _, .inl rfl⟩
  simpa only [prod_mul_distrib, prod_ite_mem, inter_eq_right.mpr ht] using Bound.prod hb

private theorem scaled (d : Factors p) (hf : d.floor = 0) (X : Finset V) :
    Bound (delta d) (H d) (D d * p.card X) (D d * (problem d).card X) := by
  have hb := support (subset_univ X) d.base (fun v _ => d.base_nn v) (delta_pos d) (delta_le_one d)
  have he := support (show edgesIn (queryEdges p) X ⊆ queryEdges p from filter_subset _ _)
    d.edge d.edge_nn (delta_pos d) (delta_le_one d)
  rw [raw_card d hf X]
  convert hb.mul he using 1 <;> simp only [H, D, Factors.raw, problem] <;>
    exact mul_mul_mul_comm _ _ _ _

/-- Positive prices remain exact. A newly positive price is small on the common grid. -/
theorem support_price (d : Factors p) (hf : d.floor = 0) (X : Finset V) :
    (problem d).card X = p.card X ∨
    p.card X = 0 ∧ D d * (problem d).card X ≤ delta d * H d := by
  rcases (scaled d hf X).change with h | ⟨h, he⟩
  · exact .inl (mul_left_cancel₀ (D_pos d).ne' h)
  · exact .inr ⟨(mul_eq_zero.mp h).resolve_left (D_pos d).ne', he⟩

/-- One common grid for all plans, not a separate denominator for each join. -/
theorem cost_integral (d : Factors p) (hf : d.floor = 0) (t : JoinTree V) :
    ∃ n : ℤ, D d * COut p t = n := by
  induction t with
  | leaf => exact ⟨0, by simp⟩
  | join l r il ir =>
    obtain ⟨x, hx⟩ := (scaled d hf (l.leafSet ∪ r.leafSet)).integral
    obtain ⟨y, hy⟩ := il
    obtain ⟨z, hz⟩ := ir
    exact ⟨x + y + z, by rw [COut_join, mul_add, mul_add, hx, hy, hz, Int.cast_add, Int.cast_add]⟩

theorem gap (d : Factors p) (hf : d.floor = 0) (h : COut p t < COut p u) :
    D d * COut p t + 1 ≤ D d * COut p u := by
  obtain ⟨m, hm⟩ := cost_integral d hf t
  obtain ⟨n, hn⟩ := cost_integral d hf u
  have hlt := mul_lt_mul_of_pos_left h (D_pos d)
  rw [hm, hn] at hlt ⊢
  exact_mod_cast Int.add_one_le_of_lt (Int.cast_lt.mp hlt)

private theorem error_pos (d : Factors p) : 0 < delta d * H d :=
  mul_pos (delta_pos d) (zero_lt_one.trans_le (H_ge_one d))

private theorem total_error (d : Factors p) :
    (Fintype.card V : ℚ) * (delta d * H d) ≤ 1 / 2 := by
  have he : 2 * max (Fintype.card V : ℚ) 1 * (delta d * H d) = 1 := by
    calc
      _ = delta d * (2 * max (Fintype.card V : ℚ) 1 * H d) := mul_left_comm _ _ _
      _ = 1 := div_mul_cancel₀ _ (zero_lt_one.trans_le (divisor_ge_one d)).ne'
  have h := mul_le_mul_of_nonneg_right (le_max_left (Fintype.card V : ℚ) 1) (error_pos d).le
  linarith only [he, h]

/-- Charging one extra error on the left makes the induction additive: each
internal node consumes exactly one of its two child allowances. -/
private theorem cost_error (d : Factors p) (hf : d.floor = 0) (t : JoinTree V) :
    D d * COut p t ≤ D d * COut (problem d) t ∧
    D d * COut (problem d) t + delta d * H d ≤
      D d * COut p t + (t.leaves.length : ℚ) * (delta d * H d) := by
  induction t with
  | leaf => simp
  | join l r il ir =>
    have h := scaled d hf (l.leafSet ∪ r.leafSet)
    have hc : D d * (problem d).card (l.leafSet ∪ r.leafSet) ≤
        D d * p.card (l.leafSet ∪ r.leafSet) + delta d * H d := by
      rcases h.change with he | ⟨hz, he⟩
      · rw [he]; exact le_add_of_nonneg_right (error_pos d).le
      · rwa [hz, zero_add]
    simp only [COut_join, JoinTree.leaves_join, List.length_append, Nat.cast_add, mul_add]
    exact ⟨add_le_add (add_le_add h.mono il.1) ir.1, by linarith only [hc, il.2, ir.2]⟩

/-- Every duplicate-free plan moves upwards by at most half a grid unit. -/
theorem cost_bound (d : Factors p) (hf : d.floor = 0) (hn : t.leaves.Nodup) :
    D d * COut p t ≤ D d * COut (problem d) t ∧
    D d * COut (problem d) t ≤ D d * COut p t + 1 / 2 := by
  have hlen : (t.leaves.length : ℚ) ≤ Fintype.card V := by exact_mod_cast hn.length_le_card
  have he := (mul_le_mul_of_nonneg_right hlen (error_pos d).le).trans (total_error d)
  obtain ⟨lo, hi⟩ := cost_error d hf t
  exact ⟨lo, by linarith only [he, hi, error_pos d]⟩

/-- A half-grid margin turns either comparison on the original instance into
one closed comparison on the positive instance. -/
def cutoff (d : Factors p) (m : ℤ) := ((m : ℚ) + 1 / 2) / D d

private theorem grid (d : Factors p) (hf : d.floor = 0) (ht : IsValidPlan p t)
    (m : ℤ) : D d * COut p t ≤ m ↔ COut (problem d) t ≤ cutoff d m := by
  rw [cutoff, le_div_iff₀ (D_pos d), mul_comm _ (D d)]
  obtain ⟨lo, hi⟩ := cost_bound d hf ht.1.1
  constructor
  · exact fun h => hi.trans (add_le_add_left h _)
  · intro h
    obtain ⟨n, hn⟩ := cost_integral d hf t
    by_contra! hlt
    rw [hn] at hlt
    have he : (m : ℚ) + 1 ≤ n := by exact_mod_cast Int.add_one_le_of_lt (Int.cast_lt.mp hlt)
    linarith only [hn, lo, he, h]

theorem closed (d : Factors p) (hf : d.floor = 0) (ht : IsValidPlan p t) (z : ℚ) :
    COut p t ≤ z ↔ COut (problem d) t ≤ cutoff d (D d * z).floor := by
  obtain ⟨m, hm⟩ := cost_integral d hf t
  rw [← grid d hf ht, ← mul_le_mul_iff_right₀ (D_pos d), hm, Int.cast_le, Rat.le_floor_iff]

theorem strict_cut (d : Factors p) (hf : d.floor = 0) (ht : IsValidPlan p t) (z : ℚ) :
    COut p t < z ↔ COut (problem d) t ≤ cutoff d ((D d * z).ceil - 1) := by
  obtain ⟨m, hm⟩ := cost_integral d hf t
  rw [← grid d hf ht, ← mul_lt_mul_iff_right₀ (D_pos d), hm, Int.cast_le, ← Rat.lt_ceil_iff]
  omega

/-- Strict comparisons survive. The more expensive tree need not even be valid. -/
theorem strict (d : Factors p) (hf : d.floor = 0) (ht : IsValidPlan p t)
    (h : COut p t < COut p u) : COut (problem d) t < COut (problem d) u := by
  apply lt_of_mul_lt_mul_left _ (D_pos d).le
  linarith only [(cost_bound d hf ht.1.1).2, gap d hf h, (cost_error d hf u).1]

/-- Replay a weak improvement on the original instance. Ties need not persist
in the forward direction. -/
theorem replay_le (d : Factors p) (hf : d.floor = 0) (hu : IsValidPlan p u)
    (h : COut (problem d) t ≤ COut (problem d) u) : COut p t ≤ COut p u :=
  le_of_not_gt fun hlt => h.not_gt (strict d hf hu hlt)

theorem optimal (d : Factors p) (hf : d.floor = 0) (ht : IsOptimalPlan (problem d) t) :
    IsOptimalPlan p t :=
  ⟨(valid_iff d t).mp ht.1, fun u hu => replay_le d hf hu (ht.2 u ((valid_iff d u).mpr hu))⟩

/-- A fixed candidate list covering an arbitrary shape class still covers it
when scored on the original input. The class may, for example, fix the cherries. -/
theorem cover (d : Factors p) (hf : d.floor = 0) (P : JoinTree V → Prop) (L : List (JoinTree V))
    (h : ∀ t, IsValidPlan (problem d) t → P t →
      ∃ s ∈ L, IsValidPlan (problem d) s ∧ P s ∧ COut (problem d) s ≤ COut (problem d) t) :
    ∀ t, IsValidPlan p t → P t → ∃ s ∈ L, IsValidPlan p s ∧ P s ∧ COut p s ≤ COut p t := by
  intro t ht hp
  obtain ⟨s, hs, hv, hc, hle⟩ := h t ((valid_iff d t).mpr ht) hp
  exact ⟨s, hs, (valid_iff d s).mp hv, hc, replay_le d hf ht hle⟩

end

end JoinOrder.H2.Zero
