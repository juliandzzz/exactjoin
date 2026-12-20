import JoinOrderNext.H2Potential

/-!
# Cut barriers survive deletion of nonnegative-rank free jobs

On the positive part of the old potential, the ratio of new to old is
at least one and increasing. At two thresholds `k ≤ r`, use the ratio at
an intermediate threshold as a scale. Both updates produce an additional
nonnegative offset, larger at `r` than at `k`; clipping at one preserves
the comparison. A negative insertion rank needs a separate equality on
nonpositive thresholds, which is not needed for nonnegative insertions.
-/

namespace JoinOrder.H2.Cutoff
noncomputable section

variable {A : Type*} {a : Block A} {r k : ℚ} {u v w : List (Block A)}
  {s t : List (Step A)}

/-- Compare ratios only where their denominators are positive. -/
structure PotentialCmp (u v : List (Block A)) : Prop where
  growth : ∀ {r}, 0 ≤ r → 0 < potential u r → potential u r ≤ potential v r
  ratio : ∀ {k r}, 0 ≤ k → k ≤ r → 0 < potential u r →
    potential v k * potential u r ≤ potential v r * potential u k

def FlatNeg (u v : List (Block A)) : Prop :=
  ∀ {r}, r ≤ 0 → potential u r = potential v r

theorem PotentialCmp.empty (u : List (Block A)) : PotentialCmp u [] where
  growth _ _ := potential_le _ _
  ratio _ h _ := by simpa [potential] using potential_anti u h

theorem PotentialCmp.trans (h : PotentialCmp u v) (g : PotentialCmp v w) :
    PotentialCmp u w where
  growth hr hp := (h.growth hr hp).trans (g.growth hr (hp.trans_le (h.growth hr hp)))
  ratio hk hkr hp := by
    have hv := hp.trans_le (h.growth (hk.trans hkr) hp)
    have hw := hv.trans_le (g.growth (hk.trans hkr) hv)
    apply le_of_mul_le_mul_right _ hv
    linarith only [mul_le_mul_of_nonneg_right (g.ratio hk hkr hv) hp.le,
      mul_le_mul_of_nonneg_left (h.ratio hk hkr hp) hw.le]

theorem PotentialCmp.high (h : PotentialCmp u v) (hv : Ordered v) (hr : 0 ≤ r)
    (hu : High r u) : High r v := by
  have he := high_potential hu
  apply (high_iff hv).mpr
  exact le_antisymm (potential_le _ _) (he.ge.trans (h.growth hr (he.symm ▸ zero_lt_one)))

/-- A common scale at `k` bounds the ratio from above to its left and from
below at `r`. Only the old potential is used as a divisor. -/
private theorem PotentialCmp.scale (h : PotentialCmp u v) (hk : 0 ≤ k) (hkr : k ≤ r)
    (hp : 0 < potential u r) :
    ∃ q : ℚ, 1 ≤ q ∧ (∀ j, 0 ≤ j → j ≤ k → potential v j ≤ q * potential u j) ∧
      q * potential u r ≤ potential v r := by
  have hpk := hp.trans_le (potential_anti u hkr)
  refine ⟨potential v k / potential u k, (le_div_iff₀ hpk).mpr ?_, ?_, ?_⟩
  · rw [one_mul]; exact h.growth hk hpk
  · intro j hj hjk
    rw [div_mul_eq_mul_div, le_div_iff₀ hpk]
    exact h.ratio hj hjk hpk
  · rw [div_mul_eq_mul_div, div_le_iff₀ hpk]
    exact h.ratio hk hkr hp

/-- The nonnegative offset contributes more to the ratio at the smaller
potential. If the upper threshold saturates, antitonicity alone suffices. -/
private theorem of_offsets (h : ∀ {k r}, 0 ≤ k → k ≤ r → 0 < potential u r →
    ∃ q d : ℚ, 1 ≤ q ∧ 0 ≤ d ∧ potential v k ≤ q * potential u k + d ∧
      min 1 (q * potential u r + d) ≤ potential v r) : PotentialCmp u v where
  growth hr hp := by
    obtain ⟨q, d, hq, hd, _, hv⟩ := h hr le_rfl hp
    exact (le_min (potential_le _ _) ((le_mul_of_one_le_left hp.le hq).trans
      (le_add_of_nonneg_right hd))).trans hv
  ratio {k r} hk hkr hp := by
    obtain ⟨q, d, _, hd, hvk, hvr⟩ := h hk hkr hp
    have ha := potential_anti u hkr
    have hu := hp.le.trans ha
    rcases le_total 1 (q * potential u r + d) with he | he
    · rw [min_eq_left he] at hvr
      exact ((mul_le_of_le_one_left hp.le (potential_le v k)).trans ha).trans
        (le_mul_of_one_le_left hu hvr)
    · rw [min_eq_right he] at hvr
      calc
        _ ≤ (q * potential u k + d) * potential u r := mul_le_mul_of_nonneg_right hvk hp.le
        _ ≤ (q * potential u r + d) * potential u k := by
          linarith only [mul_le_mul_of_nonneg_left ha hd]
        _ ≤ _ := mul_le_mul_of_nonneg_right hvr hu

theorem PotentialCmp.pool (h : PotentialCmp u v) (a : Block A) :
    PotentialCmp (pool a u) (pool a v) := by
  apply of_offsets
  intro k r hk hkr hp
  rw [potential_pool] at hp
  have hp0 : 0 < potential u r := pos_of_mul_pos_right
    ((mul_nonneg (hk.trans hkr) a.cost.le).trans_lt (sub_pos.mp (lt_min_iff.mp hp).2)) a.pos.le
  obtain ⟨q, hq, below, above⟩ := h.scale hk hkr hp0
  have hd := mul_nonneg (mul_nonneg hk a.cost.le) (sub_nonneg.mpr hq)
  refine ⟨q, _, hq, hd, ?_, ?_⟩
  · rw [potential_pool, potential_pool]
    rcases le_total 1 (a.t * potential u k - k * a.c) with he | he
    · rw [min_eq_left he, mul_one]
      exact (min_le_left _ _).trans (hq.trans (le_add_of_nonneg_right hd))
    · rw [min_eq_right he]
      refine (min_le_right _ _).trans ?_
      linarith only [mul_le_mul_of_nonneg_left (below k hk le_rfl) a.pos.le]
  · rw [potential_pool, potential_pool]
    apply min_le_min le_rfl
    linarith only [mul_le_mul_of_nonneg_left (min_le_right 1 (a.t * potential u r - r * a.c))
      (zero_le_one.trans hq), mul_le_mul_of_nonneg_left above a.pos.le,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkr a.cost.le) (sub_nonneg.mpr hq)]

private theorem put_rank (hu : Ordered u) (a : Block A) :
    potential (put a u) (rank a) = potential u (rank a) := by
  have he : rank a * a.c = a.t - 1 := div_mul_cancel₀ _ a.cost.ne'
  rw [potential_put a hu, ite_eq_left le_rfl, he]
  ring

private theorem put_pos (hu : Ordered u) (hr : 0 ≤ r) (ha : rank a ≤ r)
    (hp : 0 < potential (put a u) r) :
    0 < potential u r ∧ 0 < potential u (rank a) := by
  have hb := hp.trans_le (potential_anti (put a u) ha)
  rw [put_rank hu] at hb
  rw [potential_put a hu, ite_eq_left ha] at hp
  exact ⟨pos_of_mul_pos_right ((mul_nonneg (mul_nonneg hr a.cost.le) hb.le).trans_lt
    (sub_pos.mp hp)) a.pos.le, hb⟩

/-- Anchor the scale at `max k (rank a)`: this controls the subtraction at
the rank even when the lower threshold is below the insertion. -/
theorem PotentialCmp.put (h : PotentialCmp u v) (hu : Ordered u) (hv : Ordered v)
    (ha : 0 ≤ rank a ∨ FlatNeg u v) : PotentialCmp (put a u) (put a v) := by
  apply of_offsets
  intro k r hk hkr hp
  by_cases hbr : rank a ≤ r
  · obtain ⟨hp0, _⟩ := put_pos hu (hk.trans hkr) hbr hp
    obtain ⟨q, hq, below, above⟩ := h.scale (hk.trans (le_max_left k (rank a)))
      (max_le hkr hbr) hp0
    have hb : potential v (rank a) ≤ q * potential u (rank a) := by
      rcases le_or_gt 0 (rank a) with h0 | h0
      · exact below _ h0 (le_max_right _ _)
      rw [← ha.resolve_left (not_le.mpr h0) h0.le]
      exact le_mul_of_one_le_left (potential_nn u h0.le).le hq
    have hd := mul_nonneg (mul_nonneg hk a.cost.le) (sub_nonneg.mpr hb)
    have hvk := below k hk (le_max_left _ _)
    refine ⟨q, _, hq, hd, ?_, ?_⟩
    · rw [potential_put a hv, potential_put a hu]
      split
      · linarith only [mul_le_mul_of_nonneg_left hvk a.pos.le]
      · exact hvk.trans (le_add_of_nonneg_right hd)
    · refine (min_le_right _ _).trans ?_
      rw [potential_put a hv, potential_put a hu, ite_eq_left hbr, ite_eq_left hbr]
      linarith only [mul_le_mul_of_nonneg_left above a.pos.le,
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkr a.cost.le) (sub_nonneg.mpr hb)]
  · have hbk : ¬ rank a ≤ k := fun he => hbr (he.trans hkr)
    rw [potential_put a hu, ite_eq_right hbr] at hp
    obtain ⟨q, hq, below, above⟩ := h.scale hk hkr hp
    refine ⟨q, 0, hq, le_rfl, ?_, ?_⟩
    · simpa only [potential_put a hu, potential_put a hv, ite_eq_right hbk, add_zero]
        using (show potential v k ≤ q * potential u k from below k hk le_rfl)
    · simp only [potential_put a hu, potential_put a hv, ite_eq_right hbr, add_zero]
      exact (min_le_right _ _).trans above

/-- Inserting a free job of nonnegative rank can only lower the potential
in the old positive region. The loss is increasing with the threshold. -/
theorem PotentialCmp.drop (hu : Ordered u) (ha : 0 ≤ rank a) :
    PotentialCmp (Cutoff.put a u) u := by
  apply of_offsets
  intro k r hk hkr hp
  by_cases hbr : rank a ≤ r
  · obtain ⟨hr, hb⟩ := put_pos hu (hk.trans hkr) hbr hp
    have hd : 0 ≤ potential u r - potential (Cutoff.put a u) r := by
      rw [potential_put a hu, ite_eq_left hbr]
      linarith only [mul_le_mul_of_nonneg_right (rank_le.mp hbr) hr.le,
        mul_le_mul_of_nonneg_left (potential_anti u hbr) (mul_nonneg (hk.trans hkr) a.cost.le)]
    refine ⟨1, _, le_rfl, hd, ?_, ?_⟩
    · rw [one_mul, potential_put a hu k]
      split
      · rw [potential_put a hu r, ite_eq_left hbr]
        have ht : 0 ≤ a.t - 1 := by simpa using le_rank.mp ha
        linarith only [mul_nonneg ht (sub_nonneg.mpr (potential_anti u hkr)),
          mul_nonneg (mul_nonneg (sub_nonneg.mpr hkr) a.cost.le) hb.le]
      · exact le_add_of_nonneg_right hd
    · refine (min_le_right _ _).trans ?_
      exact le_of_eq (by ring)
  · have hbk : ¬ rank a ≤ k := fun he => hbr (he.trans hkr)
    refine ⟨1, 0, le_rfl, le_rfl, ?_, ?_⟩
    · rw [potential_put a hu k, ite_eq_right hbk, one_mul, add_zero]
    · rw [potential_put a hu r, ite_eq_right hbr, one_mul, add_zero]
      exact min_le_right _ _

/-- Keep any step or delete a free step of nonnegative rank. Both lists are
in their original, pre-normalization order. -/
inductive Deletes : List (Step A) → List (Step A) → Prop where
  | nil : Deletes [] []
  | keep {s t : List (Step A)} (e : Step A) (h : Deletes s t) : Deletes (e :: s) (e :: t)
  | drop {s t : List (Step A)} {a : Block A} (ha : 0 ≤ rank a) (h : Deletes s t) :
      Deletes (.free a :: s) t

theorem Deletes.of_filter (s : List (Step A)) (f : Step A → Bool)
    (hd : ∀ e ∈ s, f e = false → ∃ a, e = .free a ∧ 0 ≤ rank a) : Deletes s (s.filter f) := by
  induction s with
  | nil => exact .nil
  | cons e s ih =>
    have ht := ih (fun x hx => hd x (List.mem_cons_of_mem _ hx))
    cases he : f e with
    | true => simpa [he] using Deletes.keep e ht
    | false =>
      obtain ⟨a, rfl, ha⟩ := hd e List.mem_cons_self he
      simpa [he] using Deletes.drop ha ht

theorem Deletes.compare (h : Deletes s t) :
    PotentialCmp (norm s) (norm t) ∧ FlatNeg (norm s) (norm t) := by
  induction h with
  | nil => exact ⟨PotentialCmp.empty _, fun _ => rfl⟩
  | @keep s t e _ ih =>
    rw [norm_cons, norm_cons]
    cases e with
    | path a =>
      refine ⟨ih.1.pool a, ?_⟩
      intro r hr
      rw [Step.act, potential_pool, potential_pool, ih.2 hr]
    | free a =>
      refine ⟨ih.1.put (norm_ordered s) (norm_ordered t) (.inr ih.2), ?_⟩
      intro r hr
      rw [Step.act, potential_put a (norm_ordered s), potential_put a (norm_ordered t),
        ih.2 hr]
      split
      · rename_i hbr; rw [ih.2 (hbr.trans hr)]
      · rfl
  | @drop s t a ha _ ih =>
    rw [norm_cons, Step.act]
    refine ⟨(PotentialCmp.drop (norm_ordered s) ha).trans ih.1, ?_⟩
    intro r hr
    refine Eq.trans ?_ (ih.2 hr)
    rcases lt_or_eq_of_le (hr.trans ha) with hlt | he
    · rw [potential_put a (norm_ordered s), ite_eq_right (not_le.mpr hlt)]
    · rw [he, put_rank (norm_ordered s)]

/-- A positive cut barrier survives any number of permitted deletions. -/
theorem Deletes.high (h : Deletes s t) (hr : 0 < r) (hs : High r (norm s)) :
    High r (norm t) :=
  h.compare.1.high (norm_ordered t) hr.le hs

/-- Truncating a tail needs no agreement on negative thresholds provided
the retained prefix has no negative-rank free jobs. The tail is arbitrary. -/
theorem high_prefix (hr : 0 ≤ r) (hs : ∀ a, Step.free a ∈ s → 0 ≤ rank a)
    (h : High r (norm (s ++ t))) : High r (norm s) := by
  suffices PotentialCmp (norm (s ++ t)) (norm s) from this.high (norm_ordered s) hr h
  clear h
  induction s with
  | nil => exact PotentialCmp.empty _
  | cons e s ih =>
    have htail := ih (fun a ha => hs a (List.mem_cons_of_mem _ ha))
    rw [List.cons_append, norm_cons, norm_cons]
    cases e with
    | path a => exact htail.pool a
    | free a =>
      exact htail.put (norm_ordered _) (norm_ordered _) (.inl (hs a List.mem_cons_self))

end
end JoinOrder.H2.Cutoff
