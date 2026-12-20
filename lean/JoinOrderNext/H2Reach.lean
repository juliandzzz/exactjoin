import JoinOrderNext.H2Shape
import JoinOrderNext.H2Native
import JoinOrderNext.H2One

/-!
# Native reachability through singleton, one-seed and two-seed roots

Each diagonal ordered pair stands for one singleton. Other pairs stand for
the normalized one-seed candidates. A six-endpoint cut is the root of a
two-seed schedule problem; the root bound does not count its schedules.
-/

namespace JoinOrder.H2
open AlgebraComplete QueryGraph JoinTree Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {p : Problem V} {d : Factors p}
  {t : JoinTree V}

omit [Fintype V] [DecidableEq V] in
theorem Cut.replay_two (k : Cut V) (s : Schedule V) : Two (k.replay s) :=
  ⟨k.left s, k.right s, s.tail, ⟨k.a, k.b, s.l, rfl⟩, ⟨k.c, k.d, s.r, rfl⟩, rfl⟩

/-- Extract the crossing endpoints at the unique junction before the tail. -/
theorem Two.schedule (hg : (queryGraph p).IsAcyclic) (ht : IsValidPlan p t) (h : Two t) :
    ∃ (k : Cut V) (s : Schedule V), k.Legal s p ∧ k.replay s = t := by
  obtain ⟨l, r, tail, hl, hr, rfl⟩ := h
  obtain ⟨a, b, xs, rfl⟩ := hl
  obtain ⟨c, e, ys, rfl⟩ := hr
  obtain ⟨x, hx, y, hy, he⟩ := (on_caterpillar_base (on_univ_iff_valid.mpr ht)).2.2.1
  let k : Cut V := ⟨a, b, c, e, x, y⟩
  let s : Schedule V := ⟨xs, ys, tail⟩
  exact ⟨k, s, k.of_valid s hg ht hx hy he, rfl⟩

theorem Two.native_iff (hg : (queryGraph p).IsAcyclic) (t : JoinTree V) :
    IsValidPlan p t ∧ (cherries t).length = 2 ↔
    ∃ (k : Cut V) (s : Schedule V), k.Legal s p ∧ k.replay s = orient t ∧
      COut p (k.replay s) = COut p t := by
  constructor
  · rintro ⟨ht, hc⟩
    obtain ⟨hv, he⟩ := orient_valid ht
    obtain ⟨k, s, hs, hr⟩ := ((two_iff t).mp hc).schedule hg hv
    exact ⟨k, s, hs, hr, by rw [hr, he]⟩
  · rintro ⟨k, s, hs, hr, _⟩
    rw [two_iff, ← reorient_valid p (orient_reorient t), ← hr]
    exact ⟨hs.valid k s, k.replay_two s⟩

/-- Two-seed replay preserves the entire set of attainable costs. -/
theorem Two.reach (hg : (queryGraph p).IsAcyclic) (hf : d.floor = 0) (P : ℚ → Prop) :
    (∃ t, IsValidPlan p t ∧ (cherries t).length = 2 ∧ P (COut p t)) ↔
    ∃ (k : Cut V) (s : Schedule V), k.Legal s p ∧ P (k.price s d) := by
  constructor
  · rintro ⟨t, ht, hc, hp⟩
    obtain ⟨k, s, hs, _, he⟩ := (Two.native_iff hg t).mp ⟨ht, hc⟩
    exact ⟨k, s, hs, by rwa [← hs.cost k s d hg hf, he]⟩
  · rintro ⟨k, s, hs, hp⟩
    exact ⟨k.replay s, hs.valid k s, (k.replay_two s).cherryCount, by rwa [hs.cost k s d hg hf]⟩

theorem Two.reach_iff (hg : (queryGraph p).IsAcyclic) (hf : d.floor = 0) (z : ℚ) :
    (∃ t, IsValidPlan p t ∧ (cherries t).length = 2 ∧ COut p t ≤ z) ↔
    ∃ (k : Cut V) (s : Schedule V), k.Legal s p ∧ k.price s d ≤ z :=
  Two.reach hg hf (· ≤ z)

theorem Two.reach_lt_iff (hg : (queryGraph p).IsAcyclic) (hf : d.floor = 0) (z : ℚ) :
    (∃ t, IsValidPlan p t ∧ (cherries t).length = 2 ∧ COut p t < z) ↔
    ∃ (k : Cut V) (s : Schedule V), k.Legal s p ∧ k.price s d < z :=
  Two.reach hg hf (· < z)

theorem Two.reach_eq_iff (hg : (queryGraph p).IsAcyclic) (hf : d.floor = 0) (z : ℚ) :
    (∃ t, IsValidPlan p t ∧ (cherries t).length = 2 ∧ COut p t = z) ↔
    ∃ (k : Cut V) (s : Schedule V), k.Legal s p ∧ k.price s d = z :=
  Two.reach hg hf (· = z)

abbrev Root (V : Type*) := (V × V) ⊕ Cut V

omit [DecidableEq V] in
theorem Root.card_le : Fintype.card (Root V) ≤ Fintype.card V ^ 2 + Fintype.card V ^ 6 := by
  change Fintype.card ((V × V) ⊕ Cut V) ≤ _
  rw [Fintype.card_sum, Fintype.card_prod, ← pow_two]
  exact add_le_add le_rfl Cut.card_le

def linear (d : Factors p) (hg : (queryGraph p).IsAcyclic) (e : V × V) : JoinTree V :=
  if e.1 = e.2 then .leaf e.1 else One.replay e.1 e.2 (One.blocks d hg e.1 e.2)

def Root.accepts (d : Factors p) (hg : (queryGraph p).IsAcyclic) (P : ℚ → Prop) : Root V → Prop
  | .inl e => IsValidPlan p (linear d hg e) ∧ P (COut p (linear d hg e))
  | .inr k => ∃ s : Schedule V, k.Legal s p ∧ P (k.price s d)

private theorem linear_bound (d : Factors p) (hg : (queryGraph p).IsAcyclic) (e : V × V) :
    (cherries (linear d hg e)).length ≤ 1 := by
  unfold linear
  split
  · exact Nat.zero_le _
  · exact (One.cherryCount ⟨e.1, e.2, _, rfl⟩).le

private theorem candidate_linear (d : Factors p) (hg : (queryGraph p).IsAcyclic)
    (ht : IsValidPlan p t) (h : t ∈ One.candidates d hg) : ∃ e, linear d hg e = t := by
  obtain ⟨a, b, rfl⟩ := (One.mem_candidates d hg).mp h
  have hn := (on_caterpillar_base (on_univ_iff_valid.mpr ht)).2.1
  have hab : a ≠ b := by simpa [Cut.seed] using hn
  exact ⟨(a, b), by simp [linear, hab]⟩

theorem Root.reach (hg : (queryGraph p).IsAcyclic) (hf : d.floor = 0) (P : ℚ → Prop)
    (lower : ∀ {x y}, x ≤ y → P y → P x) :
    (∃ t, IsValidPlan p t ∧ (cherries t).length ≤ 2 ∧ P (COut p t)) ↔
    ∃ i : Root V, i.accepts d hg P := by
  constructor
  · rintro ⟨t, ht, hc, hp⟩
    obtain ⟨hv, he, form⟩ := normal_of_le_two ht hc
    rw [← he] at hp
    rcases form with ⟨a, ha⟩ | ho | hb
    · refine ⟨.inl (a, a), ?_⟩
      simpa only [Root.accepts, linear, ↓reduceIte, ← ha] using And.intro hv hp
    · obtain ⟨s, hs, hvs, hle⟩ := One.dominate d hg hf hv ho
      obtain ⟨e, rfl⟩ := candidate_linear d hg hvs hs
      exact ⟨.inl e, hvs, lower hle hp⟩
    · obtain ⟨k, s, hs, hc⟩ := (Two.reach hg hf P).mp ⟨_, hv, hb.cherryCount, hp⟩
      exact ⟨.inr k, s, hs, hc⟩
  · rintro ⟨e | k, h⟩
    · exact ⟨linear d hg e, h.1, (linear_bound d hg e).trans (by decide), h.2⟩
    · obtain ⟨t, ht, hc, hp⟩ := (Two.reach hg hf P).mpr ⟨k, h⟩
      exact ⟨t, ht, hc.le, hp⟩

theorem Root.reach_iff (hg : (queryGraph p).IsAcyclic) (hf : d.floor = 0) (z : ℚ) :
    (∃ t, IsValidPlan p t ∧ (cherries t).length ≤ 2 ∧ COut p t ≤ z) ↔
    ∃ i : Root V, i.accepts d hg (· ≤ z) :=
  Root.reach hg hf (· ≤ z) fun h => le_trans h

theorem Root.reach_lt_iff (hg : (queryGraph p).IsAcyclic) (hf : d.floor = 0) (z : ℚ) :
    (∃ t, IsValidPlan p t ∧ (cherries t).length ≤ 2 ∧ COut p t < z) ↔
    ∃ i : Root V, i.accepts d hg (· < z) :=
  Root.reach hg hf (· < z) fun h => lt_of_le_of_lt h

private theorem small_count (hn : Fintype.card V ≤ 2) (ht : IsValidPlan p t) :
    (cherries t).length ≤ 2 := by
  rcases small_shape hn ht with ⟨v, rfl⟩ | ⟨a, b, rfl⟩
  · exact Nat.zero_le _
  · change 1 ≤ 2; decide

/-! ## Equality at the affordable matching cap
`hD` uses a strict inequality. With positive prices, a third cherry forces
an additional positive charge below the root. Otherwise a zero factor gives
an entire zero-cost caterpillar, even if a tied bushy plan exceeds the budget.
-/

omit [Fintype V] in
private theorem split_cherries {l r : JoinTree V} (h : 1 < (cherries (.join l r)).length) :
    cherries (.join l r) = cherries l ++ cherries r := by
  cases l <;> cases r <;> first | rfl | (change 1 < 1 at h; omega)

private theorem extra (hpos : ∀ X, 0 < p.card X) (hn : t.leaves.Nodup)
    (hc : NoCrossProducts p t) (h : 1 < (cherries t).length) :
    ((cherries t).map p.card).sum < COut p t := by
  cases t with
  | leaf => simp [cherries] at h
  | join l r =>
    have h0 := fun X => (hpos X).le
    obtain ⟨hl, hr, _⟩ := List.nodup_append.mp hn
    rw [split_cherries h, List.map_append, List.sum_append, COut_join]
    linarith only [(cherryMatching h0 hl hc.2.1).2.2, (cherryMatching h0 hr hc.2.2).2.2,
      hpos (l.leafSet ∪ r.leafSet)]

private theorem strict_bill (hpos : ∀ X, 0 < p.card X) (ht : IsValidPlan p t)
    (h : 2 < (cherries t).length) :
    p.card univ + ((cherries t).map p.card).sum < COut p t := by
  cases t with
  | leaf => simp [cherries] at h
  | join l r =>
    have hs := split_cherries (lt_trans (by decide : 1 < 2) h)
    rw [hs, List.length_append] at h
    obtain ⟨hl, hr, hj⟩ := joinChildren (on_univ_iff_valid.mpr ht)
    rw [hs, List.map_append, List.sum_append, COut_join, hj.1]
    have h0 := fun X => (hpos X).le
    by_cases hleft : 1 < (cherries l).length
    · linarith only [extra hpos hl.2.1 hl.2.2 hleft, (cherryMatching h0 hr.2.1 hr.2.2).2.2]
    · linarith only [extra hpos hr.2.1 hr.2.2 (by omega), (cherryMatching h0 hl.2.1 hl.2.2).2.2]

private theorem zero_seed (hf : d.floor = 0) (hg : (queryGraph p).IsTree)
    (hn : 3 ≤ Fintype.card V) (hz : ¬ ∀ X, 0 < p.card X) :
    ∃ a b, (queryGraph p).Adj a b ∧ p.card {a, b} = 0 := by
  by_contra! h
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hb (v : V) : 0 < d.base v := by
    refine (d.base_nn v).lt_of_ne ?_
    intro hv
    obtain ⟨w, hw⟩ := exists_ne v
    obtain ⟨walk⟩ := hg.connected v w
    cases walk with
    | nil => exact hw rfl
    | cons e _ =>
      apply h _ _ e
      rw [raw_card d hf, Factors.raw, prod_eq_zero (mem_insert_self _ _) hv.symm, zero_mul]
  have he (e) (hm : e ∈ queryEdges p) : 0 < d.edge e := by
    refine (d.edge_nn e hm).lt_of_ne ?_
    intro hz
    obtain ⟨x, y, hxy, ha, rfl⟩ := mem_queryEdges.mp hm
    apply h x y ⟨hxy, ha⟩
    have hi : ({x, y} : Finset V) ∈ edgesIn (queryEdges p) {x, y} :=
      mem_filter.mpr ⟨hm, Subset.rfl⟩
    rw [raw_card d hf, Factors.raw, prod_eq_zero hi hz.symm, mul_zero]
  apply hz
  intro X
  rw [raw_card d hf X, Factors.raw]
  exact mul_pos (prod_pos fun v _ => hb v) (prod_pos fun e hi => he e (mem_filter.mp hi).1)

private theorem zero_plan (hf : d.floor = 0) (hg : (queryGraph p).IsTree)
    (hn : 3 ≤ Fintype.card V) (hz : ¬ ∀ X, 0 < p.card X) :
    ∃ t, IsValidPlan p t ∧ (cherries t).length ≤ 2 ∧ COut p t = 0 := by
  obtain ⟨a, b, hab, hc⟩ := zero_seed hf hg hn hz
  let bs := One.blocks d hg.isAcyclic a b
  have ht : IsValidPlan p ((Cut.seed a b).caterpillar bs.flatten) :=
    (One.blocks_spec d hg.isAcyclic a b).valid hg hab
  have ho : One ((Cut.seed a b).caterpillar bs.flatten) := ⟨a, b, _, rfl⟩
  refine ⟨_, ht, ho.cherryCount.le.trans (by decide), ?_⟩
  have hv := on_univ_iff_valid.mpr ht
  have hr : Ready p (fun _ => a) (Cut.seed a b).leafSet bs.flatten :=
    ready_of_cat hv (by simp [Cut.seed])
  rw [(hr.eval d hg.isAcyclic hf (on_caterpillar_base hv)).2]
  simp [Cut.seed, hc]

variable [DecidableRel p.Adj] {U : ℚ}

theorem Root.strict_cherries (h0 : ∀ S, 0 ≤ p.card S) (hd : XPComplete.hD p U ≤ 2)
    (ht : IsValidPlan p t) (hu : COut p t < U) : (cherries t).length ≤ 2 := by
  rcases le_or_gt 3 (Fintype.card V) with hn | hn
  · exact (cherries_le_hD h0 hn ht hu).trans hd
  exact small_count (by omega) ht

theorem Root.hD_lt_iff (hg : (queryGraph p).IsAcyclic) (hf : d.floor = 0)
    (hd : XPComplete.hD p U ≤ 2) :
    (∃ t, IsValidPlan p t ∧ COut p t < U) ↔ ∃ i : Root V, i.accepts d hg (· < U) := by
  rw [← Root.reach_lt_iff hg hf]
  exact ⟨fun ⟨t, ht, hu⟩ => ⟨t, ht, Root.strict_cherries d.card_nn hd ht hu, hu⟩,
    fun ⟨t, ht, _, hu⟩ => ⟨t, ht, hu⟩⟩

private theorem capped_positive (hd : XPComplete.hD p U ≤ 2) (hpos : ∀ X, 0 < p.card X)
    (ht : IsValidPlan p t) (hu : COut p t ≤ U) : (cherries t).length ≤ 2 := by
  by_contra! h
  have hb := (strict_bill hpos ht h).trans_le hu
  have h0 := fun X => (hpos X).le
  obtain ⟨hedge, hpair, _⟩ := cherryMatching h0 ht.1.1 ht.2
  have hm : AffordableMatching p univ U (cherries t) := by
    refine ⟨hpair, ?_, hb⟩
    intro e he
    refine mem_activeEdges.mpr ⟨(hedge e he).mono (subset_univ _), ?_⟩
    have hc : p.card e ≤ ((cherries t).map p.card).sum := by
      refine List.single_le_sum ?_ _ (List.mem_map_of_mem he)
      intro x hx
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx
      exact h0 f
    linarith only [hb, hc]
  exact h.not_ge (((XPComplete.hD_maximum p h0 U).2 _ hm).trans hd)

/-- Even equality with the strict matching cap is decidable by these roots.
This is existential: not every tied plan has at most two cherries. -/
theorem Root.hD_le_iff (hg : (queryGraph p).IsAcyclic) (hf : d.floor = 0)
    (hd : XPComplete.hD p U ≤ 2) {z : ℚ} (hz : z ≤ U) :
    (∃ t, IsValidPlan p t ∧ COut p t ≤ z) ↔ ∃ i : Root V, i.accepts d hg (· ≤ z) := by
  rw [← Root.reach_iff hg hf]
  constructor
  · rintro ⟨t, ht, hc⟩
    by_cases hn : 3 ≤ Fintype.card V
    · by_cases hp : ∀ X, 0 < p.card X
      · exact ⟨t, ht, capped_positive hd hp ht (hc.trans hz), hc⟩
      have hcon := connected_support ht.1.1 ht.2
      rw [ht.1.2, coe_univ] at hcon
      have htree : (queryGraph p).IsTree :=
        ⟨(SimpleGraph.induceUnivIso _).connected_iff.mp hcon, hg⟩
      obtain ⟨s, hs, hb, he⟩ := zero_plan hf htree hn hp
      exact ⟨s, hs, hb, he.trans_le ((costNonneg p d.card_nn t).trans hc)⟩
    · exact ⟨t, ht, small_count (by omega) ht, hc⟩
  · exact fun ⟨t, ht, _, hc⟩ => ⟨t, ht, hc⟩

end
end JoinOrder.H2
