import JoinOrder.AlgebraComplete
import JoinOrderNext.LiveMemory.Core
import JoinOrderNext.LiveMemory.StarGreedy

/-!
# Minimum root-inclusive work under a live-memory cap on a star

`order_of_plan` and `plan_of_order` identify all valid star plans, up to
child swaps, with spoke permutations. `order_prices` accounts for both
resources with singleton-inclusive floors and no feedback into raw prices.
`Run` is the two-direction minimum-affordable algorithm; `Run.optimal`
and `Run.failure_iff` hold for every resolution of equal multipliers.
-/

namespace JoinOrder.LiveStar

open JoinTree Spine QueryGraph AlgebraComplete

variable {R : Type*} [Fintype R] [DecidableEq R] {p : Problem R} {c : R}
  {t : JoinTree R} {xs : List R}

noncomputable def spokes (c : R) : List R := (Finset.univ.erase c).toList

def plan (c : R) (xs : List R) := caterpillar (.leaf c) xs

private theorem extend_order (p : Problem R) (i : R) (hp : (c :: xs).Perm t.leaves)
    (hm : LiveMem p (plan c xs) = LiveMem p t) (hw : COut p (plan c xs) = COut p t) :
    (c :: (xs ++ [i])).Perm (t.join (.leaf i)).leaves ∧
      LiveMem p (plan c (xs ++ [i])) = LiveMem p (t.join (.leaf i)) ∧
      COut p (plan c (xs ++ [i])) = COut p (t.join (.leaf i)) := by
  have hset : (plan c xs).leafSet = t.leafSet := by
    ext v
    simp only [plan, leafSet, List.mem_toFinset, caterpillar_leaves, leaves_leaf,
      List.singleton_append]
    exact hp.mem_iff
  have hsnoc : plan c (xs ++ [i]) = (plan c xs).join (.leaf i) := by
    simp [plan, caterpillar_append]
  refine ⟨hp.append (.refl [i]), ?_, ?_⟩
  · simp only [hsnoc, LiveMem, hset, hm]
  · rw [hsnoc, COut_join, COut_join, hset, hw]

private theorem normalize (hs : IsStar p c) (hn : t.leaves.Nodup)
    (hc : NoCrossProducts p t) (hct : c ∈ t.leafSet) :
    ¬ IsBushy t ∧ ∃ xs, (c :: xs).Perm t.leaves ∧
      LiveMem p (plan c xs) = LiveMem p t ∧ COut p (plan c xs) = COut p t := by
  induction t with
  | leaf i =>
    obtain rfl : c = i := by simpa using hct
    exact ⟨id, [], .refl _, rfl, rfl⟩
  | join l r ihl ihr =>
    have hd := children_leafSets_disjoint l r hn
    obtain ⟨hl, hr, _⟩ := List.nodup_append.mp hn
    rw [leafSet_join] at hct
    rcases Finset.mem_union.mp hct with hcl | hcr
    · obtain ⟨i, rfl⟩ := star_without_center_is_leaf hs hc.2.2 (Finset.disjoint_left.mp hd hcl)
      obtain ⟨hnb, xs, hp, hm, hw⟩ := ihl hl hc.2.1 hcl
      exact ⟨by simp [IsBushy, hnb], xs ++ [i], extend_order p i hp hm hw⟩
    · obtain ⟨i, rfl⟩ := star_without_center_is_leaf hs hc.2.1 (Finset.disjoint_right.mp hd hcr)
      obtain ⟨hnb, xs, hp, hm, hw⟩ := ihr hr hc.2.2 hcr
      obtain ⟨hperm, hmem, hwork⟩ := extend_order p i hp hm hw
      refine ⟨by simp [IsBushy, hnb], xs ++ [i], hperm.trans List.perm_append_comm,
        hmem.trans (LiveMem_swap _ _ _), hwork.trans ?_⟩
      simp [Finset.union_comm, add_comm]

/-- Even when singleton children are on either side, both resource values
are preserved by one and the same center-out permutation. -/
theorem order_of_plan (hs : IsStar p c) (ht : IsValidPlan p t) :
    ¬ IsBushy t ∧ ∃ xs, (spokes c).Perm xs ∧
      LiveMem p (plan c xs) = LiveMem p t ∧ COut p (plan c xs) = COut p t := by
  have hall (i : R) : i ∈ t.leaves := by
    exact List.mem_toFinset.mp (show i ∈ t.leafSet by rw [ht.1.2]; simp)
  obtain ⟨hn, xs, hp, hm, hw⟩ := normalize hs ht.1.1 ht.2 (List.mem_toFinset.mpr (hall c))
  obtain ⟨hc, hnd⟩ := List.nodup_cons.mp (hp.nodup_iff.mpr ht.1.1)
  refine ⟨hn, xs, (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnd).mpr ?_, hm, hw⟩
  intro i
  have hi := hp.mem_iff.mpr (hall i)
  by_cases e : i = c
  · simp [e, hc]
  · simpa [e] using hi

private theorem spoke_properties (hp : (spokes c).Perm xs) :
    xs.Nodup ∧ c ∉ xs ∧ xs.toFinset = Finset.univ.erase c := by
  have hset : xs.toFinset = Finset.univ.erase c := by
    ext i
    rw [List.mem_toFinset, ← hp.mem_iff, spokes, Finset.mem_toList]
  exact ⟨hp.nodup_iff.mp (Finset.nodup_toList _), by rw [← List.mem_toFinset, hset]; simp, hset⟩

theorem plan_of_order (hs : IsStar p c) (hp : (spokes c).Perm xs) :
    IsValidPlan p (plan c xs) := by
  obtain ⟨hn, hc, hset⟩ := spoke_properties hp
  exact caterpillar_valid_on_star hs hn hc hset

/-! ## Dictionary for the factorized problem -/

variable (d : Factors p)

/-- The center is never scheduled. No positivity hypothesis is imposed on
the factor of the non-edge `{c,c}`. -/
def rate (c i : R) : ℚ := if i = c then 1 else d.q i c

def price (i : R) : ℚ := max d.floor (d.base i)

private theorem raw_singleton (i : R) : d.raw {i} = d.base i := by
  rw [Factors.raw, edgesIn_singleton (fun _ h => (queryEdges_card h).ge),
    Finset.prod_singleton, Finset.prod_empty, mul_one]

theorem singleton_price (i : R) : p.card {i} = price d i := by
  rw [d.card_eq, raw_singleton]; rfl

private theorem raw_step (hs : IsStar p c) {S : Finset R} (hc : c ∈ S) {i : R} (hi : i ∉ S) :
    d.raw (S ∪ {i}) = d.raw S * rate d c i := by
  have hne : i ≠ c := fun h => hi (h ▸ hc)
  have hleaf : LeafAt p (insert i S) i c := by
    refine ⟨by simp, by simp [hc], ⟨hne, (hs _ _).mpr (.inr ⟨rfl, hne⟩)⟩, ?_⟩
    intro j _ hadj
    exact ((hs i j).mp hadj.2).elim (fun h => (hne h.1).elim) And.left
  rw [Finset.union_singleton, hleaf.raw d, Finset.erase_insert hi, rate, ite_eq_right hne]

variable {H : ℚ}

private theorem spine_prices (hs : IsStar p c) (hc : c ∈ t.leafSet)
    (hn : xs.Nodup) (hd : ∀ i ∈ xs, i ∉ t.leafSet) :
    (LiveMem p (caterpillar t xs) ≤ H ↔ LiveMem p t ≤ H ∧
        Fits (rate d c) (price d) d.floor H (d.raw t.leafSet) xs) ∧
      COut p (caterpillar t xs) = COut p t + work (rate d c) d.floor (d.raw t.leafSet) xs := by
  induction xs generalizing t with
  | nil => simp [Fits, work]
  | cons i xs ih =>
    obtain ⟨hi, hn'⟩ := List.nodup_cons.mp hn
    have hc' : c ∈ (t.join (.leaf i)).leafSet := by simp [hc]
    have hd' : ∀ j ∈ xs, j ∉ (t.join (.leaf i)).leafSet := by
      intro j hj
      have hne : j ≠ i := fun e => hi (e ▸ hj)
      simp [hd j (List.mem_cons_of_mem _ hj), hne]
    obtain ⟨hm, hw⟩ := ih hc' hn' hd'
    have hraw := raw_step d hs hc (hd i List.mem_cons_self)
    have hcard := (d.card_eq _).trans (congrArg (max d.floor) hraw)
    rw [caterpillar_cons, hm, hw, LiveMem_join_leaf p d.card_nn, COut_join, COut_leaf,
      leafSet_join, leafSet_leaf, hcard, hraw, d.card_eq t.leafSet, singleton_price d i]
    rw [max_le_iff, and_assoc, add_zero, add_comm _ (COut p t), add_assoc (COut p t)]
    exact ⟨Iff.rfl, rfl⟩

theorem order_prices (hs : IsStar p c) (hp : (spokes c).Perm xs) (H : ℚ) :
    (LiveMem p (plan c xs) ≤ H ↔ max d.floor (d.base c) ≤ H ∧
        Fits (rate d c) (price d) d.floor H (d.base c) xs) ∧
      COut p (plan c xs) = work (rate d c) d.floor (d.base c) xs := by
  obtain ⟨hn, hc, _⟩ := spoke_properties hp
  have hd : ∀ i ∈ xs, i ∉ (leaf c).leafSet := by
    intro i hi
    simp only [leafSet_leaf, Finset.mem_singleton]
    exact fun e => hc (e ▸ hi)
  have h := spine_prices d (H := H) hs (by simp : c ∈ (leaf c).leafSet) hn hd
  simpa only [plan, leafSet_leaf, raw_singleton, LiveMem, singleton_price d, price,
    COut_leaf, zero_add] using h

theorem feasible_order_iff (hs : IsStar p c) (H : ℚ) :
    (∃ t, IsValidPlan p t ∧ LiveMem p t ≤ H) ↔
    ∃ xs, (spokes c).Perm xs ∧ max d.floor (d.base c) ≤ H ∧
      Fits (rate d c) (price d) d.floor H (d.base c) xs := by
  constructor
  · rintro ⟨t, ht, hm⟩
    obtain ⟨xs, hp, he, _⟩ := (order_of_plan hs ht).2
    exact ⟨xs, hp, (order_prices d hs hp H).1.mp (he.trans_le hm)⟩
  · rintro ⟨xs, hp, hf⟩
    exact ⟨plan c xs, plan_of_order hs hp, (order_prices d hs hp H).1.mpr hf⟩

/-! ## Exactness at an arbitrary cap -/

/-- Strict positivity concerns actual bases and edges only. `Factors` already
requires a nonnegative floor, which may be active at any number of steps. -/
structure Positive : Prop where
  base : ∀ i, 0 < d.base i
  edge : ∀ e ∈ queryEdges p, 0 < d.edge e

def Run (c : R) (H : ℚ) (out : Option (List R)) : Prop :=
  Greedy (rate d c) (price d) d.floor H (d.base c) (spokes c) out

theorem run_exists (c : R) (H : ℚ) : ∃ out, Run d c H out :=
  greedy_exists (rate d c) (price d) d.floor H (d.base c) (spokes c)

variable {d} {out : Option (List R)}

private theorem Positive.rate_pos (h : Positive d) (hs : IsStar p c) : ∀ i, 0 < rate d c i := by
  intro i
  by_cases hi : i = c
  · simp [rate, hi]
  rw [rate, ite_eq_right hi]
  exact mul_pos (h.base i) (h.edge _ (mem_queryEdges.mpr
    ⟨i, c, hi, (hs _ _).mpr (.inr ⟨rfl, hi⟩), rfl⟩))

/-- For a fixed run, success is equivalent to existence of a cap-feasible order. -/
theorem Run.success_iff (hg : Run d c H out) (hs : IsStar p c) (h : Positive d) :
    (∃ xs, out = some xs) ↔ ∃ ys, (spokes c).Perm ys ∧ max d.floor (d.base c) ≤ H ∧
      Fits (rate d c) (price d) d.floor H (d.base c) ys := by
  constructor
  · rintro ⟨xs, rfl⟩
    exact ⟨xs, Greedy.sound hg (h.rate_pos hs)⟩
  · rintro ⟨ys, hp, hc, hf⟩
    obtain ⟨xs, he, _⟩ := Greedy.dominates hg (h.rate_pos hs) (h.base c) hc hp hf
    exact ⟨xs, he⟩

/-- No run stalls on a feasible instance; every stall certifies infeasibility. -/
theorem Run.failure_iff (hg : Run d c H out) (hs : IsStar p c) (h : Positive d) :
    out = none ↔ ¬ ∃ t, IsValidPlan p t ∧ LiveMem p t ≤ H := by
  rw [feasible_order_iff d hs H]
  exact Greedy.failure_iff hg (h.rate_pos hs) (h.base c)

theorem Run.optimal (hg : Run d c H (some xs)) (hs : IsStar p c) (h : Positive d) :
    (spokes c).Perm xs ∧ IsValidPlan p (plan c xs) ∧ LiveMem p (plan c xs) ≤ H ∧
      ∀ t, IsValidPlan p t → LiveMem p t ≤ H → COut p (plan c xs) ≤ COut p t := by
  obtain ⟨hp, hf⟩ := Greedy.sound hg (h.rate_pos hs)
  obtain ⟨hm, hw⟩ := order_prices d hs hp H
  refine ⟨hp, plan_of_order hs hp, hm.mpr hf, fun t ht hcap => ?_⟩
  obtain ⟨ys, hpy, hmy, hwy⟩ := (order_of_plan hs ht).2
  obtain ⟨hmem, hwork⟩ := order_prices d hs hpy H
  obtain ⟨hbase, hfit⟩ := hmem.mp (hmy.trans_le hcap)
  obtain ⟨zs, he, hle⟩ := Greedy.dominates hg (h.rate_pos hs) (h.base c) hbase hpy hfit
  cases he
  rw [hw, ← hwy, hwork]
  exact hle

/-- A single run decides all work thresholds at the given memory cap. -/
theorem Run.joint_iff (hg : Run d c H out) (hs : IsStar p c) (h : Positive d) (K : ℚ) :
    (∃ t, IsValidPlan p t ∧ LiveMem p t ≤ H ∧ COut p t ≤ K) ↔
      ∃ xs, out = some xs ∧ COut p (plan c xs) ≤ K := by
  cases out with
  | none =>
    have hn := (hg.failure_iff hs h).mp rfl
    exact ⟨fun ⟨t, ht, hm, _⟩ => (hn ⟨t, ht, hm⟩).elim, fun ⟨_, he, _⟩ => by cases he⟩
  | some xs =>
    obtain ⟨_, ht, hm, hw⟩ := hg.optimal hs h
    constructor
    · rintro ⟨t, hv, hf, hk⟩
      exact ⟨xs, rfl, (hw t hv hf).trans hk⟩
    · rintro ⟨_, he, hk⟩
      cases he
      exact ⟨plan c xs, ht, hm, hk⟩

end JoinOrder.LiveStar
