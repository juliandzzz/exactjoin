import JoinOrderNext.PrefixBasic

/-!
# The four-vertex obstruction to dropping isotonicity

Vertices `0, 1, 2, 3` are `A, u, v, B` in path order. The cheaper substitution
puts `B` first, but the cheapest plan starts with the opposite end of the path.
-/

namespace JoinOrder.CrossAnchorPrefix

open JoinTree QueryGraph Finset

namespace Path4

/-- Bases `(1, 2, 20, 1)`, edge factors `(1/2, 1/10, 1/4)`, floor zero.
The two endpoint bases are units. `CrossAdj` symmetrizes the three edges. -/
def problem : Problem (Fin 4) where
  Adj i j := i.val + 1 = j.val
  card S := max 0 (
    (if 1 ∈ S then 2 else 1) * (if 2 ∈ S then 20 else 1) *
    (if 0 ∈ S ∧ 1 ∈ S then 1 / 2 else 1) *
    (if 1 ∈ S ∧ 2 ∈ S then 1 / 10 else 1) *
    (if 2 ∈ S ∧ 3 ∈ S then 1 / 4 else 1))

def rank (i : Fin 4) : ℕ := 3 - i.val

theorem nonneg (S) : 0 ≤ problem.card S := le_max_left _ _

/-- The six charged intervals, in increasing order of length. -/
theorem charges :
    problem.card {0, 1} = 1 ∧ problem.card {1, 2} = 4 ∧ problem.card {2, 3} = 5 ∧
    problem.card {0, 1, 2} = 2 ∧ problem.card {1, 2, 3} = 1 ∧ problem.card univ = 1 / 2 := by
  decide +kernel

theorem pendant_iff : ∀ i j, IsPendant problem i j ↔
    (i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 2) := by
  unfold IsPendant queryGraph CrossAdj problem
  decide +kernel

theorem left_pendant : IsPendant problem 0 1 := (pendant_iff _ _).mpr (.inl ⟨rfl, rfl⟩)

theorem right_pendant : IsPendant problem 3 2 := (pendant_iff _ _).mpr (.inr ⟨rfl, rfl⟩)

theorem ranked : Ranked problem rank := by
  intro i _ j _ he
  unfold rank at he
  omega

private theorem earlier {A a B b} (ha : IsPendant problem A a) (hb : IsPendant problem B b)
    (hr : rank B < rank A) : A = 0 ∧ a = 1 ∧ B = 3 ∧ b = 2 := by
  rw [pendant_iff] at ha hb
  unfold rank at hr
  omega

theorem ordered : OrderedSubstitution problem rank := by
  intro A a B b ha hb hr S hc hA hbS hB
  obtain ⟨rfl, rfl, rfl, rfl⟩ := earlier ha hb hr
  have only : ∀ T ∈ (univ : Finset (Fin 4)).powerset,
      0 ∈ T → 1 ∈ T → 2 ∈ T → 3 ∉ T → T = {0, 1, 2} := by decide +kernel
  rw [only S (mem_powerset.mpr (subset_univ _)) hA (ha.anchor_mem hc hA) hbS hB]
  decide +kernel

/-- Lower bounds on subplans, with `restricted` selecting the prefix requirement.
Among connected pairs containing `A` the minimum charge is 1, otherwise it is 4. The
triple `Auv` costs at least 3 and is forbidden with the prefix; `uvB` costs at least 5. -/
private def bound (restricted : Bool) (S : Finset (Fin 4)) : Rat :=
  if S.card < 2 then 0
  else if S.card = 2 then if 0 ∈ S then 1 else 4
  else if S.card = 3 then if 0 ∈ S ∧ restricted = false then 3 else 5
  else if restricted then 11 / 2 else 7 / 2

/-- Check both Bellman inequalities for every disjoint split. Only `B`'s
anchor and, in restricted mode, the prefix implication are needed. -/
private theorem step : ∀ restricted : Bool, ∀ L ∈ (univ : Finset (Fin 4)).powerset,
    ∀ R ∈ (univ : Finset (Fin 4)).powerset, Disjoint L R →
      (3 ∈ L ∪ R → 2 ∈ L ∪ R) →
      (restricted = true → 0 ∈ L ∪ R → 2 ∈ L ∪ R → 3 ∈ L ∪ R) →
      bound restricted (L ∪ R) ≤ problem.card (L ∪ R) + bound restricted L + bound restricted R := by
  decide +kernel

private theorem lower (restricted : Bool) (t : JoinTree (Fin 4))
    (ht : On problem t.leafSet t) (hp : restricted = true → PrefixClosed problem rank t) :
    bound restricted t.leafSet ≤ COut problem t := by
  induction t with
  | leaf i => simp [bound]
  | join l r ihl ihr =>
    obtain ⟨hl, hr, hsplit⟩ := joinChildren ht
    have hsize : 2 ≤ (join l r).leafSet.card := by
      have := legalCard hsplit
      omega
    have hc : ConnectedSupport problem (join l r).leafSet :=
      ⟨connected_support ht.2.1 ht.2.2, hsize⟩
    have hanchor := right_pendant.anchor_mem hc
    have hprefix : restricted = true → 0 ∈ (join l r).leafSet → 2 ∈ (join l r).leafSet →
        3 ∈ (join l r).leafSet := fun h =>
      hp h (.refl _) hsize left_pendant right_pendant (by decide)
    rw [leafSet_join] at hanchor hprefix
    rw [leafSet_join, COut_join]
    refine (step restricted _ (mem_powerset.mpr (subset_univ _)) _ (mem_powerset.mpr (subset_univ _))
      hsplit.2.1 hanchor hprefix).trans (add_le_add (add_le_add le_rfl (ihl hl ?_)) (ihr hr ?_))
    · intro h s hs; exact hp h (.left hs)
    · intro h s hs; exact hp h (.right hs)

private def freePlan : JoinTree (Fin 4) := join (join (join (leaf 0) (leaf 1)) (leaf 2)) (leaf 3)

private def prefixPlan : JoinTree (Fin 4) := join (leaf 0) (join (join (leaf 1) (leaf 2)) (leaf 3))

private theorem valid_free : IsValidPlan problem freePlan := by
  simp only [freePlan, IsValidPlan, IsFullPlan, NoCrossProducts, HasCrossingEdge, CrossAdj, problem]
  decide +kernel

private theorem valid_prefix : IsValidPlan problem prefixPlan := by
  simp only [prefixPlan, IsValidPlan, IsFullPlan, NoCrossProducts, HasCrossingEdge, CrossAdj, problem]
  decide +kernel

theorem connected : (queryGraph problem).Connected := by
  have hc := connected_support valid_free.1.1 valid_free.2
  rw [valid_free.1.2, coe_univ] at hc
  exact (SimpleGraph.induceUnivIso _).connected_iff.mp hc

/-- The connected pair `uv` costs 4, its connected superset `Auv` only 2. -/
theorem not_isotone : ¬ Isotone problem := by
  let uv : JoinTree (Fin 4) := join (leaf 1) (leaf 2)
  let Auv := join (leaf 0) uv
  have ht : NoCrossProducts problem Auv := by
    simp only [Auv, uv, NoCrossProducts, HasCrossingEdge, CrossAdj, problem]
    decide +kernel
  have hD : ConnectedSupport problem uv.leafSet :=
    ⟨connected_support (by decide) ht.2.2, by decide⟩
  have hS : ConnectedSupport problem Auv.leafSet :=
    ⟨connected_support (by decide) ht, by decide⟩
  intro hi
  exact (by decide +kernel : ¬ problem.card uv.leafSet ≤ problem.card Auv.leafSet)
    (hi hD hS (by decide))

private theorem prefix_closed : PrefixClosed problem rank prefixPlan := by
  intro s hs hn A a B b ha hb hr hA _
  obtain ⟨rfl, rfl, rfl, rfl⟩ := earlier ha hb hr
  cases hs with
  | refl => decide +kernel
  | left hx => cases hx; simp at hn
  | right hx => exact False.elim ((by decide : ¬ _) (subtree_subset hx hA))

theorem optimum : IsOptimumValue problem (7 / 2) := by
  refine ⟨⟨freePlan, valid_free, by decide +kernel⟩, ?_⟩
  intro t ht
  have h := lower false t ⟨rfl, ht.1.1, ht.2⟩ (by simp)
  rw [ht.1.2] at h
  exact h

theorem prefix_optimum :
    (∃ t, IsValidPlan problem t ∧ PrefixClosed problem rank t ∧ COut problem t = 11 / 2) ∧
    ∀ t, IsValidPlan problem t → PrefixClosed problem rank t → 11 / 2 ≤ COut problem t := by
  refine ⟨⟨prefixPlan, valid_prefix, prefix_closed, by decide +kernel⟩, ?_⟩
  intro t ht hp
  have h := lower true t ⟨rfl, ht.1.1, ht.2⟩ (fun _ => hp)
  rw [ht.1.2] at h
  exact h

theorem no_prefix_optimum : ¬ ∃ t, IsOptimalPlan problem t ∧ PrefixClosed problem rank t := by
  rintro ⟨t, ht, hp⟩
  obtain ⟨u, hu, hcost⟩ := optimum.1
  have h := (prefix_optimum.2 t ht.1 hp).trans (ht.2 u hu)
  rw [hcost] at h
  exact (by decide +kernel : ¬ (11 / 2 : Rat) ≤ 7 / 2) h

/-- Even on a connected path with two original pendants at distinct anchors,
ordered substitution alone need not yield a prefix-closed optimum. -/
theorem counterexample :
    (queryGraph problem).Connected ∧ (∀ S, 0 ≤ problem.card S) ∧
    IsPendant problem 0 1 ∧ IsPendant problem 3 2 ∧ (1 : Fin 4) ≠ 2 ∧ rank 3 < rank 0 ∧
    Ranked problem rank ∧ OrderedSubstitution problem rank ∧ ¬ Isotone problem ∧
    ¬ ∃ t, IsOptimalPlan problem t ∧ PrefixClosed problem rank t :=
  ⟨connected, nonneg, left_pendant, right_pendant, by decide, by decide, ranked, ordered,
    not_isotone, no_prefix_optimum⟩

end Path4

end JoinOrder.CrossAnchorPrefix
