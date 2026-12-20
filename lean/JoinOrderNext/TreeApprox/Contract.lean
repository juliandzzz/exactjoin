import JoinOrderNext.TreeCuts

/-!
Left-deep dominance for antitone output charges. The objective never charges a
singleton, so the abstract result needs no monotonicity at singleton supports.
The factorized corollary allows a common floor and zero factors.
-/

namespace JoinOrder.TreeApprox

open Finset QueryGraph JoinTree AlgebraComplete

variable {V : Type*} [Fintype V] [DecidableEq V] {p : Problem V}
  {A B S : Finset V} {t : JoinTree V}

/-- Only nested, connected, nonsingleton supports are compared. -/
def AntitoneOnJoins (p : Problem V) : Prop :=
  ∀ ⦃A S : Finset V⦄, Connected p A → Connected p S → 2 ≤ A.card → A ⊆ S →
    p.card S ≤ p.card A

private theorem connectedOn (ht : On p S t) : Connected p S :=
  ht.1 ▸ connected_support ht.2.1 ht.2.2

private theorem leafOn (p : Problem V) (x : V) : On p {x} (.leaf x) :=
  ⟨rfl, by simp, trivial⟩

/-- Count the internal charges of the discarded child, not its leaves. -/
private theorem chargeLower (ht : On p S t) (b : ℚ)
    (bound : ∀ X ⊆ S, Connected p X → 2 ≤ X.card → b ≤ p.card X) :
    ((S.card : ℚ) - 1) * b ≤ COut p t := by
  induction t generalizing S with
  | leaf a => simp [← ht.1]
  | join l r il ir =>
    obtain ⟨hl, hr, hc⟩ := joinChildren ht
    obtain ⟨he, h1, h2⟩ := legalCard hc
    have left := il hl (fun X hx => bound X (hx.trans (hc.1 ▸ subset_union_left)))
    have right := ir hr (fun X hx => bound X (hx.trans (hc.1 ▸ subset_union_right)))
    have root := bound S Subset.rfl (connectedOn ht) (by omega)
    rw [COut_join, hc.1, he, Nat.cast_add]
    linarith

/-- Keep the seed. Pay the actual final output separately; only the intervening
joins have to be charged against the internal joins of the discarded child. -/
private theorem extend (hm : AntitoneOnJoins p) (cut : Legal p S A B) (ht : On p B t)
    {b : ℚ} (seed : ∃ a xs, On p A (caterpillar (.leaf a) xs) ∧
      COut p (caterpillar (.leaf a) xs) ≤ b)
    (cheap : 2 ≤ B.card → 2 ≤ A.card ∧ p.card A ≤ p.card B) :
    ∃ a ys, On p S (caterpillar (.leaf a) ys) ∧
      COut p (caterpillar (.leaf a) ys) ≤ p.card S + b + COut p t := by
  obtain ⟨a, xs, ha, hcost⟩ := seed
  have he := (legalCard cut).1
  let P (X : Finset V) := ∃ ys, On p X (caterpillar (.leaf a) ys) ∧
    COut p (caterpillar (.leaf a) ys) ≤ COut p (caterpillar (.leaf a) xs) +
      p.card X + ((X.card : ℚ) - A.card - 1) * p.card A
  suffices P S by
    obtain ⟨ys, hys, hycost⟩ := this
    have lower := chargeLower ht (p.card A) fun X hX hconn hsize =>
      (cheap (hsize.trans (card_le_card hX))).2.trans (hm hconn (connectedOn ht) hsize hX)
    rw [he, Nat.cast_add] at hycost
    exact ⟨a, ys, hys, by linarith⟩
  refine TreeCuts.grow (P := P) (connectedOn ha) (connectedOn (glue cut ha ht))
    (cut.1 ▸ subset_union_left) ⟨xs, ha, by simp⟩ ?_
  rintro X u v seedSub inside hc hu hv hadj ⟨ys, hy, hprefix⟩
  have hle : p.card X ≤ p.card A := by
    by_cases he : A = X
    · exact he ▸ le_rfl
    have haX := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨seedSub, he⟩)
    have hxS := card_lt_card inside
    exact hm (connectedOn ha) hc (cheap (by omega)).1 seedSub
  refine ⟨ys ++ [v], ?_⟩
  rw [caterpillar_append, caterpillar_cons, caterpillar_nil]
  refine ⟨glue ⟨union_singleton _ _, disjoint_singleton_right.mpr hv,
    ⟨u, hu, v, mem_singleton_self _, hadj.2⟩, ⟨_, hy⟩, ⟨_, leafOn p v⟩⟩ hy (leafOn p v), ?_⟩
  rw [COut_join, hy.1, leafSet_leaf, union_singleton, COut_leaf, card_insert_of_notMem hv,
    Nat.cast_add, Nat.cast_one]
  linarith

/-- A plan on an arbitrary support has a genuine singleton-right caterpillar
on the same support costing no more, including the root. -/
theorem linearize_on (hm : AntitoneOnJoins p) (ht : On p S t) :
    ∃ a xs, On p S (caterpillar (.leaf a) xs) ∧ COut p (caterpillar (.leaf a) xs) ≤ COut p t := by
  induction t generalizing S with
  | leaf a => exact ⟨a, [], ht, le_rfl⟩
  | join l r il ir =>
    obtain ⟨hl, hr, hc⟩ := joinChildren ht
    -- Keep the cheaper nonsingleton child; append a singleton sibling directly.
    rw [COut_join, hc.1]
    by_cases h : 2 ≤ r.leafSet.card → 2 ≤ l.leafSet.card ∧ p.card l.leafSet ≤ p.card r.leafSet
    · exact extend hm hc hr (il hl) h
    obtain ⟨he, hd, ⟨a, ha, b, hb, hab⟩, hL, hR⟩ := hc
    have rev : Legal p S r.leafSet l.leafSet :=
      ⟨(union_comm _ _).trans he, hd.symm, ⟨b, hb, a, ha, hab.symm⟩, hR, hL⟩
    rw [add_right_comm]
    push Not at h
    exact extend hm rev hl (ir hr) (fun hl2 => ⟨h.1, (h.2 hl2).le⟩)

/-- Left-deep dominance for full plans on any query graph. -/
theorem linearize (hm : AntitoneOnJoins p) (ht : IsValidPlan p t) :
    ∃ a xs, IsValidPlan p (caterpillar (.leaf a) xs) ∧
      COut p (caterpillar (.leaf a) xs) ≤ COut p t := by
  obtain ⟨a, xs, hv, hle⟩ := linearize_on hm (on_univ_iff_valid.mpr ht)
  exact ⟨a, xs, on_univ_iff_valid.mp hv, hle⟩

/-- Minimize over full left-deep plans. Dominance makes this an unrestricted optimum. -/
theorem exists_optimal_leftDeep (hc : (queryGraph p).Connected) (hm : AntitoneOnJoins p) :
    ∃ a xs, IsOptimalPlan p (caterpillar (.leaf a) xs) := by
  let plans := {u | IsValidPlan p u ∧ ∃ a xs, u = caterpillar (.leaf a) xs}
  have hf : plans.Finite := by
    refine (Set.finite_range (fun z : V × List.Vector V (Fintype.card V - 1) =>
      caterpillar (.leaf z.1) z.2.toList)).subset ?_
    rintro u ⟨hu, a, xs, rfl⟩
    have he := congrArg Finset.card hu.1.2
    rw [JoinTree.leafSet, List.toFinset_card_of_nodup hu.1.1, caterpillar_leaves,
      leaves_leaf, List.length_append, List.length_singleton, card_univ] at he
    exact ⟨⟨a, xs, by omega⟩, rfl⟩
  have dom (u : JoinTree V) (hu : IsValidPlan p u) : ∃ l ∈ plans, COut p l ≤ COut p u := by
    obtain ⟨a, xs, hv, hle⟩ := linearize hm hu
    exact ⟨_, ⟨hv, a, xs, rfl⟩, hle⟩
  obtain ⟨u, hu⟩ := TreeCuts.fullPlan hc
  obtain ⟨l, hl, _⟩ := dom u (on_univ_iff_valid.mp hu)
  classical
  obtain ⟨v, hmem, hmin⟩ := Finset.exists_min_image hf.toFinset (COut p)
    ⟨l, hf.mem_toFinset.mpr hl⟩
  obtain ⟨hv, a, xs, rfl⟩ := hf.mem_toFinset.mp hmem
  refine ⟨a, xs, hv, fun t ht => ?_⟩
  obtain ⟨s, hs, hle⟩ := dom t ht
  exact (hmin s (hf.mem_toFinset.mpr hs)).trans hle

/-- On a forest an added vertex has a unique neighbor in the connected prefix.
The hypothesis ranges over ordered adjacent pairs, hence over both orientations. -/
theorem contracting_antitone (d : Factors p) (hg : (queryGraph p).IsAcyclic)
    (hq : ∀ v u, (queryGraph p).Adj v u → d.q v u ≤ 1)
    (ha : Connected p A) (hs : Connected p S) (has : A ⊆ S) : p.card S ≤ p.card A := by
  refine TreeCuts.grow (P := fun X => p.card X ≤ p.card A) ha hs has le_rfl ?_
  intro X u v _ _ hc hu hv hadj hle
  have leaf : LeafAt p (insert v X) v u := by
    refine ⟨mem_insert_self _ _, mem_insert_of_mem hu, hadj.symm, ?_⟩
    intro w hw hwv
    have hwX := (mem_insert.mp hw).resolve_left hwv.ne.symm
    exact (connected_crossing_unique hg hc (connectedOn (leafOn p v))
      (disjoint_coe.mpr (disjoint_singleton_right.mpr hv)) hu (mem_singleton_self _) hadj
      hwX (mem_singleton_self _) hwv.symm).1
  refine le_trans ?_ hle
  rw [d.card_eq, d.card_eq, leaf.raw, erase_insert hv]
  exact max_le_max le_rfl (mul_le_of_le_one_right (d.raw_nn _) (hq v u hadj.symm))

/-- Uniformly contracting trees have a left-deep optimum for root-inclusive `COut`. -/
theorem contracting_optimal_leftDeep (d : Factors p) (hg : (queryGraph p).IsTree)
    (hq : ∀ v u, (queryGraph p).Adj v u → d.q v u ≤ 1) :
    ∃ a xs, IsOptimalPlan p (caterpillar (.leaf a) xs) :=
  exists_optimal_leftDeep hg.connected fun _ _ ha hs _ =>
    contracting_antitone d hg.isAcyclic hq ha hs

end JoinOrder.TreeApprox
