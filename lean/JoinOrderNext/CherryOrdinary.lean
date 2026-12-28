import JoinOrderNext.CherrySeeds

/-! # Edge case: first occurrences are precisely leaf-leaf joins -/

namespace JoinOrder.CherryUniqueness

open QueryGraph SimpleGraph

variable {P : TreeProperty} {A : Type} [Fintype A]

/-- A nontrivial tree contains an induced edge; the only smaller tree is `K₁`. -/
theorem EdgeCase.holds_iff_of_isTree (hP : EdgeCase P) {G : SimpleGraph A} (hG : G.IsTree) :
    P.holds G ↔ 2 ≤ Fintype.card A := by
  constructor
  · intro h
    have hpos := Fintype.card_pos_iff.mpr hG.connected.nonempty
    have hne := property_ne_one h
    omega
  · intro hcard
    have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp hcard
    have hne : G ≠ ⊥ := fun he => not_connected_bot (he ▸ hG.connected)
    let f := topEmbeddingOfNotCliqueFree (cliqueFree_two.not.mpr hne)
    exact P.upward ⟨connected_top, hG.isAcyclic.embedding f⟩ hG f hP

variable [DecidableEq A] {p : Problem A} {S : Finset A} {t s : JoinTree A}

theorem EdgeCase.holds_iff (hP : EdgeCase P) (hG : (queryGraph p).IsTree)
    (hS : ConnectedOn p S) : Holds p P S ↔ 2 ≤ S.card := by
  have hT : ((queryGraph p).induce (↑S : Set A)).IsTree := ⟨hS, hG.isAcyclic.induce _⟩
  rw [← Fintype.card_coe S]
  exact hP.holds_iff_of_isTree hT

private theorem EdgeCase.firstJoin_iff (hP : EdgeCase P) (hG : (queryGraph p).IsTree)
    {l r : JoinTree A} (ht : On p S (.join l r)) :
    (Holds p P (l.leafSet ∪ r.leafSet) ∧ ¬Holds p P l.leafSet ∧ ¬Holds p P r.leafSet) ↔
      l.leafSet.card = 1 ∧ r.leafSet.card = 1 := by
  obtain ⟨hl, hr, hcut⟩ := joinChildren ht
  have hc := connected_support ht.2.1 ht.2.2
  rw [JoinTree.leafSet_join] at hc
  rw [hP.holds_iff hG hc, hP.holds_iff hG (connected_support hl.2.1 hl.2.2),
    hP.holds_iff hG (connected_support hr.2.1 hr.2.2), hcut.1]
  obtain ⟨hcard, hleft, hright⟩ := legalCard hcut
  omega

theorem EdgeCase.isSeed_iff (hP : EdgeCase P) (hG : (queryGraph p).IsTree)
    (ht : IsValidPlan p t) :
    IsSeed p P t s ↔ Subtree s t ∧ ∃ a b, s = .join (.leaf a) (.leaf b) := by
  unfold IsSeed
  refine and_congr_right fun hs => ?_
  have hOn : On p s.leafSet s :=
    ⟨rfl, subtree_nodup hs ht.1.1, subtree_noCrossProducts hs ht.2⟩
  cases s with
  | leaf a =>
    rw [hP.holds_iff hG (connected_support hOn.2.1 hOn.2.2)]
    simp
  | join l r =>
    obtain ⟨hl, hr, _⟩ := joinChildren hOn
    have hroot := hP.firstJoin_iff hG hOn
    rw [leafSet_card_eq_one_iff_leaf hl.2.1, leafSet_card_eq_one_iff_leaf hr.2.1] at hroot
    simp only [JoinTree.leafSet_join, JoinTree.join.injEq, exists_and_left, exists_and_right]
    rw [← hroot]
    refine and_congr_right fun _ => ⟨fun h => h l r ⟨rfl, rfl⟩, ?_⟩
    rintro h _ _ ⟨rfl, rfl⟩
    exact h

theorem EdgeCase.seedCount_eq_cherries (hP : EdgeCase P) (hG : (queryGraph p).IsTree)
    (ht : IsValidPlan p t) : seedCount p P t = (cherries t).length := by
  suffices ∀ {S : Finset A} {u : JoinTree A}, On p S u →
      seedCount p P u = (cherries u).length from this (on_univ_iff_valid.mpr ht)
  intro S u hu
  induction u generalizing S with
  | leaf _ => rfl
  | join l r ihl ihr =>
    obtain ⟨hl, hr, _⟩ := joinChildren hu
    simp only [seedCount, ihl hl, ihr hr, cherryLength_join hl.2.1 hr.2.1,
      hP.firstJoin_iff hG hu]

/-- Reorientation changes only child order, independently at each internal node. -/
inductive ChildFlips {V : Type} : JoinTree V → JoinTree V → Prop where
  | leaf (a : V) : ChildFlips (.leaf a) (.leaf a)
  | keep {l r l' r'} : ChildFlips l l' → ChildFlips r r' → ChildFlips (.join l r) (.join l' r')
  | swap {l r l' r'} : ChildFlips l l' → ChildFlips r r' → ChildFlips (.join l r) (.join r' l')

theorem ChildFlips.on_cost (h : ChildFlips t s) (ht : On p S t) :
    On p S s ∧ COut p s = COut p t := by
  induction h generalizing S with
  | leaf => exact ⟨ht, rfl⟩
  | keep _ _ ihl ihr =>
    obtain ⟨hl, hr, hc⟩ := joinChildren ht
    obtain ⟨hl', hcl⟩ := ihl hl
    obtain ⟨hr', hcr⟩ := ihr hr
    exact ⟨glue hc hl' hr', by rw [COut_join, COut_join, hl'.1, hr'.1, hcl, hcr]⟩
  | swap _ _ ihl ihr =>
    obtain ⟨hl, hr, hu, hd, ⟨a, ha, b, hb, hab⟩, hle, hre⟩ := joinChildren ht
    obtain ⟨hl', hcl⟩ := ihl hl
    obtain ⟨hr', hcr⟩ := ihr hr
    refine ⟨glue ⟨(Finset.union_comm _ _).trans hu, hd.symm,
      ⟨b, hb, a, ha, hab.symm⟩, hre, hle⟩ hr' hl', ?_⟩
    rw [COut_join, COut_join, hl'.1, hr'.1, hcl, hcr, Finset.union_comm, add_right_comm]

omit [Fintype A] in
/-- A structural certificate, independent of the graph and its prices. The order of the
two base leaves can be prescribed, even though `cherries` records unordered supports. -/
theorem uniqueCherry_flips {a b : A} (hc : cherries t = [{a, b}]) :
    ∃ xs, ChildFlips t (JoinTree.caterpillar (.join (.leaf a) (.leaf b)) xs) := by
  induction t with
  | leaf => simp [cherries] at hc
  | join l r ihl ihr =>
    cases l with
    | leaf x =>
      cases r with
      | leaf y =>
        change [({x, y} : Finset A)] = [{a, b}] at hc
        have he : ({x, y} : Set A) = {a, b} := by
          simpa using congrArg (fun s : Finset A => (s : Set A)) (List.singleton_inj.mp hc)
        refine ⟨[], ?_⟩
        rcases Set.pair_eq_pair_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .keep (.leaf _) (.leaf _)
        · exact .swap (.leaf _) (.leaf _)
      | join u v =>
        obtain ⟨xs, hxs⟩ := ihr hc
        refine ⟨xs ++ [x], ?_⟩
        rw [JoinTree.caterpillar_append]
        exact .swap (.leaf x) hxs
    | join u v =>
      cases r with
      | leaf y =>
        change cherries (.join u v) ++ [] = [{a, b}] at hc
        rw [List.append_nil] at hc
        obtain ⟨xs, hxs⟩ := ihl hc
        refine ⟨xs ++ [y], ?_⟩
        rw [JoinTree.caterpillar_append]
        exact .keep hxs (.leaf y)
      | join w z =>
        have hb := (bushy_iff_two_cherries (.join (.join u v) (.join w z))).mp
          (.inl ⟨⟨u, v, rfl⟩, ⟨w, z, rfl⟩⟩)
        simp [hc] at hb

/-- The normalized plan itself is related by actual child exchanges, not merely equal in cost. -/
theorem EdgeCase.singleSeed_caterpillar (hP : EdgeCase P) (hG : (queryGraph p).IsTree)
    (ht : IsValidPlan p t) (hone : seedCount p P t = 1) :
    ∃ a b xs, cherries t = [{a, b}] ∧
      ChildFlips t (JoinTree.caterpillar (.join (.leaf a) (.leaf b)) xs) ∧
      IsValidPlan p (JoinTree.caterpillar (.join (.leaf a) (.leaf b)) xs) ∧
      COut p (JoinTree.caterpillar (.join (.leaf a) (.leaf b)) xs) = COut p t := by
  rw [hP.seedCount_eq_cherries hG ht, List.length_eq_one_iff] at hone
  obtain ⟨e, hc⟩ := hone
  have hOn := on_univ_iff_valid.mpr ht
  -- The cost theorem identifies the base edge, but does not certify the order by flips.
  obtain ⟨a, b, _, rfl, _, _⟩ := uniqueCherry_caterpillar hOn hc
  obtain ⟨xs, hf⟩ := uniqueCherry_flips hc
  obtain ⟨hvalid, hcost⟩ := hf.on_cost hOn
  exact ⟨a, b, xs, hc, hf, on_univ_iff_valid.mp hvalid, hcost⟩

end JoinOrder.CherryUniqueness
