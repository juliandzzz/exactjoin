import JoinOrderNext.PrefixBasic

/-!
Cross-anchor surgery. An induction on the operand just before the missing
pendant is appended descends to the LCA, then replays one sibling per return.
The two open sides carry the original crossing edge. Their total cost omits
the final join, whose support (and hence charge) is unchanged.
-/

namespace JoinOrder.CrossAnchorPrefix

open JoinTree QueryGraph Finset

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Strict substitution is only needed to force the property in *every* optimum. -/
def StrictSubstitution (p : Problem V) (rk : V → ℕ) : Prop :=
  ∀ ⦃A a B b : V⦄, IsPendant p A a → IsPendant p B b → rk B < rk A →
    ∀ ⦃S : Finset V⦄, ConnectedSupport p S → A ∈ S → b ∈ S → B ∉ S →
      p.card (insert B (S.erase A)) < p.card S

/-- Secondary charge: one unit per vertex plus the positions of original leaves. -/
noncomputable def tieCharge (p : Problem V) (rk : V → ℕ) (S : Finset V) : ℕ :=
  S.card + ∑ v ∈ S ∩ pendants p, rk v

noncomputable def tieCost (p : Problem V) (rk : V → ℕ) : JoinTree V → ℕ
  | leaf _ => 0
  | join x y => tieCharge p rk (x.leafSet ∪ y.leafSet) + tieCost p rk x + tieCost p rk y

variable {p : Problem V} {rk : V → ℕ} {S T : Finset V} {A a B b : V}
  {x y t z : JoinTree V}

private theorem tie_mono (p : Problem V) (rk : V → ℕ) (h : S ⊆ T) :
    tieCharge p rk S ≤ tieCharge p rk T :=
  Nat.add_le_add (card_le_card h)
    (sum_le_sum_of_subset (inter_subset_inter h (Subset.refl _)))

private theorem tie_insert (h : A ∈ pendants p) (hA : A ∉ S) :
    tieCharge p rk (insert A S) = tieCharge p rk S + 1 + rk A := by
  have hi : insert A S ∩ pendants p = insert A (S ∩ pendants p) := by
    ext; simp only [mem_inter, mem_insert]; grind
  have hn : A ∉ S ∩ pendants p := fun hm => hA (mem_inter.mp hm).1
  rw [tieCharge, tieCharge, hi, sum_insert hn, card_insert_of_notMem hA]
  omega

private theorem tie_exchange (ha : IsPendant p A a) (hb : IsPendant p B b)
    (hlt : rk B < rk A) (hA : A ∈ S) (hB : B ∉ S) (h : T ⊆ insert B (S.erase A)) :
    tieCharge p rk T < tieCharge p rk S := by
  apply lt_of_le_of_lt (tie_mono p rk h)
  have h₁ := tie_insert (rk := rk) (mem_pendants.mpr ⟨a, ha⟩) (notMem_erase A S)
  rw [insert_erase hA] at h₁
  rw [tie_insert (mem_pendants.mpr ⟨b, hb⟩) (fun h => hB (mem_of_mem_erase h))]
  omega

private abbrev Good (p : Problem V) (t : JoinTree V) := On p t.leafSet t

private theorem good_join (hx : Good p x) (hy : Good p y) (hd : Disjoint x.leafSet y.leafSet)
    (he : HasCrossingEdge p x.leafSet y.leafSet) : Good p (join x y) :=
  glue ⟨(leafSet_join x y).symm, hd, he, ⟨_, hx⟩, ⟨_, hy⟩⟩ hx hy

private theorem connected_join (h : Good p (join x y)) :
    ConnectedSupport p (x.leafSet ∪ y.leafSet) := by
  have hc := connected_support h.2.1 h.2.2
  obtain ⟨he, hl, hr⟩ := legalCard (joinChildren h).2.2
  rw [leafSet_join] at he hc
  exact ⟨hc, by omega⟩

private theorem swap_good (h : Good p (join x y)) : Good p (join y x) := by
  obtain ⟨hx, hy, _, hd, ⟨u, hu, v, hv, e⟩, _⟩ := joinChildren h
  exact good_join hy hx hd.symm ⟨v, hv, u, hu, e.symm⟩

/-- `t` is the old prefix; `x` and `y` are the new, as yet unjoined, sides. -/
private structure Split (p : Problem V) (rk : V → ℕ) (A B : V) (t x y : JoinTree V) : Prop where
  plan : On p (insert B t.leafSet) (join x y)
  left : A ∈ x.leafSet
  right : B ∈ y.leafSet
  cost : COut p x + COut p y ≤ COut p t
  ties : tieCost p rk x + tieCost p rk y < tieCost p rk t
  strict : StrictSubstitution p rk → COut p x + COut p y < COut p t

private abbrev Splits (p : Problem V) (rk : V → ℕ) (A B : V) (t : JoinTree V) :=
  ∃ x y, Split p rk A B t x y

private theorem swap_splits (h : Splits p rk A B (join x y)) : Splits p rk A B (join y x) := by
  obtain ⟨l, r, h⟩ := h
  refine ⟨l, r, ?_, h.left, h.right, ?_, ?_, ?_⟩
  · simpa only [leafSet_join, union_comm y.leafSet x.leafSet] using h.plan
  · simpa only [COut_join, union_comm y.leafSet x.leafSet, add_right_comm _ (COut p y) (COut p x)]
      using h.cost
  · simpa only [tieCost, union_comm y.leafSet x.leafSet,
      add_right_comm _ (tieCost p rk y) (tieCost p rk x)] using h.ties
  · simpa only [COut_join, union_comm y.leafSet x.leafSet, add_right_comm _ (COut p y) (COut p x)]
      using h.strict

/-- The first comparison is through `(X ∪ Y) - A + B`, never through the singleton `Y`. -/
private theorem start (iso : Isotone p) (sub : OrderedSubstitution p rk)
    (ha : IsPendant p A a) (hb : IsPendant p B b) (hlt : rk B < rk A)
    (ht : Good p (join x y)) (hA : A ∈ x.leafSet) (hbY : b ∈ y.leafSet)
    (hB : B ∉ x.leafSet ∪ y.leafSet) : Splits p rk A B (join x y) := by
  obtain ⟨hx, hy, _, hd, ⟨u, hu, v, hv, e⟩, _⟩ := joinChildren ht
  have hBx : B ∉ x.leafSet := fun h => hB (mem_union_left _ h)
  have hBy : B ∉ y.leafSet := fun h => hB (mem_union_right _ h)
  have hAy : A ∉ y.leafSet := disjoint_left.mp hd hA
  have hg : Good p (join y (leaf B)) := by
    apply good_join (y := leaf B) hy ⟨rfl, by simp, trivial⟩
    · simpa using hBy
    · exact ⟨b, hbY, B, by simp, hb.1.symm.2⟩
  have hc := connected_join ht
  have hm := mem_union_left y.leafSet hA
  have hn := mem_union_right x.leafSet hbY
  have hi : y.leafSet ∪ (leaf B).leafSet ⊆ insert B ((x.leafSet ∪ y.leafSet).erase A) := by
    intro w hw
    simp only [leafSet_leaf, mem_union, mem_singleton, mem_insert, mem_erase] at hw ⊢
    grind
  have hle := iso (connected_join hg) (substitution_connected ha hb hc hm hn hB) hi
  have hs := sub ha hb hlt hc hm hn hB
  have hnw := tie_exchange ha hb hlt hm hB hi
  refine ⟨x, join y (leaf B), ?_, hA, by simp, ?_, ?_, ?_⟩
  · have hxy : Good p (join x (join y (leaf B))) := by
      apply good_join hx hg
      · simpa only [leafSet_join, leafSet_leaf, disjoint_union_right, disjoint_singleton_right]
          using And.intro hd hBx
      · exact ⟨u, hu, v, by simp [hv], e⟩
    exact ⟨by ext; simp, hxy.2⟩
  · rw [COut_join, COut_leaf, COut_join]
    linarith
  · rw [tieCost, tieCost, tieCost]
    omega
  · intro hstrict
    rw [COut_join, COut_leaf, COut_join]
    linarith [hstrict ha hb hlt hc hm hn hB]

/-- The current edge out of the old prefix meets at least one of the two new sides. -/
private theorem crossing_side (s : Split p rk A B t x y)
    (he : HasCrossingEdge p t.leafSet z.leafSet) :
    HasCrossingEdge p x.leafSet z.leafSet ∨ HasCrossingEdge p y.leafSet z.leafSet := by
  obtain ⟨u, hu, v, hv, e⟩ := he
  have hm : u ∈ (join x y).leafSet := s.plan.1.symm ▸ mem_insert_of_mem hu
  rw [leafSet_join] at hm
  rcases mem_union.mp hm with hx | hy
  · exact .inl ⟨u, hx, v, hv, e⟩
  · exact .inr ⟨u, hy, v, hv, e⟩

/-- Replay one old sibling. Exactly one new support is charged. -/
private theorem replay_one (iso : Isotone p) (sub : OrderedSubstitution p rk)
    (ha : IsPendant p A a) (hb : IsPendant p B b) (hlt : rk B < rk A)
    (hbT : b ∈ t.leafSet) (hB : B ∉ t.leafSet ∪ z.leafSet)
    (hg : Good p (join t z)) (hs : Splits p rk A B t) : Splits p rk A B (join t z) := by
  obtain ⟨x, y, s⟩ := hs
  obtain ⟨_, hz, _, htz, he, _⟩ := joinChildren hg
  obtain ⟨hx, hy, cover, hxy, ⟨u, hu, v, hv, edge⟩, _⟩ := joinChildren s.plan
  have hd : Disjoint (x.leafSet ∪ y.leafSet) z.leafSet := by
    rw [cover, disjoint_insert_left]
    exact ⟨fun h => hB (mem_union_right _ h), htz⟩
  obtain ⟨hxz, hyz⟩ := disjoint_union_left.mp hd
  have hc := connected_join hg
  have hxT : x.leafSet ⊆ t.leafSet := by
    intro w hw
    have h : w ∈ insert B t.leafSet := cover ▸ mem_union_left _ hw
    exact (mem_insert.mp h).resolve_left (by
      rintro rfl; exact disjoint_left.mp hxy hw s.right)
  have hc₀ := s.cost
  have hd₀ := s.ties
  rcases crossing_side s he with ex | ey
  · -- The X side has not acquired B. Compare to the old support directly.
    have xl := good_join hx hz hxz ex
    have xy : Good p (join (join x z) y) := by
      apply good_join xl hy
      · rw [leafSet_join, disjoint_union_left]; exact ⟨hxy, hyz.symm⟩
      · exact ⟨u, by simp [hu], v, hv, edge⟩
    have hsub := union_subset_union hxT (Subset.refl z.leafSet)
    have hle := iso (connected_join xl) hc hsub
    have htie := tie_mono p rk hsub
    refine ⟨join x z, y, ⟨?_, xy.2⟩, by simp [s.left], s.right, ?_, ?_, ?_⟩
    · simp only [leafSet_join, union_right_comm x.leafSet z.leafSet y.leafSet, cover, insert_union]
    · rw [COut_join, COut_join]; linarith
    · rw [tieCost, tieCost]; omega
    · intro hstrict
      rw [COut_join, COut_join]; linarith [s.strict hstrict]
  · -- The Y side has B but not A. Compare through the substituted old support.
    have yr := good_join hy hz hyz ey
    have xy : Good p (join x (join y z)) := by
      apply good_join hx yr
      · rw [leafSet_join, disjoint_union_right]; exact ⟨hxy, hxz⟩
      · exact ⟨u, hu, v, by simp [hv], edge⟩
    have hm := mem_union_left z.leafSet (hxT s.left)
    have hn := mem_union_left z.leafSet hbT
    have hsub : y.leafSet ∪ z.leafSet ⊆ insert B ((t.leafSet ∪ z.leafSet).erase A) := by
      intro w hw
      have hwa : w ≠ A := by
        rintro rfl
        exact disjoint_left.mp (disjoint_union_right.mpr ⟨hxy, hxz⟩) s.left hw
      rcases mem_union.mp hw with hy | hz
      · have ht : w ∈ insert B t.leafSet := cover ▸ mem_union_right _ hy
        exact mem_insert.mpr ((mem_insert.mp ht).imp_right fun h =>
          mem_erase.mpr ⟨hwa, mem_union_left _ h⟩)
      · exact mem_insert_of_mem (mem_erase.mpr ⟨hwa, mem_union_right _ hz⟩)
    have hle := (iso (connected_join yr) (substitution_connected ha hb hc hm hn hB) hsub).trans
      (sub ha hb hlt hc hm hn hB)
    have htie := tie_exchange ha hb hlt hm hB hsub
    refine ⟨x, join y z, ⟨?_, xy.2⟩, s.left, by simp [s.right], ?_, ?_, ?_⟩
    · simp only [leafSet_join, ← union_assoc, cover, insert_union]
    · rw [COut_join, COut_join]; linarith
    · rw [tieCost, tieCost]; omega
    · intro hstrict
      rw [COut_join, COut_join]; linarith [s.strict hstrict]

/-- Descend until `A` and `b` are in different children, then unwind the path. -/
private theorem split (iso : Isotone p) (sub : OrderedSubstitution p rk)
    (ha : IsPendant p A a) (hb : IsPendant p B b) (hlt : rk B < rk A) (hba : b ≠ A)
    (ht : Good p t) (hA : A ∈ t.leafSet) (hbT : b ∈ t.leafSet) (hB : B ∉ t.leafSet) :
    Splits p rk A B t := by
  induction t with
  | leaf v =>
    simp only [leafSet_leaf, mem_singleton] at hA hbT
    exact (hba (hbT.trans hA.symm)).elim
  | join x y ihx ihy =>
    obtain ⟨hx, hy, _⟩ := joinChildren ht
    rw [leafSet_join] at hA hbT hB
    have hBx : B ∉ x.leafSet := fun h => hB (mem_union_left _ h)
    have hBy : B ∉ y.leafSet := fun h => hB (mem_union_right _ h)
    rcases mem_union.mp hA with ax | ay <;> rcases mem_union.mp hbT with bX | bY
    · exact replay_one iso sub ha hb hlt bX hB ht (ihx hx ax bX hBx)
    · exact start iso sub ha hb hlt ht ax bY hB
    · rw [union_comm] at hB
      exact swap_splits (start iso sub ha hb hlt (swap_good ht) ay bX hB)
    · rw [union_comm] at hB
      exact swap_splits (replay_one iso sub ha hb hlt bY hB (swap_good ht)
        (ihy hy ay bY hBy))

/-- A same-support replacement. Both quantities improve simultaneously, not just
lexicographically. Strict substitution also forces strict primary progress. -/
private def Improves (p : Problem V) (rk : V → ℕ) (t : JoinTree V) : Prop :=
  ∃ u, On p t.leafSet u ∧ COut p u ≤ COut p t ∧ tieCost p rk u < tieCost p rk t ∧
    (StrictSubstitution p rk → COut p u < COut p t)

private theorem swap_improves (h : Improves p rk (join x y)) : Improves p rk (join y x) := by
  have hc : COut p (join y x) = COut p (join x y) := by
    rw [COut_join, COut_join, union_comm, add_right_comm]
  have hd : tieCost p rk (join y x) = tieCost p rk (join x y) := by
    rw [tieCost, tieCost, union_comm, add_right_comm]
  unfold Improves at h ⊢
  rw [hc, hd, leafSet_join, union_comm, ← leafSet_join]
  exact h

private theorem lift_improvement (ht : Good p (join x y)) (h : Improves p rk x) :
    Improves p rk (join x y) := by
  obtain ⟨u, hu, hc, hd, hs⟩ := h
  obtain ⟨_, hy, legal⟩ := joinChildren ht
  refine ⟨join u y, glue legal hu hy, ?_, ?_, ?_⟩
  · rw [COut_join, COut_join, hu.1]; linarith
  · rw [tieCost, tieCost, hu.1]; omega
  · intro hstrict
    rw [COut_join, COut_join, hu.1]; linarith [hs hstrict]

private theorem close_split (h : Splits p rk A B t) : Improves p rk (join t (leaf B)) := by
  obtain ⟨x, y, s⟩ := h
  have he : x.leafSet ∪ y.leafSet = t.leafSet ∪ (leaf B).leafSet := by
    rw [← leafSet_join, s.plan.1, leafSet_leaf, union_singleton]
  refine ⟨join x y, ⟨by rw [leafSet_join, leafSet_join, he], s.plan.2⟩, ?_, ?_, ?_⟩
  · rw [COut_join, COut_join, he, COut_leaf]; linarith [s.cost]
  · rw [tieCost, tieCost, he, tieCost]; have := s.ties; omega
  · intro hstrict
    rw [COut_join, COut_join, he, COut_leaf]; linarith [s.strict hstrict]

/-- A sibling containing `B` but not its unique neighbor can only be the leaf `B`. -/
private theorem isolated_leaf (hb : IsPendant p B b) (ht : Good p t)
    (hB : B ∈ t.leafSet) (hn : b ∉ t.leafSet) : t = leaf B := by
  cases t with
  | leaf v => simp only [leafSet_leaf, mem_singleton] at hB; rw [hB]
  | join x y =>
    rw [leafSet_join] at hB hn
    exact (hn (hb.anchor_mem (connected_join ht) hB)).elim

/-- The append of `B` is either lower down the path, or exactly here. -/
private theorem ancestor (iso : Isotone p) (sub : OrderedSubstitution p rk)
    (ha : IsPendant p A a) (hb : IsPendant p B b) (hlt : rk B < rk A) (hba : b ≠ A)
    (ht : Good p (join x y)) (hA : A ∈ x.leafSet) (hbX : b ∈ x.leafSet)
    (hB : B ∈ x.leafSet ∪ y.leafSet)
    (ih : Good p x → B ∈ x.leafSet → Improves p rk x) : Improves p rk (join x y) := by
  obtain ⟨hx, hy, _, hd, _⟩ := joinChildren ht
  by_cases h : B ∈ x.leafSet
  · exact lift_improvement ht (ih hx h)
  have ey := isolated_leaf hb hy ((mem_union.mp hB).resolve_left h) (disjoint_left.mp hd hbX)
  rw [ey]
  exact close_split (split iso sub ha hb hlt hba hx hA hbX h)

private theorem repair (iso : Isotone p) (sub : OrderedSubstitution p rk)
    (ha : IsPendant p A a) (hb : IsPendant p B b) (hlt : rk B < rk A) (hba : b ≠ A)
    {s : JoinTree V} (hA : A ∈ s.leafSet) (hbS : b ∈ s.leafSet) (hB : B ∉ s.leafSet)
    (h : Subtree s t) (ht : Good p t) (hBt : B ∈ t.leafSet) : Improves p rk t := by
  induction h with
  | refl => contradiction
  | left h ih =>
    rw [leafSet_join] at hBt
    exact ancestor iso sub ha hb hlt hba ht (subtree_subset h hA) (subtree_subset h hbS) hBt ih
  | right h ih =>
    rw [leafSet_join, union_comm] at hBt
    exact swap_improves (ancestor iso sub ha hb hlt hba (swap_good ht)
      (subtree_subset h hA) (subtree_subset h hbS) hBt ih)

/-- LCA split-and-replay on an arbitrary violation in a valid plan. -/
theorem split_and_replay (iso : Isotone p) (sub : OrderedSubstitution p rk)
    (ht : IsValidPlan p t) (bad : ¬ PrefixClosed p rk t) :
    ∃ u, IsValidPlan p u ∧ COut p u ≤ COut p t ∧ tieCost p rk u < tieCost p rk t ∧
      (StrictSubstitution p rk → COut p u < COut p t) := by
  unfold PrefixClosed at bad
  push Not at bad
  obtain ⟨s, hs, hn, A, a, B, b, ha, hb, hlt, hA, hbS, hB⟩ := bad
  have hc : ConnectedSupport p s.leafSet :=
    ⟨connected_support (subtree_nodup hs ht.1.1) (subtree_noCrossProducts hs ht.2), hn⟩
  have hba := ha.other_anchor_ne hb hc hA hB
  have hg : Good p t := ⟨rfl, ht.1.1, ht.2⟩
  obtain ⟨u, hu, less⟩ := repair iso sub ha hb hlt hba hA hbS hB hs hg (by simp [ht.1.2])
  exact ⟨u, on_univ_iff_valid.mp (ht.1.2 ▸ hu), less⟩

/-- In the strict case no secondary minimization is necessary. -/
theorem prefix_of_strict (iso : Isotone p) (sub : StrictSubstitution p rk)
    (ht : IsOptimalPlan p t) : PrefixClosed p rk t := by
  have hle : OrderedSubstitution p rk := fun _ _ _ _ ha hb hlt _ hc hA hbS hB =>
    (sub ha hb hlt hc hA hbS hB).le
  by_contra h
  obtain ⟨u, hu, _, _, hlt⟩ := split_and_replay iso hle ht.1 h
  exact (hlt sub).not_ge (ht.2 u hu)

end JoinOrder.CrossAnchorPrefix
