import JoinOrderNext.CherrySeeds

/-! # Maximum seed count as a packing number -/

namespace JoinOrder.CherryUniqueness

open Finset QueryGraph
noncomputable section
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]
variable {p : Problem A} {P : TreeProperty} {S : Finset A} {t : JoinTree A}

/-- Assemble disjoint preplanned blocks on a connected support. A superadditive score
lets the empty packing give plan existence before we instantiate the score with seed count. -/
private theorem assemble (h : ConnectedOn p S) (score : JoinTree A → ℕ)
    (add : ∀ l r, score l + score r ≤ score (.join l r))
    (D : Finset (Finset A)) (hd : (↑D : Set (Finset A)).Pairwise Disjoint)
    (ready : ∀ B ∈ D, B ⊆ S ∧ ∃ t, On p B t ∧ 0 < score t) :
    ∃ t, On p S t ∧ D.card ≤ score t := by
  -- Each block of R is either paid for by the plan or remains completely outside X.
  let Can (R : Finset (Finset A)) (X : Finset A) : Prop :=
    X ⊆ S ∧ ∃ t, On p X t ∧ ∃ U ⊆ R, (∀ B ∈ U, Disjoint X B) ∧ R.card ≤ score t + U.card
  have pick {R : Finset (Finset A)} {X : Finset A} {y : A} (hr : R ⊆ D)
      (hout : ∀ B ∈ R, Disjoint X B) (hy : y ∈ S) (hyx : y ∉ X) :
      ∃ Y, y ∈ Y ∧ Disjoint X Y ∧ Can R Y := by
    by_cases hmem : ∃ B ∈ R, y ∈ B
    · obtain ⟨B, hb, hyb⟩ := hmem
      obtain ⟨hbs, u, hu, hpos⟩ := ready B (hr hb)
      refine ⟨B, hyb, hout B hb, hbs, u, hu, R.erase B, erase_subset _ _, ?_, ?_⟩
      · intro C hc
        obtain ⟨hne, hcr⟩ := mem_erase.mp hc
        exact hd (hr hb) (hr hcr) hne.symm
      · have := card_erase_add_one hb
        omega
    · refine ⟨{y}, mem_singleton_self _, disjoint_singleton_right.mpr hyx,
        singleton_subset_iff.mpr hy, .leaf y, ⟨rfl, by simp, trivial⟩, R, Subset.rfl, ?_,
        Nat.le_add_left _ _⟩
      exact fun B hb => disjoint_singleton_left.mpr fun hby => hmem ⟨B, hb, hby⟩
  obtain ⟨⟨a, ha⟩⟩ := h.nonempty
  obtain ⟨Z, _, _, hz⟩ := pick (X := ∅) (R := D) Subset.rfl (by simp) ha (by simp)
  obtain ⟨X, hx, hmax⟩ := (Set.toFinite {X | Can D X}).exists_maximal ⟨Z, hz⟩
  obtain ⟨hxs, l, hl, R, hr, hout, hpaid⟩ := hx
  have heq : X = S := by
    by_contra hne
    obtain ⟨x, hxx⟩ := (show X.Nonempty from hl.1 ▸ leafSet_nonempty l)
    obtain ⟨y, hy, hyx⟩ := exists_of_ssubset (lt_of_le_of_ne hxs hne)
    obtain ⟨w⟩ := h.preconnected ⟨x, hxs hxx⟩ ⟨y, hy⟩
    obtain ⟨d, _, hin, hexit⟩ := w.exists_boundary_dart {v | v.val ∈ X} hxx hyx
    obtain ⟨Y, hdy, hxy, hys, r, hright, U, hu, huout, hcost⟩ :=
      pick hr hout d.snd.property hexit
    have hc : HasCrossingEdge p X Y := ⟨d.fst, hin, d.snd, hdy, d.adj.2⟩
    have hj := glue (S := X ∪ Y) ⟨rfl, hxy, hc, ⟨_, hl⟩, ⟨_, hright⟩⟩ hl hright
    have hcan : Can D (X ∪ Y) := by
      refine ⟨union_subset hxs hys, _, hj, U, hu.trans hr, ?_, ?_⟩
      · exact fun B hb => disjoint_union_left.mpr ⟨hout B (hu hb), huout B hb⟩
      · have := add l r
        omega
    have hsub : X ∪ Y ⊆ X := hmax hcan subset_union_left
    exact hexit (hsub (mem_union_right _ hdy))
  subst X
  have hempty : R = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun B hb => ?_
    obtain ⟨hbs, u, hu, _⟩ := ready B (hr hb)
    obtain ⟨b, hbu⟩ := leafSet_nonempty u
    have hbb : b ∈ B := hu.1 ▸ hbu
    exact disjoint_left.mp (hout B hb) (hbs hbb) hbb
  exact ⟨l, hl, by simpa [hempty] using hpaid⟩

/-- Every connected support admits a plan with no Cartesian product. -/
theorem exists_on (h : ConnectedOn p S) : ∃ t, On p S t := by
  obtain ⟨t, ht, _⟩ := assemble h (fun _ => 0) (by simp) ∅ (by simp) (by simp)
  exact ⟨t, ht⟩

/-- One seed survives for each packed support, even without an acyclicity hypothesis. -/
theorem exists_plan_of_packing (hg : (queryGraph p).Connected) {D : Finset (Finset A)}
    (hD : Packs (Family p P) D) : ∃ t, IsValidPlan p t ∧ D.card ≤ seedCount p P t := by
  have hc : ConnectedOn p univ := by
    rw [ConnectedOn, coe_univ]
    exact (SimpleGraph.induceUnivIso _).connected_iff.mpr hg
  have hblock : ∀ B ∈ D, B ⊆ univ ∧ ∃ t, On p B t ∧ 0 < seedCount p P t := by
    intro B hb
    obtain ⟨_, hconn, hhold⟩ := mem_filter.mp (hD.1 hb)
    obtain ⟨u, hu⟩ := exists_on hconn
    refine ⟨subset_univ _, u, hu, seedCount_pos ⟨rfl, hu.2⟩ ?_⟩
    rwa [hu.1]
  obtain ⟨u, hu, hcount⟩ := assemble hc (seedCount p P)
    (fun l r => by rw [seedCount]; exact Nat.le_add_right _ _) D hD.2 hblock
  exact ⟨u, on_univ_iff_valid.mp hu, hcount⟩

/-- A new seed replaces two empty packings. Otherwise the child packings are
disjoint, since their containing supports are disjoint and every block is nonempty. -/
private theorem packing_of_plan (hg : (queryGraph p).IsTree) (P : TreeProperty)
    (ht : On p t.leafSet t) :
    ∃ D, Packs (Family p P) D ∧ (∀ B ∈ D, B ⊆ t.leafSet) ∧ D.card = seedCount p P t := by
  induction t with
  | leaf a => exact ⟨∅, by simp [Packs], by simp, rfl⟩
  | join l r ihl ihr =>
    obtain ⟨hl, hr, hsplit⟩ := joinChildren ht
    obtain ⟨L, hL, hls, hlc⟩ := ihl hl
    obtain ⟨R, hR, hrs, hrc⟩ := ihr hr
    rw [seedCount, ← hlc, ← hrc]
    split
    · rename_i hseed
      have clear {D : Finset (Finset A)} {u : JoinTree A} (hu : On p u.leafSet u)
          (hn : ¬Holds p P u.leafSet) (hD : Packs (Family p P) D)
          (hsub : ∀ B ∈ D, B ⊆ u.leafSet) : D = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun B hb => ?_
        obtain ⟨_, hc, hp⟩ := mem_filter.mp (hD.1 hb)
        exact hn (holds_mono hg hc (connected_support hu.2.1 hu.2.2) (hsub B hb) hp)
      rw [clear hl hseed.2.1 hL hls, clear hr hseed.2.2 hR hrs]
      refine ⟨{(JoinTree.join l r).leafSet}, ⟨singleton_subset_iff.mpr ?_, by simp⟩,
        by simp, by simp⟩
      exact mem_filter.mpr ⟨mem_univ _, connected_support ht.2.1 ht.2.2,
        by rw [JoinTree.leafSet_join]; exact hseed.1⟩
    · have hcross : ∀ B ∈ L, ∀ C ∈ R, Disjoint B C :=
        fun B hb C hc => Disjoint.mono (hls B hb) (hrs C hc) hsplit.2.1
      have hd : Disjoint L R := by
        refine disjoint_left.mpr fun B hb hb' => ?_
        obtain ⟨⟨b, hbb⟩⟩ := (mem_filter.mp (hL.1 hb)).2.1.nonempty
        exact disjoint_left.mp (hcross B hb B hb') hbb hbb
      refine ⟨L ∪ R, ⟨union_subset hL.1 hR.1, ?_⟩, ?_, by simp [card_union_of_disjoint hd]⟩
      · rw [coe_union, Set.pairwise_union_of_symm]
        exact ⟨hL.2, hR.2, fun B hb C hc _ => hcross B hb C hc⟩
      · rw [JoinTree.leafSet_join]
        intro B hb
        rcases mem_union.mp hb with h | h
        · exact (hls B h).trans subset_union_left
        · exact (hrs B h).trans subset_union_right

theorem seedCount_le_nu (hg : (queryGraph p).IsTree) (P : TreeProperty)
    (ht : IsValidPlan p t) : seedCount p P t ≤ nu p P := by
  obtain ⟨D, hd, _, hcard⟩ := packing_of_plan hg P (t := t) ⟨rfl, ht.1.1, ht.2⟩
  rw [← hcard]
  exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ _, hd⟩)

private theorem greatest_seedCount (hg : (queryGraph p).IsTree) (P : TreeProperty) :
    IsGreatest {n : ℕ | ∃ t, IsValidPlan p t ∧ seedCount p P t = n} (nu p P) := by
  let packings := univ.filter fun D => Packs (Family p P) D
  have hne : packings.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp [Packs]⟩⟩
  obtain ⟨D, hd, heq⟩ := packings.exists_mem_eq_sup hne Finset.card
  obtain ⟨u, hu, hcount⟩ := exists_plan_of_packing hg.connected (mem_filter.mp hd).2
  have hle : nu p P ≤ seedCount p P u := heq.le.trans hcount
  refine ⟨⟨u, hu, le_antisymm (seedCount_le_nu hg P hu) hle⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact seedCount_le_nu hg P hv

/-- The maximum number of seeds is the connected-support packing number. -/
theorem maxSeedCount_eq_nu (hg : (queryGraph p).IsTree) (P : TreeProperty) :
    maxSeedCount p P = nu p P :=
  (greatest_seedCount hg P).csSup_eq

/-- The supremum is attained by a valid plan, also when the family is empty. -/
theorem exists_maxSeedCount (hg : (queryGraph p).IsTree) (P : TreeProperty) :
    ∃ t, IsValidPlan p t ∧ seedCount p P t = maxSeedCount p P := by
  rw [maxSeedCount_eq_nu hg P]
  exact (greatest_seedCount hg P).1

end
end JoinOrder.CherryUniqueness
