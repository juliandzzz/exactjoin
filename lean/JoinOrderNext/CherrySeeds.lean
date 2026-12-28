import JoinOrderNext.CherryBasic

/-! # Seed counting and least witnesses -/

namespace JoinOrder.CherryUniqueness

open Finset QueryGraph SimpleGraph
noncomputable section
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]
variable {p : Problem A} {P : TreeProperty} {S T : Finset A} {t : JoinTree A}

theorem holds_mono (hg : (queryGraph p).IsTree) (hs : ConnectedOn p S) (ht : ConnectedOn p T)
    (hst : S ⊆ T) (h : Holds p P S) : Holds p P T :=
  P.upward ⟨hs, hg.isAcyclic.induce _⟩ ⟨ht, hg.isAcyclic.induce _⟩
    ((queryGraph p).induceHomOfLE (Finset.coe_subset.mpr hst)) h

omit [DecidableEq A] in
theorem property_ne_one {G : SimpleGraph A} (h : P.holds G) : Fintype.card A ≠ 1 := by
  intro he
  let e : A ≃ Fin 1 := Fintype.equivOfCardEq (by simpa using he)
  have i : G ≃g (⊥ : SimpleGraph (Fin 1)) := by
    refine ⟨e, ?_⟩
    intro a b
    have hab := e.injective (Subsingleton.elim (e a) (e b))
    simp [hab]
  exact P.not_singleton ((P.iso_inv i).mp h)

theorem singleton_fails (p : Problem A) (P : TreeProperty) (a : A) : ¬Holds p P {a} := by
  intro h
  exact property_ne_one h (by simp)

theorem seedCount_pos (ht : On p t.leafSet t) (h : Holds p P t.leafSet) :
    0 < seedCount p P t := by
  induction t with
  | leaf a => exact (singleton_fails p P a (by simpa using h)).elim
  | join l r ihl ihr =>
    obtain ⟨hl, hr, _⟩ := joinChildren ht
    rw [seedCount]
    by_cases h₁ : Holds p P l.leafSet
    · have := ihl hl h₁; omega
    by_cases h₂ : Holds p P r.leafSet
    · have := ihr hr h₂; omega
    rw [JoinTree.leafSet_join] at h
    rw [ite_eq_left ⟨h, h₁, h₂⟩]
    omega

/-- If every positive support passes through the same vertex, at most one child
can pass the test. This also handles subplans that do not contain the vertex. -/
theorem anchored_count (hg : (queryGraph p).IsTree) (a : A)
    (hit : ∀ s, On p s.leafSet s → Holds p P s.leafSet → a ∈ s.leafSet)
    (ht : On p t.leafSet t) :
    seedCount p P t = if Holds p P t.leafSet then 1 else 0 := by
  induction t with
  | leaf v => simp [seedCount, singleton_fails]
  | join l r ihl ihr =>
    obtain ⟨hl, hr, hsplit⟩ := joinChildren ht
    have hc := connected_support ht.2.1 ht.2.2
    rw [seedCount, ihl hl, ihr hr, JoinTree.leafSet_join]
    by_cases h₁ : Holds p P l.leafSet
    · have h₂ : ¬Holds p P r.leafSet := fun h₂ =>
        Finset.disjoint_left.mp hsplit.2.1 (hit l hl h₁) (hit r hr h₂)
      have h := holds_mono hg (connected_support hl.2.1 hl.2.2) hc
        (by simp) h₁
      rw [JoinTree.leafSet_join] at h
      simp [h₁, h₂, h]
    by_cases h₂ : Holds p P r.leafSet
    · have h := holds_mono hg (connected_support hr.2.1 hr.2.2) hc
        (by simp) h₂
      rw [JoinTree.leafSet_join] at h
      simp [h₁, h₂, h]
    simp [h₁, h₂]

theorem seedCount_pos_of_seed {s : JoinTree A} (h : IsSeed p P t s) : 0 < seedCount p P t := by
  obtain ⟨hs, hp, hn⟩ := h
  induction hs with
  | refl =>
    cases s with
    | leaf a => exact (singleton_fails p P a (by simpa using hp)).elim
    | join l r =>
      rw [JoinTree.leafSet_join] at hp
      rw [seedCount, ite_eq_left ⟨hp, hn l r rfl⟩]
      omega
  | left _ ih => rw [seedCount]; omega
  | right _ ih => rw [seedCount]; omega

theorem seed_unique {s w : JoinTree A} (hc : seedCount p P t ≤ 1)
    (hs : IsSeed p P t s) (hw : IsSeed p P t w) : s = w := by
  induction t with
  | leaf a => cases hs.1; cases hw.1; rfl
  | join l r ihl ihr =>
    rw [seedCount] at hc
    obtain ⟨hs, hsp, hsn⟩ := hs
    obtain ⟨hw, hwp, hwn⟩ := hw
    cases hs with
    | refl =>
      rw [JoinTree.leafSet_join] at hsp
      rw [ite_eq_left ⟨hsp, hsn l r rfl⟩] at hc
      cases hw with
      | refl => rfl
      | left h => have := seedCount_pos_of_seed (p := p) (P := P) ⟨h, hwp, hwn⟩; omega
      | right h => have := seedCount_pos_of_seed (p := p) (P := P) ⟨h, hwp, hwn⟩; omega
    | left h =>
      have := seedCount_pos_of_seed (p := p) (P := P) ⟨h, hsp, hsn⟩
      cases hw with
      | refl =>
        rw [JoinTree.leafSet_join] at hwp
        rw [ite_eq_left ⟨hwp, hwn l r rfl⟩] at hc
        omega
      | left g => exact ihl (by omega) ⟨h, hsp, hsn⟩ ⟨g, hwp, hwn⟩
      | right g => have := seedCount_pos_of_seed (p := p) (P := P) ⟨g, hwp, hwn⟩; omega
    | right h =>
      have := seedCount_pos_of_seed (p := p) (P := P) ⟨h, hsp, hsn⟩
      cases hw with
      | refl =>
        rw [JoinTree.leafSet_join] at hwp
        rw [ite_eq_left ⟨hwp, hwn l r rfl⟩] at hc
        omega
      | right g => exact ihr (by omega) ⟨h, hsp, hsn⟩ ⟨g, hwp, hwn⟩
      | left g => have := seedCount_pos_of_seed (p := p) (P := P) ⟨g, hwp, hwn⟩; omega

/-- The order bound applies to witnesses over *all* finite vertex types. -/
structure LeastWitness (P : TreeProperty) {A : Type} [Fintype A] (W : SimpleGraph A) : Prop where
  tree : W.IsTree
  positive : P.holds W
  least : ∀ {B : Type} [Fintype B] {G : SimpleGraph B},
    G.IsTree → P.holds G → Fintype.card A ≤ Fintype.card B

theorem leastWitness_exists (P : TreeProperty) :
    ∃ (B : Type) (_ : Fintype B) (G : SimpleGraph B), LeastWitness P G := by
  let good (n : ℕ) := ∃ (B : Type) (_ : Fintype B) (G : SimpleGraph B),
    G.IsTree ∧ P.holds G ∧ Fintype.card B = n
  have h : ∃ n, good n := by
    obtain ⟨B, f, G, ht, hg⟩ := P.nonempty
    exact ⟨_, B, f, G, ht, hg, rfl⟩
  obtain ⟨B, f, G, ht, hg, he⟩ := Nat.find_spec h
  refine ⟨B, f, G, ht, hg, ?_⟩
  intro C c H h₁ h₂
  exact he.trans_le (Nat.find_min' h ⟨C, c, H, h₁, h₂, rfl⟩)

omit [DecidableEq A] in
theorem three_le_of_not_edge {G : SimpleGraph A} (hn : ¬EdgeCase P) (ht : G.IsTree)
    (h : P.holds G) : 3 ≤ Fintype.card A := by
  by_contra! hlt
  have hpos := Fintype.card_pos_iff.mpr ht.connected.nonempty
  have hne := property_ne_one h
  have he : Fintype.card A = 2 := by omega
  let : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let e : A ≃ Fin 2 := Fintype.equivOfCardEq (by simpa using he)
  have i : G ≃g (⊤ : SimpleGraph (Fin 2)) := by
    refine ⟨e, ?_⟩
    intro a b
    change e a ≠ e b ↔ G.Adj a b
    refine ⟨fun hab => ?_, fun h => fun he => h.ne (e.injective he)⟩
    obtain ⟨c, hac⟩ := ht.connected.preconnected.exists_adj_of_nontrivial a
    have hne : e a ≠ e c := fun he => hac.ne (e.injective he)
    have heq : c = b := e.injective (by omega)
    exact heq ▸ hac
  exact hn ((P.iso_inv i).mp h)

end
end JoinOrder.CherryUniqueness
