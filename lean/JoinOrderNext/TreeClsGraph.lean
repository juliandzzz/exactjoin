module

public import JoinOrderNext.TreeClsGraphCount
public import JoinOrderNext.TreeClsGraphFamilies
public import JoinOrderNext.TreeClsGraphStates

@[expose] public section

/-!
# Downward closed classes of finite trees

The vertex type ranges over all small types carrying a finite enumeration. The
closure condition only allows tree patterns: a disconnected subgraph of a tree
cannot itself be required to belong to a class consisting entirely of trees.
-/

namespace JoinOrder.TreeClsGraph

open SimpleGraph Finset
open scoped Classical
noncomputable section

theorem leafStateCount_bound {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {s t : ℕ} (hG : G.IsTree) (ht : 1 ≤ t)
    (hS : ¬ HasTopMinor (spider2 s) G) (hB : ¬ HasTopMinor (regularComb t) G) :
    leafStateCount G ≤ (Fintype.card V + 1) ^ (4 * (max 1 (s - 2) ^ (t - 1) * t) + 1) := by
  have h := pendantAnchorCount_bound hG ht hS hB
  exact (leafStateCount_upper hG).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))

structure TreeClass where
  contains : {V : Type} → [Fintype V] → SimpleGraph V → Prop
  tree : ∀ {V : Type} [Fintype V] {G : SimpleGraph V}, contains G → G.IsTree
  downward : ∀ {V W : Type} [Fintype V] [Fintype W] {H : SimpleGraph V} {G : SimpleGraph W},
    H.IsTree → HasTopMinor H G → contains G → contains H

namespace TreeClass

variable (C : TreeClass)

theorem iso_iff {V W : Type} [Fintype V] [Fintype W] {H : SimpleGraph V} {G : SimpleGraph W}
    (e : H ≃g G) : C.contains H ↔ C.contains G := by
  constructor
  · intro h
    exact C.downward (e.isTree_iff.mp (C.tree h)) (.of_iso e.symm) h
  · intro h
    exact C.downward (e.isTree_iff.mpr (C.tree h)) (.of_iso e) h

def BoundedCoreLeaves : Prop :=
  ∃ B : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
    C.contains G → coreLeafCount G ≤ B

def BoundedAnchors : Prop :=
  ∃ B : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
    C.contains G → pendantAnchorCount G ≤ B

/-- At some common obstruction size both families exceed any given degree bound. -/
private theorem exponential_gap (k : ℕ) : ∃ m : ℕ, 2 ≤ m ∧ (2 * m + 2) ^ k < 2 ^ m := by
  let d := k + 4 + k
  have hk : k < 2 ^ k := Nat.lt_pow_self (by decide)
  have hk3 : k + 3 < 2 ^ (k + 3) := Nat.lt_pow_self (by decide)
  have hd : d + 2 ≤ 2 ^ (k + 4) := by
    rw [pow_succ 2 (k + 3)]
    unfold d
    omega
  have hd2 : 2 ≤ 2 ^ d := by
    have : d < 2 ^ d := Nat.lt_pow_self (by decide)
    unfold d at *
    omega
  refine ⟨2 ^ d, hd2, ?_⟩
  calc
    (2 * 2 ^ d + 2) ^ k ≤ (2 ^ (d + 2)) ^ k := by
      apply Nat.pow_le_pow_left
      rw [pow_add 2 d 2]
      omega
    _ = 2 ^ ((d + 2) * k) := (pow_mul _ _ _).symm
    _ < 2 ^ (2 ^ d) := by
      apply Nat.pow_lt_pow_right (by decide)
      calc
        (d + 2) * k ≤ 2 ^ (k + 4) * k := Nat.mul_le_mul_right _ hd
        _ < 2 ^ (k + 4) * 2 ^ k := Nat.mul_lt_mul_of_pos_left hk (by omega)
        _ = 2 ^ d := (pow_add _ _ _).symm

/-- A uniform polynomial envelope. The `+ 1` absorbs fixed coefficients
by increasing the exponent on nonempty trees. -/
def PolynomialLeafStates : Prop :=
  ∃ k : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
    C.contains G → leafStateCount G ≤ (Fintype.card V + 1) ^ k

/-- Core-leaf obstruction theorem for topological-minor-closed tree classes. -/
theorem coreLeafCount_bounded_iff : C.BoundedCoreLeaves ↔
    ∃ s t : ℕ, 2 ≤ s ∧ 2 ≤ t ∧ ¬ C.contains (spider2 s) ∧ ¬ C.contains (doubleComb t) := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B + 2, B + 2, by omega, by omega, ?_, ?_⟩
    · intro h
      have := hB h
      rw [coreLeafCount_spider2 _ (by omega)] at this
      omega
    · intro h
      have := hB h
      rw [coreLeafCount_doubleComb _ (by omega)] at this
      omega
  · rintro ⟨s, t, hs, ht, hS, hD⟩
    refine ⟨2 * max 1 (s - 2) ^ (t - 1), ?_⟩
    intro V _ _ G h
    exact coreLeafCount_le_of_excludes (C.tree h) (by omega : 1 ≤ t)
      (fun p => hS (C.downward (spider2_isTree s (by omega)) p h))
      (fun p => hD (C.downward (doubleComb_isTree t (by omega)) p h))

/-- Regular combs detect unbounded *anchors*, not arbitrary long core paths. -/
theorem pendantAnchorCount_bounded_iff : C.BoundedAnchors ↔
    ∃ s t : ℕ, 2 ≤ s ∧ 2 ≤ t ∧ ¬ C.contains (spider2 s) ∧ ¬ C.contains (regularComb t) := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B + 2, B + 2, by omega, by omega, ?_, ?_⟩
    · intro h
      have := hB h
      rw [pendantAnchorCount_spider2 _ (by omega)] at this
      omega
    · intro h
      have := hB h
      rw [pendantAnchorCount_regularComb _ (by omega)] at this
      omega
  · rintro ⟨s, t, hs, ht, hS, hB⟩
    refine ⟨2 * (max 1 (s - 2) ^ (t - 1) * t), ?_⟩
    intro V _ _ G h
    exact pendantAnchorCount_bound (C.tree h) (by omega : 1 ≤ t)
      (fun p => hS (C.downward (spider2_isTree s (by omega)) p h))
      (fun p => hB (C.downward (regularComb_isTree t (by omega)) p h))

theorem BoundedAnchors.boundedCoreLeaves {C : TreeClass} (h : C.BoundedAnchors) :
    C.BoundedCoreLeaves := by
  obtain ⟨B, hB⟩ := h
  exact ⟨B, fun h => (coreLeafCount_le_pendantAnchorCount _).trans (hB h)⟩

/-- Anchor boundedness already includes the core-leaf bound. -/
theorem boundedCounts_iff : C.BoundedCoreLeaves ∧ C.BoundedAnchors ↔
    ∃ s t : ℕ, 2 ≤ s ∧ 2 ≤ t ∧ ¬ C.contains (spider2 s) ∧ ¬ C.contains (regularComb t) :=
  (and_iff_right_of_imp BoundedAnchors.boundedCoreLeaves).trans (pendantAnchorCount_bounded_iff C)

/-- A single support, the full core, already witnesses exponential growth on
both obstruction families. The converse counts *all* connected supports. -/
theorem polynomialLeafStates_iff_boundedAnchors : C.PolynomialLeafStates ↔ C.BoundedAnchors := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨m, hm, hgap⟩ := exponential_gap k
    have excludes {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
        (ha : pendantAnchorCount G = m) (hc : Fintype.card V ≤ 2 * m + 1) : ¬ C.contains G := by
      intro h
      have pos : 0 < pendantAnchorCount G := by omega
      obtain ⟨a, _⟩ := card_pos.mp pos
      have hl := leafStateCount_lower (coreGraph_isTree (C.tree h) ⟨a.val, a.property⟩)
      rw [ha] at hl
      exact hgap.not_ge (hl.trans ((hk h).trans (Nat.pow_le_pow_left (by omega) _)))
    apply (pendantAnchorCount_bounded_iff C).mpr
    exact ⟨m, m, hm, hm, excludes (pendantAnchorCount_spider2 m hm) (card_spider2 m).le,
      excludes (pendantAnchorCount_regularComb m hm) (by rw [card_regularComb]; omega)⟩
  · rintro ⟨B, hB⟩
    refine ⟨2 * B + 1, ?_⟩
    intro V _ _ G h
    exact (leafStateCount_upper (C.tree h)).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by have := hB h; omega))

/-- Per-Anchor Leaf Quotient dichotomy (full, unpruned state space). -/
theorem leafQuotient_poly_iff : C.PolynomialLeafStates ↔
    ∃ s t : ℕ, 2 ≤ s ∧ 2 ≤ t ∧ ¬ C.contains (spider2 s) ∧ ¬ C.contains (regularComb t) :=
  (polynomialLeafStates_iff_boundedAnchors C).trans (pendantAnchorCount_bounded_iff C)

end TreeClass

end
end JoinOrder.TreeClsGraph
