import JoinOrder.QueryGraph

/-!
# Startup agenda certificates

A priority is represented by its strict rational cuts: it is below `B` exactly when
some matching of the required size makes the bill less than `B`. No witness means
infinite priority. The argument uses nonnegative charges, not acyclicity.
-/

namespace JoinOrder.StartupDual

open QueryGraph

universe u
variable {V : Type u} [DecidableEq V]

/-- Exact cherry count through two, with one class for three or more. -/
def hSat (t : JoinTree V) : ℕ := min 3 (cherries t).length

/-- The join itself contributes a cherry precisely when both children are leaves. -/
def merge (i j : ℕ) : ℕ := min 3 (max 1 (i + j))

@[simp] theorem hSat_leaf (v : V) : hSat (.leaf v) = 0 := rfl

theorem hSat_eq_zero_iff (t : JoinTree V) : hSat t = 0 ↔ ∃ v, t = .leaf v := by
  rw [← cherries_eq_nil_iff, ← List.length_eq_zero_iff, hSat]
  omega

theorem hSat_join (l r : JoinTree V) :
    hSat (.join l r) = merge (hSat l) (hSat r) := by
  have singleton (t : JoinTree V) : (profile t).singleton = true ↔ (cherries t).length = 0 := by
    rw [profile_singleton, List.length_eq_zero_iff, cherries_eq_nil_iff]
  unfold hSat merge
  rw [← profile_cherries, profile, Profile.join, profile_cherries, profile_cherries]
  simp only [Bool.and_eq_true, singleton]
  split <;> omega

variable [Fintype V] {p : Problem V} {k i j : ℕ} {S L R : Finset V} {B : Rat}

/-- Outside raw-edge matching. Singletons are free seeds, never queued: their
auxiliary key leaves the whole universe available, since a future cherry may
use the seed itself. For every queued state the matching must avoid `S`. -/
structure Completion (p : Problem V) (k : ℕ) (S : Finset V) (i : ℕ)
    (es : List (Finset V)) : Prop where
  size : es.length = k - i
  disjoint : es.Pairwise Disjoint
  edges : ∀ e ∈ es, EdgeWithin p Finset.univ e
  outside : i ≠ 0 → ∀ e ∈ es, Disjoint S e

/-- Strict cut of paid cost plus the cheapest completion, including infeasibility. -/
def KeyBelow (p : Problem V) (k : ℕ) (S : Finset V) (i : ℕ) (x B : Rat) : Prop :=
  ∃ es, Completion p k S i es ∧ x + (es.map p.card).sum < B

@[simp] theorem keyBelow_target {x : Rat} : KeyBelow p k S k x B ↔ x < B := by
  constructor
  · rintro ⟨es, h, hlt⟩
    have hempty := List.length_eq_zero_iff.mp (by simpa using h.size : es.length = 0)
    simpa [hempty] using hlt
  · intro h
    exact ⟨[], ⟨by simp, by simp, by simp, by simp⟩, by simpa using h⟩

/-- Fill the child's deficit from a paid subtree inside the parent, then from
the parent's outside matching. Taking only the required prefix handles saturation. -/
private theorem extendCompletion (hcard : ∀ X, 0 ≤ p.card X)
    {es : List (Finset V)} (he : Completion p k S j es) (hj : j ≠ 0)
    (hL : L ⊆ S) (hR : R ⊆ S) (hd : i ≠ 0 → Disjoint L R)
    {w : JoinTree V} (hw : On p R w) (hcount : j ≤ i + (cherries w).length) :
    ∃ fs, Completion p k L i fs ∧ (fs.map p.card).sum ≤ COut p w + (es.map p.card).sum := by
  obtain ⟨hedge, hpair, hcost⟩ := cherryMatching hcard hw.2.1 hw.2.2
  rw [hw.1] at hedge
  have hp : (cherries w ++ es).Pairwise Disjoint := by
    refine List.pairwise_append.mpr ⟨hpair, he.disjoint, ?_⟩
    intro e ha f hb
    exact (he.outside hj f hb).mono_left ((hedge e ha).subset.trans hR)
  have hs := List.take_sublist (k - i) (cherries w ++ es)
  refine ⟨_, ⟨?_, hp.sublist hs, ?_, ?_⟩, ?_⟩
  · rw [List.length_take, List.length_append, he.size]; omega
  · intro e hmem
    rcases List.mem_append.mp (hs.subset hmem) with h | h
    · exact (hedge e h).mono (Finset.subset_univ _)
    · exact he.edges e h
  · intro hi e hmem
    rcases List.mem_append.mp (hs.subset hmem) with h | h
    · exact (hd hi).mono_right (hedge e h).subset
    · exact (he.outside hj e h).mono_left hL
  · refine ((hs.map p.card).sum_le_sum ?_).trans ?_
    · intro a ha
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha
      exact hcard e
    · rw [List.map_append, List.sum_append]
      exact add_le_add_left hcost _

private theorem key_left (hcard : ∀ X, 0 ≤ p.card X) (cut : Legal p S L R)
    {l r : JoinTree V} (hl : On p L l) (hr : On p R r)
    (hkey : KeyBelow p k S (merge (hSat l) (hSat r)) (p.card S + COut p l + COut p r) B) :
    KeyBelow p k L (hSat l) (COut p l) (B - if 3 ≤ S.card then p.card S else 0) := by
  obtain ⟨es, he, hlt⟩ := hkey
  have hj : merge (hSat l) (hSat r) ≠ 0 := by unfold merge; omega
  have hL : L ⊆ S := cut.1 ▸ Finset.subset_union_left
  by_cases hzero : hSat l + hSat r = 0
  · -- The new leaf-leaf cherry, not the empty sibling, pays for the missing edge.
    obtain ⟨a, rfl⟩ := (hSat_eq_zero_iff l).mp (by omega)
    obtain ⟨b, rfl⟩ := (hSat_eq_zero_iff r).mp (by omega)
    have hsize := (legalCard cut).1
    rw [← hl.1, ← hr.1] at hsize
    simp only [JoinTree.leafSet_leaf, Finset.card_singleton] at hsize
    obtain ⟨fs, hf, hle⟩ := extendCompletion hcard he hj hL (Finset.Subset.refl S)
      (i := 0) (by simp) (glue cut hl hr) (by
        rw [← hSat_join, hSat, zero_add]
        exact min_le_right _ _)
    refine ⟨fs, hf, ?_⟩
    rw [COut_join, hl.1, hr.1, cut.1] at hle
    simp only [COut_leaf] at hle hlt ⊢
    rw [ite_eq_right (by omega : ¬3 ≤ S.card)]; linarith
  · have hR : R ⊆ S := cut.1 ▸ Finset.subset_union_right
    obtain ⟨fs, hf, hle⟩ := extendCompletion hcard he hj hL hR (i := hSat l)
      (fun _ => cut.2.1) hr (by unfold merge; unfold hSat at hzero ⊢; omega)
    refine ⟨fs, hf, ?_⟩
    split <;> linarith [hcard S]

/-- Each child key is at most the parent key, with the entire parent charge
to spare except for a cherry. This quantifies over every rational strict cut,
so impossible matchings need no finite sentinel. -/
theorem startup_key_mono (hcard : ∀ X, 0 ≤ p.card X) {l r : JoinTree V}
    (ht : On p S (.join l r))
    (hkey : KeyBelow p k S (hSat (.join l r)) (COut p (.join l r)) B) :
    KeyBelow p k l.leafSet (hSat l) (COut p l) (B - if 3 ≤ S.card then p.card S else 0) ∧
    KeyBelow p k r.leafSet (hSat r) (COut p r) (B - if 3 ≤ S.card then p.card S else 0) := by
  obtain ⟨hl, hr, cut⟩ := joinChildren ht
  rw [hSat_join, COut_join, cut.1] at hkey
  refine ⟨key_left hcard cut hl hr hkey, key_left hcard ?_ hr hl ?_⟩
  · obtain ⟨hu, hd, ⟨a, ha, b, hb, hab⟩, hl', hr'⟩ := cut
    exact ⟨(Finset.union_comm _ _).trans hu, hd.symm, ⟨b, hb, a, ha, hab.symm⟩, hr', hl'⟩
  · rw [add_right_comm, merge, Nat.add_comm (hSat r)]
    exact hkey

/-! ## Local completeness and the two size tests -/

/-- A completed chart cut. The only test is local: consider valid joins of two
settled labels, not arbitrary trees. A generated proposal below the cut cannot
still be unsettled. Testing all realizations is equivalent to testing the least
paid cost at each such join, since the matching term depends only on the label. -/
structure CompleteBoundary (p : Problem V) (k : ℕ) (B : Rat)
    (settled : Finset V → ℕ → Prop) : Prop where
  singleton : ∀ v, settled {v} 0
  generate : ∀ {S l r}, On p S (.join l r) → hSat (.join l r) ≤ k →
    settled l.leafSet (hSat l) → settled r.leafSet (hSat r) →
    KeyBelow p k S (hSat (.join l r)) (COut p (.join l r)) B → settled S (hSat (.join l r))

variable {settled : Finset V → ℕ → Prop} {t : JoinTree V}

omit [Fintype V] in
private theorem child_classes {l r : JoinTree V} (hk : hSat (.join l r) ≤ k) :
    hSat l ≤ k ∧ hSat r ≤ k := by
  rw [hSat_join, merge] at hk
  unfold hSat at hk ⊢
  omega

/-- Every realization strictly below a complete boundary has a settled label. -/
theorem startup_settled (hcard : ∀ X, 0 ≤ p.card X)
    (chart : CompleteBoundary p k B settled) (ht : On p S t) (hk : hSat t ≤ k)
    (hkey : KeyBelow p k S (hSat t) (COut p t) B) : settled S (hSat t) := by
  induction t generalizing S with
  | leaf v => rw [← ht.1, JoinTree.leafSet_leaf, hSat_leaf]; exact chart.singleton v
  | join l r ihl ihr =>
    obtain ⟨hl, hr, _⟩ := joinChildren ht
    obtain ⟨hkl, hkr⟩ := child_classes hk
    obtain ⟨⟨es, he, hel⟩, ⟨fs, hf, hfr⟩⟩ := startup_key_mono hcard ht hkey
    have hle : B - (if 3 ≤ S.card then p.card S else 0) ≤ B := by
      apply sub_le_self
      split <;> simp [hcard]
    exact chart.generate ht hk (ihl hl hkl ⟨es, he, hel.trans_le hle⟩)
      (ihr hr hkr ⟨fs, hf, hfr.trans_le hle⟩) hkey

/-- `dᵢ`: largest settled size in class `i`, or zero when absent. -/
noncomputable def maxSize (settled : Finset V → ℕ → Prop) (i : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun S => settled S i).sup Finset.card

omit [DecidableEq V] in
theorem le_maxSize (hs : settled S i) : S.card ≤ maxSize settled i := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)

/-- `Hₖ`: maximum sum of settled sizes over pairs of present classes merging to `k`. -/
noncomputable def pairCapacity (settled : Finset V → ℕ → Prop) (k : ℕ) : ℕ :=
  (((Finset.range 4) ×ˢ (Finset.range 4)).filter fun ij =>
    merge ij.1 ij.2 = k ∧ 0 < maxSize settled ij.1 ∧ 0 < maxSize settled ij.2).sup
      fun ij => maxSize settled ij.1 + maxSize settled ij.2

omit [DecidableEq V] in
theorem le_pairCapacity (hi : i ≤ 3) (hj : j ≤ 3) (hk : merge i j = k)
    (hdi : 0 < maxSize settled i) (hdj : 0 < maxSize settled j) :
    maxSize settled i + maxSize settled j ≤ pairCapacity settled k := by
  unfold pairCapacity
  apply Finset.le_sup (b := (i, j)) (f := fun ij => maxSize settled ij.1 + maxSize settled ij.2)
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi), Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩,
    hk, hdi, hdj⟩

/-- Direct size formulation; no assumptions about how the size certificate was obtained. -/
theorem inclusive_of_sizes {n : ℕ}
    (small : ∀ {U w}, On p U w → hSat w = k → KeyBelow p k U k (COut p w) B → U.card ≤ n)
    (ht : On p S t) (hk : hSat t = k) (hsize : n < S.card) : B ≤ COut p t := by
  by_contra! hcheap
  exact hsize.not_ge (small ht hk (keyBelow_target.mpr hcheap))

/-- Beyond `dₖ` the first exit may be the root, so its bill is inclusive. -/
theorem startup_exit_inclusive (hcard : ∀ X, 0 ≤ p.card X)
    (chart : CompleteBoundary p k B settled) (ht : On p S t) (hk : hSat t = k)
    (hsize : maxSize settled k < S.card) : B ≤ COut p t := by
  refine inclusive_of_sizes ?_ ht hk hsize
  intro U w hw hwk hkey
  have hs := startup_settled hcard chart hw hwk.le (by rwa [hwk])
  rw [hwk] at hs
  exact le_maxSize hs

/-- Any size bounds for the strict sublevel set suffice. Only class pairs
with two nonempty labels can occur at a legal join. -/
theorem proper_of_sizes (hcard : ∀ X, 0 ≤ p.card X) {d : ℕ → ℕ} {H : ℕ}
    (small : ∀ {U w}, On p U w → hSat w ≤ k → KeyBelow p k U (hSat w) (COut p w) B →
      U.card ≤ d (hSat w))
    (capacity : ∀ {i j}, i ≤ 3 → j ≤ 3 → merge i j = k → 0 < d i → 0 < d j → d i + d j ≤ H)
    (ht : On p S t) (hk : hSat t = k) (hsize : H < S.card) (hthree : 3 ≤ S.card) :
    p.card S + B ≤ COut p t := by
  by_contra! hcheap
  cases t with
  | leaf v => simp [← ht.1] at hthree
  | join l r =>
    obtain ⟨hl, hr, cut⟩ := joinChildren ht
    have hkey : KeyBelow p k S (hSat (.join l r)) (COut p (.join l r)) (B + p.card S) := by
      rw [hk, keyBelow_target, add_comm B]; exact hcheap
    have hkeys := startup_key_mono hcard ht hkey
    rw [ite_eq_left hthree, add_sub_cancel_right] at hkeys
    obtain ⟨hkl, hkr⟩ := child_classes hk.le
    have dl := small hl hkl hkeys.1
    have dr := small hr hkr hkeys.2
    obtain ⟨hadd, hposl, hposr⟩ := legalCard cut
    rw [hSat_join] at hk
    have hcap := capacity (min_le_left _ _) (min_le_left _ _) hk
      (hposl.trans_le dl) (hposr.trans_le dr)
    exact hsize.not_ge (hadd.trans_le ((Nat.add_le_add dl dr).trans hcap))

/-- Beyond `Hₖ` a cheap proper bill would settle both children. Only here is
the exit price independent of the root charge. -/
theorem startup_exit_proper (hcard : ∀ X, 0 ≤ p.card X)
    (chart : CompleteBoundary p k B settled) (ht : On p S t) (hk : hSat t = k)
    (hsize : pairCapacity settled k < S.card) (hpos : 1 ≤ k) :
    p.card S + B ≤ COut p t := by
  refine proper_of_sizes hcard (d := maxSize settled)
    (fun hw hle hkey => le_maxSize (startup_settled hcard chart hw hle hkey))
    (fun hi hj hmerge => le_pairCapacity hi hj hmerge) ht hk hsize ?_
  cases t with
  | leaf a => simp [← hk] at hpos
  | join l r =>
    by_contra! hsmall
    obtain ⟨hl, hr, cut⟩ := joinChildren ht
    obtain ⟨he, hpl, hpr⟩ := legalCard cut
    obtain ⟨a, rfl⟩ := (leafSet_card_eq_one_iff_leaf hl.2.1).mp (by omega)
    obtain ⟨b, rfl⟩ := (leafSet_card_eq_one_iff_leaf hr.2.1).mp (by omega)
    have h0 := le_maxSize (chart.singleton a)
    rw [Finset.card_singleton] at h0
    rw [hSat_join, hSat_leaf, hSat_leaf] at hk
    have hcap := le_pairCapacity (by decide) (by decide) hk h0 h0
    omega

/-! ## Z29: the first exit may be the root of the three-vertex path -/

namespace Z29

/-- All bases and edge factors are one, with no cardinality floor. -/
def path : Problem (Fin 3) := ⟨(SimpleGraph.pathGraph 3).Adj, fun _ => 1⟩

/-- Settle the free seeds and both edges, but not the full path. -/
def labels (S : Finset (Fin 3)) (i : ℕ) : Prop :=
  (i = 0 ∧ S.card = 1) ∨ (i = 1 ∧ S ∈ queryEdges path)

private theorem bill {S : Finset (Fin 3)} {t : JoinTree (Fin 3)} (ht : On path S t) :
    COut path t + 1 = (S.card : Rat) := by
  induction t generalizing S with
  | leaf a => simp [← ht.1]
  | join l r ihl ihr =>
    obtain ⟨hl, hr, cut⟩ := joinChildren ht
    rw [COut_join, (legalCard cut).1, Nat.cast_add]
    change 1 + COut path l + COut path r + 1 = _
    linarith [ihl hl, ihr hr]

theorem boundary : CompleteBoundary path 1 2 labels := by
  refine ⟨fun v => Or.inl ⟨rfl, Finset.card_singleton v⟩, ?_⟩
  intro S l r ht hk _ _ hkey
  have hclass : hSat (.join l r) = 1 := by rw [hSat_join, merge] at hk ⊢; omega
  rw [hclass, keyBelow_target] at hkey
  have hsize : S.card < 3 := by
    apply (Nat.cast_lt (α := Rat)).mp
    rw [← bill ht]
    norm_num only; linarith
  obtain ⟨_, _, cut⟩ := joinChildren ht
  obtain ⟨a, ha, b, hb, hab⟩ := cut.2.2.1
  have hne : a ≠ b := by rintro rfl; exact Finset.disjoint_left.mp cut.2.1 ha hb
  have hedge : {a, b} ∈ queryEdges path := mem_queryEdges.mpr ⟨a, b, hne, hab, rfl⟩
  have hsub : {a, b} ⊆ S := by
    rw [← cut.1]
    exact Finset.insert_subset (Finset.mem_union_left _ ha)
      (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hb))
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [queryEdges_card hedge]; omega)
  exact Or.inr ⟨hclass, heq ▸ hedge⟩

private theorem edge01 : labels {0, 1} 1 := by
  refine Or.inr ⟨rfl, mem_queryEdges.mpr ⟨0, 1, by decide, Or.inl ?_, rfl⟩⟩
  exact SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)

theorem size_one : maxSize labels 1 = 2 := by
  classical
  apply le_antisymm
  · apply Finset.sup_le
    intro S hS
    rcases (Finset.mem_filter.mp hS).2 with ⟨h, _⟩ | ⟨_, he⟩
    · contradiction
    · exact (queryEdges_card he).le
  · simpa [Finset.card_pair (show (0 : Fin 3) ≠ 1 by decide)] using le_maxSize edge01

theorem capacity : 3 ≤ pairCapacity labels 1 := by
  have h0 := le_maxSize (boundary.singleton 2)
  rw [Finset.card_singleton] at h0
  have h := le_pairCapacity (i := 1) (j := 0) (k := 1) (by decide) (by decide) rfl
    (by rw [size_one]; decide) h0
  rw [size_one] at h
  omega

/-- The cap is attained by a generated, unsettled class-one proposal. -/
theorem first_exit : ∃ l r : JoinTree (Fin 3),
    On path Finset.univ (.join l r) ∧ labels l.leafSet (hSat l) ∧ labels r.leafSet (hSat r) ∧
    hSat (.join l r) = 1 ∧ ¬ labels Finset.univ 1 ∧ COut path (.join l r) = 2 ∧
    properCost path (.join l r) = 1 := by
  refine ⟨.join (.leaf 0) (.leaf 1), .leaf 2, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, ⟨⟨1, by decide, 2, by decide, Or.inl ?_⟩,
      ⟨⟨0, by decide, 1, by decide, Or.inl ?_⟩, trivial, trivial⟩, trivial⟩⟩
    · exact SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
    · exact SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
  · rw [hSat_join, hSat_leaf, hSat_leaf]
    change labels _ 1
    simpa [Finset.singleton_union] using edge01
  · simpa using boundary.singleton 2
  · intro hs
    have h := le_maxSize hs
    simp [size_one] at h
  · norm_num [COut, path]
  · rw [properCost, rootCharge_of_two_le path (by decide)]
    norm_num [COut, path]

/-- The unit root charge cannot be added to `B = 2` at size `3 > d₁`. -/
theorem root_overlap : CompleteBoundary path 1 2 labels ∧ maxSize labels 1 = 2 ∧
    3 ≤ pairCapacity labels 1 ∧ IsOptimumValue path 2 ∧ 2 < 2 + path.card Finset.univ := by
  obtain ⟨l, r, ht, _, _, _, _, hcost, _⟩ := first_exit
  refine ⟨boundary, size_one, capacity, ⟨⟨_, on_univ_iff_valid.mp ht, hcost⟩, ?_⟩,
    by norm_num [path]⟩
  intro t hvalid
  have h := bill (on_univ_iff_valid.mpr hvalid)
  norm_num at h
  linarith

end Z29

end JoinOrder.StartupDual
