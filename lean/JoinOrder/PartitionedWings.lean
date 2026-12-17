import JoinOrder.AlgebraComplete

/-! Strict-cap pruning and partitioned pendant forests on a cyclic core.
The exchange is over actual join-tree siblings. Its projected chains generate
a support-indexed chart whose transitions may splice different partitions. -/

namespace JoinOrder.PartitionedWings

open JoinTree QueryGraph Spine AlgebraComplete AlgebraComplete.Frame

variable {α : Type*} [Fintype α] [DecidableEq α] {p : Problem α}
  {u v : α} {K W S : Finset α} {t : JoinTree α}

/-! ## Strict cap pruning
A rejection applies to the actual proper derivation or to a lower bound for
all its realizations. A large tentative label alone cannot close a support. -/

/-- The subderivations retained below the incumbent; the root is never tested. -/
def Survives (keep : JoinTree α → Prop) (t : JoinTree α) : Prop :=
  ∀ s, ProperSubtree s t → keep s

/-- Every improving derivation survives any pruning test with a certified rejection. -/
theorem cap_preserves_improver (hn : ∀ X, 0 ≤ p.card X) {U : Rat}
    (ht : IsValidPlan p t) (hcost : COut p t < U) {keep : JoinTree α → Prop}
    (reject : ∀ s, On p s.leafSet s → ¬keep s → U - p.card Finset.univ ≤ COut p s) :
    Survives keep t := by
  intro s hs
  have hsub : Subtree s t := by
    cases t with
    | leaf => exact False.elim hs
    | join => exact hs.elim Subtree.left Subtree.right
  have h := properSubtree_cost_add_root_le hn hs
  rw [ht.1.2] at h
  exact by_contra fun hk => (not_le_of_gt hcost) ((sub_le_iff_le_add'.mp
    (reject s ⟨rfl, subtree_nodup hsub ht.1.1, subtree_noCrossProducts hsub ht.2⟩ hk)).trans h)

/-- A support-wide lower label, including an attained optimum, may be tested at equality. -/
theorem cap_label_lt (hn : ∀ X, 0 ≤ p.card X) {U : Rat} (ht : IsValidPlan p t)
    (hcost : COut p t < U) (g : Finset α → Rat) (hg : ∀ S, Lower p S (g S)) :
    Survives (fun s => g s.leafSet < U - p.card Finset.univ) t :=
  cap_preserves_improver hn ht hcost (fun s hs h => (le_of_not_gt h).trans (hg _ s hs))

/-- Integer-scale rejection: a conservative dyadic lower envelope for the raw
charge cannot remove an improving internal join. Leaves have no charge. -/
theorem scaled_rejection (d : Factors p) {D U lower : Rat} (hD : 0 < D)
    {l r : JoinTree α} (hs : On p S (.join l r)) (hl : lower ≤ D * d.raw S)
    (hc : D * (U - p.card Finset.univ) ≤ lower) : U - p.card Finset.univ ≤ COut p (.join l r) := by
  have h := le_of_mul_le_mul_left (hc.trans hl) hD
  have hcard : d.raw S ≤ p.card S := by rw [d.card_eq]; exact le_max_right _ _
  rw [COut, hs.1]
  exact (h.trans hcard).trans (le_add_of_le_of_nonneg
    (le_add_of_nonneg_right (costNonneg p d.card_nn l)) (costNonneg p d.card_nn r))

private theorem dyadic_product {ι : Type*} (A : Finset ι) (q : ι → ℤ) (f : ι → Rat) (k : ℕ)
    (hq : ∀ i ∈ A, (2 : Rat) ^ q i ≤ f i ^ k) :
    (2 : Rat) ^ (∑ i ∈ A, q i) ≤ (∏ i ∈ A, f i) ^ k := by
  classical
  have he : (2 : Rat) ^ (∑ i ∈ A, q i) = ∏ i ∈ A, (2 : Rat) ^ q i := by
    clear hq
    induction A using Finset.induction_on with
    | empty => simp
    | insert i A hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ (by norm_num : (2 : Rat) ≠ 0), ih]
  rw [he, ← Finset.prod_pow]
  exact Finset.prod_le_prod₀ (fun _ _ => zpow_nonneg (by norm_num : (0 : Rat) ≤ 2) _) hq

/-- A signed, additive dyadic certificate. The per-factor inequalities encode
downward rounding at precision k (e.g. 64); the cap exponent rounds upward.
No logarithm or assumption about the monotonicity of support charges is needed. -/
theorem dyadic_rejection (d : Factors p) {l r : JoinTree α} (hs : On p S (.join l r))
    {U D : Rat} (hD : 0 < D) {k : ℕ} (hk : k ≠ 0) (q : α → ℤ) (w : Finset α → ℤ) {m : ℤ}
    (hb : ∀ v ∈ S, (2 : Rat) ^ q v ≤ d.base v ^ k)
    (he : ∀ e ∈ edgesIn (queryEdges p) S, (2 : Rat) ^ w e ≤ d.edge e ^ k)
    (hc : (D * (U - p.card Finset.univ)) ^ k ≤ D ^ k * (2 : Rat) ^ m)
    (hit : m ≤ (∑ v ∈ S, q v) + ∑ e ∈ edgesIn (queryEdges p) S, w e) :
    U - p.card Finset.univ ≤ COut p (.join l r) := by
  apply scaled_rejection d hD hs (lower := D * d.raw S) le_rfl
  by_contra! hlt
  apply (pow_lt_pow_left₀ hlt (mul_nonneg hD.le (d.raw_nn S)) hk).not_ge
  refine hc.trans ?_
  rw [mul_pow D (d.raw S), Factors.raw, mul_pow]
  refine mul_le_mul_of_nonneg_left ((zpow_le_zpow_right₀ (by norm_num : (1 : Rat) ≤ 2) hit).trans ?_)
    (pow_nonneg hD.le _)
  rw [zpow_add₀ (by norm_num : (2 : Rat) ≠ 0)]
  exact mul_le_mul (dyadic_product _ _ _ _ hb) (dyadic_product _ _ _ _ he)
    (zpow_nonneg (by norm_num : (0 : Rat) ≤ 2) _)
    ((zpow_nonneg (by norm_num : (0 : Rat) ≤ 2) _).trans (dyadic_product _ _ _ _ hb))

/-- Exhaustion of surviving root derivations, not a timeout, certifies the incumbent. -/
theorem cap_pruned_optimal (hn : ∀ X, 0 ≤ p.card X) (hi : IsValidPlan p t)
    {keep : JoinTree α → Prop}
    (reject : ∀ s, On p s.leafSet s → ¬keep s → COut p t - p.card Finset.univ ≤ COut p s)
    (exhausted : ∀ z, IsValidPlan p z → Survives keep z → COut p t ≤ COut p z) :
    IsOptimalPlan p t := by
  refine ⟨hi, fun z hz => le_of_not_gt fun h => ?_⟩
  exact (not_le_of_gt h) (exhausted z hz (cap_preserves_improver hn hz h reject))

/-! ## Maximal off-core subtrees and disjoint reservation -/

/-- Stop at the first whole operand in the wing. The child containing the
anchor goes first, so these atoms appear in attachment order, not leaf order. -/
def atoms (u : α) (W : Finset α) : JoinTree α → List (JoinTree α)
  | .leaf x => if x ∈ W then [.leaf x] else []
  | .join l r => if l.leafSet ∪ r.leafSet ⊆ W then [.join l r]
      else if u ∈ l.leafSet then atoms u W l ++ atoms u W r
      else atoms u W r ++ atoms u W l

/-- Charge the realized internal plans of the listed atoms, including their own roots. -/
def bill (p : Problem α) (xs : List (JoinTree α)) : Rat := (xs.map (COut p)).sum

/-- Keep exactly the internal charges not wholly inside the designated wing. -/
def outside (p : Problem α) (W : Finset α) : Problem α :=
  { p with card := fun A => if A ⊆ W then 0 else p.card A }

omit [Fintype α] in
private theorem whole (u : α) (h : t.leafSet ⊆ W) : atoms u W t = [t] := by
  cases t with
  | leaf => simp [atoms, Finset.singleton_subset_iff.mp (by simpa only [leafSet_leaf] using h)]
  | join => rw [leafSet_join] at h; simp [atoms, h]

omit [Fintype α] in
private theorem atom_mem {a : JoinTree α} (ha : a ∈ atoms u W t) :
    Subtree a t ∧ a.leafSet ⊆ W := by
  induction t with
  | leaf x =>
    simp only [atoms] at ha
    split at ha
    · obtain rfl := List.mem_singleton.mp ha; exact ⟨.refl _, by simpa⟩
    · contradiction
  | join l r ihl ihr =>
    simp only [atoms] at ha
    split at ha
    · obtain rfl := List.mem_singleton.mp ha; exact ⟨.refl _, by rwa [leafSet_join]⟩
    · have h : a ∈ atoms u W l ∨ a ∈ atoms u W r := by
        split at ha <;> simp only [List.mem_append] at ha <;> tauto
      exact h.elim (fun h => ⟨.left (ihl h).1, (ihl h).2⟩)
        (fun h => ⟨.right (ihr h).1, (ihr h).2⟩)

omit [Fintype α] in
private theorem below_atom {s : JoinTree α} (hs : Subtree s t) (hw : s.leafSet ⊆ W) (u : α) :
    ∃ a ∈ atoms u W t, Subtree s a := by
  induction hs with
  | refl => exact ⟨_, by rw [whole u hw]; simp, .refl _⟩
  | @left l r hs ih =>
    obtain ⟨a, ha, e⟩ := ih
    rw [atoms]; split
    · exact ⟨l.join r, by simp, hs.left⟩
    · exact ⟨a, by split <;> simp [ha], e⟩
  | @right l r hs ih =>
    obtain ⟨a, ha, e⟩ := ih
    rw [atoms]; split
    · exact ⟨l.join r, by simp, hs.right⟩
    · exact ⟨a, by split <;> simp [ha], e⟩

omit [Fintype α] in
private theorem sub_support {s : JoinTree α} (h : Subtree s t) : s.leafSet ⊆ t.leafSet := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | left _ ih => rw [leafSet_join]; exact ih.trans Finset.subset_union_left
  | right _ ih => rw [leafSet_join]; exact ih.trans Finset.subset_union_right

omit [Fintype α] in
private theorem separate_atoms (hn : t.leaves.Nodup) :
    (atoms u W t).Pairwise (fun a b => Disjoint a.leafSet b.leafSet) := by
  induction t with
  | leaf => rw [atoms]; split <;> simp
  | join l r ihl ihr =>
    have hd := children_leafSets_disjoint l r hn
    obtain ⟨hl, hr, _⟩ := List.nodup_append.mp hn
    have cross : ∀ a ∈ atoms u W l, ∀ b ∈ atoms u W r, Disjoint a.leafSet b.leafSet :=
      fun _ ha _ hb => hd.mono (sub_support (atom_mem ha).1) (sub_support (atom_mem hb).1)
    rw [atoms]; split
    · simp
    · split
      · exact List.pairwise_append.mpr ⟨ihl hl, ihr hr, cross⟩
      · exact List.pairwise_append.mpr ⟨ihr hr, ihl hl, fun b hb a ha => (cross a ha b hb).symm⟩

omit [Fintype α] in
private theorem leaf_below {x : α} (hx : x ∈ t.leafSet) : Subtree (.leaf x) t := by
  induction t with
  | leaf => rw [leafSet_leaf, Finset.mem_singleton] at hx; exact hx ▸ .refl _
  | join _ _ ihl ihr =>
    rw [leafSet_join] at hx
    exact (Finset.mem_union.mp hx).elim (fun h => (ihl h).left) (fun h => (ihr h).right)

/-- The selected subtrees partition W into disjoint connected supports. Every
wholly-W subtree lies in one of them, witnessing maximality. -/
theorem atom_partition (ht : IsValidPlan p t) (u : α) (W : Finset α) :
    (atoms u W t).Pairwise (fun a b => Disjoint a.leafSet b.leafSet) ∧
    (∀ a ∈ atoms u W t, Subtree a t ∧ a.leafSet ⊆ W ∧ On p a.leafSet a ∧ Connected p a.leafSet) ∧
    (∀ x ∈ W, ∃ a ∈ atoms u W t, x ∈ a.leafSet) ∧
    ∀ s, Subtree s t → s.leafSet ⊆ W → ∃ a ∈ atoms u W t, Subtree s a := by
  refine ⟨separate_atoms ht.1.1, ?_, ?_, fun _ hs hw => below_atom hs hw u⟩
  · intro a ha
    obtain ⟨hs, hw⟩ := atom_mem ha
    have hn := subtree_nodup hs ht.1.1
    have hc := subtree_noCrossProducts hs ht.2
    exact ⟨hs, hw, ⟨rfl, hn, hc⟩, connected_support hn hc⟩
  · intro x hx
    obtain ⟨a, ha, hs⟩ := below_atom (leaf_below (t := t) (x := x) (by simp [ht.1.2]))
      (W := W) (by simpa using hx) u
    exact ⟨a, ha, sub_support hs (by simp)⟩

private theorem outside_zero (p : Problem α) (h : t.leafSet ⊆ W) : COut (outside p W) t = 0 := by
  induction t with
  | leaf => simp
  | join l r ihl ihr =>
    rw [leafSet_join] at h
    rw [COut_join, ihl (Finset.subset_union_left.trans h), ihr (Finset.subset_union_right.trans h)]
    simp [outside, h]

/-- Exact separation of all preassembly costs from the remaining charges. -/
theorem atom_cost_split (p : Problem α) (u : α) (W : Finset α) (t : JoinTree α) :
    COut p t = bill p (atoms u W t) + COut (outside p W) t := by
  induction t with
  | leaf => rw [atoms]; split <;> simp [bill]
  | join l r ihl ihr =>
    by_cases hw : l.leafSet ∪ r.leafSet ⊆ W
    · rw [outside_zero p (by simpa using hw), whole u (by simpa using hw)]; simp [bill]
    simp only [atoms, ite_eq_right hw, COut_join, ihl, ihr]
    have he : (outside p W).card (l.leafSet ∪ r.leafSet) = p.card (l.leafSet ∪ r.leafSet) :=
      ite_eq_right hw
    rw [he]; split <;> simp only [bill, List.map_append, List.sum_append] <;> ring

/-- Only nonsingleton root children meeting the core are reserved. -/
def payment (p : Problem α) (K S : Finset α) : Rat :=
  if Disjoint S K then 0 else rootCharge p S

/-- Any lower bound on the finite legal root-split minimum is sufficient. -/
def Reservation (p : Problem α) (K : Finset α) (L : Rat) : Prop :=
  ∀ A B, Legal p Finset.univ A B → L ≤ payment p K A + payment p K B

/-- A nontrivial valid seed witnesses that the root-split family has an
attained minimum. This is the largest admissible reservation. -/
theorem exists_min_reservation (K : Finset α) (ht : IsValidPlan p t) (hn : 2 ≤ Fintype.card α) :
    ∃ A B, Legal p Finset.univ A B ∧ Reservation p K (payment p K A + payment p K B) := by
  classical
  let splits := Finset.univ.filter fun ab : Finset α × Finset α => Legal p Finset.univ ab.1 ab.2
  have hne : splits.Nonempty := by
    cases t with
    | leaf => have hc := congrArg Finset.card ht.1.2; simp at hc; omega
    | join l r => exact ⟨(l.leafSet, r.leafSet), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (joinChildren (on_univ_iff_valid.mpr ht)).2.2⟩⟩
  obtain ⟨⟨A, B⟩, hab, hmin⟩ := splits.exists_min_image
    (fun ab => payment p K ab.1 + payment p K ab.2) hne
  exact ⟨A, B, (Finset.mem_filter.mp hab).2, fun C D h =>
    hmin (C, D) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩

private theorem payment_le (hn : ∀ X, 0 ≤ p.card X) (hd : Disjoint W K)
    (t : JoinTree α) : payment p K t.leafSet ≤ COut (outside p W) t := by
  have nn : ∀ X, 0 ≤ (outside p W).card X := by
    intro X; unfold outside; dsimp; split <;> [exact le_rfl; exact hn _]
  unfold payment
  split
  · exact costNonneg _ nn _
  next h =>
    have hw : ¬t.leafSet ⊆ W := fun s => h (hd.mono_left s)
    cases t with
    | leaf => simp
    | join l r =>
      rw [COut]
      have he : (outside p W).card (l.join r).leafSet = p.card (l.join r).leafSet := ite_eq_right hw
      rw [he]
      refine le_trans ?_ (le_add_of_le_of_nonneg (le_add_of_nonneg_right (costNonneg _ nn l))
        (costNonneg _ nn r))
      unfold rootCharge; split <;> [exact hn _; exact le_rfl]

/-- A single anchor bill can be reserved in addition to the common root and
both core-child charges. It need not include any other anchor. -/
theorem reserved_bill_le (hn : ∀ X, 0 ≤ p.card X) (hd : Disjoint W K) (u : α) (hk : K.Nonempty)
    {L : Rat} (hr : Reservation p K L) (ht : IsValidPlan p t)
    (hnon : 2 ≤ Fintype.card α) :
    L + bill p (atoms u W t) ≤ COut p t - p.card Finset.univ := by
  rw [atom_cost_split p u W t]
  suffices h : p.card Finset.univ + L ≤ COut (outside p W) t by linarith
  cases t with
  | leaf x =>
    have hc := congrArg Finset.card ht.1.2
    simp at hc; omega
  | join l r =>
    have hg := (joinChildren (on_univ_iff_valid.mpr ht)).2.2
    have hw : ¬(l.join r).leafSet ⊆ W := by
      intro h
      rw [ht.1.2] at h
      obtain ⟨x, hx⟩ := hk
      exact Finset.disjoint_left.mp hd (h (Finset.mem_univ _)) hx
    rw [COut, show (outside p W).card (l.join r).leafSet = p.card (l.join r).leafSet from ite_eq_right hw,
      ht.1.2]
    linarith [hr _ _ hg, payment_le hn hd l, payment_le hn hd r]

open scoped Sym2

/-- A cyclic core with singly attached forests: the core may contain arbitrary
chords. The bridge condition applies only to edges touching a wing. -/
structure Layout (p : Problem α) (K : Finset α) (wing : α → Finset α) : Prop where
  core : K.Nonempty
  cover : ∀ x, x ∉ K → ∃ u ∈ K, x ∈ wing u
  off : ∀ u ∈ K, Disjoint (wing u) K
  apart : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → Disjoint (wing u) (wing v)
  boundary : ∀ u ∈ K, Branch p u (wing u)
  bridge : ∀ u ∈ K, ∀ x y, y ∈ wing u → (queryGraph p).Adj x y →
    (queryGraph p).IsBridge s(x, y)

variable {wing : α → Finset α}

private theorem isolated (hb : Branch p u W) (h : On p t.leafSet t) (hu : u ∉ t.leafSet)
    {x : α} (hx : x ∈ t.leafSet) (hw : x ∈ W) : t.leafSet ⊆ W := by
  intro y hy
  obtain ⟨path⟩ := connected_support h.2.1 h.2.2 ⟨x, hx⟩ ⟨y, hy⟩
  suffices stay : ∀ {a b : (t.leafSet : Set α)},
      ((queryGraph p).induce (t.leafSet : Set α)).Walk a b → a.val ∈ W → b.val ∈ W from stay path hw
  intro a b w
  induction w with
  | nil => exact id
  | @cons a b c e _ ih =>
    intro ha
    exact ih (by_contra fun hn => hu ((hb.boundary a ha b e.2 hn) ▸ b.property))

/-- A connected off-core subplan belongs to a single anchor and is contained
in one of its maximal atoms. No assumption on the plan shape is needed. -/
theorem off_core_atom (h : Layout p K wing) (ht : IsValidPlan p t)
    {s : JoinTree α} (hs : Subtree s t) (hoff : Disjoint s.leafSet K) :
    ∃ u ∈ K, ∃ a ∈ atoms u (wing u) t, Subtree s a := by
  obtain ⟨x, hx⟩ := leafSet_nonempty s
  obtain ⟨u, hu, hw⟩ := h.cover x (Finset.disjoint_left.mp hoff hx)
  have hon : On p s.leafSet s := ⟨rfl, subtree_nodup hs ht.1.1, subtree_noCrossProducts hs ht.2⟩
  exact ⟨u, hu, below_atom hs (isolated (h.boundary u hu) hon (Finset.disjoint_right.mp hoff hu) hx hw) u⟩

private theorem sum_axis_charge (h : Layout p K wing) (ht : On p t.leafSet t) :
    (∑ u ∈ K, if t.leafSet ⊆ wing u then p.card t.leafSet else 0) +
      (outside p Kᶜ).card t.leafSet = p.card t.leafSet := by
  obtain ⟨x, hx⟩ := leafSet_nonempty t
  by_cases hoff : t.leafSet ⊆ Kᶜ
  · obtain ⟨u, hu, hw⟩ := h.cover x (Finset.mem_compl.mp (hoff hx))
    have hno : u ∉ t.leafSet := fun hm => Finset.mem_compl.mp (hoff hm) hu
    have hsub := isolated (h.boundary u hu) ht hno hx hw
    rw [Finset.sum_eq_single_of_mem u hu]
    · simp [outside, hoff, hsub]
    · intro v hv hne
      exact ite_eq_right (fun hs => Finset.disjoint_left.mp (h.apart v hv u hu hne) (hs hx) hw)
  · rw [Finset.sum_eq_zero]
    · simp [outside, hoff]
    · intro v hv
      exact ite_eq_right (fun hs => hoff (Finset.subset_compl_iff_disjoint_right.mpr
        ((h.off v hv).mono_left hs)))

private theorem bill_join (p : Problem α) (u : α) (W : Finset α) (l r : JoinTree α) :
    bill p (atoms u W (l.join r)) = (if (l.join r).leafSet ⊆ W then p.card (l.join r).leafSet else 0) +
      bill p (atoms u W l) + bill p (atoms u W r) := by
  have h := atom_cost_split p u W (l.join r)
  rw [COut, COut] at h
  have e : (outside p W).card (l.join r).leafSet =
      if (l.join r).leafSet ⊆ W then 0 else p.card (l.join r).leafSet := rfl
  rw [e] at h
  split <;> rename_i hh <;> simp only [hh, ↓reduceIte] at h <;>
    linarith [atom_cost_split p u W l, atom_cost_split p u W r]

/-- Simultaneous accounting: the remaining joins are exactly those with at
least one core vertex. Each off-core join is charged to exactly one axis. -/
theorem all_axis_cost_split (h : Layout p K wing) (ht : On p S t) :
    COut p t = (∑ u ∈ K, bill p (atoms u (wing u) t)) + COut (outside p Kᶜ) t := by
  induction t generalizing S with
  | leaf x =>
    have he (u : α) : bill p (atoms u (wing u) (.leaf x)) = 0 := by
      rw [atoms]; split <;> simp [bill]
    simp [he]
  | join l r ihl ihr =>
    obtain ⟨hl, hr, _⟩ := joinChildren ht
    simp only [bill_join, Finset.sum_add_distrib]
    rw [COut, COut]
    linarith [ihl hl, ihr hr, sum_axis_charge h (t := l.join r) ⟨rfl, ht.2⟩]

/-- Any lower estimate B for the bill of this partition is safe for pruning. -/
theorem partition_rejection (hn : ∀ X, 0 ≤ p.card X) (h : Layout p K wing) (hu : u ∈ K)
    {L U B : Rat} (hr : Reservation p K L) (ht : IsValidPlan p t) (hnon : 2 ≤ Fintype.card α)
    (hb : B ≤ bill p (atoms u (wing u) t)) (cut : U - p.card Finset.univ ≤ L + B) : U ≤ COut p t := by
  linarith [reserved_bill_le hn (h.off u hu) u h.core hr ht hnon]

/-! ## Affine jobs on a cyclic graph
An external job records the preceding external support, not just one
arbitrarily chosen crossing. Thus all crossing factors on a core cut survive. -/

private noncomputable def cut (p : Problem α) (S A : Finset α) : Finset (Finset α) := by
  classical
  exact (queryEdges p).filter (fun e => ∃ x ∈ S, ∃ y ∈ A, e = {x, y})

private theorem mem_cut {A e : Finset α} : e ∈ cut p S A ↔
    e ∈ queryEdges p ∧ ∃ x ∈ S, ∃ y ∈ A, e = {x, y} := by classical simp only [cut, Finset.mem_filter]

private theorem cut_adj {x y : α} (h : {x, y} ∈ queryEdges p) : (queryGraph p).Adj x y := by
  obtain ⟨a, b, hab, e, eq⟩ := mem_queryEdges.mp h
  have hxy : x ≠ y := by
    intro he; subst y
    have hc := queryEdges_card h
    simp at hc
  have hx : x = a ∨ x = b := by simpa using (show x ∈ ({a, b} : Finset α) by rw [← eq]; simp)
  have hy : y = a ∨ y = b := by simpa using (show y ∈ ({a, b} : Finset α) by rw [← eq]; simp)
  refine ⟨hxy, ?_⟩
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first | contradiction | exact e | exact e.symm

private theorem edges_split (p : Problem α) (S A : Finset α) :
    edgesIn (queryEdges p) (S ∪ A) =
      edgesIn (queryEdges p) S ∪ edgesIn (queryEdges p) A ∪ cut p S A := by
  ext e
  simp only [Finset.mem_union, mem_cut, edgesIn, Finset.mem_filter]
  constructor
  · rintro ⟨he, h⟩
    obtain ⟨x, y, _, _, rfl⟩ := mem_queryEdges.mp he
    obtain ⟨hx, hy⟩ := Finset.insert_subset_iff.mp h
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp (Finset.singleton_subset_iff.mp hy) with hy | hy
    · exact .inl (.inl ⟨he, by simp [Finset.insert_subset_iff, hx, hy]⟩)
    · exact .inr ⟨he, x, hx, y, hy, rfl⟩
    · exact .inr ⟨he, y, hy, x, hx, Finset.pair_comm _ _⟩
    · exact .inl (.inr ⟨he, by simp [Finset.insert_subset_iff, hx, hy]⟩)
  · rintro ((⟨he, hs⟩ | ⟨he, ha⟩) | ⟨he, x, hx, y, hy, rfl⟩)
    · exact ⟨he, hs.trans Finset.subset_union_left⟩
    · exact ⟨he, ha.trans Finset.subset_union_right⟩
    · exact ⟨he, by simp [Finset.insert_subset_iff, hx, hy]⟩

private theorem raw_step (d : Factors p) {A : Finset α} (hd : Disjoint S A) :
    d.raw (S ∪ A) = d.raw S * (d.raw A * ∏ e ∈ cut p S A, d.edge e) := by
  have hdis : Disjoint (edgesIn (queryEdges p) S ∪ edgesIn (queryEdges p) A) (cut p S A) := by
    rw [Finset.disjoint_left]
    intro e he hf
    obtain ⟨_, x, hx, y, hy, rfl⟩ := mem_cut.mp hf
    rcases Finset.mem_union.mp he with h | h
    · exact Finset.disjoint_right.mp hd hy ((Finset.mem_filter.mp h).2 (by simp))
    · exact Finset.disjoint_left.mp hd hx ((Finset.mem_filter.mp h).2 (by simp))
  unfold Factors.raw
  rw [edges_split p S A, Finset.prod_union hdis, Finset.prod_union hd,
    Finset.prod_union (edgesIn_disjoint (fun _ hh => (queryEdges_card hh).ge) hd)]
  ring

private theorem wing_cut (h : Layout p K wing) (hu : u ∈ K) {a : Frame p}
    (ha : a.child ∈ wing u) (hs : On p S t) (hd : Disjoint S a.tree.leafSet)
    (hp : a.parent ∈ S) : cut p S a.tree.leafSet = {{a.parent, a.child}} := by
  have hc : Connected p S := by rw [← hs.1]; exact connected_support hs.2.1 hs.2.2
  have hg := connected_support a.legal.2.1 a.legal.2.2
  have hb := h.bridge u hu _ _ ha a.link
  ext e
  rw [Finset.mem_singleton, mem_cut]
  constructor
  · rintro ⟨he, x, hx, y, hy, rfl⟩
    have reachParent := reachable_delete_of_induce_connected (x := a.parent) (y := a.child) hc
      (fun z => Finset.disjoint_right.mp hd a.inside z.2) hp hx
    have reachChild := reachable_delete_of_induce_connected (x := a.parent) (y := a.child) hg
      (fun z => a.outside z.1) a.inside hy
    have eq : s(x, y) = s(a.parent, a.child) := by
      by_contra hn
      have adj : ((queryGraph p).deleteEdges {s(a.parent, a.child)}).Adj x y := by
        simpa using And.intro (cut_adj he) hn
      exact SimpleGraph.isBridge_iff.mp hb (reachParent.trans (adj.reachable.trans reachChild.symm))
    rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Finset.pair_comm]
  · rintro rfl
    exact ⟨mem_queryEdges.mpr ⟨_, _, a.link.ne, a.link.2, rfl⟩, _, hp, _, a.inside, rfl⟩

private theorem foreign_cut (hb : Branch p u W) {a : Frame p} (ha : a.child ∉ W)
    (hu : u ∉ a.tree.leafSet) : cut p S a.tree.leafSet = cut p (S \ W) a.tree.leafSet := by
  ext e
  rw [mem_cut, mem_cut]
  constructor
  · rintro ⟨he, x, hx, y, hy, rfl⟩
    have hyw : y ∉ W := fun hw => ha (isolated hb a.legal hu hy hw a.inside)
    have hxw : x ∉ W := fun hw => hu ((hb.boundary x hw y (cut_adj he).2 hyw) ▸ hy)
    exact ⟨he, x, Finset.mem_sdiff.mpr ⟨hx, hxw⟩, y, hy, rfl⟩
  · rintro ⟨he, x, hx, y, hy, rfl⟩
    exact ⟨he, x, (Finset.mem_sdiff.mp hx).1, y, hy, rfl⟩

/-- One actual sibling and the context of earlier foreign siblings. For a
wing atom the context field is empty: its unique edge determines the price. -/
structure Job (p : Problem α) where
  frame : Frame p
  context : Finset α

namespace Job

/-- The selected color in the two-color ASI normalization. -/
def localJob (W : Finset α) (a : Job p) := heavy W a.frame

/-- A prerequisite is the operand supplying the crossing parent. -/
def needs (a b : Job p) := a.frame.needs b.frame

/-- The ASI multiplier uses every predicate crossing an external cut. -/
noncomputable def rate (d : Factors p) (W : Finset α) (a : Job p) : Rat :=
  if a.localJob W then a.frame.factor d else
    d.raw a.frame.tree.leafSet * ∏ e ∈ cut p a.context a.frame.tree.leafSet, d.edge e

private theorem rate_nn (d : Factors p) (W : Finset α) (a : Job p) : 0 ≤ a.rate d W := by
  unfold rate; split
  · exact a.frame.factor_nn _
  · exact mul_nonneg (d.raw_nn _) (Finset.prod_nonneg (fun e h => d.edge_nn e (mem_cut.mp h).1))

/-- Affine operation on the current charge, excluding the fixed side bill. -/
noncomputable def op (d : Factors p) (W : Finset α) (a : Job p) : SpineOp :=
  atomicOp (a.rate d W) (a.rate_nn d W)

end Job

private def tag (W : Finset α) : Finset α → List (Frame p) → List (Job p)
  | _, [] => []
  | A, a :: xs => if heavy W a then ⟨a, ∅⟩ :: tag W A xs
    else ⟨a, A⟩ :: tag W (A ∪ a.tree.leafSet) xs

/-- Verify a foreign trace against its successive external context masks. -/
def scanned : Finset α → List (Job p) → Prop
  | _, [] => True
  | S, a :: xs => a.context = S ∧ scanned (S ∪ a.frame.tree.leafSet) xs

private theorem tagged (W A : Finset α) (xs : List (Frame p)) :
    (tag W A xs).map Job.frame = xs ∧
    scanned A ((tag W A xs).filter (fun a => !a.localJob W)) := by
  induction xs generalizing A with
  | nil => simp [tag, scanned]
  | cons a xs ih =>
    rw [tag]; split <;> rename_i h
    · simp [Job.localJob, h, ih]; exact (ih _).2
    · simp [Job.localJob, h, scanned, ih]; exact (ih _).2

variable {xs ys : List (Job p)} {d : Factors p}

/-- Materialize the scheduled sibling joins over an arbitrary seed. -/
def runJobs (s : JoinTree α) (xs : List (Job p)) := assemble s (xs.map Job.frame)

private theorem run_mem {x : α} : x ∈ (runJobs t xs).leafSet ↔
    x ∈ t.leafSet ∨ ∃ a ∈ xs, x ∈ a.frame.tree.leafSet := by
  simp only [runJobs, mem_assemble, List.mem_map]; grind

private theorem run_leaves (t : JoinTree α) (xs : List (Job p)) :
    (runJobs t xs).leaves = t.leaves ++ xs.flatMap (fun a => a.frame.tree.leaves) := by
  simp [runJobs, leaves_assemble, List.flatMap_map]

private theorem unique_jobs (hn : (runJobs (.leaf u) xs).leaves.Nodup) :
    (∀ a ∈ xs, u ∉ a.frame.tree.leafSet) ∧ xs.Nodup ∧
    ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, a.needs b → a.needs c → b = c := by
  rw [run_leaves, leaves_leaf, List.nodup_append] at hn
  refine ⟨?_, ?_⟩
  · intro a ha hu
    exact hn.2.2 u (by simp) u (List.mem_flatMap.mpr ⟨a, ha, by simpa [leafSet] using hu⟩) rfl
  have hd : xs.Pairwise (fun a b => Disjoint a.frame.tree.leafSet b.frame.tree.leafSet) := by
    refine (List.nodup_flatMap.mp hn.2.1).2.imp ?_
    intro a b h
    change List.Disjoint a.frame.tree.leaves b.frame.tree.leaves at h
    simpa [Finset.disjoint_left, leafSet, List.disjoint_left] using h
  refine ⟨hd.imp ?_, ?_⟩
  · rintro a b h rfl; exact Finset.disjoint_left.mp h a.frame.inside a.frame.inside
  · let : Std.Symm (fun a b : Job p => Disjoint a.frame.tree.leafSet b.frame.tree.leafSet) :=
      ⟨fun _ _ h => h.symm⟩
    intro a _ b hb c hc hab hac
    exact by_contra fun e => Finset.disjoint_left.mp (hd.forall hb hc e) hab hac

private theorem colors (hb : Branch p u W) (hn : (runJobs (.leaf u) xs).leaves.Nodup) :
    ∀ a ∈ xs, ∀ b ∈ xs, a.needs b → a.localJob W = b.localJob W := by
  have hu := (unique_jobs hn).1
  intro a ha b hba hab
  change a.frame.parent ∈ b.frame.tree.leafSet at hab
  apply Bool.eq_iff_iff.mpr
  simp only [Job.localJob, heavy, decide_eq_true_eq]
  have hc : a.frame.parent ∈ W ↔ b.frame.child ∈ W :=
    ⟨fun h => isolated hb b.frame.legal (hu b hba) hab h b.frame.inside,
     fun h => isolated hb b.frame.legal (hu b hba) b.frame.inside h hab⟩
  rw [← hc]
  exact ⟨fun h => by_contra fun he => hu b hba ((hb.boundary _ h _ a.frame.link.2.symm he) ▸ hab),
    fun h => by_contra fun he => hu a ha ((hb.boundary _ h _ a.frame.link.2 he) ▸ a.frame.inside)⟩

/-- Only connected products containing the anchor must escape clamping. -/
def Free (d : Factors p) (u : α) : Prop :=
  ∀ A, Connected p A → u ∈ A → d.floor ≤ d.raw A

private theorem free_card (hf : Free d u) (hs : On p t.leafSet t) (hu : u ∈ t.leafSet) :
    p.card t.leafSet = d.raw t.leafSet := by
  rw [d.card_eq, max_eq_right (hf _ (connected_support hs.2.1 hs.2.2) hu)]

private theorem one_step (h : Layout p K wing) (hu : u ∈ K) (hf : Free d u)
    (hs : On p t.leafSet t) (hm : u ∈ t.leafSet) (a : Job p)
    (hp : a.frame.parent ∈ t.leafSet) (hn : (t.join a.frame.tree).leaves.Nodup)
    (hc : scanned (t.leafSet \ wing u) ((a :: xs).filter (fun b => !b.localJob (wing u)))) :
    let z := t.join a.frame.tree
    On p z.leafSet z ∧ p.card z.leafSet = p.card t.leafSet * a.rate d (wing u) ∧
      scanned (z.leafSet \ wing u) (xs.filter (fun b => !b.localJob (wing u))) := by
  have hj : On p (t.join a.frame.tree).leafSet (t.join a.frame.tree) :=
    ⟨rfl, hn, ⟨_, hp, _, a.frame.inside, a.frame.link.2⟩, hs.2.2, a.frame.legal.2.2⟩
  have hd := children_leafSets_disjoint _ _ hn
  have hb := h.boundary u hu
  have hno := Finset.disjoint_left.mp hd hm
  refine ⟨hj, ?_⟩
  rw [free_card hf hj (by simp [hm]), free_card hf hs hm, leafSet_join, raw_step d hd]
  by_cases ha : a.localJob (wing u) = true
  · have hh : a.frame.child ∈ wing u := of_decide_eq_true ha
    have hw := isolated hb a.frame.legal hno a.frame.inside hh
    have eq : (t.leafSet ∪ a.frame.tree.leafSet) \ wing u = t.leafSet \ wing u := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; grind
    rw [wing_cut h hu (a := a.frame) hh hs hd hp, Finset.prod_singleton, Job.rate, ite_eq_left ha, eq]
    exact ⟨rfl, by simpa [ha] using hc⟩
  · have hh : a.frame.child ∉ wing u := fun hmem => ha (decide_eq_true hmem)
    have hw : Disjoint a.frame.tree.leafSet (wing u) := Finset.disjoint_left.mpr
      (fun _ hx hw => hh (isolated hb a.frame.legal hno hx hw a.frame.inside))
    have eq : (t.leafSet ∪ a.frame.tree.leafSet) \ wing u =
        t.leafSet \ wing u ∪ a.frame.tree.leafSet := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      have : x ∈ a.frame.tree.leafSet → x ∉ wing u := fun hx => Finset.disjoint_left.mp hw hx
      tauto
    simp [ha, scanned] at hc
    rw [foreign_cut hb (a := a.frame) hh hno, Job.rate, ite_eq_right ha, hc.1, eq]
    exact ⟨rfl, hc.2⟩

/-- Given an ordered schedule, membership, disjointness and the foreign scan
suffice to construct all legal joins and recover the exact affine side bill. -/
private theorem realize_jobs (h : Layout p K wing) (hu : u ∈ K) (hf : Free d u)
    (hs : On p t.leafSet t) (hm : u ∈ t.leafSet)
    (ho : xs.Pairwise (fun a b => ¬a.needs b)) (hn : (runJobs t xs).leaves.Nodup)
    (hp : ∀ a ∈ xs, a.frame.parent ∈ (runJobs t xs).leafSet)
    (hc : scanned (t.leafSet \ wing u) (xs.filter (fun b => !b.localJob (wing u)))) :
    NoCrossProducts p (runJobs t xs) ∧
    COut p (runJobs t xs) = COut p t + (p.card t.leafSet * coefficient (Job.op d (wing u)) xs +
      (xs.map (fun a => COut p a.frame.tree)).sum) := by
  induction xs generalizing t with
  | nil =>
    refine ⟨hs.2.2, ?_⟩
    change COut p t = COut p t + (p.card t.leafSet * 0 + 0); ring
  | cons a xs ih =>
    obtain ⟨ha, ho⟩ := List.pairwise_cons.mp ho
    have hpar : a.frame.parent ∈ t.leafSet := by
      rcases run_mem.mp (hp a List.mem_cons_self) with h | ⟨b, hb, hb'⟩
      · exact h
      rcases List.mem_cons.mp hb with rfl | hb
      · exact (b.frame.outside hb').elim
      · exact (ha b hb hb').elim
    change (runJobs (t.join a.frame.tree) xs).leaves.Nodup at hn
    have hnd := hn
    rw [run_leaves] at hnd
    obtain ⟨hj, he, hc'⟩ := one_step h hu hf hs hm a hpar (List.nodup_append.mp hnd).1 hc
    obtain ⟨hv, hv'⟩ := ih hj (by simp [hm]) ho hn (fun b hb => hp b (List.mem_cons_of_mem _ hb)) hc'
    refine ⟨hv, ?_⟩
    have cc : coefficient (Job.op d (wing u)) (a :: xs) = a.rate d (wing u) +
        a.rate d (wing u) * coefficient (Job.op d (wing u)) xs := rfl
    change COut p (runJobs (t.join a.frame.tree) xs) = _
    rw [hv', COut, he, cc, List.map_cons, List.sum_cons]; ring

/-- An annotated source schedule. The external contexts can be checked in
one pass on the foreign subsequence, independently of local interleavings. -/
structure Schedule (u : α) (W : Finset α) (xs : List (Job p)) : Prop where
  valid : IsValidPlan p (runJobs (.leaf u) xs)
  order : xs.Pairwise (fun a b => ¬a.needs b)
  scan : scanned ({u} \ W) (xs.filter (fun b => !b.localJob W))

private theorem schedule_cost (h : Layout p K wing) (hu : u ∈ K) (hf : Free d u)
    (hn : (runJobs (.leaf u) xs).leaves.Nodup) (he : (runJobs (.leaf u) xs).leafSet = Finset.univ)
    (ho : xs.Pairwise (fun a b => ¬a.needs b))
    (hc : scanned ({u} \ wing u) (xs.filter (fun b => !b.localJob (wing u)))) :
    Schedule u (wing u) xs ∧
      COut p (runJobs (.leaf u) xs) = p.card {u} * coefficient (Job.op d (wing u)) xs +
        (xs.map (fun a => COut p a.frame.tree)).sum := by
  obtain ⟨hv, hv'⟩ := realize_jobs h hu hf (t := .leaf u) ⟨rfl, by simp, trivial⟩ (by simp) ho hn
    (by simp [he]) (by simpa only [leafSet_leaf] using hc)
  exact ⟨⟨⟨⟨hn, he⟩, hv⟩, ho, hc⟩, by simpa using hv'⟩

/-- ASI exchanges keep the actual side plans. As long as they preserve their
foreign order and respect parent edges, decreasing the affine coefficient
decreases the full root-inclusive objective weakly, even with core chords. -/
theorem affine_exchange (h : Layout p K wing) (hu : u ∈ K) (hf : Free d u)
    (hs : Schedule u (wing u) xs) (hp : ys.Perm xs)
    (ho : ys.Pairwise (fun a b => ¬a.needs b))
    (he : ys.filter (fun a => !a.localJob (wing u)) = xs.filter (fun a => !a.localJob (wing u)))
    (hc : coefficient (Job.op d (wing u)) ys ≤ coefficient (Job.op d (wing u)) xs) :
    Schedule u (wing u) ys ∧ COut p (runJobs (.leaf u) ys) ≤ COut p (runJobs (.leaf u) xs) := by
  have hn : (runJobs (.leaf u) ys).leaves.Nodup := by
    rw [run_leaves]
    exact ((hp.flatMap_right _).append_left _).nodup_iff.mpr (by rw [← run_leaves]; exact hs.valid.1.1)
  have hfull : (runJobs (.leaf u) ys).leafSet = Finset.univ := by
    rw [← hs.valid.1.2]
    ext; simp only [run_mem, hp.mem_iff]
  obtain ⟨hv, hy⟩ := schedule_cost h hu hf hn hfull ho (by rw [he]; exact hs.scan)
  have hx := (schedule_cost h hu hf hs.valid.1.1 hs.valid.1.2 hs.order hs.scan).2
  refine ⟨hv, ?_⟩
  rw [hy, hx, (hp.map (fun a => COut p a.frame.tree)).sum_eq]
  exact add_le_add (mul_le_mul_of_nonneg_left hc (d.card_nn _)) le_rfl

/-- Rank-normal chains consist of ASI-pooled, increasing-rank blocks. -/
def Ranked (d : Factors p) (W : Finset α) (bs : List (List (Job p))) : Prop :=
  bs.Pairwise (IK.Before (Job.op d W)) ∧ ∀ b ∈ bs, IK.Block (Job.op d W) Job.needs b

/-- One chain works for every feasible schedule with this partition of
annotated operands, regardless of the identity or order of its external joins. -/
theorem uniform_partition_chain (h : Layout p K wing) (hu : u ∈ K) (hf : Free d u)
    (hs : Schedule u (wing u) xs) :
    ∃ bs, Ranked d (wing u) bs ∧ ∀ zs : List (Job p), Schedule u (wing u) zs →
      (zs.filter (Job.localJob (wing u))).Perm (xs.filter (Job.localJob (wing u))) →
      ∃ ys, Schedule u (wing u) ys ∧ ys.Perm zs ∧
        ys.filter (fun a => !a.localJob (wing u)) = zs.filter (fun a => !a.localJob (wing u)) ∧
        bs.flatten = ys.filter (Job.localJob (wing u)) ∧ (∀ b ∈ bs, ∃ l r, ys = l ++ b ++ r) ∧
        COut p (runJobs (.leaf u) ys) ≤ COut p (runJobs (.leaf u) zs) := by
  obtain ⟨_, hn, huniq⟩ := unique_jobs hs.valid.1.1
  obtain ⟨bs, hall⟩ := IK.normalizeUniform (Job.op d (wing u)) (Job.localJob (wing u)) Job.needs xs hn huniq
  refine ⟨bs, ?_, ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, ho, hb⟩ :=
      hall xs (.refl _) hs.order (colors (h.boundary u hu) hs.valid.1.1)
    exact ⟨ho, fun b h => (hb b h).1⟩
  · intro zs hz hperm
    obtain ⟨ys, hp, ho, he, hc, hflat, _, _, hb⟩ :=
      hall zs hperm hz.order (colors (h.boundary u hu) hz.valid.1.1)
    obtain ⟨hys, hcost⟩ := affine_exchange h hu hf hz hp ho he hc
    exact ⟨ys, hys, hp, he, hflat, fun b h => (hb b h).2, hcost⟩

/-! ## Simultaneous projections
At another anchor the local jobs contribute no atoms; removing them leaves
exactly the old foreign list. This is stronger than preserving its bill. -/

private theorem other_empty (hb : Branch p v W) (ht : On p t.leafSet t)
    (hv : v ∉ t.leafSet) {x : α} (hx : x ∈ t.leafSet) (hw : x ∉ W) : atoms v W t = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a ha
  obtain ⟨hs, hsW⟩ := atom_mem ha
  obtain ⟨y, hy⟩ := leafSet_nonempty a
  exact hw (isolated hb ht hv (sub_support hs hy) (hsW hy) hx)

private theorem spine_atoms (hb : Branch p v W) (hu : u ∉ W)
    (ht : On p t.leafSet t) (hm : u ∈ t.leafSet) :
    atoms v W t = (siblings u t).flatMap (atoms v W) := by
  induction t with
  | leaf x =>
    obtain rfl : u = x := by simpa using hm
    simp [atoms, hu, siblings]
  | join l r ihl ihr =>
    obtain ⟨hl, hr, hc⟩ := joinChildren ht
    rw [leafSet_join] at hm
    rw [atoms, ite_eq_right (fun hs => hu (hs hm)), siblings]
    by_cases h : u ∈ l.leafSet
    · rw [ite_eq_left h, List.flatMap_append, ← ihl hl h, List.flatMap_singleton]
      split
      · rfl
      · rename_i hn; simp [other_empty hb hl hn h hu]
    · have h' := (Finset.mem_union.mp hm).resolve_left h
      rw [ite_eq_right h, List.flatMap_append, ← ihr hr h', List.flatMap_singleton]
      split
      · rename_i hv; simp [other_empty hb hr (Finset.disjoint_left.mp hc.2.1 hv) h' hu]
      · rfl

private theorem run_siblings (u : α) (xs : List (Job p)) :
    siblings u (runJobs (.leaf u) xs) = xs.map (fun a => a.frame.tree) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs a ih =>
    have hu : u ∈ (runJobs (.leaf u) xs).leafSet := run_mem.mpr (.inl (by simp))
    have e : runJobs (.leaf u) (xs ++ [a]) = (runJobs (.leaf u) xs).join a.frame.tree := by
      simp [runJobs, assemble_append]
    rw [e, siblings, ite_eq_left hu, ih, List.map_append]; rfl

private theorem schedule_atoms (hs : Schedule u W xs) (hb : Branch p v S) (hu : u ∉ S) :
    atoms v S (runJobs (.leaf u) xs) = xs.flatMap (fun a => atoms v S a.frame.tree) := by
  have ht := hs.valid
  rw [spine_atoms hb hu ⟨rfl, ht.1.1, ht.2⟩ (by simp [ht.1.2]), run_siblings, List.flatMap_map]

private theorem selected_atoms (hs : Schedule u W xs) (hb : Branch p u W) :
    atoms u W (runJobs (.leaf u) xs) = (xs.filter (Job.localJob W)).map (fun a => a.frame.tree) := by
  rw [schedule_atoms hs hb hb.outside]
  have hn := (unique_jobs hs.valid.1.1).1
  clear hs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have hno := hn a List.mem_cons_self
    rw [List.flatMap_cons, ih (fun b h => hn b (List.mem_cons_of_mem _ h))]
    by_cases ha : a.localJob W = true
    · have hh : a.frame.child ∈ W := of_decide_eq_true ha
      rw [whole u (isolated hb a.frame.legal hno a.frame.inside hh)]; simp [ha]
    · have hh : a.frame.child ∉ W := fun hw => ha (decide_eq_true hw)
      simp [ha, other_empty hb a.frame.legal hno a.frame.inside hh]

private theorem foreign_atoms (h : Layout p K wing) (hu : u ∈ K) (hv : v ∈ K) (hne : u ≠ v)
    (hs : Schedule u (wing u) xs) :
    atoms v (wing v) (runJobs (.leaf u) xs) =
      (xs.filter (fun a => !a.localJob (wing u))).flatMap (fun a => atoms v (wing v) a.frame.tree) := by
  rw [schedule_atoms hs (h.boundary v hv) (Finset.disjoint_right.mp (h.off v hv) hu)]
  have hn := (unique_jobs hs.valid.1.1).1
  clear hs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons, ih (fun b hh => hn b (List.mem_cons_of_mem _ hh))]
    by_cases ha : a.localJob (wing u) = true
    · have hh : a.frame.child ∈ wing u := of_decide_eq_true ha
      have hw := isolated (h.boundary u hu) a.frame.legal (hn a List.mem_cons_self) a.frame.inside hh
      have hno : v ∉ a.frame.tree.leafSet := fun hm => Finset.disjoint_left.mp (h.off u hu) (hw hm) hv
      simp [ha, other_empty (h.boundary v hv) a.frame.legal hno a.frame.inside
        (Finset.disjoint_left.mp (h.apart u hu v hv hne) hh)]
    · simp [ha]

private theorem decompose_plan (h : Layout p K wing) (hu : u ∈ K) (ht : IsValidPlan p t) :
    ∃ xs : List (Job p), Schedule u (wing u) xs ∧ COut p (runJobs (.leaf u) xs) = COut p t ∧
      ∀ v ∈ K, atoms v (wing v) (runJobs (.leaf u) xs) = atoms v (wing v) t := by
  obtain ⟨fs, ho, _, hv, hc, _, he⟩ := decompose (on_univ_iff_valid.mpr ht) (Finset.mem_univ u)
  let xs := tag (wing u) ({u} \ wing u) fs
  obtain ⟨hf, hs⟩ := tagged (wing u) ({u} \ wing u) fs
  have hr : runJobs (.leaf u) xs = assemble (.leaf u) fs := by rw [runJobs, show xs.map Job.frame = fs from hf]
  have hv' : Schedule u (wing u) xs := by
    refine ⟨hr.symm ▸ on_univ_iff_valid.mp hv, ?_, hs⟩
    rw [← hf, Ordered, List.pairwise_map] at ho
    exact ho
  refine ⟨xs, hv', hr ▸ hc, fun v hvm => ?_⟩
  have hno := Finset.disjoint_right.mp (h.off v hvm) hu
  rw [schedule_atoms hv' (h.boundary v hvm) hno,
    spine_atoms (h.boundary v hvm) hno ⟨rfl, ht.1.1, ht.2⟩ (by simp [ht.1.2]), ← he, ← hf]
  simp only [List.flatMap_map]; rfl

/-- A rank chain realized by a feasible annotated order. No other axis is
part of its key; blocks are expanded to individual atom steps. -/
def NormalAxis (d : Factors p) (u : α) (W : Finset α) (as : List (JoinTree α)) : Prop :=
  ∃ bs, Ranked d W bs ∧ (∀ a ∈ bs.flatten, a.localJob W = true ∧ a.frame.parent ∈ insert u W) ∧
    bs.flatten.Pairwise (fun a b => ¬a.needs b) ∧ bs.flatten.map (fun a => a.frame.tree) = as

private theorem normalize_one (h : Layout p K wing) (hu : u ∈ K) (hf : Free d u)
    (ht : IsValidPlan p t) :
    ∃ z, IsValidPlan p z ∧ COut p z ≤ COut p t ∧ NormalAxis d u (wing u) (atoms u (wing u) z) ∧
      (atoms u (wing u) z).Perm (atoms u (wing u) t) ∧
      ∀ v ∈ K, u ≠ v → atoms v (wing v) z = atoms v (wing v) t := by
  obtain ⟨xs, hx, hc, he⟩ := decompose_plan h hu ht
  obtain ⟨bs, hr, hall⟩ := uniform_partition_chain h hu hf hx
  obtain ⟨ys, hy, hp, hfore, hflat, _, hcost⟩ := hall xs hx (.refl _)
  refine ⟨_, hy.valid, hcost.trans_eq hc, ?_, ?_, ?_⟩
  · refine ⟨bs, hr, ?_, ?_, ?_⟩
    · rw [hflat]
      intro a ha
      have hh := (List.mem_filter.mp ha).2
      refine ⟨hh, ?_⟩
      by_cases hw : a.frame.parent ∈ wing u
      · exact Finset.mem_insert_of_mem hw
      · exact Finset.mem_insert.mpr (.inl ((h.boundary u hu).boundary _
          (show a.frame.child ∈ wing u from of_decide_eq_true hh) _ a.frame.link.2.symm hw))
    · rw [hflat]; exact hy.order.filter _
    · rw [hflat, selected_atoms hy (h.boundary u hu)]
  · rw [← he u hu, selected_atoms hx (h.boundary u hu), selected_atoms hy (h.boundary u hu)]
    exact (hp.filter _).map _
  · intro v hv hne
    rw [← he v hv, foreign_atoms h hu hv hne hy, foreign_atoms h hu hv hne hx, hfore]

/-- Normalize all anchors in sequence, preserving each partition including
its actual side plans. Only the core and the interleaving may be cyclic. -/
theorem simultaneous_normal_form (h : Layout p K wing) (hf : ∀ u ∈ K, Free d u)
    (ht : IsValidPlan p t) :
    ∃ z, IsValidPlan p z ∧ COut p z ≤ COut p t ∧
      (∀ u ∈ K, (atoms u (wing u) z).Perm (atoms u (wing u) t)) ∧
      ∀ u ∈ K, NormalAxis d u (wing u) (atoms u (wing u) z) := by
  suffices aux : ∀ A ⊆ K, ∃ z, IsValidPlan p z ∧ COut p z ≤ COut p t ∧
      (∀ u ∈ K, (atoms u (wing u) z).Perm (atoms u (wing u) t)) ∧
      ∀ u ∈ A, NormalAxis d u (wing u) (atoms u (wing u) z) from aux K (Finset.Subset.refl _)
  intro A
  induction A using Finset.induction_on with
  | empty => exact fun _ => ⟨t, ht, le_rfl, fun _ _ => .refl _, by simp⟩
  | @insert u A hnot ih =>
    intro hsub
    obtain ⟨hu, ha⟩ := Finset.insert_subset_iff.mp hsub
    obtain ⟨y, hy, hc, hp, hr⟩ := ih ha
    obtain ⟨z, hz, hcost, hn, hperm, he⟩ := normalize_one h hu (hf _ hu) hy
    refine ⟨z, hz, hcost.trans hc, ?_, ?_⟩
    · intro v hv
      by_cases e : u = v
      · subst v; exact hperm.trans (hp u hu)
      · rw [he v hv e]; exact hp v hv
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hn
      · rw [he v (ha hv) (fun e => hnot (e.symm ▸ hv))]; exact hr v hv

/-! ## Mask-indexed union of retained chains -/

/-- Union of operand supports; the only per-axis state remembered by a splice. -/
def mask (as : List (JoinTree α)) : Finset α := (as.flatMap leaves).toFinset

omit [Fintype α] in
private theorem mem_mask {x : α} {as : List (JoinTree α)} :
    x ∈ mask as ↔ ∃ a ∈ as, x ∈ a.leafSet := by simp [mask, leafSet]

omit [Fintype α] in
private theorem atom_mask (u : α) (W : Finset α) (t : JoinTree α) :
    mask (atoms u W t) = t.leafSet ∩ W := by
  ext x
  rw [mem_mask, Finset.mem_inter]
  constructor
  · rintro ⟨a, ha, hx⟩
    exact ⟨sub_support (atom_mem ha).1 hx, (atom_mem ha).2 hx⟩
  · rintro ⟨hx, hw⟩
    obtain ⟨a, ha, hs⟩ := below_atom (leaf_below hx) (W := W) (by simpa using hw) u
    exact ⟨a, ha, sub_support hs (by simp)⟩

/-- A retained partition is a full disjoint wing cover in rank order whose
side bill fits after reserving the mandatory core payment L. -/
structure Retained (d : Factors p) (L U : Rat) (u : α) (W : Finset α)
    (as : List (JoinTree α)) : Prop where
  normal : NormalAxis d u W as
  covers : mask as = W
  disjoint : as.Pairwise (fun a b => Disjoint a.leafSet b.leafSet)
  fits : L + bill p as < U - p.card Finset.univ

/-- One step in the union. The partition witnessing the arc is existential;
the incoming state is just M and need not have used the same partition. -/
def Arc (d : Factors p) (L U : Rat) (u : α) (W M : Finset α) (a : JoinTree α) : Prop :=
  ∃ pre post, mask pre = M ∧ Retained d L U u W (pre ++ a :: post)

variable {L U : Rat} {M : Finset α} {a : JoinTree α}

/-- Every retained arc adds a fresh valid operand via an already-present
parent. In particular its destination mask is strictly larger. -/
theorem arc_sound (ha : Arc d L U u W M a) :
    On p a.leafSet a ∧ a.leafSet ⊆ W ∧ Disjoint M a.leafSet ∧
      HasCrossingEdge p (insert u M) a.leafSet ∧ M.card < (M ∪ a.leafSet).card := by
  obtain ⟨pre, post, rfl, hr⟩ := ha
  have hd : Disjoint (mask pre) a.leafSet := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨b, hb, hbx⟩ := mem_mask.mp hx
    exact Finset.disjoint_left.mp ((List.pairwise_append.mp hr.disjoint).2.2 b hb a List.mem_cons_self) hbx hy
  have hin : a.leafSet ⊆ W := fun x hx => hr.covers ▸ mem_mask.mpr ⟨a, by simp, hx⟩
  obtain ⟨bs, _, hparents, ho, he⟩ := hr.normal
  obtain ⟨xs, rest, heq, hl, hh⟩ := List.map_eq_append_iff.mp he
  obtain ⟨j, ys, rfl, rfl, hy⟩ := List.map_eq_cons_iff.mp hh
  have hp := (hparents j (by rw [heq]; simp)).2
  have hs : j.frame.parent ∈ insert u (mask pre) := by
    rcases Finset.mem_insert.mp hp with he | hw
    · exact Finset.mem_insert.mpr (.inl he)
    · rw [← hr.covers] at hw
      obtain ⟨b, hb, hx⟩ := mem_mask.mp hw
      rcases List.mem_append.mp hb with hb | hb
      · exact Finset.mem_insert_of_mem (mem_mask.mpr ⟨b, hb, hx⟩)
      rcases List.mem_cons.mp hb with rfl | hb
      · exact (j.frame.outside hx).elim
      rw [← hy] at hb
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
      rw [heq] at ho
      exact ((List.pairwise_cons.mp (List.pairwise_append.mp ho).2.1).1 k hk hx).elim
  refine ⟨j.frame.legal, hin, hd, ⟨_, hs, _, j.frame.inside, j.frame.link.2⟩, Finset.card_lt_card ?_⟩
  exact (Finset.ssubset_iff_of_subset Finset.subset_union_left).mpr
    ⟨_, Finset.mem_union_right _ j.frame.inside, Finset.disjoint_right.mp hd j.frame.inside⟩

/-- Core products are keyed by support (equivalently, core and reached masks).
An axis arc is queried only by the intersection with its own wing. -/
inductive Derives (d : Factors p) (K : Finset α) (wing : α → Finset α) (L U : Rat) :
    Finset α → JoinTree α → Prop
  | anchor {u : α} : u ∈ K → Derives d K wing L U {u} (.leaf u)
  | merge {A B : Finset α} {l r : JoinTree α} : Derives d K wing L U A l → Derives d K wing L U B r →
      Disjoint A B → HasCrossingEdge p (A ∩ K) (B ∩ K) →
      Derives d K wing L U (A ∪ B) (.join l r)
  | splice {A : Finset α} {u : α} {l a z : JoinTree α} : Derives d K wing L U A l → u ∈ K → u ∈ A →
      Arc d L U u (wing u) (A ∩ wing u) a → (z = .join l a ∨ z = .join a l) →
      Derives d K wing L U (A ∪ a.leafSet) z

/-- Soundness of arbitrary cross-partition splices, including inside pooled
blocks. Neither a shared partition ID nor a cost premise is required. -/
theorem prefix_dag_sound (hd : Derives d K wing L U S t) : On p S t := by
  induction hd with
  | anchor => exact ⟨by simp, by simp, trivial⟩
  | merge _ _ hdis hc hl hr =>
    obtain ⟨x, hx, y, hy, he⟩ := hc
    exact glue ⟨rfl, hdis, ⟨x, (Finset.mem_inter.mp hx).1, y, (Finset.mem_inter.mp hy).1, he⟩,
      ⟨_, hl⟩, ⟨_, hr⟩⟩ hl hr
  | @splice A u l a z _ _ hu ha he hl =>
    obtain ⟨hon, hsub, hd, ⟨x, hx, y, hy, hxy⟩, _⟩ := arc_sound ha
    have hdis : Disjoint A a.leafSet := Finset.disjoint_left.mpr fun _ h h' =>
      Finset.disjoint_left.mp hd (Finset.mem_inter.mpr ⟨h, hsub h'⟩) h'
    have hx' : x ∈ A := (Finset.insert_subset_iff.mpr ⟨hu, Finset.inter_subset_left⟩) hx
    rcases he with rfl | rfl
    · exact glue ⟨rfl, hdis, ⟨x, hx', y, hy, hxy⟩, ⟨_, hl⟩, ⟨_, hon⟩⟩ hl hon
    · exact glue ⟨Finset.union_comm _ _, hdis.symm, ⟨y, hy, x, hx', hxy.symm⟩, ⟨_, hon⟩, ⟨_, hl⟩⟩ hon hl

private def Reached (d : Factors p) (K : Finset α) (wing : α → Finset α) (L U : Rat)
    (t : JoinTree α) : Prop :=
  ∀ u ∈ K, u ∈ t.leafSet → ∀ pre a post, atoms u (wing u) t = pre ++ a :: post →
    Arc d L U u (wing u) (mask pre) a

private theorem left_atoms (h : Layout p K wing) (hu : u ∈ K) {l r : JoinTree α}
    (hm : u ∈ l.leafSet) :
    atoms u (wing u) (l.join r) = atoms u (wing u) l ++ atoms u (wing u) r := by
  rw [atoms, ite_eq_right (fun hs => (h.boundary u hu).outside (hs (Finset.mem_union_left _ hm))),
    ite_eq_left hm]

private theorem right_atoms (h : Layout p K wing) (hu : u ∈ K) {l r : JoinTree α}
    (hd : Disjoint l.leafSet r.leafSet) (hm : u ∈ r.leafSet) :
    atoms u (wing u) (l.join r) = atoms u (wing u) r ++ atoms u (wing u) l := by
  rw [atoms, ite_eq_right (fun hs => (h.boundary u hu).outside (hs (Finset.mem_union_right _ hm))),
    ite_eq_right (Finset.disjoint_right.mp hd hm)]

private theorem contains_anchor (h : Layout p K wing) (hu : u ∈ K) (ht : On p t.leafSet t)
    (hit : (t.leafSet ∩ K).Nonempty) {x : α} (hx : x ∈ t.leafSet) (hm : x ∈ wing u) :
    u ∈ t.leafSet := by
  obtain ⟨y, hy⟩ := hit
  obtain ⟨hyt, hyk⟩ := Finset.mem_inter.mp hy
  exact by_contra fun hn => Finset.disjoint_right.mp (h.off u hu) hyk
    (isolated (h.boundary u hu) ht hn hx hm hyt)

private theorem core_endpoint (h : Layout p K wing) {l r : JoinTree α}
    (hl : On p l.leafSet l) (hr : On p r.leafSet r) (hd : Disjoint l.leafSet r.leafSet)
    (hL : (l.leafSet ∩ K).Nonempty) (hR : (r.leafSet ∩ K).Nonempty)
    {x y : α} (hx : x ∈ l.leafSet) (hy : y ∈ r.leafSet) (he : CrossAdj p x y) : x ∈ K := by
  by_contra hn
  obtain ⟨u, hu, hw⟩ := h.cover x hn
  have hm := contains_anchor h hu hl hL hx hw
  have hno := Finset.disjoint_left.mp hd hm
  have hyw : y ∉ wing u := fun hmem => hno (contains_anchor h hu hr hR hy hmem)
  exact hno (((h.boundary u hu).boundary _ hw _ he hyw) ▸ hy)

private theorem splice_reached (h : Layout p K wing) {l r z : JoinTree α}
    (hl : On p l.leafSet l) (hr : On p r.leafSet r)
    (hL : (l.leafSet ∩ K).Nonempty) (hR : ¬ (r.leafSet ∩ K).Nonempty)
    (hc : HasCrossingEdge p l.leafSet r.leafSet) (hd : Derives d K wing L U l.leafSet l)
    (he : z = l.join r ∨ z = r.join l) (hz : Reached d K wing L U z)
    (ha : ∀ u ∈ K, u ∈ l.leafSet → atoms u (wing u) z = atoms u (wing u) l ++ atoms u (wing u) r) :
    Derives d K wing L U (l.leafSet ∪ r.leafSet) z := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hc
  obtain ⟨u, hu, hw⟩ := h.cover y (fun h => hR ⟨_, Finset.mem_inter.mpr ⟨hy, h⟩⟩)
  have hno : u ∉ r.leafSet := fun hm => hR ⟨_, Finset.mem_inter.mpr ⟨hm, hu⟩⟩
  have hs := isolated (h.boundary u hu) hr hno hy hw
  have hm : u ∈ l.leafSet := by
    by_cases hmem : x ∈ wing u
    · exact contains_anchor h hu hl hL hx hmem
    · exact ((h.boundary u hu).boundary _ hw _ hxy.symm hmem) ▸ hx
  have hu' : u ∈ z.leafSet := by rcases he with rfl | rfl <;> simp [hm]
  refine .splice hd hu hm ?_ he
  rw [← atom_mask u (wing u) l]
  exact hz u hu hu' _ r [] (by rw [ha u hu hm, whole u hs])

private theorem derive_reached (h : Layout p K wing) (ht : On p t.leafSet t)
    (hit : (t.leafSet ∩ K).Nonempty) (hz : Reached d K wing L U t) :
    Derives d K wing L U t.leafSet t := by
  induction t with
  | leaf x =>
    obtain ⟨y, hy⟩ := hit
    rw [leafSet_leaf, Finset.mem_inter, Finset.mem_singleton] at hy
    rw [leafSet_leaf]
    exact .anchor (hy.1 ▸ hy.2)
  | join l r ihl ihr =>
    obtain ⟨hl, hr, hc⟩ := joinChildren ht
    have hd := hc.2.1
    have el := fun u hu hm => left_atoms (l := l) (r := r) h (u := u) hu hm
    have er := fun u hu hm => right_atoms h (u := u) hu hd hm
    have zl : Reached d K wing L U l := by
      intro u hu hm pre a post he
      apply hz u hu (by simp [hm]) pre a (post ++ atoms u (wing u) r)
      rw [el u hu hm, he, List.append_assoc, List.cons_append]
    have zr : Reached d K wing L U r := by
      intro u hu hm pre a post he
      apply hz u hu (by simp [hm]) pre a (post ++ atoms u (wing u) l)
      rw [er u hu hm, he, List.append_assoc, List.cons_append]
    rw [leafSet_join]
    by_cases hL : (l.leafSet ∩ K).Nonempty
    · have hdl := ihl hl hL zl
      by_cases hR : (r.leafSet ∩ K).Nonempty
      · refine .merge hdl (ihr hr hR zr) hd ?_
        obtain ⟨x, hx, y, hy, he⟩ := hc.2.2.1
        exact ⟨x, Finset.mem_inter.mpr ⟨hx, core_endpoint h hl hr hd hL hR hx hy he⟩,
          y, Finset.mem_inter.mpr ⟨hy, core_endpoint h hr hl hd.symm hR hL hy hx he.symm⟩, he⟩
      · exact splice_reached h hl hr hL hR hc.2.2.1 hdl (.inl rfl) hz el
    · obtain ⟨x, hx⟩ := hit
      rw [leafSet_join, Finset.mem_inter, Finset.mem_union] at hx
      have hR : (r.leafSet ∩ K).Nonempty := ⟨x, Finset.mem_inter.mpr
        ⟨hx.1.resolve_left (fun hm => hL ⟨x, Finset.mem_inter.mpr ⟨hm, hx.2⟩⟩), hx.2⟩⟩
      obtain ⟨x, hx, y, hy, he⟩ := hc.2.2.1
      rw [Finset.union_comm]
      exact splice_reached h hr hl hR hL ⟨y, hy, x, hx, he.symm⟩ (ihr hr hR zr) (.inr rfl) hz er

/-- Every strict improver has a no-worse simultaneous normal form in the
union DAG. The per-axis bill test is derived, not a coverage assumption. -/
theorem prefix_dag_complete (h : Layout p K wing) (hf : ∀ u ∈ K, Free d u)
    (hr : Reservation p K L) (hn : 2 ≤ Fintype.card α) (ht : IsValidPlan p t) (hc : COut p t < U) :
    ∃ z, Derives d K wing L U Finset.univ z ∧ COut p z ≤ COut p t ∧
      ∀ u ∈ K, (atoms u (wing u) z).Perm (atoms u (wing u) t) ∧
        Retained d L U u (wing u) (atoms u (wing u) z) := by
  obtain ⟨z, hv, hle, hp, hnz⟩ := simultaneous_normal_form h hf ht
  have keep : ∀ u ∈ K, Retained d L U u (wing u) (atoms u (wing u) z) := by
    intro u hu
    refine ⟨hnz u hu, by rw [atom_mask, hv.1.2, Finset.univ_inter], separate_atoms hv.1.1, ?_⟩
    exact (reserved_bill_le d.card_nn (h.off u hu) u h.core hr hv hn).trans_lt (by linarith)
  refine ⟨z, ?_, hle, fun u hu => ⟨hp u hu, keep u hu⟩⟩
  have reached : Reached d K wing L U z := by
    intro u hu _ pre a post he
    exact ⟨pre, post, rfl, he ▸ keep u hu⟩
  have hz := derive_reached h ⟨rfl, hv.1.1, hv.2⟩ (by rw [hv.1.2, Finset.univ_inter]; exact h.core) reached
  rwa [hv.1.2] at hz

/-- Comparing to the original seed handles excluded ties: a valid incumbent
is optimal if no full union-chart derivation is strictly cheaper. -/
theorem prefix_dag_optimal (h : Layout p K wing) (hf : ∀ u ∈ K, Free d u)
    (hr : Reservation p K L) (hn : 2 ≤ Fintype.card α) (hi : IsValidPlan p t)
    (exhausted : ∀ z, Derives d K wing L (COut p t) Finset.univ z → COut p t ≤ COut p z) :
    IsOptimalPlan p t := by
  refine ⟨hi, fun s hs => le_of_not_gt fun hc => ?_⟩
  obtain ⟨z, hz, hcost, _⟩ := prefix_dag_complete h hf hr hn hs hc
  exact (not_le_of_gt hc) ((exhausted z hz).trans hcost)

end JoinOrder.PartitionedWings
