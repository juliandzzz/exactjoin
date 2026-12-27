import JoinOrder.Model
import JoinOrder.Spine
import JoinOrderNext.Wave13.Lock

/-!
# One maintained join tree, many delta sources

A single-source event pays on its internal ancestors, including the root. The
equivalent support table uses the total rate below each join. Probing charges
the changed child, not its sibling. For stars, sorting uses raw multipliers;
the floor is applied once to each output, never propagated as an input.
`Lock` covers the moment and rounding arguments for the contracting spider.
-/

namespace JoinOrder.Wave13.IVM

open JoinTree Spine

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- Reprice the very same query graph by the total incident event rate. -/
def weighted (p : Problem R) (μ : R → ℚ) : Problem R where
  Adj := p.Adj
  card S := (∑ i ∈ S, μ i) * p.card S

def work (p : Problem R) (μ : R → ℚ) := COut (weighted p μ)

theorem weighted_valid_iff (p : Problem R) (μ : R → ℚ) (t : JoinTree R) :
    IsValidPlan (weighted p μ) t ↔ IsValidPlan p t := by
  unfold IsValidPlan
  refine and_congr Iff.rfl ?_
  induction t with
  | leaf i => rfl
  | join l r ihl ihr =>
    rw [NoCrossProducts, NoCrossProducts, ihl, ihr]
    rfl

/-- Per-event volume from one relation, without its frequency. -/
def ancestors (p : Problem R) (i : R) : JoinTree R → ℚ
  | .leaf _ => 0
  | .join l r =>
    (if i ∈ l.leafSet ∪ r.leafSet then p.card (l.leafSet ∪ r.leafSet) else 0) +
      ancestors p i l + ancestors p i r

theorem work_eq_sources (p : Problem R) (μ : R → ℚ) (t : JoinTree R) :
    work p μ t = ∑ i, μ i * ancestors p i t := by
  unfold work
  induction t with
  | leaf i => simp [ancestors]
  | join l r ihl ihr =>
    rw [COut_join, ihl, ihr]
    simp only [ancestors, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      ← Finset.sum_filter, ← Finset.sum_mul]
    have h : Finset.univ.filter (fun i => i ∈ l.leafSet ∪ r.leafSet) =
        l.leafSet ∪ r.leafSet := by ext; simp
    rw [h]; rfl

def probes (p : Problem R) (μ : R → ℚ) : JoinTree R → ℚ
  | .leaf _ => 0
  | .join l r => (weighted p μ).card l.leafSet + (weighted p μ).card r.leafSet +
      probes p μ l + probes p μ r

private theorem probe_balance (p : Problem R) (μ : R → ℚ) (t : JoinTree R)
    (hn : t.leaves.Nodup) :
    probes p μ t + (weighted p μ).card t.leafSet =
      work p μ t + ∑ i ∈ t.leafSet, μ i * p.card {i} := by
  unfold work
  induction t with
  | leaf i => simp [probes, weighted]
  | join l r ihl ihr =>
    have hd := children_leafSets_disjoint l r hn
    obtain ⟨hl, hr, _⟩ := List.nodup_append.mp hn
    rw [probes, COut_join, leafSet_join, Finset.sum_union hd]
    linarith only [ihl hl, ihr hr]

/-- The shift is constant across full plans, including on a single relation. -/
theorem probe_gauge (p : Problem R) (μ : R → ℚ) {t : JoinTree R} (ht : IsFullPlan t) :
    probes p μ t = work p μ t + (∑ i, μ i * p.card {i}) - (∑ i, μ i) * p.card Finset.univ := by
  have h := probe_balance p μ t ht.1
  rw [ht.2] at h
  exact eq_sub_iff_add_eq.mpr h

/-! ## Uniform star exchange -/

section Uniform

variable {p : Problem R} {c : R} {b F : ℚ} {q : R → ℚ} {ρ : ℚ}

private theorem uniform_swap (hf : IsFactorizedStar p c b q F) (hr : 0 ≤ ρ)
    {S : Finset R} (hc : c ∈ S) {x y : R} (hx : x ∉ S) (hy : y ∉ S)
    (hne : x ≠ y) (hq : q x ≤ q y) (zs : List R) :
    catCost (weighted p (fun _ => ρ)) S (x :: y :: zs) ≤
      catCost (weighted p (fun _ => ρ)) S (y :: x :: zs) := by
  have ha : p.card (S ∪ {x}) ≤ p.card (S ∪ {y}) := by
    have h := catCost_swap_le hf hc hx hy hne hq []
    simp only [catCost, Finset.union_right_comm S {x} {y}] at h
    simpa using h
  simp only [catCost, Finset.union_right_comm S {x} {y}]
  apply add_le_add_left _ _
  change (∑ _ ∈ S ∪ {x}, ρ) * p.card (S ∪ {x}) ≤ (∑ _ ∈ S ∪ {y}, ρ) * p.card (S ∪ {y})
  rw [Finset.union_singleton, Finset.union_singleton, Finset.sum_insert hx, Finset.sum_insert hy]
  exact mul_le_mul_of_nonneg_left (by simpa [Finset.union_singleton] using ha)
    (add_nonneg hr (Finset.sum_nonneg fun _ _ => hr))

/-- Bubble a minimum to the front, keeping the entire suffix fixed. -/
private theorem move_min (hf : IsFactorizedStar p c b q F) (hr : 0 ≤ ρ)
    {S : Finset R} (hc : c ∈ S) {x : R} (hx : x ∉ S) {pre : List R} (post : List R)
    (hn : pre.Nodup) (hd : ∀ y ∈ pre, y ∉ S) (hmin : ∀ y ∈ pre, x ≠ y ∧ q x ≤ q y) :
    catCost (weighted p (fun _ => ρ)) S (x :: (pre ++ post)) ≤
      catCost (weighted p (fun _ => ρ)) S (pre ++ x :: post) := by
  induction pre generalizing S with
  | nil => exact le_rfl
  | cons y ys ih =>
    obtain ⟨hy, hn'⟩ := List.nodup_cons.mp hn
    obtain ⟨hne, hq⟩ := hmin y List.mem_cons_self
    refine (uniform_swap hf hr hc hx (hd y List.mem_cons_self) hne hq (ys ++ post)).trans ?_
    rw [List.cons_append, catCost, catCost]
    refine add_le_add_right (ih (Finset.mem_union_left _ hc) (by simp [hx, hne]) hn' ?_ ?_) _
    · intro z hz
      have hzy : z ≠ y := fun e => hy (e ▸ hz)
      simp [hd z (List.mem_cons_of_mem _ hz), hzy]
    · exact fun z hz => hmin z (List.mem_cons_of_mem _ hz)

/-- No permutation is cheaper than an ascending order, even with an active floor
and with ties. `S` is the current support, e.g. just the center initially. -/
theorem uniform_star_sort (hf : IsFactorizedStar p c b q F) (hr : 0 ≤ ρ)
    {S : Finset R} (hc : c ∈ S) {xs ys : List R} (hn : xs.Nodup) (hd : ∀ x ∈ xs, x ∉ S)
    (hs : xs.Pairwise (fun i j => q i ≤ q j)) (hp : xs.Perm ys) :
    catCost (weighted p (fun _ => ρ)) S xs ≤ catCost (weighted p (fun _ => ρ)) S ys := by
  induction xs generalizing ys S with
  | nil => rw [List.nil_perm.mp hp]
  | cons x xs ih =>
    obtain ⟨hx, hn'⟩ := List.nodup_cons.mp hn
    obtain ⟨hmin, hs'⟩ := List.pairwise_cons.mp hs
    obtain ⟨pre, post, rfl⟩ := List.mem_iff_append.mp (hp.subset List.mem_cons_self)
    have hp' : xs.Perm (pre ++ post) := (hp.trans List.perm_middle).cons_inv
    have hpre (y) (hy : y ∈ pre) : y ∈ xs := hp'.mem_iff.mpr (List.mem_append_left _ hy)
    have hd' (y) (hy : y ∈ xs) : y ∉ S ∪ {x} := by
      have hyx : y ≠ x := fun e => hx (e ▸ hy)
      simp [hd y (List.mem_cons_of_mem _ hy), hyx]
    refine le_trans ?_ (move_min hf hr hc (hd x List.mem_cons_self) post
      (List.nodup_append.mp (hp'.nodup_iff.mp hn')).1
      (fun y hy => hd y (List.mem_cons_of_mem _ (hpre y hy)))
      (fun y hy => ⟨fun e => hx (e.symm ▸ hpre y hy), hmin y (hpre y hy)⟩))
    rw [catCost, catCost]
    exact add_le_add_right (ih (Finset.mem_union_left _ hc) hn' hd' hs' hp') _

/-- Choose *one* permutation for all support prices simultaneously. This
preserves the static and maintenance costs of a given plan as a pair. -/
private theorem normalize_star (hs : IsStar p c) (t : JoinTree R)
    (hn : t.leaves.Nodup) (hcross : NoCrossProducts p t) (hct : c ∈ t.leafSet) :
    ∃ xs, (c :: xs).Perm t.leaves ∧
      ∀ P : Problem R, COut P t = COut P (caterpillar (.leaf c) xs) := by
  have step {u : JoinTree R} {xs : List R} (i : R) (h : (c :: xs).Perm u.leaves)
      (he : ∀ P : Problem R, COut P u = COut P (caterpillar (.leaf c) xs)) (P : Problem R) :
      COut P (.join u (.leaf i)) = COut P (caterpillar (.leaf c) (xs ++ [i])) := by
    have hset : (caterpillar (.leaf c) xs).leafSet = u.leafSet := by
      ext j
      simp only [leafSet, List.mem_toFinset, caterpillar_leaves, leaves_leaf, List.singleton_append]
      exact h.mem_iff
    rw [caterpillar_append, caterpillar_cons, caterpillar_nil, COut_join, COut_join, hset, he P]
  induction t with
  | leaf i =>
    obtain rfl : c = i := by simpa using hct
    exact ⟨[], .refl _, fun _ => rfl⟩
  | join l r ihl ihr =>
    have hd := children_leafSets_disjoint l r hn
    obtain ⟨hl, hr, _⟩ := List.nodup_append.mp hn
    rw [leafSet_join] at hct
    rcases Finset.mem_union.mp hct with hcl | hcr
    · obtain ⟨i, rfl⟩ := star_without_center_is_leaf hs hcross.2.2 (Finset.disjoint_left.mp hd hcl)
      obtain ⟨xs, hp, he⟩ := ihl hl hcross.2.1 hcl
      exact ⟨xs ++ [i], hp.append (.refl [i]), step i hp he⟩
    · obtain ⟨i, rfl⟩ := star_without_center_is_leaf hs hcross.2.1 (Finset.disjoint_right.mp hd hcr)
      obtain ⟨xs, hp, he⟩ := ihr hr hcross.2.2 hcr
      refine ⟨xs ++ [i], (hp.append (.refl [i])).trans List.perm_append_comm, fun P => ?_⟩
      rw [← step i hp he P]
      simp [Finset.union_comm, add_comm]

theorem star_order (hs : IsStar p c) {t : JoinTree R} (ht : IsValidPlan p t)
    {xs : List R} (hx : IsFullPlan (caterpillar (.leaf c) xs)) :
    ∃ ys, xs.Perm ys ∧ ∀ P : Problem R, COut P t = COut P (caterpillar (.leaf c) ys) := by
  obtain ⟨ys, hp, he⟩ := normalize_star hs t ht.1.1 ht.2 (by rw [ht.1.2]; simp)
  have h : (caterpillar (.leaf c) xs).leaves.Perm t.leaves := by
    rw [List.perm_ext_iff_of_nodup hx.1 ht.1.1]
    intro i
    rw [← List.mem_toFinset, ← List.mem_toFinset]
    exact Iff.of_eq (congrArg (fun S : Finset R => i ∈ S) (hx.2.trans ht.1.2.symm))
  rw [caterpillar_leaves, leaves_leaf, List.singleton_append] at h
  exact ⟨ys, (h.trans hp.symm).cons_inv, he⟩

/-- The sorted left-deep certificate is globally optimal over valid trees. -/
theorem uniform_star_optimal (hs : IsStar p c) (hf : IsFactorizedStar p c b q F)
    (hr : 0 ≤ ρ) {xs : List R} (hn : xs.Nodup) (hset : xs.toFinset = Finset.univ.erase c)
    (hsorted : xs.Pairwise (fun i j => q i ≤ q j)) :
    IsOptimalPlan (weighted p (fun _ => ρ)) (caterpillar (.leaf c) xs) := by
  have hcx : c ∉ xs := by rw [← List.mem_toFinset, hset]; simp
  have hs' : IsStar (weighted p (fun _ => ρ)) c := hs
  have hx := caterpillar_valid_on_star hs' hn hcx hset
  refine ⟨hx, fun t ht => ?_⟩
  obtain ⟨ys, hp, he⟩ := star_order hs' ht hx.1
  rw [he, COut_caterpillar, COut_caterpillar, leafSet_leaf]
  exact add_le_add_right (uniform_star_sort hf hr (S := {c}) (by simp) hn
    (fun z hz h => hcx (Finset.mem_singleton.mp h ▸ hz)) hsorted hp) _

end Uniform

/-! ## Z71: strictly contracting four-vertex path -/

namespace Z71

/-- Unit bases, no floor. Each nonempty connected support has `|S|-1` edges. -/
def path : Problem (Fin 4) where
  Adj i j := i.val + 1 = j.val
  card S := (3 / 4 : ℚ) ^ (S.card - 1)

theorem contracting : (0 : ℚ) < 3/4 ∧ (3/4 : ℚ) < 1 ∧
    (∀ i, path.card {i} = 1) ∧
    ∀ i j, CrossAdj path i j → path.card {i, j} = 3/4 := by
  refine ⟨by norm_num, by norm_num, by simp [path], ?_⟩
  intro i j h
  have hne : i ≠ j := by simp only [CrossAdj, path] at h; omega
  simp [path, Finset.card_pair hne]

def linear : JoinTree (Fin 4) := caterpillar (.leaf 0) [1, 2, 3]

def balanced : JoinTree (Fin 4) := .join (.join (.leaf 0) (.leaf 1)) (.join (.leaf 2) (.leaf 3))

private theorem internal_iff {t : JoinTree (Fin 4)} (hn : t.leaves.Nodup) :
    (∃ l r, t = .join l r) ↔ t.leafSet.card ≠ 1 := by
  rw [ne_eq, QueryGraph.leafSet_card_eq_one_iff_leaf hn]
  cases t <;> simp

private theorem split {l r : JoinTree (Fin 4)} (hn : (join l r).leaves.Nodup) :
    (join l r).leafSet.card = l.leafSet.card + r.leafSet.card ∧
    (IsBushy (join l r) ↔ (l.leafSet.card ≠ 1 ∧ r.leafSet.card ≠ 1) ∨ IsBushy l ∨ IsBushy r) ∧
    COut path (join l r) = (3/4 : ℚ) ^ (l.leafSet.card + r.leafSet.card - 1) +
      COut path l + COut path r ∧
    work path (fun _ => 1) (join l r) =
      ((l.leafSet.card + r.leafSet.card : ℕ) : ℚ) * (3/4) ^ (l.leafSet.card + r.leafSet.card - 1) +
        work path (fun _ => 1) l + work path (fun _ => 1) r := by
  obtain ⟨hl, hr, _⟩ := List.nodup_append.mp hn
  have h := Finset.card_union_of_disjoint (children_leafSets_disjoint l r hn)
  refine ⟨by rw [leafSet_join, h], ?_, ?_, ?_⟩
  · rw [IsBushy, internal_iff hl, internal_iff hr]
  · simp only [COut_join, path, h]
  · simp [work, weighted, path, h]

private def smallStatic (n : ℕ) : ℚ := if n = 1 then 0 else if n = 2 then 3/4 else 21/16
private def smallWork (n : ℕ) : ℚ := if n = 1 then 0 else if n = 2 then 3/2 else 51/16

private theorem small (t : JoinTree (Fin 4)) (hn : t.leaves.Nodup) (hs : t.leafSet.card ≤ 3) :
    ¬ IsBushy t ∧ COut path t = smallStatic t.leafSet.card ∧
      work path (fun _ => 1) t = smallWork t.leafSet.card := by
  induction t with
  | leaf i => simp [IsBushy, work, smallStatic, smallWork]
  | join l r ihl ihr =>
    obtain ⟨hl, hr, _⟩ := List.nodup_append.mp hn
    obtain ⟨hsz, hshape, ha, hw⟩ := split hn
    have hpl := Finset.card_pos.mpr (QueryGraph.leafSet_nonempty l)
    have hpr := Finset.card_pos.mpr (QueryGraph.leafSet_nonempty r)
    obtain ⟨hbl, hal, hwl⟩ := ihl hl (by omega)
    obtain ⟨hbr, har, hwr⟩ := ihr hr (by omega)
    simp only [hsz, hshape, ha, hw, hbl, hbr, hal, har, hwl, hwr]
    have hcases : (l.leafSet.card = 1 ∧ r.leafSet.card = 1) ∨
        (l.leafSet.card = 1 ∧ r.leafSet.card = 2) ∨ (l.leafSet.card = 2 ∧ r.leafSet.card = 1) := by
      omega
    rcases hcases with ⟨hl', hr'⟩ | ⟨hl', hr'⟩ | ⟨hl', hr'⟩ <;>
      rw [hl', hr'] <;> norm_num [smallStatic, smallWork]

/-- All orientations and labelings: the only distinction is `2+2` vs `1+3`. -/
theorem costs {t : JoinTree (Fin 4)} (ht : IsValidPlan path t) :
    (¬ IsBushy t ∧ COut path t = 111/64 ∧ work path (fun _ => 1) t = 39/8) ∨
    (IsBushy t ∧ COut path t = 123/64 ∧ work path (fun _ => 1) t = 75/16) := by
  have h4 : t.leafSet.card = 4 := by rw [ht.1.2]; simp
  cases t with
  | leaf i => simp at h4
  | join l r =>
    obtain ⟨hl, hr, _⟩ := List.nodup_append.mp ht.1.1
    obtain ⟨hsz, hshape, ha, hw⟩ := split ht.1.1
    have hpl := Finset.card_pos.mpr (QueryGraph.leafSet_nonempty l)
    have hpr := Finset.card_pos.mpr (QueryGraph.leafSet_nonempty r)
    obtain ⟨hbl, hal, hwl⟩ := small l hl (by omega)
    obtain ⟨hbr, har, hwr⟩ := small r hr (by omega)
    simp only [hshape, ha, hw, hbl, hbr, hal, har, hwl, hwr]
    have hcases : (l.leafSet.card = 1 ∧ r.leafSet.card = 3) ∨
        (l.leafSet.card = 2 ∧ r.leafSet.card = 2) ∨ (l.leafSet.card = 3 ∧ r.leafSet.card = 1) := by
      omega
    rcases hcases with ⟨hl', hr'⟩ | ⟨hl', hr'⟩ | ⟨hl', hr'⟩ <;>
      rw [hl', hr'] <;> norm_num [smallStatic, smallWork]

theorem reversal : IsOptimalPlan path linear ∧ ¬ IsBushy linear ∧
    IsValidPlan path balanced ∧ IsBushy balanced ∧ IsOptimalPlan (weighted path (fun _ => 1)) balanced ∧
    COut path linear < COut path balanced ∧
    work path (fun _ => 1) balanced = 75/16 ∧ (75/16 : ℚ) < 39/8 ∧
    ∀ t, IsValidPlan path t → ¬ IsBushy t → work path (fun _ => 1) t = 39/8 := by
  have hl : IsValidPlan path linear := by
    refine ⟨by unfold IsFullPlan; decide, ?_⟩
    simp [linear, NoCrossProducts, HasCrossingEdge, CrossAdj, path]
  have hb : IsValidPlan path balanced := by
    refine ⟨by unfold IsFullPlan; decide, ?_⟩
    simp [balanced, NoCrossProducts, HasCrossingEdge, CrossAdj, path]
  have hnl : ¬ IsBushy linear := by simp [linear, IsBushy]
  have hbb : IsBushy balanced := by simp [balanced, IsBushy]
  obtain ⟨_, al, _⟩ := (costs hl).resolve_right (fun h => hnl h.1)
  obtain ⟨_, ab, wb⟩ := (costs hb).resolve_left (fun h => h.1 hbb)
  refine ⟨⟨hl, ?_⟩, hnl, hb, hbb, ⟨(weighted_valid_iff _ _ _).mpr hb, ?_⟩,
    by rw [al, ab]; norm_num, wb, by norm_num, ?_⟩
  · intro t ht
    rcases costs ht with ⟨_, ha, _⟩ | ⟨_, ha, _⟩ <;> rw [al, ha]
    norm_num
  · intro t ht
    change work path (fun _ => 1) balanced ≤ work path (fun _ => 1) t
    rcases costs ((weighted_valid_iff _ _ _).mp ht) with ⟨_, _, hw⟩ | ⟨_, _, hw⟩ <;>
      rw [wb, hw]
    norm_num
  · intro t ht hn
    exact ((costs ht).resolve_right fun h => hn h.1).2.2

end Z71

/-! ## Z72: weighted stars -/

namespace Z72

/-- Unit bases, no floor. The center has dummy multiplier `q 0 = 1`. -/
def star {n : ℕ} (q : Fin (n + 1) → ℚ) : Problem (Fin (n + 1)) where
  Adj i j := i = 0 ∧ j ≠ 0
  card S := if 0 ∈ S then ∏ i ∈ S, q i else 1

theorem star_graph {n : ℕ} (q : Fin (n + 1) → ℚ) : IsStar (star q) 0 := fun _ _ => Iff.rfl

theorem star_factors {n : ℕ} {q : Fin (n + 1) → ℚ} (h0 : q 0 = 1) (hq : ∀ i, 0 ≤ q i) :
    IsFactorizedStar (star q) 0 1 q 0 := by
  refine ⟨zero_le_one, hq, le_rfl, fun S _ hc => ?_⟩
  have hp := Finset.prod_nonneg (s := S.erase 0) (f := q) (fun i _ => hq i)
  simp only [star, ite_eq_left hc, ← Finset.mul_prod_erase S q hc, h0, one_mul, max_eq_right hp]

def context : Problem (Fin 4) := star fun i =>
  if i = 1 then 1/3 else if i = 2 then 1/2 else if i = 3 then 3/4 else 1

def frequency (i : Fin 4) : ℚ := if i = 1 ∨ i = 3 then 3 else 1

/-- The extra spoke of rate three is last or first, on the *same* star.
The two swaps have incoming loads one and four respectively. -/
theorem asi_flip :
    IsValidPlan context (caterpillar (.leaf 0) [1, 2, 3]) ∧
    IsValidPlan context (caterpillar (.leaf 0) [2, 1, 3]) ∧
    IsValidPlan context (caterpillar (.leaf 0) [3, 1, 2]) ∧
    IsValidPlan context (caterpillar (.leaf 0) [3, 2, 1]) ∧
    work context frequency (caterpillar (.leaf 0) [1, 2, 3]) -
      work context frequency (caterpillar (.leaf 0) [2, 1, 3]) = 1/3 ∧ (0 : ℚ) < 1/3 ∧
    work context frequency (caterpillar (.leaf 0) [3, 1, 2]) -
      work context frequency (caterpillar (.leaf 0) [3, 2, 1]) = -1/8 ∧ (-1/8 : ℚ) < 0 := by
  have hs : IsStar context 0 := star_graph _
  refine ⟨caterpillar_valid_on_star hs (by decide) (by decide) (by decide),
    caterpillar_valid_on_star hs (by decide) (by decide) (by decide),
    caterpillar_valid_on_star hs (by decide) (by decide) (by decide),
    caterpillar_valid_on_star hs (by decide) (by decide) (by decide), ?_⟩
  norm_num [work, weighted, context, star, frequency]

def twoQ (a b : ℚ) (i : Fin 3) : ℚ := if i = 1 then a else if i = 2 then b else 1

def two (a b : ℚ) := star (twoQ a b)

def rates (w : ℚ) (i : Fin 3) : ℚ := if i = 1 then w else 1

def order12 : JoinTree (Fin 3) := caterpillar (.leaf 0) [1, 2]
def order21 : JoinTree (Fin 3) := caterpillar (.leaf 0) [2, 1]

theorem bills (a b w : ℚ) :
    COut (two a b) order12 = a * b + a ∧ COut (two a b) order21 = a * b + b ∧
    work (two a b) (rates w) order12 = (w + 2) * (a * b) + (1 + w) * a ∧
    work (two a b) (rates w) order21 = (w + 2) * (a * b) + 2 * b := by
  norm_num [order12, order21, two, star, twoQ, work, weighted, rates]
  ring_nf
  simp

private theorem pair_valid {p : Problem (Fin 3)} (hs : IsStar p 0) :
    IsValidPlan p order12 ∧ IsValidPlan p order21 :=
  ⟨caterpillar_valid_on_star hs (xs := [1, 2]) (by decide) (by decide) (by decide),
    caterpillar_valid_on_star hs (xs := [2, 1]) (by decide) (by decide) (by decide)⟩

/-- Exhaustive even with child swaps and an arbitrary label at the first leaf. -/
theorem two_orders {p : Problem (Fin 3)} (hs : IsStar p 0) {t : JoinTree (Fin 3)}
    (ht : IsValidPlan p t) : (∀ P : Problem (Fin 3), COut P t = COut P order12) ∨
      (∀ P : Problem (Fin 3), COut P t = COut P order21) := by
  obtain ⟨ys, hp, he⟩ := star_order hs ht (xs := [1, 2]) (pair_valid hs).1.1
  rcases List.pair_perm.mp hp with rfl | rfl
  · exact .inl he
  · exact .inr he

theorem small_reversal :
    IsValidPlan (two (1/3) (1/2)) order12 ∧ IsValidPlan (two (1/3) (1/2)) order21 ∧
    COut (two (1/3) (1/2)) order12 < COut (two (1/3) (1/2)) order21 ∧
    work (two (1/3) (1/2)) (rates 3) order12 = 13/6 ∧
    work (two (1/3) (1/2)) (rates 3) order21 = 11/6 ∧ (11/6 : ℚ) < 13/6 := by
  have h := pair_valid (star_graph (twoQ (1/3) (1/2)))
  refine ⟨h.1, h.2, ?_⟩
  obtain ⟨ha, hb, wa, wb⟩ := bills (1/3) (1/2) 3
  rw [ha, hb, wa, wb]; norm_num

/-- For `t > 1` both factors strictly contract in both directions. -/
def family (t : ℚ) := two (1/(t+1)) (1/t)

def load (t : ℚ) := rates (t^3)

theorem family_contracting {t : ℚ} (ht : 1 < t) :
    IsStar (family t) 0 ∧ IsFactorizedStar (family t) 0 1 (twoQ (1/(t+1)) (1/t)) 0 ∧
    (∀ i, (family t).card {i} = 1 ∧ 0 < load t i) ∧
    ∀ i, i ≠ 0 → 0 < (family t).card {0, i} ∧ (family t).card {0, i} < 1 := by
  have ht0 : 0 < t := by linarith
  refine ⟨star_graph _, star_factors (by norm_num [twoQ]) ?_, ?_, ?_⟩
  · intro i; unfold twoQ; split_ifs <;> positivity
  · intro i
    constructor
    · by_cases hi : i = 0
      · norm_num [hi, family, two, star, twoQ]
      · simp [family, two, star, Ne.symm hi]
    · unfold load rates; split_ifs <;> positivity
  · intro i h
    have hi : i = 1 ∨ i = 2 := (show ∀ j : Fin 3, j ≠ 0 → j = 1 ∨ j = 2 by decide) i h
    rcases hi with rfl | rfl <;> norm_num [family, two, star, twoQ] <;>
      constructor <;> first | positivity | exact inv_lt_one_of_one_lt₀ (by linarith)

/-- Static chooses `order12` uniquely up to orientations. The alternative always
has positive work and its comparison ratio grows at least as `t-1`. -/
theorem family_gap {t : ℚ} (ht : 1 < t) :
    COut (family t) order12 < COut (family t) order21 ∧
    0 < work (family t) (load t) order21 ∧
    t - 1 < work (family t) (load t) order12 / work (family t) (load t) order21 := by
  have h0 : 0 < t := by linarith
  obtain ⟨ha, hb, wa, wb⟩ := bills (1/(t+1)) (1/t) (t^3)
  unfold family load
  rw [ha, hb, wa, wb]
  have hw : 0 < (t^3+2)*(1/(t+1)*(1/t)) + 2*(1/t) := by positivity
  refine ⟨add_lt_add_right (one_div_lt_one_div_of_lt h0 (by linarith)) _, hw, ?_⟩
  rw [lt_div_iff₀ hw]
  field_simp
  have hpos : 0 < (t-1)*(2*t^2-1) + 5 := by
    have hp : 0 < 2*t^2-1 := by nlinarith
    have hm : 0 < t-1 := by linarith
    positivity
  linarith only [hpos]

theorem family_static {t : ℚ} (ht : 1 < t) :
    IsOptimalPlan (family t) order12 ∧ ∀ u, IsOptimalPlan (family t) u →
      work (family t) (load t) u = work (family t) (load t) order12 := by
  have hs := (family_contracting ht).1
  have hv := (pair_valid hs).1
  have ha := (family_gap ht).1
  constructor
  · refine ⟨hv, fun u hu => ?_⟩
    rcases two_orders hs hu with h | h
    · exact (h _).symm.le
    · exact ha.le.trans_eq (h _).symm
  · intro u hu
    rcases two_orders hs hu.1 with h | h
    · exact h _
    · have hle := hu.2 order12 hv
      rw [h] at hle
      exact (ha.not_ge hle).elim

theorem family_optimal {t : ℚ} (ht : 2 ≤ t) :
    IsOptimalPlan (weighted (family t) (load t)) order21 := by
  have ht' : 1 < t := by linarith
  have hs : IsStar (weighted (family t) (load t)) 0 := (family_contracting ht').1
  obtain ⟨_, hw, hgap⟩ := family_gap ht'
  have hlt : work (family t) (load t) order21 < work (family t) (load t) order12 := by
    exact (one_lt_div hw).mp (lt_of_le_of_lt (by linarith : 1 ≤ t - 1) hgap)
  refine ⟨(pair_valid hs).2, fun u hu => ?_⟩
  rcases two_orders hs hu with h | h
  · exact hlt.le.trans_eq (h _).symm
  · exact (h _).symm.le

/-- Unbounded *actual* regret, against the work optimum and for every static tie. -/
theorem unbounded_static_regret (K : ℚ) :
    ∃ t : ℚ, 1 < t ∧ IsOptimalPlan (family t) order12 ∧ IsValidPlan (family t) order21 ∧
      IsOptimalPlan (weighted (family t) (load t)) order21 ∧ 0 < work (family t) (load t) order21 ∧
      ∀ u, IsOptimalPlan (family t) u →
        K < work (family t) (load t) u / work (family t) (load t) order21 := by
  let t := max 2 (K+1)
  have ht : 2 ≤ t := le_max_left _ _
  have ht' : 1 < t := by linarith
  obtain ⟨hab, hu⟩ := family_static ht'
  obtain ⟨_, hw, hgap⟩ := family_gap ht'
  refine ⟨t, ht', hab, (pair_valid (family_contracting ht').1).2, family_optimal ht, hw, ?_⟩
  intro u h
  rw [hu u h]
  exact lt_of_le_of_lt (le_sub_iff_add_le.mpr (le_max_right _ _)) hgap

end Z72

end JoinOrder.Wave13.IVM
