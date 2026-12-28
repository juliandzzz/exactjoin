import JoinOrder.SmoothedBounds
import JoinOrder.SymmetricSpider
import Mathlib.Algebra.BigOperators.Fin

/-!
# Strict matching budgets and deterministic zero-drift obstructions

`XPComplete.hD` takes the root-inclusive cap `U`. The matching threshold is
therefore `U - p.card univ`, and equality with the threshold is unaffordable.
The examples below concern realized rational factors, not probabilities.
-/

namespace JoinOrder.FixedSmoothedPhase

open QueryGraph XPComplete Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {p : Problem V} {t : JoinTree V}

/-- Left-deep up to swapping children at individual joins. -/
def IsLinearOptimum (p : Problem V) (t : JoinTree V) : Prop :=
  IsValidPlan p t ∧ ¬ IsBushy t ∧
    ∀ u, IsValidPlan p u → ¬ IsBushy u → COut p t ≤ COut p u

/-- `B ≤ L₂`, including when the graph has no two-edge matching. -/
def PairBound (p : Problem V) (B : ℚ) : Prop :=
  ∀ e f, EdgeWithin p univ e → EdgeWithin p univ f → Disjoint e f → B ≤ p.card e + p.card f

/-- The nonleaf child pays the entire proper bill of a linear plan on at least four vertices. -/
private theorem linear_child (hn : 4 ≤ Fintype.card V) (ht : IsValidPlan p t)
    (hl : ¬ IsBushy t) :
    ∃ u, On p u.leafSet u ∧ u.leafSet.card + 1 = Fintype.card V ∧
      COut p t = p.card univ + COut p u := by
  cases t with
  | leaf a =>
    have h := congrArg Finset.card ht.1.2
    simp at h
    omega
  | join l r =>
    obtain ⟨hlv, hrv, hs⟩ := joinChildren (on_univ_iff_valid.mpr ht)
    have hc := (legalCard hs).1
    rw [card_univ] at hc
    have hleaf : (∃ v, l = .leaf v) ∨ ∃ v, r = .leaf v := by
      cases l <;> cases r <;> simp [IsBushy] at hl ⊢
    rcases hleaf with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · simp only [JoinTree.leafSet_leaf, card_singleton] at hc
      exact ⟨r, hrv, by omega, by rw [COut_join, hs.1, COut_leaf, add_zero]⟩
    · simp only [JoinTree.leafSet_leaf, card_singleton] at hc
      exact ⟨l, hlv, by omega, by rw [COut_join, hs.1, COut_leaf, add_zero]⟩

section Budget

variable [DecidableRel p.Adj] {U : ℚ}

/-- Exact cutoff at every positive matching size, without a sentinel for infeasibility. -/
theorem hD_lt_iff {k : ℕ} (hk : 0 < k) (h0 : ∀ S, 0 ≤ p.card S) :
    hD p U < k ↔ ∀ M, MatchingOn (queryGraph p) univ M → M.card = k →
      U - p.card univ ≤ ∑ e ∈ M, p.card e := by
  constructor
  · intro h M hm hsize
    by_contra! hlt
    exact h.not_ge (le_hD h0 (mem_affordableAt.mpr ⟨hsize, hm, by linarith⟩))
  · intro h
    rcases hD_attained p U with hzero | ⟨M, hM⟩
    · rwa [hzero]
    obtain ⟨hsize, ⟨he, hd⟩, hcost⟩ := mem_affordableAt.mp hM
    by_contra! hle
    obtain ⟨N, hN, hn⟩ := exists_subset_card_eq (hle.trans hsize.ge)
    have hb := h N ⟨fun e hx => he e (hN hx), fun _ hx _ hy => hd (hN hx) (hN hy)⟩ hn
    have hsum := hb.trans (sum_le_sum_of_subset_of_nonneg hN (fun e _ _ => h0 e))
    linarith

/-- The scan is monotone in the root-inclusive cap. -/
theorem hD_mono (h0 : ∀ S, 0 ≤ p.card S) : Monotone (hD p) := by
  intro U W h
  rcases hD_attained p U with hz | ⟨M, hM⟩
  · exact hz.le.trans (Nat.zero_le _)
  obtain ⟨hsize, hm, hcost⟩ := mem_affordableAt.mp hM
  exact le_hD h0 (mem_affordableAt.mpr ⟨hsize, hm, hcost.trans_le h⟩)

theorem optimal_budget_order {b l : JoinTree V} (h0 : ∀ S, 0 ≤ p.card S)
    (hb : IsOptimalPlan p b) (hl : IsLinearOptimum p l) :
    properCost p b ≤ properCost p l ∧ hD p (COut p b) ≤ hD p (COut p l) := by
  have h := hb.2 l hl.1
  refine ⟨?_, hD_mono h0 h⟩
  rw [properCost, properCost, hb.1.1.2, hl.1.1.2]
  exact sub_le_sub_right h _

theorem hD_pos_iff (h0 : ∀ S, 0 ≤ p.card S) :
    0 < hD p U ↔ ∃ e, EdgeWithin p univ e ∧ p.card e < U - p.card univ := by
  rw [← not_le, ← Nat.lt_succ_iff, hD_lt_iff (by decide) h0]
  push Not
  constructor
  · rintro ⟨M, hm, hs, hlt⟩
    obtain ⟨e, rfl⟩ := card_eq_one.mp hs
    obtain ⟨x, hx, y, hy, ha, rfl⟩ := hm.1 e (mem_singleton_self _)
    exact ⟨_, ⟨x, hx, y, hy, ha.1, ha.2, rfl⟩, by simpa using hlt⟩
  · rintro ⟨e, ⟨x, hx, y, hy, hxy, ha, rfl⟩, hlt⟩
    refine ⟨{{x, y}}, ⟨?_, ?_⟩, card_singleton _, by simpa using hlt⟩
    · intro e he
      exact ⟨x, hx, y, hy, ⟨hxy, ha⟩, mem_singleton.mp he⟩
    · intro e he f hf hne
      exact (hne ((mem_singleton.mp he).trans (mem_singleton.mp hf).symm)).elim

theorem hD_le_matchingNumber (p : Problem V) [DecidableRel p.Adj] (U : ℚ) :
    hD p U ≤ matchingNumber (queryGraph p) := by
  rcases hD_attained p U with hz | ⟨M, hM⟩
  · exact hz.le.trans (Nat.zero_le _)
  obtain ⟨hsize, hm, _⟩ := mem_affordableAt.mp hM
  exact hsize ▸ hm.card_le_matchingNumber

/-- A sufficient saturation test: even all pair prices together fit strictly. -/
theorem hD_saturated (h0 : ∀ S, 0 ≤ p.card S)
    (h : (∑ e ∈ queryEdges p, p.card e) < U - p.card univ) :
    hD p U = matchingNumber (queryGraph p) := by
  refine le_antisymm (hD_le_matchingNumber p U) ?_
  obtain ⟨M, hm, hsize⟩ := exists_max_matching (queryGraph p)
  have hsub : M ⊆ queryEdges p := by
    intro e he
    obtain ⟨x, _, y, _, ha, rfl⟩ := hm.1 e he
    exact mem_queryEdges.mpr ⟨x, y, ha.1, ha.2, rfl⟩
  have hlt := lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => h0 e)) h
  exact le_hD h0 (mem_affordableAt.mpr ⟨hsize, hm, by linarith⟩)

theorem hD_le_one_iff (h0 : ∀ S, 0 ≤ p.card S) :
    hD p U ≤ 1 ↔ PairBound p (U - p.card univ) := by
  rw [← Nat.lt_succ_iff, hD_lt_iff (by decide) h0]
  constructor
  · intro h e f he hf hd
    have hne : e ≠ f := by
      obtain ⟨x, _, y, _, _, _, rfl⟩ := he
      rintro rfl
      exact disjoint_left.mp hd (mem_insert_self _ _) (mem_insert_self _ _)
    have hm : MatchingOn (queryGraph p) univ {e, f} := by
      constructor
      · intro a ha
        have ha : EdgeWithin p univ a := by
          rcases mem_insert.mp ha with rfl | ha
          · exact he
          · exact (mem_singleton.mp ha).symm ▸ hf
        obtain ⟨x, hx, y, hy, hxy, hcross, rfl⟩ := ha
        exact ⟨x, hx, y, hy, ⟨hxy, hcross⟩, rfl⟩
      · intro a ha b hb hab
        simp only [mem_coe, mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hd
        · exact hd.symm
        · exact (hab rfl).elim
    simpa only [sum_pair hne] using h _ hm (by simp [hne])
  · intro h M hm hsize
    obtain ⟨e, f, hne, rfl⟩ := card_eq_two.mp hsize
    have edge (a) (ha : a ∈ ({e, f} : Finset (Finset V))) : EdgeWithin p univ a := by
      obtain ⟨x, hx, y, hy, hxy, rfl⟩ := hm.1 a ha
      exact ⟨x, hx, y, hy, hxy.1, hxy.2, rfl⟩
    rw [sum_pair hne]
    exact h e f (edge _ (by simp)) (edge _ (by simp)) (hm.2 (by simp) (by simp) hne)

/-- Every linear incumbent on a positive instance can afford at least its seed. -/
theorem linear_budget_pos (hn : 4 ≤ Fintype.card V) (hp : ∀ S, 0 < p.card S)
    (ht : IsValidPlan p t) (hl : ¬ IsBushy t) : 0 < hD p (COut p t) := by
  obtain ⟨u, hu, hc, hcost⟩ := linear_child hn ht hl
  have h0 := fun S => (hp S).le
  have hne : cherries u ≠ [] := by
    intro hnil
    have h1 := (leafSet_card_eq_one_iff_leaf hu.2.1).mpr ((cherries_eq_nil_iff u).mp hnil)
    omega
  obtain ⟨e, es, he⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨a, _, b, _, hab, ha, rfl⟩ :=
    (cherryMatching h0 hu.2.1 hu.2.2).1 e (by simp [he])
  have hsum := root_add_cherryCharge_le h0 (by omega : 3 ≤ u.leafSet.card) hu
  rw [he, List.map_cons, List.sum_cons] at hsum
  have htail : 0 ≤ (es.map p.card).sum := List.sum_nonneg fun x hx => by
    obtain ⟨S, _, rfl⟩ := List.mem_map.mp hx
    exact h0 S
  apply (hD_pos_iff h0).mpr
  refine ⟨{a, b}, ⟨a, mem_univ _, b, mem_univ _, hab, ha, rfl⟩, ?_⟩
  linarith [hp u.leafSet]

/-- On positive data the one-cherry event is exactly `D ≤ L₂`. -/
theorem linear_budget_iff (hn : 4 ≤ Fintype.card V) (hp : ∀ S, 0 < p.card S)
    (ht : IsValidPlan p t) (hl : ¬ IsBushy t) :
    hD p (COut p t) = 1 ↔ PairBound p (properCost p t) := by
  have hpos := linear_budget_pos hn hp ht hl
  rw [properCost, ht.1.2, rootCharge_of_two_le p (by rw [card_univ]; omega),
    ← hD_le_one_iff (fun S => (hp S).le)]
  omega

/-- No bushy plan can beat a best linear plan that excludes two cherries. -/
theorem linear_optimal_of_hD_le_one (hn : 3 ≤ Fintype.card V) (h0 : ∀ S, 0 ≤ p.card S)
    (ht : IsLinearOptimum p t) (h : hD p (COut p t) ≤ 1) : IsOptimalPlan p t := by
  refine ⟨ht.1, fun u hu => ?_⟩
  by_cases hb : IsBushy u
  · have hlo := singleCherryLinearity h0 (by simpa using hn : 3 ≤ (univ : Finset V).card)
      ((hD_le_one_iff h0).mp h) (on_univ_iff_valid.mpr hu) hb
    linarith
  · exact ht.2.2 u hu hb

end Budget

/-- The reverse inference from an unrestricted optimum needs `D_B < L₂`, not
`D_B ≤ L₂`: `P4.witness` below realizes equality without a linear optimum. -/
theorem linear_of_strict_pair_bound {B : ℚ} (hn : 3 ≤ Fintype.card V)
    (h0 : ∀ S, 0 ≤ p.card S) (ht : IsOptimalPlan p t) (hpair : PairBound p B)
    (hlt : properCost p t < B) : IsLinearOptimum p t := by
  refine ⟨ht.1, ?_, fun u hu _ => ht.2 u hu⟩
  intro hb
  have hs : 3 ≤ (univ : Finset V).card := by simpa using hn
  have hlo := singleCherryLinearity h0 hs hpair (on_univ_iff_valid.mpr ht.1) hb
  rw [properCost, ht.1.1.2, rootCharge_of_two_le _ (by omega)] at hlt
  linarith

private theorem bounded_trees_finite (V : Type*) [Fintype V] (n : ℕ) :
    {u : JoinTree V | u.leaves.length ≤ n}.Finite := by
  have hlen (u : JoinTree V) : 0 < u.leaves.length := by
    induction u with
    | leaf a => simp
    | join a b ha hb => simp only [JoinTree.leaves_join, List.length_append]; omega
  induction n with
  | zero =>
    refine Set.finite_empty.subset ?_
    intro u hu
    exact ((hlen u).not_ge hu).elim
  | succ n ih =>
    refine ((Set.finite_range JoinTree.leaf).union
      (Set.Finite.image2 JoinTree.join ih ih)).subset ?_
    rintro (v | ⟨l, r⟩) hu
    · exact .inl ⟨v, rfl⟩
    · change (JoinTree.join l r).leaves.length ≤ n + 1 at hu
      rw [JoinTree.leaves_join, List.length_append] at hu
      have hl := hlen l
      have hr := hlen r
      exact .inr ⟨l, show l.leaves.length ≤ n by omega, r, show r.leaves.length ≤ n by omega, rfl⟩

/-- A valid plan gives a connected graph. Grow a largest valid linear prefix,
then minimize over the finite family of full linear plans. -/
theorem exists_linear_optimum (ht : IsValidPlan p t) : ∃ u, IsLinearOptimum p u := by
  classical
  have hc := connected_support ht.1.1 ht.2
  rw [ht.1.2] at hc
  let family := univ.filter (fun S : Finset V => ∃ u, On p S u ∧ ¬ IsBushy u)
  have leaf (a : V) : On p {a} (.leaf a) := ⟨by simp, by simp, trivial⟩
  obtain ⟨x, _⟩ := leafSet_nonempty t
  have hne : family.Nonempty :=
    ⟨{x}, mem_filter.mpr ⟨mem_univ _, _, leaf x, by simp [IsBushy]⟩⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image family Finset.card hne
  obtain ⟨u, hu, hl⟩ := (mem_filter.mp hS).2
  have closed (a b : V) (ha : a ∈ S) (hab : CrossAdj p a b) : b ∈ S := by
    by_contra hb
    have hcut : Legal p (S ∪ {b}) S {b} :=
      ⟨rfl, disjoint_singleton_right.mpr hb, ⟨a, ha, b, mem_singleton_self _, hab⟩,
        ⟨u, hu⟩, ⟨_, leaf b⟩⟩
    have hlin : ¬ IsBushy (.join u (.leaf b)) := by simp [IsBushy, hl]
    have hle := hmax (S ∪ {b}) (mem_filter.mpr ⟨mem_univ _, _, glue hcut hu (leaf b), hlin⟩)
    rw [union_singleton, card_insert_of_notMem hb] at hle
    omega
  have hfull : S = univ := by
    apply eq_univ_of_forall
    intro v
    obtain ⟨a, ha⟩ := leafSet_nonempty u
    rw [hu.1] at ha
    have hp := (SimpleGraph.reachable_iff_reflTransGen _ _).mp
      (hc.preconnected ⟨a, mem_univ _⟩ ⟨v, mem_univ _⟩)
    exact Relation.ReflTransGen.rec (motive := fun z _ => z.val ∈ S) ha
      (fun _ hadj ih => closed _ _ ih hadj.2) hp
  subst S
  let plans := {v : JoinTree V | IsValidPlan p v ∧ ¬ IsBushy v}
  have hf : plans.Finite := by
    apply (bounded_trees_finite V (Fintype.card V)).subset
    intro v hv
    change v.leaves.length ≤ Fintype.card V
    rw [← List.toFinset_card_of_nodup hv.1.1.1]
    exact card_le_univ _
  have hp : hf.toFinset.Nonempty := ⟨u, hf.mem_toFinset.mpr ⟨on_univ_iff_valid.mp hu, hl⟩⟩
  obtain ⟨v, hv, hmin⟩ := exists_min_image hf.toFinset (COut p) hp
  obtain ⟨hv, hvlin⟩ := hf.mem_toFinset.mp hv
  exact ⟨v, hv, hvlin, fun w hw hlw => hmin w (hf.mem_toFinset.mpr ⟨hw, hlw⟩)⟩

namespace P4

/-- Unit bases, no floor, and three edge factors `(q⁻², q³, q⁻¹)` in path order. -/
def problem (q : ℚ) : Problem (Fin 4) where
  Adj x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3)
  card S := (if 0 ∈ S ∧ 1 ∈ S then q⁻¹ ^ 2 else 1) *
    (if 1 ∈ S ∧ 2 ∈ S then q ^ 3 else 1) * (if 2 ∈ S ∧ 3 ∈ S then q⁻¹ else 1)

instance (q : ℚ) : DecidableRel (problem q).Adj := by unfold problem; infer_instance

def linear : JoinTree (Fin 4) := .join (.join (.join (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 3)
def bushy : JoinTree (Fin 4) := .join (.join (.leaf 0) (.leaf 1)) (.join (.leaf 2) (.leaf 3))

variable {q : ℚ}

private theorem linear_valid (q : ℚ) : IsValidPlan (problem q) linear ∧ ¬ IsBushy linear := by
  norm_num [IsValidPlan, IsFullPlan, NoCrossProducts, HasCrossingEdge, CrossAdj, IsBushy,
    linear, problem]
  decide

private theorem bushy_valid (q : ℚ) : IsValidPlan (problem q) bushy := by
  norm_num [IsValidPlan, IsFullPlan, NoCrossProducts, HasCrossingEdge, CrossAdj, bushy,
    problem]
  decide

theorem card_pos (hq : 1 < q) (S : Finset (Fin 4)) : 0 < (problem q).card S := by
  have h : 0 < q := by linarith
  simp only [problem]
  split_ifs <;> positivity

theorem balanced (hq : 1 < q) : (problem q).card univ = 1 := by
  have h : 0 < q := by linarith
  simp only [problem, mem_univ, and_self, ite_true]
  field_simp

private theorem edge_cases {e} (he : EdgeWithin (problem q) univ e) :
    e = {0, 1} ∨ e = {1, 2} ∨ e = {2, 3} := by
  obtain ⟨x, _, y, _, _, hxy, rfl⟩ := he
  simp only [CrossAdj, problem] at hxy
  rcases hxy with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- On a connected triple the middle factor is unavoidable. -/
private theorem triple (hq : 1 < q) {u : JoinTree (Fin 4)}
    (hu : On (problem q) u.leafSet u) (hs : u.leafSet.card = 3) :
    q ≤ (problem q).card u.leafSet := by
  have : Nontrivial ↥u.leafSet :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe, hs]; decide)
  have hn := (connected_support hu.2.1 hu.2.2).preconnected.exists_adj_of_nontrivial
  have h0 (hx : 0 ∈ u.leafSet) : 1 ∈ u.leafSet := by
    obtain ⟨⟨y, hy⟩, _, ha⟩ := hn ⟨0, hx⟩
    norm_num [CrossAdj, problem] at ha
    exact ha ▸ hy
  have h3 (hx : 3 ∈ u.leafSet) : 2 ∈ u.leafSet := by
    obtain ⟨⟨y, hy⟩, _, ha⟩ := hn ⟨3, hx⟩
    norm_num [CrossAdj, problem] at ha
    exact ha ▸ hy
  have cases₃ : ∀ S : Finset (Fin 4), S.card = 3 → (0 ∈ S → 1 ∈ S) →
      (3 ∈ S → 2 ∈ S) → S = {0, 1, 2} ∨ S = {1, 2, 3} := by decide
  have h : 0 < q := by linarith
  rcases cases₃ u.leafSet hs h0 h3 with hl | hr
  · rw [hl]
    norm_num [problem]
    field_simp
    exact le_rfl
  · rw [hr]
    norm_num [problem]
    field_simp
    nlinarith

/-- The only two-edge matching consists of the two ends of the path. -/
theorem pair_minimum (q : ℚ) : PairBound (problem q) (q⁻¹ ^ 2 + q⁻¹) ∧
    ∃ e f, EdgeWithin (problem q) univ e ∧ EdgeWithin (problem q) univ f ∧
      Disjoint e f ∧ (problem q).card e + (problem q).card f = q⁻¹ ^ 2 + q⁻¹ := by
  constructor
  · intro e f he hf hd
    rcases edge_cases he with rfl | rfl | rfl <;>
      rcases edge_cases hf with rfl | rfl | rfl <;>
      first | exact absurd hd (by decide) | norm_num [problem, add_comm]
  · refine ⟨{0, 1}, {2, 3}, ⟨0, mem_univ _, 1, mem_univ _, by decide,
        Or.inl (Or.inl ⟨rfl, rfl⟩), rfl⟩, ⟨2, mem_univ _, 3, mem_univ _, by decide,
        Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩)), rfl⟩, by decide, ?_⟩
    norm_num [problem]

theorem linear_cost (hq : 1 < q) :
    COut (problem q) linear = (problem q).card univ + (q⁻¹ ^ 2 + q) := by
  have h : 0 < q := by linarith
  norm_num [linear, problem]
  field_simp
  ring

theorem bushy_cost (q : ℚ) :
    COut (problem q) bushy = (problem q).card univ + (q⁻¹ ^ 2 + q⁻¹) := by
  norm_num [bushy, problem]
  ring

private theorem gap (hq : 1 < q) : q⁻¹ < q :=
  (inv_lt_one_of_one_lt₀ hq).trans hq

theorem linear_optimal (hq : 1 < q) : IsLinearOptimum (problem q) linear := by
  refine ⟨(linear_valid q).1, (linear_valid q).2, ?_⟩
  intro t ht hl
  obtain ⟨u, hu, hc, hcost⟩ := linear_child (by decide) ht hl
  rw [Fintype.card_fin] at hc
  have hs : u.leafSet.card = 3 := by omega
  have hprice : ∀ a b, CrossAdj (problem q) a b → q⁻¹ ^ 2 ≤ (problem q).card {a, b} := by
    intro a b hab
    have hi := inv_lt_one_of_one_lt₀ hq
    have hi₂ : (q ^ 2)⁻¹ ≤ q⁻¹ := inv_anti₀ (by linarith) (by nlinarith)
    have h₃ : 1 < q ^ 3 := one_lt_pow₀ hq (by decide)
    simp only [CrossAdj, problem] at hab
    rcases hab with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num [problem] <;> linarith
  have hlo := cherryLower hs.ge (fun S => (card_pos hq S).le)
    (fun a _ b _ => hprice a b) u hu
  rw [linear_cost hq, hcost]
  linarith [triple hq hu hs]

theorem bushy_optimal (hq : 1 < q) : IsOptimalPlan (problem q) bushy := by
  refine ⟨bushy_valid q, fun t ht => ?_⟩
  rw [bushy_cost]
  by_cases hb : IsBushy t
  · exact singleCherryLinearity (fun S => (card_pos hq S).le) (by decide)
      (pair_minimum q).1 (on_univ_iff_valid.mpr ht) hb
  · have h := (linear_optimal hq).2.2 t ht hb
    rw [linear_cost hq] at h
    linarith [gap hq]

private theorem cover_bound (q : ℚ) : matchingNumber (queryGraph (problem q)) ≤ 2 := by
  apply matchingNumber_le_iff.mpr
  intro M hm
  have hc : CoverOn (queryGraph (problem q)) univ {1, 2} := by
    intro x y _ _ h
    have hxy := h.2
    simp only [CrossAdj, problem] at hxy
    rcases hxy with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  exact (hm.card_le_cover hc).trans (by decide)

/-- The path is factorized on its actual query edges, with no clamp. -/
def factors (hq : 1 < q) : AlgebraComplete.Factors (problem q) where
  base _ := 1
  edge e := (problem q).card e
  floor := 0
  base_nn _ := zero_le_one
  edge_nn e _ := (card_pos hq e).le
  floor_nn := le_rfl
  formula A := by
    have inventory : queryEdges (problem q) = {{0, 1}, {1, 2}, {2, 3}} := by
      rw [← edges_eq]
      change edges (problem 1) = _
      decide
    have h : (problem q).card A =
        (∏ x ∈ A, (1 : ℚ)) * ∏ e ∈ edgesIn (queryEdges (problem q)) A, (problem q).card e := by
      rw [inventory, edgesIn, prod_filter, prod_insert (by decide),
        prod_insert (by decide), prod_singleton]
      norm_num [problem, insert_subset_iff, mul_assoc]
    rw [← h, max_eq_right (card_pos hq A).le]

/-- `D_B = L₂` is not strict, whereas `D_I > L₂`. The end prices have ratio `q`,
so this obstruction has no upper bound on dispersion even at exactly unit total product. -/
theorem zero_drift_obstruction (hq : 1 < q) :
    (problem q).card univ = 1 ∧
    (problem q).card {2, 3} / (problem q).card {0, 1} = q ∧
    IsOptimalPlan (problem q) bushy ∧ IsLinearOptimum (problem q) linear ∧
    properCost (problem q) bushy = q⁻¹ ^ 2 + q⁻¹ ∧
    properCost (problem q) linear = q⁻¹ ^ 2 + q ∧
    hD (problem q) (COut (problem q) bushy) = 1 ∧
    hD (problem q) (COut (problem q) linear) = 2 ∧
    matchingNumber (queryGraph (problem q)) = 2 := by
  have h0 := fun S => (card_pos hq S).le
  have hb : properCost (problem q) bushy = q⁻¹ ^ 2 + q⁻¹ := by
    rw [properCost, (bushy_valid q).1.2, rootCharge_of_two_le _ (by decide), bushy_cost]
    ring
  have hl : properCost (problem q) linear = q⁻¹ ^ 2 + q := by
    rw [properCost, (linear_valid q).1.1.2, rootCharge_of_two_le _ (by decide), linear_cost hq]
    ring
  obtain ⟨hbnd, e, f, he, hf, hd, heq⟩ := pair_minimum q
  have hbl : 0 < hD (problem q) (COut (problem q) bushy) := by
    refine (hD_pos_iff h0).mpr ⟨e, he, ?_⟩
    rw [bushy_cost]
    linarith [card_pos hq f]
  have hbu : hD (problem q) (COut (problem q) bushy) ≤ 1 := by
    rw [hD_le_one_iff h0, bushy_cost, add_sub_cancel_left]
    exact hbnd
  have hll : 1 < hD (problem q) (COut (problem q) linear) := by
    by_contra! hle
    have h := (hD_le_one_iff h0).mp hle e f he hf hd
    rw [linear_cost hq] at h
    linarith [gap hq]
  have hlu := hD_le_matchingNumber (problem q) (COut (problem q) linear)
  have hnu := cover_bound q
  refine ⟨balanced hq, ?_, bushy_optimal hq, linear_optimal hq, hb, hl, by omega,
    by omega, by omega⟩
  have h : 0 < q := by linarith
  norm_num [problem]
  field_simp

/-- The non-strict comparison at the *bushy* optimum is insufficient. Every
unrestricted optimum here is bushy despite passing that comparison. -/
theorem equality_not_sufficient (hq : 1 < q) :
    IsOptimalPlan (problem q) bushy ∧ PairBound (problem q) (properCost (problem q) bushy) ∧
      ∀ t, IsOptimalPlan (problem q) t → IsBushy t := by
  obtain ⟨_, _, hb, hl, hcb, _, _, _, _⟩ := zero_drift_obstruction hq
  refine ⟨hb, hcb.symm ▸ (pair_minimum q).1, fun t ht => ?_⟩
  by_contra hlin
  have h := (hl.2.2 t ht.1 hlin).trans (ht.2 bushy hb.1)
  rw [linear_cost hq, bushy_cost] at h
  linarith [gap hq]

/-- At `(1/4, 8, 1/2)`, `D_B = 3/4`, `D_I = 9/4`, and the linear budget allows two cherries. -/
theorem witness :
    (problem 2).card {0, 1} = 1/4 ∧ (problem 2).card {1, 2} = 8 ∧
    (problem 2).card {2, 3} = 1/2 ∧ (problem 2).card univ = 1 ∧
    IsOptimalPlan (problem 2) bushy ∧ IsLinearOptimum (problem 2) linear ∧
    properCost (problem 2) bushy = 3/4 ∧ properCost (problem 2) linear = 9/4 ∧
    PairBound (problem 2) (3/4) ∧ hD (problem 2) (COut (problem 2) bushy) = 1 ∧
    hD (problem 2) (COut (problem 2) linear) = 2 := by
  obtain ⟨h, _, hb, hl, hcb, hcl, hdb, hdl, _⟩ := zero_drift_obstruction (q := 2) (by decide)
  have hp := (pair_minimum 2).1
  norm_num at hcb hcl hp
  refine ⟨?_, ?_, ?_, h, hb, hl, hcb, hcl, hp, hdb, hdl⟩ <;> norm_num [problem]

end P4

namespace BalancedSpider

open SymmetricSpider

variable {m : ℕ} {q : ℚ}

/-- A deterministic balanced realization: each arm has unit product, but entering
a fresh arm from the hub is expensive. -/
def weights (m : ℕ) (q : ℚ) (hq : 1 < q) : Spider m 2 where
  centerBase := 1
  legBase _ := 1
  legEdge d := if d = 0 then q else q⁻¹
  floor := 0
  center_nonneg := zero_le_one
  base_nonneg _ := zero_le_one
  edge_nonneg _ := by
    have h : 0 < q := by linarith
    split <;> positivity

scoped instance (w : Spider m 2) : DecidableRel (spiderProblem w).Adj := by
  unfold spiderProblem; infer_instance

def outer (i : Fin m) : Finset (Vertex m 2) := {some (i, 0), some (i, 1)}

theorem balanced (m : ℕ) (hq : 1 < q) : (spiderProblem (weights m q hq)).card univ = 1 := by
  have h : 0 < q := by linarith
  norm_num [spiderProblem, weights, Fin.prod_univ_two, mul_inv_cancel₀ h.ne']

private theorem hub_lower (hq : 1 < q) {S : Finset (Vertex m 2)} (hh : none ∈ S) :
    1 ≤ (spiderProblem (weights m q hq)).card S := by
  have h : 0 < q := by linarith
  refine le_max_of_le_right ?_
  simp only [hh, ite_true, weights, one_mul]
  apply one_le_prod₀
  intro i _
  by_cases hm : some (i, (0 : Fin 2)) ∈ S
  · by_cases ht : some (i, (1 : Fin 2)) ∈ S
    · norm_num [Fin.prod_univ_two, parent, weights, hh, hm, ht, mul_inv_cancel₀ h.ne']
    · simpa [Fin.prod_univ_two, parent, weights, hh, hm, ht] using hq.le
  · simp [Fin.prod_univ_two, parent, hm]

theorem outer_price (hq : 1 < q) (i : Fin m) :
    (spiderProblem (weights m q hq)).card (outer i) = q⁻¹ := by
  have h : 0 < q := by linarith
  simp only [spiderProblem, weights, outer]
  rw [prod_eq_single_of_mem i (mem_univ i)]
  · norm_num [Fin.prod_univ_two, parent, max_eq_right (inv_nonneg.mpr h.le)]
  · intro j _ hji
    simp [hji]

/-- The non-hub side of a legal cut is a segment of just one arm. Hence with
at least two arms the hub side cannot be a singleton, so its root is charged. -/
private theorem side_lower (hm : 2 ≤ m) (hq : 1 < q) {l r : JoinTree (Vertex m 2)}
    (hh : none ∈ l.leafSet) (hn : none ∉ r.leafSet) (hu : l.leafSet ∪ r.leafSet = univ)
    (hr : On (spiderProblem (weights m q hq)) r.leafSet r) :
    1 ≤ COut (spiderProblem (weights m q hq)) l := by
  cases l with
  | leaf a =>
    simp only [JoinTree.leafSet_leaf, mem_singleton] at hh
    subst a
    obtain ⟨x, hx, _⟩ := project hr
    cases x with
    | center f =>
      exact (hn (hx ▸ center_mem_central f)).elim
    | leg i a b hab =>
      have : Nontrivial (Fin m) :=
        Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
      obtain ⟨j, hji⟩ := exists_ne i
      have h : some (j, 0) ∈ (JoinTree.leaf none).leafSet ∪ r.leafSet := hu.symm ▸ mem_univ _
      simp [← hx, Shape.support, hji] at h
  | join a b =>
    have h := hub_lower hq hh
    rw [JoinTree.leafSet_join] at h
    rw [COut_join]
    exact (h.trans (le_add_of_nonneg_right (costNonneg _ (card_nonneg _) a))).trans
      (le_add_of_nonneg_right (costNonneg _ (card_nonneg _) b))

theorem proper_lower (hm : 2 ≤ m) (hq : 1 < q) {t : JoinTree (Vertex m 2)}
    (ht : IsValidPlan (spiderProblem (weights m q hq)) t) :
    (spiderProblem (weights m q hq)).card univ + 1 ≤ COut (spiderProblem (weights m q hq)) t := by
  cases t with
  | leaf a =>
    have h := congrArg Finset.card ht.1.2
    simp [Vertex] at h
    omega
  | join l r =>
    obtain ⟨hl, hr, hc⟩ := joinChildren (on_univ_iff_valid.mpr ht)
    have hu := hc.1
    have hh : none ∈ l.leafSet ∪ r.leafSet := by rw [hu]; simp
    rw [COut_join, hu]
    rcases mem_union.mp hh with h | h
    · have h1 := side_lower hm hq h (disjoint_left.mp hc.2.1 h) hu hr
      linarith [costNonneg _ (card_nonneg (weights m q hq)) r]
    · have h1 := side_lower hm hq h (disjoint_right.mp hc.2.1 h) ((union_comm _ _).trans hu) hl
      linarith [costNonneg _ (card_nonneg (weights m q hq)) l]

private theorem outer_injective : Function.Injective (outer (m := m)) := by
  intro i j h
  have hi : some (i, 0) ∈ outer j := h ▸ (mem_insert_self _ _)
  simpa [outer] using hi

/-- The outer edges attain the vertex-cover upper bound from all middle vertices. -/
theorem outer_matching (w : Spider m 2) :
    MatchingOn (queryGraph (spiderProblem w)) univ (univ.image outer) ∧
      (univ.image (outer (m := m))).card = m ∧
      matchingNumber (queryGraph (spiderProblem w)) = m := by
  have hmatch : MatchingOn (queryGraph (spiderProblem w)) univ (univ.image outer) := by
    constructor
    · intro e he
      obtain ⟨i, _, rfl⟩ := mem_image.mp he
      refine ⟨some (i, 0), mem_univ _, some (i, 1), mem_univ _, ⟨by simp, ?_⟩, rfl⟩
      exact Or.inl ⟨i, 1, rfl, rfl⟩
    · intro e he f hf hne
      obtain ⟨i, _, rfl⟩ := mem_image.mp he
      obtain ⟨j, _, rfl⟩ := mem_image.mp hf
      have hij : i ≠ j := fun h => hne (congrArg outer h)
      change Disjoint (outer i) (outer j)
      simp [outer, hij.symm]
  have hsize : (univ.image (outer (m := m))).card = m := by
    rw [card_image_of_injective _ outer_injective, card_univ, Fintype.card_fin]
  let mid : Fin m → Vertex m 2 := fun i => some (i, 0)
  have hcover : CoverOn (queryGraph (spiderProblem w)) univ (univ.image mid) := by
    have covered (i : Fin m) (d : Fin 2) :
        parent i d ∈ univ.image mid ∨ some (i, d) ∈ univ.image mid := by
      fin_cases d <;> simp [mid, parent]
    intro x y _ _ h
    rcases h.2 with ⟨i, d, rfl, rfl⟩ | ⟨i, d, rfl, rfl⟩
    · exact covered i d
    · exact (covered i d).symm
  refine ⟨hmatch, hsize, le_antisymm (matchingNumber_le_iff.mpr ?_)
    (hsize.ge.trans hmatch.card_le_matchingNumber)⟩
  intro M hm
  exact (hm.card_le_cover hcover).trans (card_image_le.trans (by simp))

/-- Whenever `q > m`, all `m` outer pairs together cost less than the unavoidable
hub-side charge. This holds for *every* valid cap, not just for a chosen seed. -/
theorem saturated (hm : 2 ≤ m) (hq : 1 < q) (hscale : (m : ℚ) < q)
    {t : JoinTree (Vertex m 2)} (ht : IsValidPlan (spiderProblem (weights m q hq)) t) :
    hD (spiderProblem (weights m q hq)) (COut (spiderProblem (weights m q hq)) t) = m := by
  obtain ⟨hmatch, hsize, hnu⟩ := outer_matching (weights m q hq)
  refine le_antisymm ((hD_le_matchingNumber _ _).trans hnu.le) ?_
  apply le_hD (card_nonneg _) (M := univ.image outer)
  refine mem_affordableAt.mpr ⟨hsize, hmatch, ?_⟩
  apply lt_of_lt_of_le _ (proper_lower hm hq ht)
  rw [sum_image outer_injective.injOn]
  have h : 0 < q := by linarith
  simp only [outer_price hq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    add_lt_add_iff_left, ← div_eq_mul_inv]
  exact (div_lt_one h).mpr hscale

/-- Deterministic non-collapse at both attained optimum budgets, for unbounded
arm count. Choosing an arbitrarily large rational `q > m` preserves balance. -/
theorem zero_drift_obstruction (hm : 2 ≤ m) (hq : 1 < q) (hscale : (m : ℚ) < q) :
    let p := spiderProblem (weights m q hq)
    p.card univ = 1 ∧ matchingNumber (queryGraph p) = m ∧
      ∃ b l, IsOptimalPlan p b ∧ IsLinearOptimum p l ∧
        hD p (COut p b) = m ∧ hD p (COut p l) = m := by
  obtain ⟨b, hb, _⟩ := exists_optimal_symmetric_spider (weights m q hq)
  obtain ⟨l, hl⟩ := exists_linear_optimum hb.1
  exact ⟨balanced m hq, (outer_matching (weights m q hq)).2.2, b, l, hb, hl,
    saturated hm hq hscale hb.1, saturated hm hq hscale hl.1⟩

end BalancedSpider

end JoinOrder.FixedSmoothedPhase
