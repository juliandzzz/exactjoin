import JoinOrderNext.CostBasic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Telescoping costs on full plans and on tree split traces
-/

namespace JoinOrder.CostEquivalence

open QueryGraph
noncomputable section

variable {R : Type*} [Fintype R] [DecidableEq R] {p : Problem R} {c : LocalCost}
  {cap : Bool}

theorem planCost_output (p : Problem R) (t : JoinTree R) :
    planCost (fun _ _ z => z) p t = (COut p t : ℝ) := by
  induction t with
  | leaf => simp [planCost]
  | join _ _ ihl ihr => simp [planCost, ihl, ihr]

theorem SameRanking.sameOpt (h : SameRanking c p) : SameOpt c p := by
  intro t
  exact ⟨fun ht => ⟨ht.1, fun s hs => (h t s ht.1 hs).mp (ht.2 s hs)⟩,
    fun ht => ⟨ht.1, fun s hs => (h t s ht.1 hs).mpr (ht.2 s hs)⟩⟩

theorem sameRanking_of_affine {a k : ℝ} (ha : 0 < a)
    (h : ∀ t, IsValidPlan p t → planCost c p t = a * (COut p t : ℝ) + k) :
    SameRanking c p := by
  intro t s ht hs
  rw [h t ht, h s hs, add_le_add_iff_right, mul_le_mul_iff_right₀ ha, Rat.cast_le]

def boundary (P : ℚ → ℝ) (p : Problem R) (S : Finset R) : ℝ :=
  (∑ v ∈ S, P (p.card {v})) - P (p.card S)

private theorem telescope {a : ℝ} {P : ℚ → ℝ}
    (h : ∀ L T, Disjoint L T →
      c (p.card L) (p.card T) (p.card (L ∪ T)) = a * p.card (L ∪ T) +
        P (p.card L) + P (p.card T) - P (p.card (L ∪ T)))
    (t : JoinTree R) (ht : t.leaves.Nodup) :
    planCost c p t = a * (COut p t : ℝ) + boundary P p t.leafSet := by
  induction t with
  | leaf => simp [planCost, boundary]
  | join l r ihl ihr =>
    have hd := children_leafSets_disjoint l r ht
    obtain ⟨hl, hr, _⟩ := List.nodup_append.mp ht
    rw [planCost, h _ _ hd, ihl hl, ihr hr, COut_join, JoinTree.leafSet_join]
    unfold boundary
    rw [Finset.sum_union hd, Rat.cast_add, Rat.cast_add]
    ring

/-- A. No sign, topology, or factorization hypotheses are needed to telescope. -/
theorem nodeGauge_cost {a : ℝ} {P : ℚ → ℝ}
    (h : ∀ x y z, c x y z = a * z + P x + P y - P z)
    (p : Problem R) {t : JoinTree R} (ht : IsFullPlan t) :
    planCost c p t = a * (COut p t : ℝ) + (∑ v : R, P (p.card {v})) -
      P (p.card Finset.univ) := by
  rw [telescope (a := a) (P := P) (fun _ _ _ => h _ _ _) t ht.1, ht.2, boundary]
  ring

theorem nodeGauge_ranking {a : ℝ} {P : ℚ → ℝ} (ha : 0 < a)
    (h : ∀ x y z, c x y z = a * z + P x + P y - P z) (p : Problem R) :
    SameRanking c p := by
  apply sameRanking_of_affine (k := boundary P p Finset.univ) ha
  intro t ht
  rw [nodeGauge_cost h p ht.1, boundary]
  ring

def NodeForm (cap : Bool) (c : LocalCost) : Prop :=
  ∃ (a : ℝ) (P : ℚ → ℝ), 0 < a ∧ ∀ x y z, ValidTriple cap x y z →
    c x y z = a * z + P x + P y - P z

def TreeForm (cap : Bool) (c : LocalCost) : Prop :=
  ∃ (a : ℝ) (P E : ℚ → ℝ), 0 < a ∧ ∀ x y z, ValidTriple cap x y z →
    c x y z = a * z + P x + P y - P z + E (z / (x*y))

/-- Pointwise agreement is needed only at disjoint joins with a crossing edge. -/
theorem planCost_congr {d : LocalCost}
    (h : ∀ L T, Disjoint L T → HasCrossingEdge p L T →
      c (p.card L) (p.card T) (p.card (L ∪ T)) = d (p.card L) (p.card T) (p.card (L ∪ T)))
    {t : JoinTree R} (ht : t.leaves.Nodup) (hn : NoCrossProducts p t) :
    planCost c p t = planCost d p t := by
  induction t with
  | leaf => rfl
  | join l r ihl ihr =>
    obtain ⟨hl, hr, _⟩ := List.nodup_append.mp ht
    rw [planCost, planCost, h _ _ (children_leafSets_disjoint l r ht) hn.1,
      ihl hl hn.2.1, ihr hr hn.2.2]

/-- A table need not itself be factorized for its local costs to be certified. -/
def Admissible (cap : Bool) (p : Problem R) : Prop :=
  ∀ L T, Disjoint L T → HasCrossingEdge p L T →
    ValidTriple cap (p.card L) (p.card T) (p.card (L ∪ T))

theorem nodeGauge_cost_on {a : ℝ} {P : ℚ → ℝ}
    (h : ∀ x y z, ValidTriple cap x y z → c x y z = a * z + P x + P y - P z)
    (hv : Admissible cap p) {t : JoinTree R} (ht : IsValidPlan p t) :
    planCost c p t = a * (COut p t : ℝ) + boundary P p Finset.univ := by
  let d : LocalCost := fun x y z => a * z + P x + P y - P z
  rw [planCost_congr (d := d) (fun L T hd he => h _ _ _ (hv L T hd he)) ht.1.1 ht.2,
    nodeGauge_cost (a := a) (P := P) (fun _ _ _ => rfl) p ht.1, boundary]
  ring

/-- Outside the reachable domain finite tests do not constrain `c`. -/
theorem NodeForm.ranking (h : NodeForm cap c) (hv : Admissible cap p) : SameRanking c p := by
  obtain ⟨a, P, ha, hc⟩ := h
  exact sameRanking_of_affine ha fun _ ht => nodeGauge_cost_on hc hv ht

namespace FactorizedProblem

variable (q : FactorizedProblem cap R)

theorem inventory (h : q.E.card + 1 = Fintype.card R) : TreeInventory q.problem q.E where
  edgeSize e he := (q.size e he).ge
  coversAdj _ hxy := q.crossing_mem hxy
  edgeCount := h

theorem card_pos (S : Finset R) : 0 < q.problem.card S :=
  mul_pos (Finset.prod_pos fun i _ => q.base i)
    (Finset.prod_pos fun e he => (q.factor e (Finset.mem_filter.mp he).1).1)

theorem valid (L T : Finset R) (hd : Disjoint L T) :
    ValidTriple cap (q.problem.card L) (q.problem.card T) (q.problem.card (L ∪ T)) := by
  refine ⟨q.card_pos _, q.card_pos _, q.card_pos _, fun hc => ?_⟩
  have hsub : edgesIn q.E L ∪ edgesIn q.E T ⊆ edgesIn q.E (L ∪ T) :=
    Finset.union_subset (edgesIn_mono Finset.subset_union_left)
      (edgesIn_mono Finset.subset_union_right)
  have hle := Finset.prod_le_prod_of_subset_of_le_one₀ (f := q.f) hsub
    (fun e he => (q.factor e (Finset.mem_filter.mp he).1).1.le)
    (fun e he _ => (q.factor e (Finset.mem_filter.mp he).1).2 hc)
  rw [Finset.prod_union (edgesIn_disjoint (fun e he => (q.size e he).ge) hd)] at hle
  simp only [problem, Finset.prod_union hd]
  rw [mul_mul_mul_comm (∏ x ∈ L, q.b x) (∏ e ∈ edgesIn q.E L, q.f e)]
  exact mul_le_mul_of_nonneg_left hle (mul_pos (Finset.prod_pos fun i _ => q.base i)
    (Finset.prod_pos fun i _ => q.base i)).le

theorem admissible : Admissible cap q.problem := fun L T hd _ => q.valid L T hd

theorem bridge_ratio {L T e : Finset R} (hd : Disjoint L T) (hb : Bridge q.E L T e) :
    q.problem.card (L ∪ T) / (q.problem.card L * q.problem.card T) = q.f e := by
  rw [div_eq_iff (mul_pos (q.card_pos _) (q.card_pos _)).ne']
  have hnot : e ∉ edgesIn q.E L ∪ edgesIn q.E T :=
    fun h => (Finset.mem_union.mp h).elim hb.2.1 hb.2.2.1
  simp only [problem, hb.2.2.2, Finset.prod_insert hnot, Finset.prod_union hd,
    Finset.prod_union (edgesIn_disjoint (fun i hi => (q.size i hi).ge) hd)]
  ring

private theorem trace_cost (E : ℚ → ℝ) (c : LocalCost) {t : JoinTree R}
    (hn : t.leaves.Nodup) {es : List (Finset R)} (hs : SplitTrace q.E t es) (he : es.Nodup) :
    planCost (fun x y z => c x y z + E (z / (x*y))) q.problem t =
      planCost c q.problem t + ∑ e ∈ es.toFinset, E (q.f e) := by
  induction t generalizing es with
  | leaf => simp [show es = [] from hs, planCost]
  | join l r ihl ihr =>
    obtain ⟨e, ls, rs, hb, hl, hr, rfl⟩ := hs
    obtain ⟨hnl, hnr, _⟩ := List.nodup_append.mp hn
    obtain ⟨hem, hnd⟩ := List.nodup_cons.mp he
    obtain ⟨hls, hrs, _⟩ := List.nodup_append.mp hnd
    rw [planCost, planCost, q.bridge_ratio (children_leafSets_disjoint l r hn) hb,
      ihl hnl hl hls, ihr hnr hr hrs, List.toFinset_cons,
      Finset.sum_insert (by simpa using hem), List.toFinset_append,
      Finset.sum_union (disjoint_toFinset_of_nodup_append ls rs hnd)]
    ring

/-- B. Every edge is priced exactly once, in the order of the certified split trace. -/
theorem edgeGauge_cost (h : TreeInventory q.problem q.E) (E : ℚ → ℝ) (c : LocalCost)
    {t : JoinTree R} (ht : IsValidPlan q.problem t) :
    planCost (fun x y z => c x y z + E (z / (x*y))) q.problem t =
      planCost c q.problem t + ∑ e ∈ q.E, E (q.f e) := by
  obtain ⟨es, hs, hn, he⟩ := full_split_inventory h ht
  rw [q.trace_cost E c ht.1.1 hs hn, he]

end FactorizedProblem

/-- The factor constraint describes exactly the reachable triples: one edge
already realizes each of them. -/
theorem validTriple_iff_realizable {x y z : ℚ} :
    ValidTriple cap x y z ↔ ∃ q : FactorizedProblem cap (Fin 2), q.problem.Adj 0 1 ∧
      q.problem.card {0} = x ∧ q.problem.card {1} = y ∧ q.problem.card {0, 1} = z := by
  constructor
  · rintro ⟨hx, hy, hz, hc⟩
    let q : FactorizedProblem cap (Fin 2) := {
      E := {{0, 1}}
      b := fun i => if i = 0 then x else y
      f := fun _ => z/(x*y)
      size := by decide
      base := fun i => by split; exact hx; exact hy
      factor := fun _ _ => Factor.div hz (mul_pos hx hy) hc }
    refine ⟨q, ⟨by decide, by simp [q]⟩, ?_, ?_, ?_⟩
    · rw [q.card_singleton]; simp [q]
    · rw [q.card_singleton]; simp [q]
    · simp +decide [q, FactorizedProblem.problem, edgesIn, Finset.filter_singleton]
      field_simp
  · rintro ⟨q, _, rfl, rfl, rfl⟩
    simpa only [Finset.singleton_union] using q.valid {0} {1} (by decide)

theorem TreeForm.ranking (h : TreeForm cap c) (q : FactorizedProblem cap R)
    (htree : TreeInventory q.problem q.E) : SameRanking c q.problem := by
  obtain ⟨a, P, E, ha, hc⟩ := h
  let d : LocalCost := fun x y z => c x y z - E (z / (x*y))
  have heq : c = fun x y z => d x y z + E (z / (x*y)) := by funext x y z; simp [d]
  have hd : NodeForm cap d := by
    refine ⟨a, P, ha, fun x y z hv => ?_⟩
    simp [d, hc x y z hv]
  intro s t hs ht
  rw [heq, q.edgeGauge_cost htree E d hs, q.edgeGauge_cost htree E d ht,
    add_le_add_iff_right]
  exact hd.ranking q.admissible _ _ hs ht

end
end JoinOrder.CostEquivalence
