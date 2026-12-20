module

public import JoinOrderNext.H2ChainDomain
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.List.Permutation

@[expose] public section

/-! # Exact epigraph LP for deformed Lovász interpolation

At mass one the homogeneous rows describe a rational polytope. The epigraph is
cut out by the planes indexed by complete ideal walks. `separate` certifies that
one walk suffices to test all those inequalities, with exactly `n + 1` value
queries, and `Optimal.recover` gives an optimal ideal among these queries.
The LP algorithm itself and bit-complexity bounds are not part of this theorem.
-/

namespace JoinOrder.H2.Chain

open Finset
noncomputable section
namespace Data

variable {d : Data} {A : Mask} {L : List ℕ} {p q : d.Point} {F : Mask → ℚ} {z u : ℚ}

/-- The order indexing an epigraph row is always a permutation of the jobs. -/
theorem Walk.permutation (w : d.Walk ∅ L) : L ∈ (range d.n).toList.permutations := by
  have aux {A : Mask} {K : List ℕ} (h : d.Walk A K) :
      (K.reverse ++ A.toList).Perm (range d.n).toList := by
    induction h with
    | finish => simp
    | @step B i K _ ni _ ih =>
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact (List.Perm.append_left _ (toList_insert ni).symm).trans ih
  have rev : L.reverse.Perm (range d.n).toList := by simpa using aux w
  exact List.mem_permutations.mpr ((List.reverse_perm L).symm.trans rev)

/-- The last group of constraints is implicit; all valid permutations are
allowed, without generating them for separation. -/
structure Epigraph (d : Data) (F : Mask → ℚ) (p : d.Point) (z : ℚ) : Prop where
  unit : d.mass p = 1
  domain : d.Domain p
  cuts : ∀ L, d.Walk ∅ L → d.plane F ∅ L p ≤ z

theorem epigraph_rows : d.Epigraph F p z ↔
    d.mass p = 1 ∧ (∀ g ∈ d.rows, 0 ≤ g p) ∧
      ∀ L ∈ (range d.n).toList.permutations, d.Walk ∅ L → d.plane F ∅ L p ≤ z := by
  exact ⟨fun h => ⟨h.unit, domain_iff_rows.mp h.domain, fun L _ => h.cuts L⟩,
    fun ⟨hu, hr, hc⟩ => ⟨hu, domain_iff_rows.mpr hr, fun L w => hc L w.permutation w⟩⟩

theorem Epigraph.convex (hp : d.Epigraph F p z) (hq : d.Epigraph F q u)
    {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a + b = 1) :
    d.Epigraph F (a • p + b • q) (a * z + b * u) := by
  refine ⟨by simp [hp.unit, hq.unit, sum], domain_iff_rows.mpr ?_, ?_⟩
  · intro g m
    simp only [map_add, map_smul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (domain_iff_rows.mp hp.domain g m))
      (mul_nonneg hb (domain_iff_rows.mp hq.domain g m))
  · intro L w
    simp only [map_add, map_smul, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hp.cuts L w) ha)
      (mul_le_mul_of_nonneg_left (hq.cuts L w) hb)

theorem Ideal.epigraph (ha : d.Ideal A) (sq : d.Squares F) :
    d.Epigraph F (d.vertex A) (F A) :=
  ⟨rfl, ha.domain, fun _ w => w.support sq ha (empty_subset _)⟩

/-- The affine interpolation on the simplex returned by `locate`. -/
def cut (d : Data) (F : Mask → ℚ) (p : d.Point) : d.Form := d.plane F ∅ (d.locate p)

theorem cut_max (sq : d.Squares F) (hp : d.Domain p) (w : d.Walk ∅ L) :
    d.plane F ∅ L p ≤ d.cut F p p := by
  obtain ⟨own, mix⟩ := hp.locate
  apply mix.compare
  intro S m
  exact (w.support sq (own.query m).1 (empty_subset _)).trans_eq (own.interpolate F m).symm

theorem epigraph_iff (sq : d.Squares F) :
    d.Epigraph F p z ↔ d.mass p = 1 ∧ d.Domain p ∧ d.cut F p p ≤ z := by
  exact ⟨fun e => ⟨e.unit, e.domain, e.cuts _ e.domain.locate.1⟩,
    fun ⟨hu, hp, h⟩ => ⟨hu, hp, fun _ w => (cut_max sq hp w).trans h⟩⟩

/-- Pricing only the listed feasible masks suffices to determine the whole
separating *form*, not merely its value at the query. -/
theorem separate (sq : d.Squares F) (hp : d.Domain p) (hu : d.mass p = 1) :
    d.rows.card ≤ (d.n + 1)^2 ∧
    (queries ∅ (d.locate p)).length = d.n + 1 ∧
    (∀ S ∈ queries ∅ (d.locate p), d.Ideal S) ∧
    (∀ G : Mask → ℚ, (∀ S ∈ queries ∅ (d.locate p), F S = G S) → d.cut F p = d.cut G p) ∧
    (∀ q z, d.Epigraph F q z → d.cut F p q ≤ z) ∧
    (∀ z, d.Epigraph F p z ↔ d.cut F p p ≤ z) := by
  refine ⟨d.rows_bound, hp.query_length, fun S m => (hp.locate.1.query m).1,
    fun _ eq => d.plane_congr eq, fun _ _ e => e.cuts _ hp.locate.1, ?_⟩
  intro z
  rw [epigraph_iff sq]
  simp only [hu, hp, true_and]

/-- Scan the same `n + 1` queries for the cheapest corner. -/
def cheapest (F : Mask → ℚ) (A : Mask) : List ℕ → Mask
  | [] => A
  | i :: L =>
    let B := cheapest F (insert i A) L
    if F A ≤ F B then A else B

theorem cheapest_spec (F : Mask → ℚ) (A : Mask) (L : List ℕ) :
    cheapest F A L ∈ queries A L ∧ ∀ S ∈ queries A L, F (cheapest F A L) ≤ F S := by
  induction L generalizing A with
  | nil => simp [cheapest, queries]
  | cons i L ih =>
    obtain ⟨m, le⟩ := ih (insert i A)
    rw [queries, cheapest]
    split
    · rename_i h
      refine ⟨by simp, ?_⟩
      intro S hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact le_rfl
      · exact h.trans (le S hs)
    · rename_i h
      refine ⟨List.mem_cons_of_mem _ m, ?_⟩
      intro S hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact le_of_not_ge h
      · exact le S hs

def recover (d : Data) (F : Mask → ℚ) (p : d.Point) : Mask := cheapest F ∅ (d.locate p)

/-- Any feasible point rounds to a queried ideal without increasing its cost. -/
theorem Epigraph.round (e : d.Epigraph F p z) :
    d.recover F p ∈ queries ∅ (d.locate p) ∧ d.Ideal (d.recover F p) ∧ F (d.recover F p) ≤ z := by
  obtain ⟨w, mix⟩ := e.domain.locate
  obtain ⟨m, le⟩ := cheapest_spec F ∅ (d.locate p)
  refine ⟨m, (w.query m).1, le_trans ?_ (e.cuts _ w)⟩
  have h : (F (d.recover F p) • d.mass : d.Form) p ≤ d.plane F ∅ (d.locate p) p := by
    apply mix.compare
    intro S ms
    rw [w.interpolate F ms, LinearMap.smul_apply, smul_eq_mul, mass_vertex, mul_one]
    exact le S ms
  simpa [e.unit] using h

/-- Exact LP equivalence for every rational threshold. -/
theorem lp_iff (sq : d.Squares F) :
    (∃ p, d.Epigraph F p z) ↔ ∃ A, d.Ideal A ∧ F A ≤ z := by
  constructor
  · rintro ⟨p, e⟩
    exact ⟨_, e.round.2⟩
  · rintro ⟨A, ha, h⟩
    exact ⟨d.vertex A, rfl, ha.domain, fun L w => ((ha.epigraph sq).cuts L w).trans h⟩

structure Optimal (d : Data) (F : Mask → ℚ) (p : d.Point) (z : ℚ) : Prop where
  feasible : d.Epigraph F p z
  least : ∀ q u, d.Epigraph F q u → z ≤ u

/-- The optimum is attained at a vertex. The existence proof is finite;
separation and recovery do not perform this enumeration. -/
theorem optimal_vertex (sq : d.Squares F) : ∃ A, d.Ideal A ∧ d.Optimal F (d.vertex A) (F A) := by
  classical
  let choices := (range d.n).powerset.filter d.Ideal
  have he : d.Ideal ∅ := ⟨empty_subset _, by simp⟩
  have nonempty : choices.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr he.bound, he⟩⟩
  obtain ⟨A, m, least⟩ := exists_min_image choices F nonempty
  have ha := (mem_filter.mp m).2
  refine ⟨A, ha, ha.epigraph sq, ?_⟩
  intro q u e
  obtain ⟨_, hb, h⟩ := e.round
  exact (least _ (mem_filter.mpr ⟨mem_powerset.mpr hb.bound, hb⟩)).trans h

/-- Every LP minimizer yields an exact minimizing ideal on its located chain. -/
theorem Optimal.recover (opt : d.Optimal F p z) (sq : d.Squares F) :
    d.recover F p ∈ queries ∅ (d.locate p) ∧ d.Ideal (d.recover F p) ∧
      F (d.recover F p) = z ∧ ∀ A, d.Ideal A → F (d.recover F p) ≤ F A := by
  obtain ⟨m, ha, le⟩ := opt.feasible.round
  exact ⟨m, ha, le_antisymm le (opt.least _ _ (ha.epigraph sq)),
    fun _ hb => le.trans (opt.least _ _ (hb.epigraph sq))⟩

end Data
end
end JoinOrder.H2.Chain
