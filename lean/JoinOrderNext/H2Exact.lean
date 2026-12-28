import JoinOrderNext.H2Linear
import JoinOrderNext.H2Grid
import JoinOrderNext.H2Planar
import JoinOrderNext.H2Scan

/-! # Exact two-cherry optimization on floor-free trees

`compile` builds the same finite family before any decision threshold is
given. `optimal_two`, `optimal_upto` and `optimal_capped` recover the
original minimum from the least LP value, even with zero primitives.
`polynomial` counts the planar pruning LPs as well as the retained words,
and bounds LP coordinates, domain rows and the entire separating walk.
It is not a machine-time bound or a formalization of an LP solver. -/

namespace JoinOrder.H2
open AlgebraComplete QueryGraph Finset Chain
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {p : Problem V}

/-- The native bridge is discharged on every positive factorization. -/
theorem Compiler.realizes (d : Factors p) (hg : (queryGraph p).IsAcyclic) (hf : d.floor = 0)
    (hb : ∀ v, 0 < d.base v) (he : ∀ e, 0 < d.edge e) :
    (Compiler.build d hg hf hb he).Realizes d := by
  refine ⟨fun _ _ _ => Stage.projects _, ?_, ?_⟩
  · intro k s hs
    obtain ⟨b,hb,q,hq,rest⟩ := Compiler.encode hg hf hb he k s hs
    exact ⟨b,hb,q,Envelope.envelope_subset _ _ hq,rest⟩
  · exact fun k b h q hq L R _ => Compiler.decode hg hf hb he k b h q hq L R

variable (d : Factors p) (hg : (queryGraph p).IsAcyclic)

theorem compile_filled : (compile d hg).Realizes (Zero.factors d) :=
  Compiler.realizes (Zero.factors d) hg (Zero.floor_eq d) (Zero.base_pos d) (Zero.edge_pos d)

/-- No positivity is required of entries indexed by nonedges. -/
theorem compile_positive (hf : d.floor = 0) (hb : ∀ v, 0 < d.base v)
    (he : ∀ e ∈ queryEdges p, 0 < d.edge e) : (compile d hg).Realizes d :=
  (compile_filled d hg).transport hg hf (Zero.floor_eq d) (Zero.unchanged d hf hb he)

/-- A homogeneous point has one mass coordinate and `right.data.n`
other coordinates. Add one variable for the epigraph height. The mass
equation is separate from the explicit domain rows. -/
theorem polynomial :
    let P := compile d hg
    let n := Fintype.card V
    P.totalLP ≤ n ^ 6 * (n + 1)^6 * (2 * n + 1) ∧
    P.numLP ≤ n ^ 6 * (n + 1)^6 ∧ Fintype.card (V × V) = n ^ 2 ∧
    ∀ k, ∀ b ∈ P.sites k, let e := P.stage k b
      e.planar.kept = e.kept ∧ (∀ C ∈ e.planar.layers, C.card ≤ 2 * (n + 1)^4) ∧
      e.right.data.n + 2 ≤ n + 2 ∧ e.kept.card ≤ (n + 1)^4 ∧
      e.right.data.rows.card ≤ (n + 1)^2 ∧
      ∀ (r : e.Pick) (x : e.right.data.Point), e.right.data.Domain x → e.right.data.mass x = 1 →
        let qs := Data.queries ∅ (e.right.data.locate x)
        qs.length ≤ n + 1 ∧ (∀ M ∈ qs, (e.project r M).length ≤ n + 1) ∧
        (∀ G, (∀ M ∈ qs, e.value r M = G M) → e.right.data.cut (e.value r) x = e.right.data.cut G x) ∧
        (∀ z, e.right.data.Epigraph (e.value r) x z ↔ e.right.data.cut (e.value r) x x ≤ z) := by
  let P := compile d hg
  let n := Fintype.card V
  refine ⟨P.totalLP_bound, P.numLP_bound, by simp only [Fintype.card_prod, pow_two], ?_⟩
  intro k b hb
  let e := P.stage k b
  have size : e.Sized n := P.size k b hb
  have dim : e.right.data.n ≤ n := e.right.job_bound.trans (by unfold Stage.Sized at size; omega)
  have width := (Envelope.sweep_layers e.seed e.neg e.ranked).2
  refine ⟨e.planar_eq, fun C h => (width C h).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.succ_le_succ size.negative) _)), Nat.add_le_add_right dim 2,
    e.kept_card.trans (Nat.pow_le_pow_left (Nat.succ_le_succ size.negative) _),
    e.right.data.rows_bound.trans (Nat.pow_le_pow_left (Nat.succ_le_succ dim) _),?_⟩
  exact fun r _ hx hu => (Stage.bounds size e.projects r hx hu).2.2

namespace Exact

/-- Minimize these LPs once, on the positive fill. -/
def two (y : ℚ) : Prop := ∃ k, (compile d hg).feasible k y

/-- Include the ordered one-seed candidates and the singleton case. -/
def upto (y : ℚ) : Prop :=
  (∃ e, let t := direct (Zero.factors d) (Zero.base_pos d) (Zero.edge_pos d) e
        IsValidPlan (Zero.problem d) t ∧ COut (Zero.problem d) t ≤ y) ∨ two d hg y

private theorem use_direct (y : ℚ) :
    (compile d hg).accepts (Zero.factors d) hg y ↔ upto d hg y :=
  or_congr (exists_congr fun e => direct_iff (Zero.factors d) hg (Zero.floor_eq d)
    (Zero.base_pos d) (Zero.edge_pos d) e y) Iff.rfl

variable (hf : d.floor = 0)
include hf

theorem exactly_two (z : ℚ) :
    (∃ t, IsValidPlan p t ∧ (cherries t).length = 2 ∧ COut p t ≤ z) ↔
    two d hg (Zero.cutoff d (Zero.D d * z).floor) :=
  (compile_filled d hg).exactly_two_filled hg hf z

theorem at_most_two (z : ℚ) :
    (∃ t, IsValidPlan p t ∧ (cherries t).length ≤ 2 ∧ COut p t ≤ z) ↔
    upto d hg (Zero.cutoff d (Zero.D d * z).floor) :=
  ((compile_filled d hg).at_most_two_filled hg hf z).trans (use_direct d hg _)

theorem optimal_two (x : ℚ) :
    IsLeast {y | ∃ t, IsValidPlan p t ∧ (cherries t).length = 2 ∧ COut p t = y} x ↔
    ∃ y, IsLeast {z | two d hg z} y ∧ Zero.unscale d y = x :=
  Zero.minimize d hf (fun t => (cherries t).length = 2) (two d hg)
    ((compile_filled d hg).exactly_two hg (Zero.floor_eq d)) x

theorem optimal_upto (x : ℚ) :
    IsLeast {y | ∃ t, IsValidPlan p t ∧ (cherries t).length ≤ 2 ∧ COut p t = y} x ↔
    ∃ y, IsLeast {z | upto d hg z} y ∧ Zero.unscale d y = x :=
  Zero.minimize d hf (fun t => (cherries t).length ≤ 2) (upto d hg)
    (fun z => ((compile_filled d hg).at_most_two hg (Zero.floor_eq d) z).trans (use_direct d hg z)) x

variable [DecidableRel p.Adj] {U : ℚ} (hd : XPComplete.hD p U ≤ 2)
include hd

theorem improves :
    (∃ t, IsValidPlan p t ∧ COut p t < U) ↔
    upto d hg (Zero.cutoff d ((Zero.D d * U).ceil - 1)) :=
  ((compile_filled d hg).strict_filled hg hf hd).trans (use_direct d hg _)

theorem capped {z : ℚ} (hz : z ≤ U) :
    (∃ t, IsValidPlan p t ∧ COut p t ≤ z) ↔ upto d hg (Zero.cutoff d (Zero.D d * z).floor) :=
  ((compile_filled d hg).capped_filled hg hf hd hz).trans (use_direct d hg _)

/-- For unrestricted optimization, the matching cap has to be an actual
upper bound. A bare number only gives the preceding two decision results. -/
theorem optimal_capped (inc : ∃ t, IsValidPlan p t ∧ COut p t ≤ U) (x : ℚ) :
    (∃ t, IsOptimalPlan p t ∧ COut p t = x) ↔
    ∃ y, IsLeast {z | upto d hg z} y ∧ Zero.unscale d y = x := by
  rw [← optimal_upto d hg hf]
  have below {z : ℚ} (hz : z ≤ U) :=
    (capped d hg hf hd hz).trans (at_most_two d hg hf z).symm
  constructor
  · rintro ⟨t,⟨ht,best⟩,rfl⟩
    obtain ⟨a,ha,le⟩ := inc
    obtain ⟨u,hu,shape,price⟩ := (below ((best a ha).trans le)).mp ⟨t,ht,le_rfl⟩
    refine ⟨⟨u,hu,shape,le_antisymm price (best u hu)⟩,?_⟩
    rintro z ⟨v,hv,_,rfl⟩; exact best v hv
  · rintro ⟨⟨t,ht,shape,rfl⟩,least⟩
    obtain ⟨u,hu,su,le⟩ := (below le_rfl).mp inc
    have cap : COut p t ≤ U := (least (show COut p u ∈ _ from ⟨u,hu,su,rfl⟩)).trans le
    refine ⟨t,⟨ht,?_⟩,rfl⟩
    intro v hv
    rcases le_total U (COut p v) with h | h
    · exact cap.trans h
    obtain ⟨w,hw,sw,cost⟩ := (below h).mp ⟨v,hv,le_rfl⟩
    exact (least (show COut p w ∈ _ from ⟨w,hw,sw,rfl⟩)).trans cost

end Exact
end
end JoinOrder.H2
