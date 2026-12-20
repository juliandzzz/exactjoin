import JoinOrderNext.H2Stage
import JoinOrderNext.H2Reach
import JoinOrderNext.H2Zero
import JoinOrderNext.H2Negative
import JoinOrderNext.H2Offers

/-! # Two-cherry exact decisions and staged reductions
`Two.reach_iff`, `Root.reach_iff`, `Root.hD_lt_iff` reduce native tree
decisions to schedules on a polynomial list of keys without any compiler
hypothesis. `Stage.reduce` eliminates the discrete searches of a projected
stage. `Program.Realizes` specifies pointwise schedule transfer. The
construction in `H2Compiler` and the unconditional theorems in `H2Exact`
discharge this interface without assuming any optimal costs. -/

namespace JoinOrder.H2
open AlgebraComplete QueryGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {p : Problem V} {d : Factors p}

/-- A boundary on each arm, allowing the empty outer interval. -/
abbrev Stops (V : Type*) [Fintype V] := Fin (Fintype.card V + 1) × Fin (Fintype.card V + 1)

/-- Infeasible edge triples need not have any stages. The scale is the
common multiplier of the prices, e.g. the positive bridge factor. -/
structure Program (V : Type*) [Fintype V] [DecidableEq V] where
  sites : Cut V → Finset (Stops V)
  stage : Cut V → Stops V → Stage V
  scale : Cut V → ℚ
  positive : ∀ k, 0 < scale k
  size : ∀ k, ∀ b ∈ sites k, (stage k b).Sized (Fintype.card V)

namespace Program

variable (P : Program V)

def numLP : ℕ := ∑ k : Cut V, ∑ b ∈ P.sites k, (P.stage k b).kept.card

theorem numLP_bound : P.numLP ≤ Fintype.card V ^ 6 * (Fintype.card V + 1)^6 := by
  let n := Fintype.card V
  have per (k : Cut V) : (∑ b ∈ P.sites k, (P.stage k b).kept.card) ≤ (n + 1)^6 := by
    calc
      _ ≤ ∑ _b ∈ P.sites k, (n + 1)^4 := sum_le_sum fun b hb =>
        (P.stage k b).kept_card.trans (Nat.pow_le_pow_left
          (Nat.succ_le_succ (P.size k b hb).negative) _)
      _ = (P.sites k).card * (n + 1)^4 := by rw [sum_const, smul_eq_mul]
      _ ≤ (n + 1)^2 * (n + 1)^4 := by
        apply Nat.mul_le_mul_right
        simpa [Stops, Fintype.card_prod, n, pow_two] using (card_le_univ (P.sites k))
      _ = _ := (pow_add _ 2 4).symm
  unfold numLP
  refine (sum_le_sum (s := (univ : Finset (Cut V))) (fun k _ => per k)).trans ?_
  rw [sum_const, smul_eq_mul, card_univ]
  exact Nat.mul_le_mul_right _ Cut.card_le

/-- Obligations on individual schedules for a physical arm compiler.
`encode` permits improving a schedule by the release exchanges; `decode`
is needed only at surviving negative words. Neither mentions LP optima. -/
structure Realizes (d : Factors p) : Prop where
  projection : ∀ k, ∀ b ∈ P.sites k, (P.stage k b).Projects
  encode : ∀ k, ∀ s : Schedule V, k.Legal s p →
    ∃ b ∈ P.sites k, ∃ q ∈ (P.stage k b).raw, ∃ L R, (P.stage k b).admissible L R ∧
      (P.stage k b).price q L R ≤ P.scale k * k.price s d
  decode : ∀ k, ∀ b ∈ P.sites k, ∀ q ∈ (P.stage k b).kept, ∀ L R,
    (P.stage k b).admissible L R →
      ∃ s : Schedule V, k.Legal s p ∧ P.scale k * k.price s d ≤ (P.stage k b).price q L R

def feasible (k : Cut V) (z : ℚ) : Prop :=
  ∃ b ∈ P.sites k, (P.stage k b).LP (P.scale k * z)

def accepts (P : Program V) (d : Factors p) (hg : (queryGraph p).IsAcyclic) (z : ℚ) : Prop :=
  (∃ e, IsValidPlan p (linear d hg e) ∧ COut p (linear d hg e) ≤ z) ∨ ∃ k, P.feasible k z

variable {P}

theorem Realizes.fixed (h : P.Realizes d) (k : Cut V) (z : ℚ) :
    (∃ s : Schedule V, k.Legal s p ∧ k.price s d ≤ z) ↔ P.feasible k z := by
  constructor
  · rintro ⟨s, hs, le⟩
    obtain ⟨b,hb,q,hq,L,R,hm,c⟩ := h.encode k s hs
    exact ⟨b,hb,(Stage.reduce (h.projection k b hb)).mpr
      ⟨q,hq,L,R,hm,c.trans (mul_le_mul_of_nonneg_left le (P.positive k).le)⟩⟩
  · rintro ⟨b,hb,q,x,e⟩
    obtain ⟨_,ha,le⟩ := e.round
    obtain ⟨L,hm,eq⟩ := Stage.realize q ha
    obtain ⟨s,hs,c⟩ := h.decode k b hb q.val q.property L _ hm
    exact ⟨s,hs,le_of_mul_le_mul_left (c.trans (eq.trans_le le)) (P.positive k)⟩

theorem Realizes.exactly_two (h : P.Realizes d) (hg : (queryGraph p).IsAcyclic)
    (hf : d.floor = 0) (z : ℚ) :
    (∃ t, IsValidPlan p t ∧ (cherries t).length = 2 ∧ COut p t ≤ z) ↔
    ∃ k, P.feasible k z := by
  rw [Two.reach_iff (d := d) hg hf]
  exact exists_congr fun k => h.fixed k z

theorem Realizes.at_most_two (h : P.Realizes d) (hg : (queryGraph p).IsAcyclic)
    (hf : d.floor = 0) (z : ℚ) :
    (∃ t, IsValidPlan p t ∧ (cherries t).length ≤ 2 ∧ COut p t ≤ z) ↔
      P.accepts d hg z := by
  rw [Root.reach_iff (d := d) hg hf]
  constructor
  · rintro ⟨e|k,m⟩
    · exact Or.inl ⟨e,m⟩
    · exact Or.inr ⟨k,(h.fixed k z).mp m⟩
  · rintro (⟨e,he⟩|⟨k,hk⟩)
    · exact ⟨.inl e,he⟩
    · exact ⟨.inr k,(h.fixed k z).mpr hk⟩

/-- Closed caps work even at the boundary of the *strict* matching test.
The native reduction may replace a zero-cost tie by a different plan. -/
theorem Realizes.capped [DecidableRel p.Adj] (h : P.Realizes d) (hg : (queryGraph p).IsAcyclic)
    (hf : d.floor = 0) {U z : ℚ} (hd : XPComplete.hD p U ≤ 2) (hz : z ≤ U) :
    (∃ t, IsValidPlan p t ∧ COut p t ≤ z) ↔
      P.accepts d hg z := by
  rw [Root.hD_le_iff hg hf hd hz, ← Root.reach_iff hg hf]
  exact h.at_most_two hg hf z

theorem Realizes.strict [DecidableRel p.Adj] (h : P.Realizes d) (hg : (queryGraph p).IsAcyclic)
    (hf : d.floor = 0) {U : ℚ} (hd : XPComplete.hD p U ≤ 2) :
    (∃ t, IsValidPlan p t ∧ COut p t < U) ↔
      ∃ z < U, P.accepts d hg z := by
  constructor
  · rintro ⟨t,ht,hu⟩
    exact ⟨_,hu,(h.at_most_two hg hf _).mp ⟨t,ht,Root.strict_cherries d.card_nn hd ht hu,le_rfl⟩⟩
  · rintro ⟨z,hz,ok⟩
    obtain ⟨t,ht,_,hc⟩ := (h.at_most_two hg hf z).mpr ok
    exact ⟨t,ht,hc.trans_lt hz⟩

/-- Exact optimum equivalence includes attainment and infeasibility: no
claim at an unattained lower bound. -/
theorem Realizes.optimal (h : P.Realizes d) (hg : (queryGraph p).IsAcyclic)
    (hf : d.floor = 0) (z : ℚ) :
    IsLeast {x | ∃ t, IsValidPlan p t ∧ (cherries t).length = 2 ∧ COut p t = x} z ↔
    IsLeast {x | ∃ k, P.feasible k x} z := by
  constructor
  · rintro ⟨⟨t,ht,hh,eq⟩,least⟩
    refine ⟨(h.exactly_two hg hf _).mp ⟨t,ht,hh,eq.le⟩, ?_⟩
    intro x hx
    obtain ⟨s,hs,hc,le⟩ := (h.exactly_two hg hf x).mpr hx
    exact (least (show COut p s ∈ _ from ⟨s,hs,hc,rfl⟩)).trans le
  · rintro ⟨ok,least⟩
    obtain ⟨t,ht,hh,le⟩ := (h.exactly_two hg hf z).mpr ok
    have best (s : JoinTree V) (hs : IsValidPlan p s) (hc : (cherries s).length = 2) : z ≤ COut p s :=
      least ((h.exactly_two hg hf _).mp ⟨s,hs,hc,le_rfl⟩)
    refine ⟨⟨t,ht,hh,le_antisymm le (best _ ht hh)⟩,?_⟩
    rintro x ⟨s,hs,hc,rfl⟩
    exact best s hs hc

/-- Compiling only the positive perturbation suffices. Apply the predicate
to the original tree, not to its cost or to a perturbed matching bound. -/
private theorem transfer (d : Factors p) (S : JoinTree V → Prop) (T : ℚ → Prop) (z : ℚ)
    (f : ∀ t, IsValidPlan p t → (T (COut p t) ↔ COut (Zero.problem d) t ≤ z)) :
    (∃ t, IsValidPlan p t ∧ S t ∧ T (COut p t)) ↔
      ∃ t, IsValidPlan (Zero.problem d) t ∧ S t ∧ COut (Zero.problem d) t ≤ z := by
  constructor
  · rintro ⟨t, ht, hs, hc⟩
    exact ⟨t, (Zero.valid_iff d t).mpr ht, hs, (f t ht).mp hc⟩
  · rintro ⟨t, ht, hs, hc⟩
    have hv := (Zero.valid_iff d t).mp ht
    exact ⟨t, hv, hs, (f t hv).mpr hc⟩

theorem Realizes.exactly_two_filled (h : P.Realizes (Zero.factors d))
    (hg : (queryGraph p).IsAcyclic) (hf : d.floor = 0) (z : ℚ) :
    (∃ t, IsValidPlan p t ∧ (cherries t).length = 2 ∧ COut p t ≤ z) ↔
      ∃ k, P.feasible k (Zero.cutoff d (Zero.D d * z).floor) :=
  (transfer d (fun t => (cherries t).length = 2) (· ≤ z) _
    (fun _ ht => Zero.closed d hf ht z)).trans (h.exactly_two hg (Zero.floor_eq d) _)

theorem Realizes.at_most_two_filled (h : P.Realizes (Zero.factors d))
    (hg : (queryGraph p).IsAcyclic) (hf : d.floor = 0) (z : ℚ) :
    (∃ t, IsValidPlan p t ∧ (cherries t).length ≤ 2 ∧ COut p t ≤ z) ↔
      P.accepts (Zero.factors d) hg (Zero.cutoff d (Zero.D d * z).floor) :=
  (transfer d (fun t => (cherries t).length ≤ 2) (· ≤ z) _
    (fun _ ht => Zero.closed d hf ht z)).trans (h.at_most_two hg (Zero.floor_eq d) _)

theorem Realizes.capped_filled [DecidableRel p.Adj] (h : P.Realizes (Zero.factors d))
    (hg : (queryGraph p).IsAcyclic) (hf : d.floor = 0) {U z : ℚ}
    (hd : XPComplete.hD p U ≤ 2) (hz : z ≤ U) :
    (∃ t, IsValidPlan p t ∧ COut p t ≤ z) ↔
      P.accepts (Zero.factors d) hg (Zero.cutoff d (Zero.D d * z).floor) := by
  rw [Root.hD_le_iff hg hf hd hz, ← Root.reach_iff hg hf]
  exact h.at_most_two_filled hg hf z

/-- A single closed LP test per surviving word, with the strict matching
cap checked before perturbation. No assumption on the new matching number. -/
theorem Realizes.strict_filled [DecidableRel p.Adj] (h : P.Realizes (Zero.factors d))
    (hg : (queryGraph p).IsAcyclic) (hf : d.floor = 0) {U : ℚ} (hd : XPComplete.hD p U ≤ 2) :
    (∃ t, IsValidPlan p t ∧ COut p t < U) ↔
      P.accepts (Zero.factors d) hg (Zero.cutoff d ((Zero.D d * U).ceil - 1)) := by
  rw [Root.hD_lt_iff hg hf hd, ← Root.reach_lt_iff hg hf]
  exact (transfer d (fun t => (cherries t).length ≤ 2) (· < U) _
    (fun _ ht => Zero.strict_cut d hf ht U)).trans (h.at_most_two hg (Zero.floor_eq d) _)

end Program
end
end JoinOrder.H2
