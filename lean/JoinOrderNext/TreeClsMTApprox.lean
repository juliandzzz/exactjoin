import JoinOrderNext.TreeClsMTExact
import JoinOrderNext.TreeClsMTFPTASReplay

namespace JoinOrder.TreeClsMT

open Finset JoinTree

variable {V : Type*} [DecidableEq V] {G : Rooted V} {s : State V} {i : V}

open FPTAS

variable [Fintype V] {ord : V → ℕ} {t : JoinTree V} {D : Deriv V}
variable {b e : V → ℚ} {c : ℕ} {ε : ℚ}

/-- The unused coordinates of the initial port vector are immaterial. -/
def initialPorts (G : Rooted V) (b e : V → ℚ) : V → ℚ :=
  Function.update (G.data true b e).q G.root (b G.root)

def rounded (G : Rooted V) (b e : V → ℚ) (c : ℕ) (ε : ℚ) (D : Deriv V) : ℚ :=
  D.cost (R (K₀ c (Fintype.card V) ε)) (initialPorts G b e)

def FullDerivation (G : Rooted V) (ord : V → ℕ) (b e : V → ℚ) (t : JoinTree V)
    (D : Deriv V) : Prop := Compiled G ord (G.data true b e) (State.initial G) t D

/-- Exact execution and the product-potential estimate specialized to the actual
grammar. `D` and the replayed join tree have the same structural choices. -/
theorem full_error (hc : CoreBound G c) (hp : (G.data true b e).Positive)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hD : FullDerivation G ord b e t D) :
    IsValidPlan (G.problem true b e) t ∧ D.depth ≤ 2 * Fintype.card V ∧
    D.cost id (initialPorts G b e) = COut (G.problem true b e) t ∧
    rounded G b e c ε D ≤ COut (G.problem true b e) t ∧
    COut (G.problem true b e) t ≤ (α (K₀ c (Fintype.card V) ε)) ^
      (2 * (c + 1) * Fintype.card V) * rounded G b e c ε D ∧
    (α (K₀ c (Fintype.card V) ε)) ^ (2 * (c + 1) * Fintype.card V) * rounded G b e c ε D ≤
      (1 + ε) * rounded G b e c ε D := by
  unfold FullDerivation at hD
  have h := hD.realizes (c := c) rfl hp (fun _ _ => hc.card_J)
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨G.root⟩
  have hd : D.depth ≤ 2 * Fintype.card V := by
    have h₁ := h.depth
    have h₂ := (State.proper_initial G).measure_le
    omega
  have hx : ∀ j ∈ D.ports, 0 < initialPorts G b e j := by
    intro j hj
    rw [h.labels] at hj
    simp [ports,State.initial] at hj
    subst j
    simpa [initialPorts,Rooted.data] using (hp rfl).1 G.root
  have he : D.cost id (initialPorts G b e) = COut (G.problem true b e) t :=
    (h.exact _ _ (Inputs.initial (State.proper_initial G) rfl)).trans hD.generates.exact_cost
  have hr := Deriv.power_bounds h.valid hd hx (K₀_pos (c := c) hn hε)
  rw [he] at hr
  exact ⟨hD.generates.valid,hd,he,hr.2.1,hr.2.2,
    mul_le_mul_of_nonneg_right (α_pow_le hn hε hε1) hr.1⟩

/-- Any rounded minimizer gives an exact valid plan within the prescribed factor
of every unrestricted competitor. No division by an optimum is needed. -/
theorem replay_optimal (hc : CoreBound G c) (hp : (G.data true b e).Positive)
    (ho : Respects G (G.data true b e) ord) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hD : FullDerivation G ord b e t D)
    (hmin : ∀ u E, FullDerivation G ord b e u E → rounded G b e c ε D ≤ rounded G b e c ε E) :
    IsValidPlan (G.problem true b e) t ∧ ∀ u, IsValidPlan (G.problem true b e) u →
      COut (G.problem true b e) t ≤ (1 + ε) * COut (G.problem true b e) u := by
  obtain ⟨v,hv,hbest⟩ := mt_optimal hp ho
  obtain ⟨E,hE⟩ := FPTAS.compile (G.data true b e) hv
  obtain ⟨ht,_,_,_,hr,ha⟩ := full_error hc hp hε hε1 hD
  have he := (full_error hc hp hε hε1 (t := v) (D := E) (ord := ord) hE).2.2.2.1
  refine ⟨ht,fun u hu => (hr.trans ha).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (((hmin v E hE).trans he).trans (hbest.2 u hu)) (by positivity)

/-- Existence of a minimizer over the finite set of all complete compiled
derivations, with its backpointer replay at the original, unrounded weights. -/
theorem multiplicative_fptas (hc : CoreBound G c) (hp : (G.data true b e).Positive)
    (ho : Respects G (G.data true b e) ord) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ t D, FullDerivation G ord b e t D ∧
      (∀ u E, FullDerivation G ord b e u E → rounded G b e c ε D ≤ rounded G b e c ε E) ∧
      IsValidPlan (G.problem true b e) t ∧ ∀ u, IsValidPlan (G.problem true b e) u →
        COut (G.problem true b e) t ≤ (1 + ε) * COut (G.problem true b e) u := by
  obtain ⟨v,hv,_⟩ := mt_optimal hp ho
  obtain ⟨E,hE⟩ := FPTAS.compile (G.data true b e) hv
  have hf := Compiled.finite G ord (G.data true b e) (State.initial G)
  obtain ⟨D,⟨t,ht⟩,hmin⟩ := Set.exists_min_image _ (rounded G b e c ε) hf ⟨E,v,hE⟩
  have hm : ∀ u A, FullDerivation G ord b e u A → rounded G b e c ε D ≤ rounded G b e c ε A :=
    fun u A h => hmin A ⟨u,h⟩
  exact ⟨t,D,ht,hm,replay_optimal hc hp ho hε hε1 ht hm⟩

end JoinOrder.TreeClsMT
