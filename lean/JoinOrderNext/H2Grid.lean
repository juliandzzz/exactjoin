import JoinOrderNext.H2Poly

/-! # Exact recovery from a single perturbed optimization

The LPs can be minimized once, on the positive fill. The original minimum
is obtained by one floor at the original common denominator. The grid
argument below is only a proof of attainment, not a search routine. -/

namespace JoinOrder.H2
open AlgebraComplete QueryGraph Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {p : Problem V}

namespace Zero

/-- Strict positivity is required only on actual input primitives. -/
theorem unchanged (d : Factors p) (hf : d.floor = 0) (hb : ∀ v, 0 < d.base v)
    (he : ∀ e ∈ queryEdges p, 0 < d.edge e) : problem d = p := by
  have card : (problem d).card = p.card := by
    funext X
    rw [raw_card d hf X]
    unfold problem Factors.raw
    dsimp only
    congr 1
    · exact prod_congr rfl fun v _ => ite_eq_left (hb v)
    · exact prod_congr rfl fun e h => ite_eq_left (he e (mem_filter.mp h).1)
  exact congrArg (Problem.mk p.Adj) card

def unscale (d : Factors p) (y : ℚ) : ℚ := ((D d * y).floor : ℚ) / D d

theorem unscale_cost (d : Factors p) (hf : d.floor = 0) {t : JoinTree V} (ht : IsValidPlan p t) :
    unscale d (COut (problem d) t) = COut p t := by
  obtain ⟨m, hm⟩ := cost_integral d hf t
  obtain ⟨lo, hi⟩ := cost_bound d hf ht.1.1
  rw [hm] at lo hi
  have e : (D d * COut (problem d) t).floor = m := by
    refine le_antisymm ?_ (Rat.le_floor_iff.mpr lo)
    by_contra! h
    have l := Rat.le_floor_iff.mp (Int.add_one_le_of_lt h)
    rw [Int.cast_add, Int.cast_one] at l
    linarith only [hi,l]
  rw [unscale, e, div_eq_iff (D_pos d).ne', ← hm, mul_comm]

private theorem minimum (d : Factors p) (hf : d.floor = 0) (S : JoinTree V → Prop)
    (nonempty : ∃ t, IsValidPlan p t ∧ S t) :
    ∃ t, IsValidPlan p t ∧ S t ∧ ∀ u, IsValidPlan p u → S u → COut p t ≤ COut p u := by
  let W (n : ℕ) := ∃ t, IsValidPlan p t ∧ S t ∧ D d * COut p t = n
  have nat (u : JoinTree V) : ∃ n : ℕ, D d * COut p u = n := by
    obtain ⟨m,hm⟩ := cost_integral d hf u
    have nn : (0 : ℚ) ≤ m := (mul_nonneg (D_pos d).le (costNonneg p d.card_nn u)).trans_eq hm
    have h : 0 ≤ m := by exact_mod_cast nn
    refine ⟨m.toNat,hm.trans ?_⟩
    exact_mod_cast (Int.toNat_of_nonneg h).symm
  have ex : ∃ n, W n := by
    obtain ⟨t,ht,hs⟩ := nonempty
    obtain ⟨n,en⟩ := nat t
    exact ⟨n,t,ht,hs,en⟩
  obtain ⟨t,ht,hs,eq⟩ := Nat.find_spec ex
  refine ⟨_,ht,hs,fun u hu hU => ?_⟩
  obtain ⟨n,en⟩ := nat u
  apply le_of_mul_le_mul_left _ (D_pos d)
  rw [eq,en]
  exact_mod_cast Nat.find_min' ex (show W n from ⟨u,hu,hU,en⟩)

/-- Attainment and value correspondence, including infeasible shape classes. -/
theorem minimize (d : Factors p) (hf : d.floor = 0) (S : JoinTree V → Prop) (F : ℚ → Prop)
    (cover : ∀ z, (∃ t, IsValidPlan (problem d) t ∧ S t ∧ COut (problem d) t ≤ z) ↔ F z)
    (x : ℚ) :
    IsLeast {y | ∃ t, IsValidPlan p t ∧ S t ∧ COut p t = y} x ↔
    ∃ y, IsLeast {z | F z} y ∧ unscale d y = x := by
  have recover {y} (h : IsLeast {z | F z} y) :
      IsLeast {z | ∃ t, IsValidPlan p t ∧ S t ∧ COut p t = z} (unscale d y) := by
    obtain ⟨t,ht,hs,le⟩ := (cover _).mpr h.1
    have least (u) (hu : IsValidPlan (problem d) u) (su : S u) : y ≤ COut (problem d) u :=
      h.2 ((cover _).mp ⟨u,hu,su,le_rfl⟩)
    have ht' := (valid_iff d t).mp ht
    have eq : COut (problem d) t = y := le_antisymm le (least _ ht hs)
    rw [← eq, unscale_cost d hf ht']
    refine ⟨⟨t,ht',hs,rfl⟩,?_⟩
    rintro z ⟨u,hu,su,rfl⟩
    exact replay_le d hf hu (le.trans (least u ((valid_iff d u).mpr hu) su))
  constructor
  · intro h
    obtain ⟨t,ht,hs,_⟩ := h.1
    obtain ⟨u,hu,su,best⟩ := minimum (factors d) (floor_eq d) S
      ⟨_,(valid_iff d t).mpr ht,hs⟩
    have least : IsLeast {z | F z} (COut (problem d) u) := by
      refine ⟨(cover _).mp ⟨u,hu,su,le_rfl⟩,?_⟩
      intro z hz
      obtain ⟨w,hw,sw,le⟩ := (cover z).mpr hz
      exact (best w hw sw).trans le
    exact ⟨_,least,(recover least).unique h⟩
  · rintro ⟨_,h,rfl⟩; exact recover h

end Zero

/-- A factorization is used only through the costs of legal replays. -/
theorem Program.Realizes.transport {q : Problem V} {d : Factors p} {e : Factors q}
    {P : Program V} (h : P.Realizes e) (hg : (queryGraph p).IsAcyclic)
    (hd : d.floor = 0) (he : e.floor = 0) (eq : q = p) : P.Realizes d := by
  subst q
  have same (k : Cut V) (w : Schedule V) (hw : k.Legal w p) : k.price w d = k.price w e :=
    (hw.cost k w d hg hd).symm.trans (hw.cost k w e hg he)
  refine ⟨h.projection, ?_, ?_⟩
  · intro k w hw; rw [same k w hw]; exact h.encode k w hw
  · intro k b hb r hr l m hm
    obtain ⟨w,hw,c⟩ := h.decode k b hb r hr l m hm
    exact ⟨_,hw,by rw [same k w hw]; exact c⟩

end
end JoinOrder.H2
