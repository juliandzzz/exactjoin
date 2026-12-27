import Mathlib.Data.Fintype.EquivFin
import JoinOrderNext.TreeClsMTComplete
import JoinOrderNext.TreeClsMTTies
import JoinOrderNext.TreeClsMTTopology
import JoinOrderNext.TreeClsMTAffineReplay
import JoinOrderNext.TreeClsMTCoreState

namespace JoinOrder.TreeClsMT

open Finset JoinTree

variable {V : Type*} [DecidableEq V] {G : Rooted V} {s : State V} {i : V}

variable [Fintype V] {t : JoinTree V} {ord : V → ℕ} {d : Data V}
variable {mul : Bool} {b e : V → ℚ} {c : ℕ}

/-- A fixed order may break ties independently of the plan. -/
theorem exists_order (G : Rooted V) (d : Data V) :
    ∃ ord, Function.Injective ord ∧ Respects G d ord := by
  let idx := Fintype.equivFin V
  let lower (i : V) := univ.filter (fun j => d.q j < d.q i ∨ d.q j = d.q i ∧ idx j < idx i)
  let ord (i : V) := (lower i).card
  have lt {i j : V} (h : d.q i < d.q j ∨ d.q i = d.q j ∧ idx i < idx j) : ord i < ord j := by
    apply card_lt_card
    refine ⟨?_,fun he => ?_⟩
    · intro v hv
      simp only [lower,mem_filter,mem_univ,true_and] at hv ⊢
      rcases hv with hv|⟨he,hv⟩ <;> rcases h with ht|⟨he₂,ht⟩
      · exact .inl (hv.trans ht)
      · exact .inl (hv.trans_eq he₂)
      · exact .inl (he.trans_lt ht)
      · exact .inr ⟨he.trans he₂,hv.trans ht⟩
    · have hnot : i ∉ lower i := by simp [lower]
      exact hnot (he (mem_filter.mpr ⟨mem_univ _,h⟩))
  refine ⟨ord,?_,?_⟩
  · intro i j he
    rcases lt_trichotomy (d.q i) (d.q j) with h|h|h
    · exact ((lt (.inl h)).ne he).elim
    · rcases lt_trichotomy (idx i) (idx j) with k|k|k
      · exact ((lt (.inr ⟨h,k⟩)).ne he).elim
      · exact idx.injective k
      · exact ((lt (.inr ⟨h.symm,k⟩)).ne he.symm).elim
    · exact ((lt (.inl h)).ne he.symm).elim
  · exact fun _ _ _ _ h => le_of_not_gt fun he => (lt (.inl he)).not_ge h.le

theorem Generates.valid (h : Generates G ord (State.initial G) t) :
    IsValidPlan (G.problem mul b e) t := to_valid h.sound.1 h.sound.2.2

theorem Generates.exact_cost (h : Generates G ord (State.initial G) t) :
    (G.data mul b e).cost t = COut (G.problem mul b e) t := oriented_cost h.sound.1

/-- Complete for every optimal projection under a strict pendant ordering. -/
theorem optimal_projection (hp : (G.data mul b e).Positive)
    (ho : Separates G (G.data mul b e) ord) (ht : IsOptimalPlan (G.problem mul b e) t) :
    ∃ u, Reorient t u ∧ Generates G ord (State.initial G) u ∧
      COut (G.problem mul b e) u = COut (G.problem mul b e) t := by
  obtain ⟨u,hs,hu,ha,hl,hcost⟩ := orient_valid ht.1
  have hb : Best G (G.data mul b e) u := by
    refine ⟨hu, ?_⟩
    intro v hv _ hvl
    rw [hcost,oriented_cost hv]
    exact ht.2 v (to_valid hv (hvl.trans hl))
  exact ⟨u,hs,complete (State.proper_initial G) hp ho hb ha hl,(oriented_cost hu).symm.trans hcost⟩

/-- Co-rank groups equal pendant values. This version permits an arbitrary choice
inside an equal-value bucket and so preserves *every* original optimal plan. The
compact fixed-order DP instead uses `mt_optimal`. -/
def bucket (G : Rooted V) (d : Data V) (i : V) :=
  (G.pend.filter (fun j => d.q j < d.q i)).card

omit [Fintype V] in
theorem bucket_separates (G : Rooted V) (d : Data V) : Separates G d (bucket G d) := by
  intro i _ j _ h
  by_contra! hji
  apply h.not_ge
  apply card_le_card
  intro v hv
  obtain ⟨hm,hv⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hm,hv.trans_le hji⟩

theorem optimal_bucket_projection (hp : (G.data mul b e).Positive)
    (ht : IsOptimalPlan (G.problem mul b e) t) :
    ∃ u, Reorient t u ∧ Generates G (bucket G (G.data mul b e)) (State.initial G) u ∧
      COut (G.problem mul b e) u = COut (G.problem mul b e) t :=
  optimal_projection hp (bucket_separates _ _) ht

/-- A single derivation attains the unrestricted minimum on the original instance,
even for an externally prescribed ordering of tied pendant multipliers. -/
theorem mt_optimal (hp : (G.data mul b e).Positive) (ho : Respects G (G.data mul b e) ord) :
    ∃ t, Generates G ord (State.initial G) t ∧ IsOptimalPlan (G.problem mul b e) t := by
  obtain ⟨v,hv,ha,hl⟩ := exists_oriented G
  obtain ⟨f,t,hf,hsep,hb,hb₀,hlt,hat⟩ := exists_separated_best hp ho hv
  have ht := complete (State.proper_initial G) hf hsep hb (hat.trans ha) (hlt.trans hl)
  refine ⟨t,ht,ht.valid,?_⟩
  intro x hx
  obtain ⟨y,_,hy,hay,hly,he⟩ := orient_valid hx
  rw [← he, ← ht.exact_cost]
  exact hb₀.2 y hy (hay.trans (hat.trans ha).symm) (hly.trans (hlt.trans hl).symm)

def MTMinimum (G : Rooted V) (ord : V → ℕ) (d : Data V) (z : ℚ) : Prop :=
  (∃ t, Generates G ord (State.initial G) t ∧ d.cost t = z) ∧
    ∀ t, Generates G ord (State.initial G) t → z ≤ d.cost t

theorem mt_minimum_iff (hp : (G.data mul b e).Positive) (ho : Respects G (G.data mul b e) ord)
    (z : ℚ) : MTMinimum G ord (G.data mul b e) z ↔ IsOptimumValue (G.problem mul b e) z := by
  obtain ⟨x,hx,hb⟩ := mt_optimal hp ho
  constructor
  · rintro ⟨⟨t,hg,he⟩,hm⟩
    refine ⟨⟨t,hg.valid,(hg.exact_cost).symm.trans he⟩,?_⟩
    intro u hu
    exact (hm x hx).trans ((hx.exact_cost).trans_le (hb.2 u hu))
  · rintro ⟨⟨t,hg,he⟩,hm⟩
    refine ⟨⟨x,hx,?_⟩,fun y hy => (hm y hy.valid).trans_eq hy.exact_cost.symm⟩
    rw [hx.exact_cost]
    exact le_antisymm ((hb.2 t hg).trans_eq he) (hm x hb.1)

/-- Per-state signed dynamic program: one set of representatives for *all* external
port assignments. No bound on signed objective magnitudes is required. -/
theorem signed_state (hc : CoreBound G c) (d : Data V) (h : ∃ t, Generates G ord s t) :
    ∃ T : Finset (JoinTree V), (∀ t, t ∈ T ↔ Generates G ord s t) ∧ ∃ ht : T.Nonempty,
    ∃ R ⊆ T, R.card ≤ (Fintype.card V + 1) ^ (c + 1) ∧ ∃ hr : R.Nonempty,
      ∀ w B A, Affine.Fits s d w B A → R.inf' hr w.cost = T.inf' ht w.cost := by
  classical
  obtain ⟨t,ht⟩ := h
  have hf : {x | Generates G ord s x}.Finite := by
    apply (bounded_oriented_finite G s.S.card).subset
    exact fun x hx => ⟨hx.sound.1, le_of_eq (congrArg Finset.card hx.sound.2.2)⟩
  have hm : ∀ x, x ∈ hf.toFinset ↔ Generates G ord s x := fun x => hf.mem_toFinset
  have hn : hf.toFinset.Nonempty := ⟨_,(hm _).mpr ht⟩
  obtain ⟨ho,ha,hl⟩ := ht.sound
  exact ⟨hf.toFinset,hm,hn,prune_generated d hn (fun x hx => (hm x).mp hx)
    ((Nat.sub_le _ _).trans (card_le_univ _)) (hc.card_J ht.proper ho ha hl)⟩

theorem signed_exact (ho : Respects G (G.data false b e) ord) :
    ∃ t F, Generates G ord (State.initial G) t ∧
      Affine.Derives ∅ (Fintype.card V - 1) F ∧
      F (b G.root) (G.data false b e).q = COut (G.problem false b e) t ∧
      IsOptimalPlan (G.problem false b e) t := by
  obtain ⟨t,ht,hb⟩ := mt_optimal (by simp [Data.Positive, Rooted.data]) ho
  obtain ⟨F,hF,he⟩ := ht.derives (d := G.data false b e) rfl
  exact ⟨t,F,ht,by simpa [State.initial] using hF,he.symm.trans ht.exact_cost,hb⟩

end JoinOrder.TreeClsMT
