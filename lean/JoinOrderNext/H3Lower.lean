import JoinOrderNext.H3Compare
import JoinOrderNext.H3Window

/-! # The unrestricted-to-canonical price comparison

Every low-price plan dominates the normal-form price with the same set of
private completions. If a deferred completion occurs before a delivery, the
plan either crosses a delivery with this job open or opens the job too soon
on the hub. Either event pays enough extra to cover all three deliveries.
Otherwise it suffices to rank the actual delivery and completion orders. -/

namespace JoinOrder.H3
open Finset
open scoped Classical
noncomputable section

namespace Input
variable {n : ℕ} [NeZero n] {p : Input n} {s : Sites n}
variable (h : p.Bounds) (hp : p.Products) (pr : p.Prices) (g : Run s)

include g in
private theorem split_delivery {j : J n} (hu : V.hub ∉ s (.u j)) (hv : V.hub ∈ s (.v j)) :
    V.u j ∈ s (.del j.2) ∧ V.v j ∉ s (.del j.2) := by
  have h₁ := g.stem (.u j) j (g.self _).1
  have h₂ := g.stem (.del j.2) (last j.2) ((g.shape _).term _ (g.self _).2)
  have h₃ : V.seed j.2 ∈ s (.v j) := g.first j h₁
  constructor
  · rcases g.lam (.u j) (.del j.2) (not_disjoint_iff.mpr ⟨V.seed j.2, h₁, h₂⟩) with lt | gt
    · exact lt.2
    · exact False.elim (hu gt.1)
  · intro hm
    have hd : Active (.del j.2) (s (.v j)) := ⟨hv, (g.shape _).full hv _ h₃⟩
    cases g.sep _ _ hd (g.done hm)

private def OnTime (s : Sites n) : Prop :=
  ∀ a j, V.v j ∈ s (.del a) → Taken s j = true

include h hp pr g in
private theorem delivery_lb (ht : OnTime s) (a : Arm) :
    p.hubCost (Taken s) (dt s) a ≤ p.problem.card (s (.del a)) := by
  let S := s (.del a)
  have hh : V.hub ∈ S := (g.self _).1
  have hc : Completed S ⊆ univ.filter (fun k => dt s k.2 ≤ dt s a ∧ Taken s k = true) := by
    intro k hk
    have hv : V.v k ∈ S := (mem_filter.mp hk).2
    have hd : Active (.del k.2) S :=
      ⟨hh, (g.shape _).full hh _ (g.stem _ k (g.anchorV hv))⟩
    exact mem_filter.mpr ⟨mem_univ _, card_le_card (g.down _ _ hd), ht _ _ hv⟩
  rw [hubCost, ← g.full_del]
  apply le_trans _ (h.card_lb hp pr S (g.shape _).toClosed)
  exact mul_le_mul (h.delivered hh) (hp.anti _ _ hc) (hp.nn h _) (by linarith [h.base_lb S])

private theorem sum_surplus {ι : Type} [Fintype ι] (f b : ι → ℚ) (hle : ∀ i, b i ≤ f i)
    {k : ι} (h₁ : b k + 11 ≤ f k) : (∑ i, b i) + 11 ≤ ∑ i, f i := by
  have h₂ := single_le_sum (f := fun i => f i - b i)
    (fun i _ => sub_nonneg.mpr (hle i)) (mem_univ k)
  rw [sum_sub_distrib] at h₂
  linarith

include h hp pr g in
private theorem hub_and_jobs (rk : p.Ranked) :
    (∑ a, p.deliveryPay (Taken s) a) + (∑ j, p.optionPay (Taken s) j) ≤
      (∑ a, p.problem.card (s (.del a))) + (∑ j, p.pairPrice s j) := by
  have ho := rk.deferred (Taken s) (vt s) g.vt_inj
  have hpairs := pair_lb h hp pr g
  have ho' := ho.trans (sum_le_sum (fun j _ => hpairs j))
  by_cases ht : OnTime s
  · exact add_le_add ((rk.deliveries _ _ g.dt_inj).trans
      (sum_le_sum (fun a _ => delivery_lb h hp pr g ht a))) ho'
  unfold OnTime at ht
  push Not at ht
  obtain ⟨a, j, hv, ht⟩ := ht
  have hh : V.hub ∈ s (.v j) := by simpa [Taken] using ht
  have hd := (p.hub_window h hp (Taken s)).2
  by_cases hu : V.hub ∈ s (.u j)
  · have hmiss : V.term a ∉ s (.u j) := by
      intro hm
      have hdel : Active (.del a) (s (.v j)) := ⟨hh, g.first j hm⟩
      cases g.sep _ _ hdel (g.done hv)
    have hex := sum_surplus _ _ hpairs (premature h hp pr g hu hmiss)
    have hn : 0 ≤ ∑ b, p.problem.card (s (.del b)) := sum_nonneg fun _ _ => pr.nonneg _
    linarith
  · obtain ⟨h₁, h₂⟩ := split_delivery g hu hh
    have hb := h.open_lb hp pr (g.shape _).toClosed h₁ h₂
    have hx : p.problem.card (s (.del j.2)) ≤ ∑ b, p.problem.card (s (.del b)) :=
      single_le_sum (fun _ _ => pr.nonneg _) (mem_univ j.2)
    exact add_le_add (hd.trans (hb.trans hx)) ho'

theorem lower (h : p.Bounds) (hp : p.Products) (pr : p.Prices) (rk : p.Ranked)
    (g : Run s) : p.direct (Taken s) ≤ p.bill s := by
  rw [direct, bill, sum_E, add_assoc (_ + _) _ _, add_assoc (_ + _) _ _]
  exact add_le_add (add_le_add (sum_le_sum fun j _ => anchor_lb h hp pr g j)
    (sum_le_sum fun a _ => terminal_lb h hp pr g a)) (hub_and_jobs h hp pr g rk)

theorem run_of_cheap (pr : p.Prices) (hs : Layout s) (hc : ∀ e, Coherent (s e))
    (hl : p.bill s < 4 * p.M) : Run s := by
  have hcl (e : E n) : Closed (s e) := pr.closed _
    ((single_le_sum (f := fun f => p.problem.card (s f))
      (fun f _ => pr.nonneg _) (mem_univ e)).trans_lt hl)
  exact ⟨hs, fun e => shape _ (hcl e) (hc e)⟩

end Input

end
end JoinOrder.H3
