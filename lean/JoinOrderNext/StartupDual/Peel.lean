import JoinOrderNext.StartupDual.Anchors

/-! # The finite-horizon singleton-peel bound

At each horizon take the cheaper of reaching the horizon and stopping at
an earlier bushy split. The independently minimized charges need not be
nested. An empty set of first junctions has price +∞, not zero. -/

namespace JoinOrder.StartupDual

open QueryGraph JoinTree AlgebraComplete Finset TreeCuts
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {p : Problem V}
  {L R X Y S : Finset V} {u v : V} {d : Factors p} {k s : ℕ} {t : JoinTree V}

def paid (d : Factors p) (S : Finset V) (s : ℕ) : ℚ :=
  ∑ i ∈ range s, tailPrice d S i

/-- First junction at s < h (including its root charge) or h singleton peels
followed by the residual exit price. -/
def horizon (d : Factors p) (c : Charts p) (S : Finset V) (k h : ℕ) : WithTop ℚ :=
  min ((range h).inf fun s => ↑(paid d S (s + 1)) + junctionPrice c S s k)
    (if 2 * k ≤ S.card - h then
      ↑(paid d S h + c.score k (S.card - h) (tailPrice d S h)) else ⊤)

/-- Keep the strongest certificate over all horizons up to D. -/
def peelEnvelope (d : Factors p) (c : Charts p) (S : Finset V) (k D : ℕ) : WithTop ℚ :=
  (range (D + 1)).sup' (by simp) (horizon d c S k)

private theorem paid_step (d : Factors p) (S : Finset V) (s : ℕ) :
    paid d S (s + 1) = paid d S s + tailPrice d S s := sum_range_succ _ _

private theorem singleton_case (ht : On p L t) (hn : L.card = 1) :
    hSat t = 0 ∧ COut p t = 0 := by
  obtain ⟨x, rfl⟩ := (leafSet_card_eq_one_iff_leaf ht.2.1).mp (ht.1.symm ▸ hn)
  exact ⟨rfl, rfl⟩

private theorem residual (d : Factors p) (c : Charts p) (hg : (queryGraph p).IsAcyclic)
    (hz : d.floor = 0) (hc : Connected p S) {h : ℕ} (hh : h + 4 ≤ S.card)
    (ht : On p X t) (hk : hSat t = k) (hs : X ⊆ S) (he : X.card + s = S.card) (sh : s ≤ h) :
    horizon d c S k h ≤ ↑(paid d S s + COut p t) := by
  induction t generalizing X s with
  | leaf a => simp [← ht.1] at he; omega
  | join l r ihl ihr =>
    obtain ⟨hl, hr, cut⟩ := joinChildren ht
    obtain ⟨hadd, hpl, hpr⟩ := legalCard cut
    obtain ⟨eq, hd, ⟨u, hu, v, hv, huv⟩, hL, hR⟩ := cut
    have b : Cut p l.leafSet r.leafSet u v := ⟨hL, hR, hd, hu, hv, huv⟩
    subst X
    obtain ⟨z, hrow, hm, hn, ha, hb, hprod⟩ := row_of_cut d hg hz hc b hs he
    have hp := (tailPrice_le hrow).trans hprod
    rcases sh.eq_or_lt with rfl | sh
    · have eqSize : S.card - s = (l.leafSet ∪ r.leafSet).card := by omega
      have hf := feasible ht
      unfold horizon
      rw [eqSize, ite_eq_left (show 2 * k ≤ _ by omega)]
      exact (min_le_right _ _).trans (WithTop.coe_mono (add_le_add le_rfl
        (c.score_le d.card_nn ht hk (by omega) hp)))
    rw [COut_join]
    by_cases ls : l.leafSet.card = 1
    · obtain ⟨lk, lc⟩ := singleton_case hl ls
      have rk := positive_class hr (by omega)
      have kr : hSat r = k := by
        rw [hSat_join, merge, lk] at hk
        unfold hSat at hk rk ⊢; omega
      refine (ihr (s := s+1) hr kr (subset_union_right.trans hs) (by omega) sh).trans ?_
      apply WithTop.coe_mono
      rw [paid_step, lc]
      linarith
    by_cases rs : r.leafSet.card = 1
    · obtain ⟨rk, rc⟩ := singleton_case hr rs
      have lk := positive_class hl (by omega)
      have kl : hSat l = k := by
        rw [hSat_join, merge, rk] at hk
        unfold hSat at hk lk ⊢; omega
      refine (ihl (s := s+1) hl kl (subset_union_left.trans hs) (by omega) sh).trans ?_
      apply WithTop.coe_mono
      rw [paid_step, rc]
      linarith
    have hbsh := junctionPrice_le c d.card_nn hrow hm hn ha hb hl hr (by omega) (by omega) hk
    unfold horizon
    refine (min_le_left _ _).trans ((inf_le (mem_range.mpr sh)).trans ?_)
    refine (add_le_add le_rfl hbsh).trans ?_
    rw [← WithTop.coe_add, paid_step]
    apply WithTop.coe_mono
    linarith

/-- Sound at any single horizon, including zero. -/
theorem horizon_le (d : Factors p) (c : Charts p) (hg : (queryGraph p).IsAcyclic)
    (hz : d.floor = 0) (ht : On p S t) (hk : hSat t = k) {h : ℕ} (hh : h + 4 ≤ S.card) :
    horizon d c S k h ≤ ↑(COut p t) := by
  simpa [paid] using residual d c hg hz (connectedOn ⟨_, ht⟩) hh ht hk Subset.rfl
    (s := 0) (by simp) (Nat.zero_le h)

/-- Sound for an arbitrary mixed-drift forest. No expansion or contraction
hypotheses; nonnegative factors suffice. -/
theorem anchored_peel_envelope (d : Factors p) (c : Charts p) (hg : (queryGraph p).IsAcyclic)
    (hz : d.floor = 0) (ht : On p S t) (hk : hSat t = k) {D : ℕ} (hh : D + 4 ≤ S.card) :
    peelEnvelope d c S k D ≤ ↑(COut p t) := by
  refine sup'_le _ _ ?_
  intro h hm
  exact horizon_le d c hg hz ht hk (by have := mem_range.mp hm; omega)

end

end JoinOrder.StartupDual
