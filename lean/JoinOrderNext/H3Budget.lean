import JoinOrderNext.H3Charges
import JoinOrderNext.H3Geometry
import JoinOrder.XPComplete

/-! # Exact affordable matching budget of the three-arm instance -/

namespace JoinOrder.H3.Input
open Finset XPComplete
open scoped Classical
noncomputable section

variable {n : ℕ} [NeZero n] (p : Input n)

private def seedPair (a : Arm) : Support n := {V.seed a, V.anchor (0, a)}

private def seeds (n : ℕ) [NeZero n] : Finset (Support n) := univ.image seedPair

private theorem seeds_card : (seeds n).card = 3 := by
  have inj : Function.Injective (seedPair (n := n)) := by
    intro a b hab
    have ha : V.seed a ∈ seedPair (n := n) b := hab ▸ (by simp [seedPair])
    simpa [seedPair] using ha
  rw [seeds, card_image_of_injective _ inj]
  simp [Arm]

private theorem seeds_matching : MatchingOn (QueryGraph.queryGraph p.problem) univ (seeds n) := by
  constructor
  · intro s hs
    obtain ⟨a, -, rfl⟩ := mem_image.mp hs
    refine ⟨V.seed a, mem_univ _, V.anchor (0, a), mem_univ _, ⟨by simp, ?_⟩, rfl⟩
    exact Or.inl ⟨E.anchor (0, a), by simp [E.left, prev], rfl⟩
  · intro s hs t ht hst
    obtain ⟨a, -, rfl⟩ := mem_image.mp hs
    obtain ⟨b, -, rfl⟩ := mem_image.mp ht
    have hab : a ≠ b := fun he => hst (congrArg seedPair he)
    change Disjoint (seedPair (n := n) a) (seedPair b)
    simp [seedPair, hab.symm]

/-- A nonhub vertex forces its seed and first anchor, exhausting a two-vertex support. -/
private theorem mem_seeds {S : Support n} (hc : Closed S) (h2 : S.card = 2) : S ∈ seeds n := by
  obtain ⟨v, hv, hne⟩ := exists_mem_ne (s := S) (by omega) V.hub
  have hs : ∃ a, V.seed a ∈ S := by
    cases v with
    | hub => exact (hne rfl).elim
    | seed a => exact ⟨a, hv⟩
    | anchor j => exact ⟨_, (anchor_prefix hc j hv).1⟩
    | term a => exact ⟨_, (anchor_prefix hc _ (hc.term a hv)).1⟩
    | u j => exact ⟨_, (anchor_prefix hc j (hc.u j hv)).1⟩
    | v j => exact ⟨_, (anchor_prefix hc j (hc.u j (hc.v j hv))).1⟩
  obtain ⟨a, ha⟩ := hs
  refine mem_image.mpr ⟨a, mem_univ _, eq_of_subset_of_card_le ?_ ?_⟩
  · exact insert_subset ha (singleton_subset_iff.mpr (hc.seed a ha))
  · simp [seedPair, h2]

private theorem seed_price (pr : p.Prices) (a : Arm) :
    p.problem.card (seedPair a) = p.price (0, a) := by
  have hc : Closed (seedPair (n := n) a) := by
    constructor <;> simp [seedPair, prev]
  have he (j : J n) : V.anchor j ∈ seedPair a ∧ nextV j ∉ seedPair a ↔ j = (0, a) := by
    simp only [seedPair, mem_insert, mem_singleton, V.anchor.injEq, reduceCtorEq, false_or]
    exact and_iff_left_of_imp (by rintro rfl; unfold nextV; split <;> simp)
  rw [pr.formula _ hc]
  simp only [boundary, he, prod_ite_eq']
  simp [seedPair, partialPay, Completed, scale]

private theorem full_price_le (hp : p.Products) (pr : p.Prices) : p.problem.card univ ≤ 1 := by
  have hc : Closed (univ : Support n) := by constructor <;> simp
  have hm : 64 * ∏ a, mu a = (1 : ℚ) := by
    rw [show (univ : Finset Arm) = {0, 1, 2} by decide]
    norm_num [mu]
  rw [pr.formula _ hc]
  simpa [boundary, partialPay, hm] using hp.upper (Completed univ)

/-- The three seed edges are jointly affordable (root included), and every affordable
matching is a subset of them. -/
theorem budget (h : p.Bounds) (hp : p.Products) (pr : p.Prices)
    (u : ℚ) (hu : 2 * p.M < u ∧ u < 4 * p.M) : hD p.problem u = 3 := by
  apply le_antisymm
  · rcases hD_attained p.problem u with hz | ⟨m, hm⟩
    · simp [hz]
    obtain ⟨hsize, hmatch, hcost⟩ := mem_affordableAt.mp hm
    have hsub : m ⊆ seeds n := by
      intro s hs
      obtain ⟨x, -, y, -, hxy, he⟩ := hmatch.1 s hs
      have hsum := single_le_sum (f := p.problem.card) (fun e _ => pr.nonneg e) hs
      apply mem_seeds (pr.closed s (by linarith only [hsum, pr.nonneg univ, hcost, hu.2]))
      rw [he, card_pair_eq_two_iff]
      exact hxy.1
    simpa [hsize, seeds_card] using card_le_card hsub
  · apply le_hD pr.nonneg (M := seeds n)
    refine mem_affordableAt.mpr ⟨seeds_card, seeds_matching p, ?_⟩
    have hsum := (seeds n).sum_le_card_nsmul p.problem.card 2 (by
      intro s hs
      obtain ⟨a, -, rfl⟩ := mem_image.mp hs
      rw [seed_price p pr]
      exact (h.price _).2.le)
    norm_num [seeds_card] at hsum
    linarith only [hsum, full_price_le p hp pr, h.m, hu.1]

end
end JoinOrder.H3.Input
