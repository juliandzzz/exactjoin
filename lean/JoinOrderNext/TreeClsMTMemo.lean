import JoinOrderNext.TreeClsMTReachable
import JoinOrderNext.TreeClsMTCorePorts

namespace JoinOrder.TreeClsMT

open Finset JoinTree

variable {V : Type*} [DecidableEq V] {G : Rooted V} {s : State V} {i : V}

open FPTAS

variable [Fintype V] {ord : V → ℕ} {d : Data V} {c : ℕ}

/-- Count actual values in any memo table at one structural state. `port` indexes
all live ports in an arbitrary fixed order. Only core regions and pendant products
are encoded; the external join trees themselves never occur in a numeric key. -/
theorem Query.count_memo (hc : CoreBound G c) (hm : d.mul = true)
    (port : Fin (ports s).card ↪ V) (hp : ∀ j, port j ∈ ports s)
    (T : Finset (Fin (ports s).card → ℚ))
    (h : ∀ x ∈ T, ∃ u, Query G ord d s u ∧ x = u ∘ port) :
    T.card ≤ Fintype.card G.CoreV ^ (18 * c) *
      (Products.subsetProducts (fun v : {v : V // v ∈ G.pend} => d.q v.val)).card ^ (c + 1) := by
  rcases T.eq_empty_or_nonempty with h₀ | ⟨x,hx⟩
  · simp [h₀]
  obtain ⟨u,hu,_⟩ := h x hx
  apply card_supported hc hu.proper hm (hu.ports_le hc) port hp T
  intro y hy
  obtain ⟨v,hv,he⟩ := h y hy
  exact ⟨v,hv.supported hm,he⟩

/-- A rank bound suffices; the entries need not be multiplicatively independent.
`L` bounds the sum of absolute input exponents at each basis coordinate. -/
theorem Query.count_memo_rank (hc : CoreBound G c) (hm : d.mul = true) (hd : d.Positive)
    (port : Fin (ports s).card ↪ V) (hp : ∀ j, port j ∈ ports s)
    (T : Finset (Fin (ports s).card → ℚ))
    (h : ∀ x ∈ T, ∃ u, Query G ord d s u ∧ x = u ∘ port)
    {n L : ℕ} (a : Fin n → ℚ) (e : {v : V // v ∈ G.pend} → Fin n → ℤ)
    (he : ∀ v, d.q v.val = ∏ j, a j ^ e v j) (hL : ∀ j, ∑ v, (e v j).natAbs ≤ L) :
    T.card ≤ Fintype.card G.CoreV ^ (18 * c) *
      ((2 * L + 1) ^ Module.finrank ℚ (Products.exponentSpan e)) ^ (c + 1) := by
  refine (count_memo hc hm port hp T h).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
  exact Products.card_subsetProducts_le_rank _ a e (fun v => (hd hm).2 _) he hL

end JoinOrder.TreeClsMT
