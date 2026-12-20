import JoinOrderNext.H3Plans
import JoinOrder.XPBounds

/-! # Factorization over the native unordered query edges

A layout separates labels even if the two endpoints are given in reverse
order. Thus the product indexed by `E` counts each ordinary edge exactly once. -/

namespace JoinOrder.H3
open Finset
open scoped Classical
noncomputable section

open QueryGraph
variable {n : ℕ} [NeZero n]

def endsOf (e : E n) : Support n := {e.left, e.right}

private theorem active_iff (e : E n) (S : Support n) : Active e S ↔ endsOf e ⊆ S := by
  simp [Active, endsOf, insert_subset_iff]

private theorem labels_unique {s : Sites n} (hs : Layout s) : Function.Injective (endsOf (n := n)) := by
  intro e f hef
  apply hs.sep
  · rw [active_iff, hef, ← active_iff]
    exact hs.self f
  · rw [active_iff, ← hef, ← active_iff]
    exact hs.self e

namespace Input
variable (p : Input n)

private theorem edges : queryEdges p.problem = univ.image endsOf := by
  ext S
  rw [mem_queryEdges, mem_image]
  constructor
  · rintro ⟨x, y, _, h, rfl⟩
    rcases h with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · exact ⟨e, mem_univ _, rfl⟩
    · exact ⟨e, mem_univ _, pair_comm ..⟩
  · rintro ⟨e, -, rfl⟩
    exact ⟨e.left, e.right, edges_ne e, Or.inl ⟨e, rfl, rfl⟩, rfl⟩

/-- Floor zero with proper selectivities in the `XPBounds.Factors` interface. -/
theorem floor_free : ∃ d : XPBounds.Factors p.problem, d.floor = 0 ∧ d.base = p.vertexBase ∧
    (∀ e, d.sel (endsOf e) = p.factor e) ∧
    (∀ S ∈ queryEdges p.problem, 0 < d.sel S ∧ d.sel S < 1) := by
  have pr := p.prices p.bounds (p.products p.bounds)
  obtain ⟨s, hs, _⟩ := p.canonical pr (fun _ => false)
  have hi := labels_unique hs
  let select (S : Support n) :=
    if h : ∃ e, endsOf e = S then p.factor h.choose else 1
  have onEdge (e : E n) : select (endsOf e) = p.factor e := by
    have hex : ∃ f, endsOf f = endsOf e := ⟨_, rfl⟩
    rw [show select (endsOf e) = p.factor hex.choose from dite_eq_left hex]
    exact congrArg p.factor (hi hex.choose_spec)
  have proper (S) (hS : S ∈ queryEdges p.problem) : 0 < select S ∧ select S < 1 := by
    rw [p.edges] at hS
    obtain ⟨e, -, rfl⟩ := mem_image.mp hS
    rw [onEdge]
    exact p.strict_factor p.bounds e
  have base (v : V n) : 0 ≤ p.vertexBase v := by
    obtain ⟨k, _, hk⟩ := p.integer_base p.bounds v
    rw [hk]
    exact Nat.cast_nonneg _
  refine ⟨⟨p.vertexBase, select, 0, base, fun S hS => (proper S hS).1.le, le_rfl, ?_⟩,
    rfl, rfl, onEdge, proper⟩
  intro S
  have hidx : (∏ X ∈ edgesIn (queryEdges p.problem) S, select X) =
      ∏ e : E n, if Active e S then p.factor e else 1 := by
    rw [edgesIn, p.edges, prod_filter, prod_image hi.injOn]
    apply prod_congr rfl
    intro e _
    by_cases h : endsOf e ⊆ S <;> simp [onEdge, active_iff, h]
  rw [hidx]
  exact (max_eq_right (pr.nonneg S)).symm

end Input

end
end JoinOrder.H3
