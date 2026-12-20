import JoinOrderNext.LiveMemory.Core
import JoinOrderNext.SubcubicTTN.Model
import JoinOrderNext.TTNTree
import JoinOrderNext.TTNClosed
import JoinOrderNext.TTNProjection

/-! Cut-coordinate memory agrees with the rational join-tree objective.
The dictionary holds on arbitrary labelled closed uniform tensor trees;
the degree bound is needed only for register and grant arguments. -/

namespace JoinOrder.TTN.Network

open Finset SubcubicTTN

variable {V : Type} [DecidableEq V] [Fintype V] {G : Network V} {d : ℕ}
  {X Y : Finset V} {t : JoinTree V}

theorem uniform_cut_size (hc : G.Closed univ) (hu : G.Uniform d) (X : Finset V) :
    G.size X = d^(G.boundary X).card := by
  have hl (v) : G.leg v = 1 := hc v (mem_univ _)
  rw [size, prod_eq_one (fun v _ => hl v), one_mul, ← prod_const]
  exact prod_congr rfl fun e he => hu.2 e (mem_filter.mp he).1

omit [Fintype V] in
private theorem input_port (hd : Disjoint X Y) (he : (G.cross X Y).card = 1) :
    0 < (G.boundary X).card := by
  obtain ⟨e, he⟩ := card_pos.mp (he.symm ▸ Nat.zero_lt_one : 0 < (G.cross X Y).card)
  obtain ⟨he, he₁ | he₂⟩ := mem_filter.mp he
  · exact card_pos.mpr ⟨e, mem_filter.mpr ⟨he, .inl ⟨he₁.1, disjoint_right.mp hd he₁.2⟩⟩⟩
  · exact card_pos.mpr ⟨e, mem_filter.mpr ⟨he, .inr ⟨he₂.1, disjoint_right.mp hd he₂.2⟩⟩⟩

omit [Fintype V] in
/-- The two connector incidences disappear at a valid connected join. -/
theorem boundary_step (hd : Disjoint X Y) (he : (G.cross X Y).card = 1) :
    (G.boundary (X ∪ Y)).card = (G.boundary X).card - 1 + ((G.boundary Y).card - 1) := by
  have hh : (G.boundary X).card + (G.boundary Y).card =
      (G.boundary (X ∪ Y)).card + (G.cross X Y).card + (G.cross X Y).card := by
    simp only [boundary, cross, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    have h₁ : e.1 ∈ X → e.1 ∉ Y := fun h => disjoint_left.mp hd h
    have h₂ : e.2 ∈ X → e.2 ∉ Y := fun h => disjoint_left.mp hd h
    by_cases ha : e.1 ∈ X <;> by_cases hb : e.2 ∈ X <;>
      by_cases hc : e.1 ∈ Y <;> by_cases he : e.2 ∈ Y <;> simp_all
  have := input_port hd he
  have := input_port (G := G) hd.symm (by rw [G.cross_comm]; exact he)
  omega

/-- Use exactly the same `merge` as the socket model, including the last
join (`a = b = 0`, scalar output). -/
def portMemory (G : Network V) (d : ℕ) : JoinTree V → ℕ
  | .leaf v => d^(G.boundary {v}).card
  | .join l r => merge d ((G.boundary l.leafSet).card - 1) ((G.boundary r.leafSet).card - 1)
      (portMemory G d l) (portMemory G d r)

theorem Valid.liveMem (ht : G.Valid t) (hc : G.Closed univ) (hu : G.Uniform d) :
    LiveMem G.supportProblem t = G.portMemory d t := by
  induction t with
  | leaf v => simp only [LiveMem, supportProblem, portMemory, uniform_cut_size hc hu]
  | join l r ihl ihr =>
    obtain ⟨hl, hr, hd, he⟩ := ht
    have ha := input_port hd he
    have hb := input_port (G := G) hd.symm (by rw [G.cross_comm]; exact he)
    rw [LiveMem, portMemory, ihl hl, ihr hr]
    simp only [supportProblem, uniform_cut_size hc hu, boundary_step hd he, merge, peak,
      Nat.sub_add_cancel ha, Nat.sub_add_cancel hb]
    push_cast
    rfl

theorem Tree.liveMem (h : G.Tree univ) (hc : G.Closed univ) (hu : G.Uniform d)
    (ht : IsValidPlan G.supportProblem t) : LiveMem G.supportProblem t = G.portMemory d t :=
  ((h.on_iff_isValidPlan t).mpr ht).1.liveMem hc hu

end JoinOrder.TTN.Network
