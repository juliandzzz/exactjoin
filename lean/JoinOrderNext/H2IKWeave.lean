import JoinOrderNext.H2IKSchedule

/-! # Context-preserving IK exchanges

`Weave` specifies occurrences rather than colors or labels, so the competing
arm and the foreign stream may contain identical blocks. An inversion can be
closed by moving the entire intervening foreign gap to one side. Both fusion
and exchange are consequences of the same closing lemma.
-/

namespace JoinOrder.H2.Cutoff

open Spine
noncomputable section
variable {A : Type*}

inductive Weave : List (Block A) → List (Block A) → List (Block A) → Prop
  | nil : Weave [] [] []
  | left (a : Block A) {u f w} : Weave u f w → Weave (a :: u) f (a :: w)
  | right (a : Block A) {u f w} : Weave u f w → Weave u (a :: f) (a :: w)

variable {a b : Block A} {f g l r u v w : List (Block A)}

theorem Weave.flip (h : Weave u f w) : Weave f u w := by
  induction h with
  | nil => exact .nil
  | left a _ ih => exact .right a ih
  | right a _ ih => exact .left a ih

theorem Weave.append (h : Weave u f w) (k : Weave l g v) :
    Weave (u ++ l) (f ++ g) (w ++ v) := by
  induction h with
  | nil => exact k
  | left a _ ih => exact .left a ih
  | right a _ ih => exact .right a ih

theorem Weave.prepend_left (h : Weave u f w) (l : List (Block A)) :
    Weave (l ++ u) f (l ++ w) := by
  induction l with
  | nil => exact h
  | cons a _ ih => exact .left a ih

theorem Weave.prepend_right (h : Weave u f w) (g : List (Block A)) :
    Weave u (g ++ f) (g ++ w) := (h.flip.prepend_left g).flip

theorem Weave.self (l : List (Block A)) : Weave l [] l := by
  simpa only [List.append_nil] using (Weave.nil.prepend_left l)

theorem Weave.empty (h : Weave [] f w) : w = f := by
  induction f generalizing w with
  | nil => cases h; rfl
  | cons a f ih =>
    cases h with
    | right _ h => rw [ih h]

theorem Weave.extract (h : Weave (l ++ a :: r) f w) :
    ∃ p q x y, f = p ++ q ∧ w = x ++ a :: y ∧ Weave l p x ∧ Weave r q y := by
  generalize he : l ++ a :: r = z at h
  induction h generalizing l with
  | nil => simp at he
  | @left b t f w h ih =>
    cases l with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨[], _, [], _, rfl, rfl, .nil, h⟩
    | cons c l =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      obtain ⟨p, q, x, y, rfl, rfl, hx, hy⟩ := ih he
      exact ⟨p, q, c :: x, y, rfl, rfl, .left c hx, hy⟩
  | @right b t f w h ih =>
    obtain ⟨p, q, x, y, rfl, rfl, hx, hy⟩ := ih he
    exact ⟨b :: p, q, b :: x, y, rfl, rfl, .right b hx, hy⟩

theorem Weave.head (h : Weave (a :: u) f w) :
    ∃ p q y, f = p ++ q ∧ w = p ++ a :: y ∧ Weave u q y := by
  obtain ⟨p, q, x, y, rfl, rfl, hx, hy⟩ := Weave.extract (l := []) h
  exact ⟨p, q, y, rfl, by rw [hx.empty], hy⟩

/-- Equality of terminal multipliers is what makes the comparison stable
under appending a common suffix. -/
structure Better (u v : List (Block A)) : Prop where
  mass : (eval u).T = (eval v).T
  cost : (eval u).C ≤ (eval v).C

theorem Better.refl (u : List (Block A)) : Better u u := ⟨rfl, le_rfl⟩

theorem Better.trans (h : Better u v) (g : Better v w) : Better u w :=
  ⟨h.mass.trans g.mass, h.cost.trans g.cost⟩

theorem Better.prefix (h : Better u v) (l : List (Block A)) : Better (l ++ u) (l ++ v) := by
  constructor <;> simp only [eval_append, AffOp.mul_T, AffOp.mul_C, h.mass]
  exact add_le_add_right (mul_le_mul_of_nonneg_left h.cost (eval l).hT) _

theorem Better.suffix (h : Better u v) (r : List (Block A)) : Better (u ++ r) (v ++ r) := by
  constructor <;> simp only [eval_append, AffOp.mul_T, AffOp.mul_C, h.mass]
  exact add_le_add_left h.cost _

private theorem gap_left (h : (eval g).T - 1 ≤ rank a * (eval g).C) :
    Better (g ++ [a]) (a :: g) := by
  rw [rank, div_mul_eq_mul_div, le_div_iff₀ a.cost] at h
  have e : eval [a] = affine a := by simp [eval]
  constructor <;> simp only [eval_append, e, eval_cons, affine, AffOp.mul_C, AffOp.mul_T]
  · exact mul_comm _ _
  · linarith only [h]

private theorem gap_right (h : rank a * (eval g).C ≤ (eval g).T - 1) :
    Better (a :: g) (g ++ [a]) := by
  rw [rank, div_mul_eq_mul_div, div_le_iff₀ a.cost] at h
  have e : eval [a] = affine a := by simp [eval]
  constructor <;> simp only [eval_append, e, eval_cons, affine, AffOp.mul_C, AffOp.mul_T]
  · exact mul_comm _ _
  · linarith only [h]

private theorem close_gap (h : rank b ≤ rank a) (g r : List (Block A)) :
    Better (g ++ a :: b :: r) (a :: (g ++ b :: r)) ∨
    Better (a :: b :: (g ++ r)) (a :: (g ++ b :: r)) := by
  rcases le_total ((eval g).T - 1) (rank a * (eval g).C) with le | ge
  · exact Or.inl (by simpa using (gap_left le).suffix (b :: r))
  · have hb := (mul_le_mul_of_nonneg_right h (eval g).hC).trans ge
    exact Or.inr (by simpa using ((gap_right hb).suffix r).prefix [a])

/-- Uniform dominance with the order of every foreign block fixed. -/
def Refines (v u : List (Block A)) : Prop :=
  ∀ ⦃f w⦄, Weave u f w → ∃ z, Weave v f z ∧ Better z w

theorem Refines.refl (u : List (Block A)) : Refines u u :=
  fun _ w h => ⟨w, h, Better.refl w⟩

theorem Refines.trans (h : Refines u v) (k : Refines v w) : Refines u w := by
  intro f z hz
  obtain ⟨x, hx, bx⟩ := k hz
  obtain ⟨y, hy, byx⟩ := h hx
  exact ⟨y, hy, byx.trans bx⟩

theorem Refines.cons (h : Refines u v) (a : Block A) : Refines (a :: u) (a :: v) := by
  intro f w hw
  obtain ⟨p, q, y, rfl, rfl, hy⟩ := hw.head
  obtain ⟨z, hz, bz⟩ := h hy
  exact ⟨_, (Weave.left a hz).prepend_right p, (bz.prefix [a]).prefix p⟩

private theorem replace_pair (h : rank b ≤ rank a) (better : Better l [a, b]) :
    Refines (l ++ u) (a :: b :: u) := by
  intro f w hw
  obtain ⟨p, q, y, rfl, rfl, hy⟩ := hw.head
  obtain ⟨g, s, z, rfl, rfl, hz⟩ := hy.head
  rcases close_gap h g z with left | right
  · refine ⟨_, ((hz.prepend_left l).prepend_right g).prepend_right p, ?_⟩
    exact (((better.suffix z).prefix g).trans left).prefix p
  · refine ⟨_, ((hz.prepend_right g).prepend_left l).prepend_right p, ?_⟩
    exact ((better.suffix (g ++ z)).trans right).prefix p

theorem refine_fuse (h : rank b ≤ rank a) :
    Refines (fuse a b :: u) (a :: b :: u) := by
  apply replace_pair (l := [fuse a b]) h
  have eq : eval [fuse a b] = eval [a, b] := by simp [eval]
  exact ⟨congrArg AffOp.T eq, (congrArg AffOp.C eq).le⟩

theorem refine_swap (h : rank b ≤ rank a) : Refines (b :: a :: u) (a :: b :: u) := by
  apply replace_pair (l := [b, a]) h
  have e : eval [a] = affine a := by simp [eval]
  apply gap_right (g := [a]) (a := b)
  rw [e]
  exact le_rank.mp h

end
end JoinOrder.H2.Cutoff
