import JoinOrder.Model
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod

/-! Exact-cover data and the two threshold inequalities at distinguished hub events. -/

namespace JoinOrder.Bottleneck

open Finset

/-- Sorted triples on the universe `[0, 3r)`. Repeated triples are allowed. -/
structure X3C (m r : ℕ) where
  hr : 0 < r
  hm : r ≤ m
  x : Fin m → Fin 3 → Fin (3*r)
  sorted : ∀ a, StrictMono (x a)

namespace X3C

variable {m r : ℕ} (I : X3C m r)

def Cover (A : Finset (Fin m)) : Prop :=
  A.card = r ∧ ∀ x : Fin (3*r), ∃! e : Fin m × Fin 3, e.1 ∈ A ∧ I.x e.1 e.2 = x

/-- The order on the six positions is the outward order on a long arm. -/
def label (e : Fin m × Fin 6) : ℕ :=
  if h : e.2.val < 3 then 6*r-1-(I.x e.1 ⟨e.2.val,h⟩).val
  else (I.x e.1 ⟨5-e.2.val,by omega⟩).val

theorem label_lt (e : Fin m × Fin 6) : I.label e < 6*r := by
  have := I.hr
  unfold label
  split <;> omega

theorem sum_label (a : Fin m) : ∑ j : Fin 6, I.label (a,j) = 3*(6*r-1) := by
  simp [Fin.sum_univ_succ, label]
  omega

/-- A launch is the first arrival of the bank; a payment time is the arrival of
its last positive step. A time tie with the launch means private preparation. -/
structure Trace where
  L : Fin m → ℕ
  P : Fin m × Fin 6 → ℕ
  G : ℕ
  prior : ∀ e, L e.1 ≤ P e
  unique : ∀ e f, L e.1 < P e → L f.1 < P f → P e = P f → e = f
  gate : r + (univ.filter fun e => P e ≤ G).card ≤ (univ.filter fun a => L a ≤ G).card
  peak : ∀ e, L e.1 < P e →
    5*(m-r) + I.label e + (univ.filter fun f => P f ≤ P e).card ≤
      (univ.filter fun a => L a ≤ P e).card + 5*m

end X3C
end JoinOrder.Bottleneck
