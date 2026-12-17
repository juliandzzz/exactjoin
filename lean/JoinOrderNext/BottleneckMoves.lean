import JoinOrderNext.BottleneckLabels

/-! Actions used to construct a witnessing plan. No converse normal-form
assumption is needed: the soundness proof extracts times directly. -/

namespace JoinOrder.Bottleneck.X3C

open Finset

variable {m r : ℕ}

def balance (S : Finset (Fin m)) (T : Finset (Fin m × Fin 6)) (g : Bool) : ℤ :=
  (T.card : ℤ) - S.card - (if g then 5*(m:ℤ) else 0)

inductive Run (I : X3C m r) : Finset (Fin m) → Finset (Fin m × Fin 6) → Bool → Prop
  | start : Run I ∅ ∅ false
  | launch {S T g} (prev : Run I S T g) (a : Fin m) (fresh : a ∉ S)
      (prior : ∀ f ∈ T, f.1 ∈ S) (cap : balance S T g - 1 ≤ 0) :
      Run I (insert a S) T g
  | gate {S T} (prev : Run I S T false) (cap : balance S T false + r ≤ 0) :
      Run I S T true
  | pay {S T g} (prev : Run I S T g) (e : Fin m × Fin 6) (fresh : e ∉ T)
      (active : e.1 ∈ S) (prior : ∀ j < e.2, (e.1,j) ∈ T)
      (cap : balance S T g + (↑(5*(m-r)+I.label e : ℕ) : ℤ) + 1 ≤ 0) :
      Run I S (insert e T) g
  | privateArm {S T g} (prev : Run I S T g) (a : Fin m) (fresh : a ∉ S)
      (prior : ∀ f ∈ T, f.1 ∈ S) (cap : balance S T g + 5 ≤ 0) :
      Run I (insert a S) (T ∪ ({a} ×ˢ univ)) g

end JoinOrder.Bottleneck.X3C
