module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Rat.Floor

@[expose] public section

/-!
# Finite-port semantics for multiplicative derivations

A derivation fixes every structural choice. Recursive calls use the same parent inputs,
but each call separately groups them into disjoint products. Only ports named by the
current node are relevant. The list of tolls keeps multiplicities; zero toll is `[]`.
-/

namespace JoinOrder.TreeClsMT.FPTAS

open Finset

variable {V : Type*}

/-- A square-free monomial in the input ports. -/
structure Monomial (V : Type*) where
  coeff : ℚ
  supp : Finset V

def Monomial.Valid (m : Monomial V) (S : Finset V) : Prop :=
  0 < m.coeff ∧ m.supp ⊆ S

def Monomial.eval (m : Monomial V) (x : V → ℚ) : ℚ :=
  m.coeff * ∏ j ∈ m.supp, x j

def tollCost (L : List (Monomial V)) (x : V → ℚ) : ℚ :=
  (L.map fun m => m.eval x).sum

def evalMap (f : V → Monomial V) (x : V → ℚ) (j : V) : ℚ :=
  (f j).eval x

/-- No parent port occurs twice in the argument vector of this child. -/
def MapOK (S T : Finset V) (f : V → Monomial V) : Prop :=
  (∀ j ∈ T, (f j).Valid S) ∧ (T : Set V).PairwiseDisjoint (fun j => (f j).supp)

/-- Complete binary derivations: a base, or a toll and two complete subderivations. -/
inductive Deriv (V : Type*) where
  | leaf (S : Finset V) (toll : List (Monomial V))
  | fork (S : Finset V) (toll : List (Monomial V)) (f g : V → Monomial V) (l r : Deriv V)

namespace Deriv

def ports : Deriv V → Finset V
  | leaf S _ | fork S _ _ _ _ _ => S

def depth : Deriv V → ℕ
  | leaf .. => 1
  | fork _ _ _ _ l r => max l.depth r.depth + 1

theorem depth_pos (D : Deriv V) : 0 < D.depth := by
  cases D <;> simp [depth]

def Valid : Deriv V → ℕ → Prop
  | leaf S L, c => S.card ≤ c + 1 ∧ ∀ m ∈ L, m.Valid S
  | fork S L f g l r, c =>
    S.card ≤ c + 1 ∧ (∀ m ∈ L, m.Valid S) ∧
      MapOK S l.ports f ∧ MapOK S r.ports g ∧ l.Valid c ∧ r.Valid c

/-- Rounding is applied on entry, never to the local coefficients or accumulated cost.
Use `id` for exact replay of the same tree. -/
def cost : Deriv V → (ℚ → ℚ) → (V → ℚ) → ℚ
  | leaf _ L, round, x => tollCost L (round ∘ x)
  | fork _ L f g l r, round, x =>
    tollCost L (round ∘ x) + l.cost round (evalMap f (round ∘ x)) +
      r.cost round (evalMap g (round ∘ x))

@[simp] theorem cost_leaf (S : Finset V) (L : List (Monomial V)) (round : ℚ → ℚ) (x : V → ℚ) :
    (leaf S L).cost round x = tollCost L (round ∘ x) := rfl

@[simp] theorem cost_fork (S : Finset V) (L : List (Monomial V)) (f g : V → Monomial V)
    (l r : Deriv V) (round : ℚ → ℚ) (x : V → ℚ) :
    (fork S L f g l r).cost round x =
      tollCost L (round ∘ x) + l.cost round (evalMap f (round ∘ x)) +
      r.cost round (evalMap g (round ∘ x)) := rfl

end Deriv

section Transfers

variable {S T J I : Finset V} {i t p : V} {a b q D : ℚ}

def copy (j : V) : Monomial V := ⟨1, {j}⟩

@[simp] theorem evalMap_copy (x : V → ℚ) : evalMap copy x = x := by
  funext j
  simp [evalMap, copy, Monomial.eval]

theorem copy_ok (h : T ⊆ S) : MapOK S T copy := by
  refine ⟨fun j hj => ⟨one_pos, singleton_subset_iff.mpr (h hj)⟩, ?_⟩
  intro j _ k _ hjk
  simpa [copy] using hjk

variable [DecidableEq V]

/-- One distinguished argument is new; the other arguments retain their labels. -/
def replace (i : V) (a : ℚ) (I : Finset V) (j : V) : Monomial V :=
  if j = i then ⟨a, I⟩ else copy j

@[simp] theorem evalMap_replace (i : V) (a : ℚ) (I : Finset V) (x : V → ℚ) :
    evalMap (replace i a I) x i = a * ∏ j ∈ I, x j := by
  simp [evalMap, replace, Monomial.eval]

theorem evalMap_replace_ne {j : V} (h : j ≠ i) (a : ℚ) (I : Finset V) (x : V → ℚ) :
    evalMap (replace i a I) x j = x j := by
  simp [evalMap, replace, h, copy, Monomial.eval]

theorem replace_ok (hi : i ∉ T) (hT : T ⊆ S) (hI : I ⊆ S)
    (hIT : Disjoint I T) (ha : 0 < a) :
    MapOK S (insert i T) (replace i a I) := by
  have hcopy : ∀ j ∈ T, replace i a I j = copy j := fun j hj =>
    ite_eq_right (show j ≠ i from fun h => hi (h ▸ hj))
  constructor
  · intro j hj
    by_cases h : j = i
    · simpa [replace, h, Monomial.Valid] using And.intro ha hI
    · rw [replace, ite_eq_right h]
      exact (copy_ok hT).1 j ((mem_insert.mp hj).resolve_left h)
  · intro j hj k hk hjk
    change Disjoint (replace i a I j).supp (replace i a I k).supp
    by_cases hji : j = i
    · subst j
      have hkt := (mem_insert.mp hk).resolve_left (Ne.symm hjk)
      rw [hcopy k hkt]
      simpa [replace, copy] using disjoint_left.mp hIT.symm hkt
    by_cases hki : k = i
    · subst k
      have hjt := (mem_insert.mp hj).resolve_left hji
      rw [hcopy j hjt]
      simpa [replace, copy] using disjoint_left.mp hIT.symm hjt
    simpa [replace, copy, hji, hki] using hjk

/-- C: X resets the terminal to the singleton base; Z receives the completed X as a
new dummy carrying its entering multiplier `q`. `I` is the set of inside dummies. -/
theorem C_maps_ok (hI : I ⊆ J) (ht : t ∉ J) (hi : i ∉ insert t J)
    (hb : 0 < b) (hq : 0 < q) (hD : 0 < D) :
    MapOK (insert t J) (insert i I) (replace i b ∅) ∧
    MapOK (insert t J) (insert t (insert i (J \ I))) (replace i (q * D) I) := by
  have hsub := hI.trans (subset_insert t J)
  have htI : t ∉ I := fun h => ht (hI h)
  have hiI : i ∉ I := fun h => hi (hsub h)
  rw [insert_comm t i]
  refine ⟨replace_ok hiI hsub (empty_subset _) (by simp) hb,
    replace_ok (fun h => hi (insert_subset_insert t sdiff_subset h))
      (insert_subset_insert t sdiff_subset) hsub ?_ (mul_pos hq hD)⟩
  exact disjoint_left.mpr fun j hj hjT => (mem_insert.mp hjT).elim
    (fun h => htI (h ▸ hj)) (fun h => (mem_sdiff.mp h).2 hj)

/-- P: Z keeps the outside dummies, and its result is the terminal of X. The new
terminal `p` may equal `t`; only collision with an inside dummy is forbidden. -/
theorem P_maps_ok (hI : I ⊆ J) (ht : t ∉ J) (hp : p ∉ I) (hD : 0 < D) :
    MapOK (insert t J) (insert t (J \ I)) copy ∧
    MapOK (insert t J) (insert p I) (replace p D (insert t (J \ I))) := by
  have hsub : insert t (J \ I) ⊆ insert t J := insert_subset_insert t sdiff_subset
  refine ⟨copy_ok hsub, replace_ok hp (hI.trans (subset_insert t J)) hsub ?_ hD⟩
  exact disjoint_left.mpr fun j hj hjI => (mem_insert.mp hj).elim
    (fun h => ht (h ▸ hI hjI)) (fun h => (mem_sdiff.mp h).2 hjI)

end Transfers

end JoinOrder.TreeClsMT.FPTAS
