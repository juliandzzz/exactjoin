import JoinOrder.QueryGraph

/-! # Upward-closed properties of finite unlabelled trees and first occurrences -/

namespace JoinOrder.CherryUniqueness

open Finset QueryGraph
noncomputable section
open scoped Classical

/-- Only the values on trees are significant. Embeddings identify induced subtrees. -/
structure TreeProperty where
  holds : {A : Type} → [Fintype A] → SimpleGraph A → Prop
  iso_inv : ∀ {A B : Type} [Fintype A] [Fintype B] {G : SimpleGraph A} {H : SimpleGraph B},
    G ≃g H → (holds G ↔ holds H)
  not_singleton : ¬holds (⊥ : SimpleGraph (Fin 1))
  nonempty : ∃ (A : Type) (_ : Fintype A) (G : SimpleGraph A), G.IsTree ∧ holds G
  upward : ∀ {A B : Type} [Fintype A] [Fintype B] {G : SimpleGraph A} {H : SimpleGraph B},
    G.IsTree → H.IsTree → (G ↪g H) → holds G → holds H

def EdgeCase (P : TreeProperty) : Prop := P.holds (⊤ : SimpleGraph (Fin 2))

variable {A : Type} [Fintype A] [DecidableEq A]

def Holds (p : Problem A) (P : TreeProperty) (S : Finset A) : Prop :=
  P.holds ((queryGraph p).induce (↑S : Set A))

def ConnectedOn (p : Problem A) (S : Finset A) : Prop :=
  ((queryGraph p).induce (↑S : Set A)).Connected

def IsSeed (p : Problem A) (P : TreeProperty) (t s : JoinTree A) : Prop :=
  Subtree s t ∧ Holds p P s.leafSet ∧
    ∀ l r, s = .join l r → ¬Holds p P l.leafSet ∧ ¬Holds p P r.leafSet

def seedCount (p : Problem A) (P : TreeProperty) : JoinTree A → ℕ
  | .leaf _ => 0
  | .join l r => seedCount p P l + seedCount p P r +
      if Holds p P (l.leafSet ∪ r.leafSet) ∧ ¬Holds p P l.leafSet ∧ ¬Holds p P r.leafSet
      then 1 else 0

def Family (p : Problem A) (P : TreeProperty) : Finset (Finset A) :=
  univ.filter fun S => ConnectedOn p S ∧ Holds p P S

def Packs (F D : Finset (Finset A)) : Prop :=
  D ⊆ F ∧ (↑D : Set (Finset A)).Pairwise Disjoint

def Hits (F : Finset (Finset A)) (X : Finset A) : Prop :=
  ∀ S ∈ F, ¬Disjoint S X

def nu (p : Problem A) (P : TreeProperty) : ℕ :=
  (univ.filter fun D => Packs (Family p P) D).sup Finset.card

def tau (p : Problem A) (P : TreeProperty) : ℕ :=
  sInf {n : ℕ | ∃ X, Hits (Family p P) X ∧ X.card = n}

def maxSeedCount (p : Problem A) (P : TreeProperty) : ℕ :=
  sSup {n : ℕ | ∃ t, IsValidPlan p t ∧ seedCount p P t = n}

end
end JoinOrder.CherryUniqueness
