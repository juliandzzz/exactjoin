import JoinOrderNext.BottleneckTree
import JoinOrderNext.BottleneckMoves

/-! Two genuine query trees with identical outward increments. With `path = false`
each bank has six children (radius three); with `path = true` its payments form
a single chain of twelve vertices (spider with arms of length thirteen). -/

namespace JoinOrder.Bottleneck.X3C

open Finset TreeData

abbrev Slot (m : ℕ) := Fin m × Fin 6
abbrev Vertex (m : ℕ) := Unit ⊕ Fin m ⊕ (Slot m × Bool) ⊕ Bool

variable {m r : ℕ}

abbrev hub : Vertex m := .inl ()
abbrev u (a : Fin m) : Vertex m := .inr (.inl a)
abbrev v (e : Slot m) : Vertex m := .inr (.inr (.inl (e,true)))
abbrev z (e : Slot m) : Vertex m := .inr (.inr (.inl (e,false)))
abbrev gate : Vertex m := .inr (.inr (.inr true))
abbrev refund : Vertex m := .inr (.inr (.inr false))

def before (path : Bool) (e : Slot m) : Vertex m :=
  if path ∧ 0 < e.2.val then z (e.1, ⟨e.2.val - 1, by omega⟩) else u e.1

def parent (path : Bool) : Vertex m → Vertex m
  | .inl _ => hub
  | .inr (.inl _) => hub
  | .inr (.inr (.inl (e,true))) => before path e
  | .inr (.inr (.inl (e,false))) => v e
  | .inr (.inr (.inr true)) => hub
  | .inr (.inr (.inr false)) => gate

def depth (path : Bool) : Vertex m → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl (e,true))) => 2 + if path then 2 * e.2.val else 0
  | .inr (.inr (.inl (e,false))) => 3 + if path then 2 * e.2.val else 0
  | .inr (.inr (.inr true)) => 1
  | .inr (.inr (.inr false)) => 2

theorem size : Fintype.card (Vertex m) = 13*m + 3 := by
  simp [Vertex, Slot]; omega

theorem radius (path : Bool) (x : Vertex m) : depth path x ≤ if path then 13 else 3 := by
  rcases x with _|a|⟨⟨a,j⟩,_|_⟩|(_|_) <;> cases path <;> simp [depth] <;> omega

variable (I : X3C m r)

def extra (e : Slot m) : ℤ := ↑(5*(m-r)+I.label e : ℕ)

def base : Vertex m → ℤ
  | .inl _ => 0
  | .inr (.inl _) => -(5*(m:ℤ)+6*r+7)
  | .inr (.inr (.inl (e,true))) => I.extra e + 1
  | .inr (.inr (.inl (_,false))) => 0
  | .inr (.inr (.inr true)) => r + 5*(m:ℤ) + 1
  | .inr (.inr (.inr false)) => 0

def inc : Vertex m → ℤ
  | .inl _ => 0
  | .inr (.inl _) => -1
  | .inr (.inr (.inl (e,true))) => I.extra e + 1
  | .inr (.inr (.inl (e,false))) => -I.extra e
  | .inr (.inr (.inr true)) => r
  | .inr (.inr (.inr false)) => -(r + 5*(m:ℤ))

def gadget (path : Bool) : TreeData (Vertex m) where
  hub := hub
  parent := parent path
  depth := depth path
  base := I.base
  q := I.inc
  root := rfl
  desc := by
    intro x h
    rcases x with _|a|⟨e,_|_⟩|(_|_) <;> cases path <;>
      simp [hub, parent, depth, before, gate, v] at *
    split_ifs <;> simp <;> omega
  atHub := rfl

theorem weight_bound (x : Vertex m) :
    |I.base x| ≤ 11*(m:ℤ)+7 ∧ |I.inc x - I.base x| ≤ 11*(m:ℤ)+7 := by
  have hm := I.hm
  have he (e) : 0 ≤ I.extra e ∧ I.extra e < 5*(m:ℤ)+6*r := by
    have := I.label_lt e
    unfold extra; omega
  rcases x with _|a|⟨e,_|_⟩|(_|_) <;> simp only [base,inc,abs_le]
  all_goals first | omega | have := he e; omega

end JoinOrder.Bottleneck.X3C
