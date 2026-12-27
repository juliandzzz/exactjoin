import JoinOrderNext.BottleneckUnaryTree

/-! Strengthen the plan invariant for the buffered construction. An early
charge can be indexed by the hub or by the first bank vertex of its arm. -/

namespace JoinOrder.Bottleneck.Unary

open Finset TreeData

variable {m r R : ℕ} {I : X3C m r} {A S : Finset (Vertex I R)}
  {u v : Vertex I R} {a b : ℤ}

def Marked (I : X3C m r) (R : ℕ) (x : Vertex I R) : Prop :=
  x = none ∨ ∃ (c : Fin m) (t : Fin (word I R (.inl c)).length),
    t.val = H m r R ∧ x = some ⟨.inl c,t⟩

def Shield (I : X3C m r) (R : ℕ) (S : Finset (Vertex I R)) (w : ℤ) : Prop :=
  w ≤ 0 ∧ (8 ∣ R → -(R:ℤ) < 8*w → w = 1 - (S.card:ℤ) ∧ ∃ x ∈ S, Marked I R x)

noncomputable def check (I : X3C m r) (R : ℕ) (S : Finset (Vertex I R)) : ℤ := by
  classical
  exact if Shield I R S ((tree I R).weight S) then 0 else 1

theorem check_le : check I R A ≤ 0 ↔ Shield I R A ((tree I R).weight A) := by
  unfold check; split <;> simp_all

def Protected (I : X3C m r) (R : ℕ) : Prop :=
  Good (tree I R).problem (check I R) 0 univ

theorem Protected.fits (h : Protected I R) : (tree I R).Fits univ := by
  obtain ⟨t,ht,hw⟩ := h
  refine ⟨t,ht, (within_iff_subtree ..).mpr ?_⟩
  exact fun l r hs => (check_le.mp ((within_iff_subtree ..).mp hw l r hs)).1

structure Stamped (I : X3C m r) (R : ℕ) (u : Vertex I R) (A : Finset (Vertex I R))
    (a : ℤ) : Prop extends (tree I R).Block u A a where
  cert : Good (tree I R).problem (check I R) 0 A

theorem Stamped.leaf (I : X3C m r) (R : ℕ) (u : Vertex I R) :
    Stamped I R u {u} ((tree I R).q u) := ⟨Block.leaf _ _,Good.single _⟩

private theorem block_weight {V : Type*} [Fintype V] [DecidableEq V] {d : TreeData V}
    {x : V} {T : Finset V} (h : d.Block x T a) :
    d.weight T = a + (d.base x - d.q x) := by
  rw [← h.value]
  unfold weight net
  rw [← sum_ite_eq_of_mem T x (fun _ => d.base x - d.q x) h.mem, ← sum_add_distrib]
  apply sum_congr rfl
  intro y hy
  by_cases e : x = y
  · subst y
    rcases h.top with rfl|ht
    · simp [d.root,h.mem,d.atHub]
    · simp [ht]
  · have hp : d.parent y ∈ T := by
      by_contra no
      exact e (top_unique h.fits h.mem hy h.top (.inr no))
    simp [hp,e]

theorem Stamped.merge (ha : Stamped I R u A a) (hb : Stamped I R v S b)
    (hd : Disjoint A S) (he : (tree I R).parent v ∈ A)
    (top : u = none ∨ (tree I R).parent u ∉ A ∪ S)
    (safe : Shield I R (A ∪ S) (a + b + ((tree I R).base u - (tree I R).q u))) :
    Stamped I R u (A ∪ S) (a+b) := by
  have h := ha.toBlock.merge hb.toBlock hd he top safe.1
  have ne : v ≠ none := by
    intro hv
    subst v
    exact disjoint_left.mp hd he hb.mem
  refine ⟨h, Good.merge ha.cert hb.cert hd ⟨_,he,_,hb.mem,.inr ⟨ne,rfl⟩⟩ ?_⟩
  rw [check_le,block_weight h]; exact safe

end JoinOrder.Bottleneck.Unary
