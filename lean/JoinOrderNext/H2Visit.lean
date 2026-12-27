import JoinOrderNext.H2ForestSides

/-! # A cost-independent feasibility pass

Visit any newly enabled vertex of a fixed bridge side. When the frontier
is empty, every ready word on this side is contained in the visited set.
In particular there is no search over permutations in the key filter. -/

namespace JoinOrder.H2
open Finset QueryGraph JoinTree
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {p : Problem V} {root : V → V}
  {M X Y : Finset V} {l : List V}

namespace Visit

def Enabled (p : Problem V) (root : V → V) (M X : Finset V) (v : V) :=
  v ∈ M ∧ v ∉ X ∧ ∃ u ∈ X, Incoming p root v u

/-- At most one scan of the vertex frontier per step. -/
def grow (p : Problem V) (root : V → V) (M : Finset V) : ℕ → Finset V → List V
  | 0, _ => []
  | n+1, X => if h : ∃ v, Enabled p root M X v then
      h.choose :: grow p root M n (insert h.choose X) else []

private theorem cover (base : Y ⊆ X) (ready : Ready p root Y l) (all : Y ∪ l.toFinset = M)
    (closed : ¬∃ v, Enabled p root M X v) : M ⊆ X := by
  induction l generalizing Y with
  | nil => simpa [← all] using base
  | cons v l ih =>
    obtain ⟨_,⟨u,hu,inc⟩,hr⟩ := ready
    rw [List.toFinset_cons, union_insert, ← insert_union] at all
    have mem : v ∈ M := all ▸ mem_union_left _ (mem_insert_self ..)
    have incl : v ∈ X := by_contra fun h => closed ⟨v,mem,h,u,base hu,inc⟩
    exact ih (insert_subset incl base) hr all

theorem grow_spec (ready : Ready p root Y l) (all : Y ∪ l.toFinset = M)
    {n : ℕ} (size : M.card ≤ X.card + n) (base : Y ⊆ X) (sub : X ⊆ M) :
    Ready p root X (grow p root M n X) ∧ X ∪ (grow p root M n X).toFinset = M := by
  induction n generalizing X with
  | zero =>
    have e := eq_of_subset_of_card_le sub (by simpa using size)
    simp [grow, Ready, e]
  | succ n ih =>
    rw [grow]
    split
    next h =>
      obtain ⟨hm,hx,he⟩ := h.choose_spec
      have card := card_insert_of_notMem hx
      obtain ⟨hr,eq⟩ := ih (X := insert h.choose X) (by omega)
        (base.trans (subset_insert ..)) (insert_subset hm sub)
      exact ⟨⟨hx,he,hr⟩, by rw [List.toFinset_cons, union_insert, ← insert_union]; exact eq⟩
    next h =>
      have e := Subset.antisymm sub (cover base ready all h)
      simp [Ready, e]

theorem finish (ready : Ready p root X l) (all : X ∪ l.toFinset = M) :
    let w := grow p root M (Fintype.card V) X
    Ready p root X w ∧ X ∪ w.toFinset = M :=
  grow_spec ready all ((card_le_univ M).trans (Nat.le_add_left _ _)) Subset.rfl
    (all ▸ subset_union_left)

end Visit

namespace Cut

/-- Both sides finish before the junction in the feasibility witness. -/
def trial (k : Cut V) (p : Problem V) : Schedule V :=
  let M := XPBounds.side (queryGraph p) k.x k.y
  ⟨Visit.grow p (k.origin p) M (Fintype.card V) (seed k.a k.b).leafSet,
   Visit.grow p (k.origin p) Mᶜ (Fintype.card V) (seed k.c k.d).leafSet, []⟩

theorem trial_of_legal {k : Cut V} {w : Schedule V} (hg : (queryGraph p).IsAcyclic)
    (h : k.Legal w p) : k.Legal (k.trial p) p := by
  obtain ⟨hx,hy,l,r,hl,el,hr,er⟩ := Forest.side_supports hg h
  obtain ⟨readyL,fullL⟩ := Visit.finish hl el
  obtain ⟨readyR,fullR⟩ := Visit.finish hr er
  let M := XPBounds.side (queryGraph p) k.x k.y
  have leftSet : (k.left (k.trial p)).leafSet = M := by
    rw [left, caterpillar_leafSet]; exact fullL
  have rightSet : (k.right (k.trial p)).leafSet = Mᶜ := by
    rw [right, caterpillar_leafSet]; exact fullR
  refine ⟨h.seedL,h.seedR,readyL,readyR,by rwa [leftSet],by rwa [rightSet],h.cross,
    show Ready _ _ _ [] from trivial, ?_⟩
  change IsFullPlan (k.before (k.trial p))
  rw [IsFullPlan,before,leafSet_join,leftSet,rightSet,union_compl,leaves_join]
  refine ⟨List.nodup_append.mpr ⟨(readyL.on_cat h.seedL).2.1,(readyR.on_cat h.seedR).2.1,?_⟩,rfl⟩
  intro x hx y hy eq
  have hx' : x ∈ (k.left (k.trial p)).leafSet := List.mem_toFinset.mpr hx
  have hy' : y ∈ (k.right (k.trial p)).leafSet := List.mem_toFinset.mpr hy
  rw [leftSet,eq] at hx'
  rw [rightSet] at hy'
  exact mem_compl.mp hy' hx'

end Cut
end
end JoinOrder.H2
