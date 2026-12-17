import JoinOrderNext.TreeClsMTCoreState
import JoinOrderNext.TreeClsMTMeasure
import JoinOrderNext.TreeClsMTGraft
import JoinOrderNext.TreeClsMTFPTASCompiled

namespace JoinOrder.TreeClsMT

open Finset JoinTree

variable {V : Type*} [DecidableEq V] {G : Rooted V} {s : State V} {i : V}


/-- Physical supports of the terminal and dummy ports. Extend the map by singleton
leaves at ordinary sites. All current labels still occur in their own components. -/
structure Exterior (G : Rooted V) (s : State V) (f : V → JoinTree V) : Prop where
  orient : ∀ i ∈ s.S, Oriented G (f i)
  anchor : ∀ i ∈ s.S, i ∈ (f i).leafSet
  rooted : ∀ i ∈ s.S, i ≠ s.t → apex (f i) = i
  disj : ∀ i ∈ s.S, ∀ j ∈ s.S, i ≠ j → Disjoint (f i).leafSet (f j).leafSet
  fresh : ∀ i ∈ s.S, i ≠ s.t → i ∉ s.J → f i = .leaf i

/-- Simultaneous substitution of previously prepared supports. -/
@[simp] def splice (f : V → JoinTree V) : JoinTree V → JoinTree V
  | .leaf i => f i
  | .join l r => .join (splice f l) (splice f r)

/-- A terminal pays no entering edge, unlike a dummy. -/
def portValue (d : Data V) (s : State V) (f : V → JoinTree V) (i : V) : ℚ :=
  if i = s.t then d.mass (f i) else d.weight (f i)

/-- The state of an exact numerical call is realized by a family of exterior supports. -/
def Supported (G : Rooted V) (d : Data V) (s : State V) (u : V → ℚ) : Prop :=
  ∃ f, Exterior G s f ∧ ∀ i ∈ FPTAS.ports s, u i = portValue d s f i

variable {f : V → JoinTree V} {t : JoinTree V} {d : Data V}

theorem mem_splice : i ∈ (splice f t).leafSet ↔ ∃ j ∈ t.leafSet, i ∈ (f j).leafSet := by
  induction t with
  | leaf => simp
  | join l r ihl ihr => simp only [splice,leafSet_join,mem_union,ihl,ihr]; grind

omit [DecidableEq V] in
theorem splice_apex (f : V → JoinTree V) (t : JoinTree V) :
    apex (splice f t) = apex (f (apex t)) := by
  induction t with
  | leaf => rfl
  | join _ _ ih _ => exact ih

theorem Exterior.oriented_splice (h : Exterior G s f) (ht : Oriented G t) (ha : apex t = s.t)
    (hl : t.leafSet = s.S) : Oriented G (splice f t) := by
  suffices ∀ x, Oriented G x → x.leafSet ⊆ s.S → Oriented G (splice f x) from
    this _ ht hl.subset
  intro x hx
  induction hx with
  | leaf i => exact fun hm => h.orient i (hm (apex_mem _))
  | @join l r ho hr hd hp ihl ihr =>
    rw [leafSet_join, union_subset_iff]
    rintro ⟨hl₁,hr₁⟩
    apply Oriented.join (ihl hl₁) (ihr hr₁)
    · rw [disjoint_left]
      intro w hw hv
      obtain ⟨i,hi,hwi⟩ := mem_splice.mp hw
      obtain ⟨j,hj,hwj⟩ := mem_splice.mp hv
      exact disjoint_left.mp (h.disj _ (hl₁ hi) _ (hr₁ hj) (ne_of_mem_of_not_mem hi (disjoint_left.mp hd.symm hj))) hwi hwj
    · have hne : apex r ≠ s.t := fun he => (G.parent _ (show apex r ≠ G.root by
        intro e
        rw [e,G.par_root,← e] at hp
        exact disjoint_left.mp hd hp (apex_mem _))) (by
          rw [he, ← ha]
          exact ht.cone (hl.symm ▸ (show G.par (apex t) ∈ s.S by rw [ha,← he]; exact hl₁ hp)))
      rw [splice_apex, h.rooted _ (hr₁ (apex_mem _)) hne]
      exact mem_splice.mpr ⟨_,hp,h.anchor _ (hl₁ hp)⟩

end JoinOrder.TreeClsMT
