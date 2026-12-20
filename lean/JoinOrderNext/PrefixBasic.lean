import JoinOrder.QueryGraph

/-! Original query pendants and the two support hypotheses for cross-anchor replay. -/

namespace JoinOrder.CrossAnchorPrefix

open JoinTree QueryGraph Finset

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Original degree one, with the unique neighbor named explicitly. -/
def IsPendant (p : Problem V) (v a : V) : Prop :=
  (queryGraph p).Adj v a ∧ ∀ x, (queryGraph p).Adj v x → x = a

noncomputable def pendants (p : Problem V) : Finset V := by
  classical
  exact univ.filter (fun v => ∃ a, IsPendant p v a)

def Ranked (p : Problem V) (rk : V → ℕ) : Prop :=
  Set.InjOn rk (↑(pendants p) : Set V)

noncomputable def core (p : Problem V) : Finset V := univ \ pendants p

def ConnectedSupport (p : Problem V) (S : Finset V) : Prop :=
  ((queryGraph p).induce (↑S : Set V)).Connected ∧ 2 ≤ S.card

def Isotone (p : Problem V) : Prop :=
  ∀ ⦃D S : Finset V⦄, ConnectedSupport p D → ConnectedSupport p S → D ⊆ S →
    p.card D ≤ p.card S

def OrderedSubstitution (p : Problem V) (rk : V → ℕ) : Prop :=
  ∀ ⦃A a B b : V⦄, IsPendant p A a → IsPendant p B b → rk B < rk A →
    ∀ ⦃S : Finset V⦄, ConnectedSupport p S → A ∈ S → b ∈ S → B ∉ S →
      p.card (insert B (S.erase A)) ≤ p.card S

/-- The order is global: `a` and `b` need not coincide. -/
def PrefixClosed (p : Problem V) (rk : V → ℕ) (t : JoinTree V) : Prop :=
  ∀ ⦃s⦄, Subtree s t → 2 ≤ s.leafSet.card →
    ∀ ⦃A a B b : V⦄, IsPendant p A a → IsPendant p B b → rk B < rk A →
      A ∈ s.leafSet → b ∈ s.leafSet → B ∈ s.leafSet

variable {p : Problem V} {A a B b : V} {S : Finset V}

@[simp] theorem mem_pendants : A ∈ pendants p ↔ ∃ a, IsPendant p A a := by
  classical
  simp [pendants]

theorem IsPendant.anchor_mem (ha : IsPendant p A a) (hc : ConnectedSupport p S)
    (hA : A ∈ S) : a ∈ S := by
  have : Nontrivial (↑S : Set V) :=
    Set.nontrivial_coe_sort.mpr (one_lt_card_iff_nontrivial.mp hc.2)
  obtain ⟨y, hy⟩ := SimpleGraph.exists_adj_iff_not_isIsolated.mpr
    (hc.1.preconnected.not_isIsolated ⟨A, hA⟩)
  exact ha.2 y hy ▸ (show y.val ∈ S from y.property)

/-- In a connected graph on at least three vertices, no two pendants are adjacent. -/
theorem IsPendant.anchor_core (ha : IsPendant p A a) (hc : (queryGraph p).Connected)
    (hn : 3 ≤ Fintype.card V) : a ∈ core p := by
  refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
  obtain ⟨x, hx⟩ := mem_pendants.mp h
  have ex := hx.2 A ha.1.symm
  subst x
  have closed (u v : V) (hu : u ∈ ({A, a} : Finset V)) (e : (queryGraph p).Adj u v) :
      v ∈ ({A, a} : Finset V) := by
    simp only [mem_insert, mem_singleton] at hu ⊢
    rcases hu with rfl | rfl
    · exact Or.inr (ha.2 _ e)
    · exact Or.inl (hx.2 _ e)
  have all : (univ : Finset V) ⊆ {A, a} := by
    intro v _
    obtain ⟨w⟩ := hc A v
    have walk_mem {u v : V} (w : (queryGraph p).Walk u v) (h : u ∈ ({A, a} : Finset V)) :
        v ∈ ({A, a} : Finset V) := by
      induction w with
      | nil => exact h
      | cons e _ ih => exact ih (closed _ _ h e)
    exact walk_mem w (by simp)
  have h := (card_le_card all).trans (card_insert_le _ _)
  rw [card_univ, card_singleton] at h
  omega

private theorem connected_erase (ha : IsPendant p A a) (hc : ConnectedSupport p S)
    (hA : A ∈ S) : ((queryGraph p).induce (↑(S.erase A) : Set V)).Connected := by
  classical
  let x : (↑S : Set V) := ⟨A, hA⟩
  have hd : ((queryGraph p).induce (↑S : Set V)).degree x = 1 := by
    apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    exact ⟨⟨a, ha.anchor_mem hc hA⟩, ha.1, fun y hy => Subtype.ext (ha.2 y hy)⟩
  have he := hc.1.induce_compl_singleton_of_degree_eq_one hd
  let f : (↑({x}ᶜ : Set (↑S : Set V))) → (↑(S.erase A) : Set V) :=
    fun y => ⟨y.val.val, mem_erase.mpr ⟨fun h => y.property (Subtype.ext h), y.val.property⟩⟩
  apply SimpleGraph.Connected.map ⟨f, fun h => h⟩ _ he
  intro y
  obtain ⟨hy, hS⟩ := mem_erase.mp y.property
  exact ⟨⟨⟨y, hS⟩, fun h => hy (congrArg Subtype.val h)⟩, rfl⟩

theorem IsPendant.other_anchor_ne (ha : IsPendant p A a) (hb : IsPendant p B b)
    (hc : ConnectedSupport p S) (hA : A ∈ S) (hB : B ∉ S) : b ≠ A := by
  rintro rfl
  exact hB ((ha.2 _ hb.1.symm).symm ▸ ha.anchor_mem hc hA)

/-- Substitution preserves connectivity; in particular this needs no hypothesis on
the charges of singleton or disconnected sets. -/
theorem substitution_connected (ha : IsPendant p A a) (hb : IsPendant p B b)
    (hc : ConnectedSupport p S) (hA : A ∈ S) (hbS : b ∈ S) (hB : B ∉ S) :
    ConnectedSupport p (insert B (S.erase A)) := by
  constructor
  · rw [← singleton_union, coe_union]
    exact SimpleGraph.connected_induce_union
      (connected_support (p := p) (t := leaf B) (by simp) trivial).preconnected
      (connected_erase ha hc hA).preconnected (by simp)
      (mem_erase.mpr ⟨ha.other_anchor_ne hb hc hA hB, hbS⟩) hb.1
  · rw [card_insert_of_notMem (fun h => hB (mem_of_mem_erase h)), card_erase_add_one hA]
    exact hc.2

omit [Fintype V] in
theorem subtree_subset {s t : JoinTree V} (h : Subtree s t) : s.leafSet ⊆ t.leafSet := by
  induction h with
  | refl => exact Subset.refl _
  | left _ ih => rw [leafSet_join]; exact ih.trans subset_union_left
  | right _ ih => rw [leafSet_join]; exact ih.trans subset_union_right

end JoinOrder.CrossAnchorPrefix
