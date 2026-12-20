import JoinOrderNext.CherryBasic

/-! # Cardinality thresholds and components after vertex deletion -/

namespace JoinOrder.CherryUniqueness

open Finset QueryGraph SimpleGraph
noncomputable section
open scoped Classical

/-- The subtree property of having at least `r` vertices. -/
def cardinalityProperty (r : ℕ) (hr : 2 ≤ r) : TreeProperty where
  holds {A} _ _ := r ≤ Fintype.card A
  iso_inv := by
    intro A B _ _ G H e
    exact iff_of_eq (congrArg (r ≤ ·) (Fintype.card_congr e.toEquiv))
  not_singleton := by simp; omega
  nonempty := ⟨Fin r, inferInstance, pathGraph r, isTree_pathGraph.mpr (by omega), by simp⟩
  upward := fun _ _ f h => h.trans (Fintype.card_le_of_injective f f.injective)

variable {A : Type} {G : SimpleGraph A} {U : Set A}

private theorem connected_component_image (C : (G.induce U).ConnectedComponent) :
    (G.induce (Subtype.val '' C.supp)).Connected := by
  let f : C.toSimpleGraph →g G.induce (Subtype.val '' C.supp) :=
    { toFun := fun x => ⟨x.val.val, x.val, x.property, rfl⟩
      map_rel' := fun {_ _} h => h }
  refine C.connected_toSimpleGraph.map f ?_
  rintro ⟨_, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

private theorem subset_component_image {S : Set A} (hc : (G.induce S).Connected) (h : S ⊆ U) :
    ∃ C : (G.induce U).ConnectedComponent, S ⊆ Subtype.val '' C.supp := by
  obtain ⟨x⟩ := hc.nonempty
  let i := G.induceHomOfLE h
  refine ⟨(G.induce U).connectedComponentMk (i x), ?_⟩
  intro y hy
  exact ⟨i ⟨y, hy⟩, ConnectedComponent.sound ((hc ⟨y, hy⟩ x).map i.toHom), rfl⟩

variable [Fintype A] [DecidableEq A]

theorem holds_cardinalityProperty (p : Problem A) (r : ℕ) (hr : 2 ≤ r) (S : Finset A) :
    Holds p (cardinalityProperty r hr) S ↔ r ≤ S.card := by
  change r ≤ Fintype.card ↥S ↔ _
  rw [Fintype.card_coe]

/-- Avoiding a hit means surviving inside a single component of the induced complement. -/
theorem hits_cardinalityProperty_iff (p : Problem A) (r : ℕ) (hr : 2 ≤ r) (X : Finset A) :
    Hits (Family p (cardinalityProperty r hr)) X ↔
      ∀ C : ((queryGraph p).induce (↑X : Set A)ᶜ).ConnectedComponent, C.supp.ncard < r := by
  constructor
  · intro hX C
    let S : Set A := Subtype.val '' C.supp
    have hs : S.toFinset.card = C.supp.ncard := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
      exact Set.ncard_image_of_injective _ Subtype.val_injective
    by_contra! hlarge
    have hmem : S.toFinset ∈ Family p (cardinalityProperty r hr) := by
      refine mem_filter.mpr ⟨mem_univ _, ?_, (holds_cardinalityProperty ..).mpr (hs.ge.trans' hlarge)⟩
      rw [ConnectedOn, Set.coe_toFinset]
      exact connected_component_image C
    obtain ⟨x, hx, hxX⟩ := Finset.not_disjoint_iff.mp (hX _ hmem)
    obtain ⟨y, _, rfl⟩ := Set.mem_toFinset.mp hx
    exact y.property hxX
  · intro hsmall S hS hdis
    obtain ⟨_, hconn, hhold⟩ := mem_filter.mp hS
    have hsub : (↑S : Set A) ⊆ (↑X : Set A)ᶜ := fun _ hy => Finset.disjoint_left.mp hdis hy
    obtain ⟨C, hC⟩ := subset_component_image hconn hsub
    have hle := Set.ncard_mono hC
    rw [Set.ncard_coe_finset, Set.ncard_image_of_injective _ Subtype.val_injective] at hle
    exact (hsmall C).not_ge (((holds_cardinalityProperty ..).mp hhold).trans hle)

/-- The minimum hitting size is the minimum number of vertices to delete so that
every remaining component has fewer than `r` vertices. No acyclicity is needed here. -/
theorem tau_cardinalityProperty (p : Problem A) (r : ℕ) (hr : 2 ≤ r) :
    tau p (cardinalityProperty r hr) =
      sInf {n : ℕ | ∃ X : Finset A,
        (∀ C : ((queryGraph p).induce (↑X : Set A)ᶜ).ConnectedComponent, C.supp.ncard < r) ∧
        X.card = n} := by
  simp only [tau, hits_cardinalityProperty_iff]

end
end JoinOrder.CherryUniqueness
