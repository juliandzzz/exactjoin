import JoinOrderNext.H3Inventory
import JoinOrderNext.H3Geometry

/-! # Event order in a laminar layout

Every completed pendant is charged at the site of its second edge. Its size
as a support gives a strict time stamp on the hub chain. No choice of a
depth-first traversal and no orientation of the joins is needed. -/

namespace JoinOrder.H3
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} [NeZero n] {s : Sites n}

/-- The properties of an unrestricted plan actually used in the lower bound. -/
structure Run (s : Sites n) : Prop extends Layout s where
  shape : ∀ e, Shape (s e)

def dt (s : Sites n) (a : Arm) : ℕ := (s (.del a)).card
def vt (s : Sites n) (j : J n) : ℕ := (s (.v j)).card

namespace Run
variable (g : Run s) {e f : E n} {a : Arm} {j : J n}
include g

theorem stem (e : E n) (j : J n) (hj : V.anchor j ∈ s e) : V.seed j.2 ∈ s e :=
  (anchor_prefix (g.shape e).toClosed j hj).1

private theorem before (e : E n) (j : J n) (hj : V.anchor j ∈ s e) :
    ∀ i : Fin n, i ≤ j.1 → V.anchor (i, j.2) ∈ s e :=
  (anchor_prefix (g.shape e).toClosed j hj).2

private theorem earlier (ha : Active e (s f)) (hne : e ≠ f) : (s e).card < (s f).card := by
  refine card_lt_card ⟨g.down _ _ ha, ?_⟩
  intro h
  exact hne (g.sep _ _ ha ⟨h (g.self f).1, h (g.self f).2⟩)

private theorem times {x : V n} (he : x ∈ s e) (hf : x ∈ s f) (ht : (s e).card ≤ (s f).card) :
    Active e (s f) := by
  rcases g.lam e f (not_disjoint_iff.mpr ⟨x, he, hf⟩) with h | h
  · exact h
  · by_cases ef : f = e
    · exact ef ▸ h
    · exact False.elim ((g.earlier h ef).not_ge ht)

private theorem unique {x : V n} (he : x ∈ s e) (hf : x ∈ s f) (ht : (s e).card = (s f).card) :
    e = f := g.sep _ _ (g.times he hf ht.le) (g.times hf he ht.ge)

private theorem touch (ha : V.anchor j ∈ s e) : Active (.anchor j) (s e) :=
  ⟨(g.shape e).anchor j ha, ha⟩

private theorem endsite (ha : V.term a ∈ s e) : Active (.term a) (s e) :=
  ⟨(g.shape e).term a ha, ha⟩

theorem done (hv : V.v j ∈ s e) : Active (.v j) (s e) :=
  ⟨(g.shape e).v j hv, hv⟩

theorem anchorV (hv : V.v j ∈ s e) : V.anchor j ∈ s e :=
  (g.shape e).u j ((g.shape e).v j hv)

theorem first (j : J n) : s (.u j) ⊆ s (.v j) := by
  have hu : V.u j ∈ s (.v j) := (g.self (.v j)).1
  exact g.down _ _ ⟨(g.shape _).u j hu, hu⟩

theorem split (j : J n) : V.v j ∉ s (.u j) := by
  intro hv
  have hu : V.u j ∈ s (.v j) := (g.self (.v j)).1
  cases g.sep _ _ (g.done hv) (show Active (.u j) (s (.v j)) from ⟨(g.shape _).u j hu, hu⟩)

theorem not_done (j : J n) : V.v j ∉ s (.anchor j) := by
  intro hv
  cases g.sep _ _ (g.done hv) (g.touch (g.anchorV (show V.v j ∈ s (.v j) from (g.self _).2)))

theorem off_anchor (j : J n) : V.hub ∉ s (.anchor j) := by
  intro hh
  have hd : Active (.del j.2) (s (.anchor j)) :=
    ⟨hh, (g.shape _).full hh _ (g.stem _ j (g.self _).2)⟩
  have ht := (g.shape (.del j.2)).term j.2 (g.self _).2
  have ha : V.anchor j ∈ s (.del j.2) :=
    g.before _ _ ht j.1 (show j.1.val ≤ n - 1 by omega)
  cases g.sep _ _ hd (g.touch ha)

theorem off_term (a : Arm) : V.hub ∉ s (.term a) := by
  intro hh
  have ht : Active (.del a) (s (.term a)) := ⟨hh, (g.self _).2⟩
  cases g.sep _ _ ht (g.endsite (show V.term a ∈ s (.del a) from (g.self _).2))

theorem off_done (hh : V.hub ∉ s e) (hv : V.v j ∈ s e) : Taken s j = true := by
  have hf : V.hub ∉ s (.v j) := fun h => hh (g.down _ _ (g.done hv) h)
  simp [Taken, hf]

theorem dt_inj : Function.Injective (dt s) := by
  intro a b hab
  exact E.del.inj (g.unique (show V.hub ∈ s (.del a) from (g.self _).1) (g.self (.del b)).1 hab)

theorem vt_inj : Set.InjOn (vt s) {j | Taken s j = false} := by
  intro i hi k hk ht
  have hi' : V.hub ∈ s (.v i) := by simpa [Taken] using hi
  have hk' : V.hub ∈ s (.v k) := by simpa [Taken] using hk
  exact E.v.inj (g.unique hi' hk' ht)

theorem completionOrder (h : e = .u j ∨ e = .v j) :
    (Completed (s e)).erase j ⊆ univ.filter (fun k => Taken s k = true ∨ vt s k < vt s j) := by
  intro k hk
  obtain ⟨hne, hk⟩ := mem_erase.mp hk
  have hv : V.v k ∈ s e := (mem_filter.mp hk).2
  have hkj : V.v k ∈ s (.v j) := by
    rcases h with rfl | rfl
    · exact g.first j hv
    · exact hv
  exact mem_filter.mpr ⟨mem_univ _, Or.inr (g.earlier (g.done hkj) (by simp [hne]))⟩

theorem full_del (a : Arm) :
    Delivered (s (.del a)) = univ.filter (fun b => dt s b ≤ dt s a) := by
  ext b
  simp only [Delivered, mem_filter, mem_univ, true_and]
  constructor
  · intro hb
    exact card_le_card (g.down (.del b) (.del a) ⟨(g.self _).1, hb⟩)
  · intro h
    exact (g.times (show V.hub ∈ s (.del b) from (g.self _).1)
      (show V.hub ∈ s (.del a) from (g.self _).1) h).2

theorem privatePrior {U : Finset (J n)} (hh : V.hub ∉ s e) (ha : V.anchor j ∈ s e)
    (hn : nextV j ∉ s e) (hu : U ⊆ Completed (s e)) (hj : j ∉ U) :
    U ⊆ Input.prior (Taken s) j := by
  intro k hk
  have hv : V.v k ∈ s e := (mem_filter.mp (hu hk)).2
  have hka := g.anchorV hv
  have he := (g.shape _).one hh _ _ (g.stem _ k hka) (g.stem _ j ha)
  refine mem_filter.mpr ⟨mem_univ _, he, ?_, g.off_done hh hv⟩
  by_contra! hle
  have hne : k.1 ≠ j.1 := fun h => hj (Prod.ext h he ▸ hk)
  have hlt : j.1.val + 1 < n := by omega
  apply hn
  rw [nextV, dite_eq_left hlt]
  rw [← he]
  exact g.before _ _ hka _ (show j.1.val + 1 ≤ k.1.val by omega)

end Run

end
end JoinOrder.H3
