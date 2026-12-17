import JoinOrderNext.TreeClsMTExterior
import JoinOrderNext.TreeClsMTCoreEncoding

/-!
# Counting supported exact calls

Intersect each physical port support with the nonpendants. These disjoint
connected regions determine every core factor: only the terminal uses `b`
rather than `q` at its apex, which is the unique vertex whose cone contains
the entire region. The remaining factors form one pendant product per port.
-/

namespace JoinOrder.TreeClsMT

open Finset JoinTree

variable {V : Type*} [DecidableEq V] {G : Rooted V} {s : State V} {d : Data V}
  {i : V} {f : V → JoinTree V} {t : JoinTree V} {k c : ℕ}

private def region (G : Rooted V) (t : JoinTree V) : Finset G.CoreV :=
  t.leafSet.subtype fun v => v ∉ G.pend

private theorem port_mem (hs : s.Proper G) (hi : i ∈ FPTAS.ports s) :
    i ∈ s.S ∧ i ∉ G.pend := by
  rcases mem_insert.mp hi with rfl | hj
  · exact ⟨hs.term, hs.core⟩
  · exact ⟨hs.sub hj, disjoint_left.mp hs.disj hj⟩

private theorem port_apex_core (hs : s.Proper G) (hf : Exterior G s f)
    (hi : i ∈ FPTAS.ports s) : apex (f i) ∉ G.pend := by
  obtain ⟨hS, hn⟩ := port_mem hs hi
  intro h
  have hcone := (hf.orient i hS).cone (hf.anchor i hS)
  rw [G.leaf _ h, mem_singleton] at hcone
  exact hn (hcone.symm ▸ h)

private theorem region_connected (ht : Oriented G t) (ha : apex t ∉ G.pend) :
    Core.Connected G.coreGraph (region G t) := by
  let a : State V := ⟨apex t, t.leafSet, ∅⟩
  have h : a.Proper G := by
    refine ⟨apex_mem t, ha, notMem_empty _, empty_subset _, disjoint_empty_left _, ?_⟩
    simp [a]
  have he : a.coreW G = region G t := by
    ext x
    simp [State.coreW, State.W, a, region, x.property]
  rw [← he]
  exact h.core_connected ht rfl rfl

private theorem regions_mem [Fintype V] (hs : s.Proper G) (hf : Exterior G s f)
    (port : Fin k ↪ V) (hp : ∀ j, port j ∈ FPTAS.ports s) :
    (fun j => region G (f (port j))) ∈ Core.regionTuples G.coreGraph k := by
  have hS (j) := (port_mem hs (hp j)).1
  apply Core.mem_regionTuples.mpr
  refine ⟨fun j => region_connected (hf.orient _ (hS j)) (port_apex_core hs hf (hp j)), ?_⟩
  intro j l hne
  have hd := hf.disj _ (hS j) _ (hS l) (port.injective.ne hne)
  exact disjoint_left.mpr fun _ hj hl =>
    disjoint_left.mp hd (mem_subtype.mp hj) (mem_subtype.mp hl)

/-- Test the apex directly from the core region without choosing a realization. -/
private theorem region_top_iff (ht : Oriented G t) (ha : apex t ∉ G.pend)
    {v : G.CoreV} (hv : v ∈ region G t) :
    (∀ w ∈ region G t, w.val ∈ G.cone v.val) ↔ v.val = apex t := by
  constructor
  · intro h
    exact G.anti (h ⟨apex t, ha⟩ (mem_subtype.mpr (apex_mem t))) (ht.cone (mem_subtype.mp hv))
  · intro h w hw
    rw [h]
    exact ht.cone (mem_subtype.mp hw)

private def coreFactor (G : Rooted V) (d : Data V) (s : State V) (i : V)
    (R : Finset G.CoreV) : ℚ :=
  ∏ v ∈ R, if i = s.t ∧ ∀ w ∈ R, w.val ∈ G.cone v.val then d.b v.val else d.q v.val

private theorem port_product (hm : d.mul = true) (s : State V) (f : V → JoinTree V) (i : V) :
    portValue d s f i =
      ∏ v ∈ (f i).leafSet, if i = s.t ∧ v = apex (f i) then d.b v else d.q v := by
  by_cases h : i = s.t
  · rw [portValue, ite_eq_left h, Data.mass, Data.op, ite_eq_left hm, Data.agg, ite_eq_left hm,
      ← mul_prod_erase _ _ (apex_mem (f i)), ite_eq_left ⟨h, rfl⟩]
    apply congrArg (d.b (apex (f i)) * ·)
    apply prod_congr rfl
    intro v hv
    exact (ite_eq_right (fun hc => (mem_erase.mp hv).1 hc.2)).symm
  · simp [portValue, h, Data.weight, Data.agg, hm]

private theorem port_factor (hm : d.mul = true) (s : State V) (ht : Oriented G (f i))
    (ha : apex (f i) ∉ G.pend) :
    portValue d s f i = coreFactor G d s i (region G (f i)) *
      ∏ v ∈ (f i).leafSet.subtype (fun v => v ∈ G.pend), d.q v.val := by
  let g (v : V) := if i = s.t ∧ v = apex (f i) then d.b v else d.q v
  have split : (∏ v ∈ (f i).leafSet, g v) = (∏ v ∈ region G (f i), g v.val) *
      ∏ v ∈ (f i).leafSet.subtype (fun v => v ∈ G.pend), g v.val := by
    rw [region, prod_subtype_eq_prod_filter g, prod_subtype_eq_prod_filter g, mul_comm,
      prod_filter_mul_prod_filter_not]
  rw [port_product hm, split]
  apply congrArg₂ (· * ·)
  · unfold coreFactor
    apply prod_congr rfl
    intro v hv
    simp only [g, region_top_iff ht ha hv]
  · apply prod_congr rfl
    intro v _
    exact ite_eq_right (fun h => ne_of_mem_of_not_mem v.property ha h.2)

/-- Exact calls supported by physical exterior components have at most the core
tuple count times one independent choice of pendant product per port. -/
theorem card_supported [Fintype V] (hc : CoreBound G c) (hs : s.Proper G) (hm : d.mul = true)
    (hk : k ≤ c + 1) (port : Fin k ↪ V) (hp : ∀ j, port j ∈ FPTAS.ports s)
    (tuples : Finset (Fin k → ℚ)) (h : ∀ x ∈ tuples, ∃ u, Supported G d s u ∧ x = u ∘ port) :
    tuples.card ≤ Fintype.card G.CoreV ^ (18 * c) *
      (Products.subsetProducts (fun v : {v : V // v ∈ G.pend} => d.q v.val)).card ^ (c + 1) := by
  refine Core.card_memo_le_pow (core := fun R j => coreFactor G d s (port j) (R j))
    hc.tree hc.two_le hc.leaves hk (Subset.refl _) ?_
  intro x hx
  obtain ⟨u, ⟨f, hf, hval⟩, rfl⟩ := h x hx
  refine ⟨_, regions_mem hs hf port hp, ?_⟩
  intro j
  refine ⟨(f (port j)).leafSet.subtype (fun v => v ∈ G.pend), ?_⟩
  rw [Function.comp_apply, hval _ (hp j)]
  exact port_factor hm s (hf.orient _ (port_mem hs (hp j)).1) (port_apex_core hs hf (hp j))

end JoinOrder.TreeClsMT
