import JoinOrderNext.TreeClsMTSound
import JoinOrderNext.TreeClsMTFPTASCompiled

/-!
# From a generated plan to a bounded multiplicative derivation

The compiler fixes the local numerical constants, not the values of the ports. A
subderivation must therefore stay correct under any packed data having the indicated
terminal base, dummy multipliers and unchanged internal vertices.
-/

namespace JoinOrder.TreeClsMT.FPTAS

open Finset JoinTree

variable {V : Type*} [DecidableEq V] {G : Rooted V} {s : State V} {i : V}
  {d e : Data V} {u : V → ℚ} {t x z : JoinTree V} {c : ℕ} {ord : V → ℕ}

theorem factor_pos (hm : d.mul = true) (hd : d.Positive) (s : State V) : 0 < factor d s :=
  prod_pos fun j _ => (hd hm).2 j

/-- `d` supplies fixed local data. Only the displayed fields of `e` matter to the
call on `u`; in particular `e.q s.t`, dummy bases, and all outside data are free. -/
structure Inputs (s : State V) (d e : Data V) (u : V → ℚ) : Prop where
  mul : e.mul = true
  term : u s.t = e.b s.t
  dummy : ∀ j ∈ s.J, u j = e.q j
  fixed : ∀ j ∈ s.S, j ≠ s.t → j ∉ s.J → e.b j = d.b j ∧ e.q j = d.q j

namespace Inputs

theorem initial (hs : s.Proper G) (hm : d.mul = true) :
    Inputs s d d (Function.update d.q s.t (d.b s.t)) := by
  refine ⟨hm, Function.update_self .., fun j hj => ?_, fun _ _ _ _ => ⟨rfl, rfl⟩⟩
  exact Function.update_of_ne (show j ≠ s.t from fun h => hs.sep (h ▸ hj)) _ _

theorem product (h : Inputs s d e u) (hs : s.Proper G) :
    ∏ j ∈ s.S.erase s.t, e.q j = factor d s * ∏ j ∈ s.J, u j := by
  have hsub : s.J ⊆ s.S.erase s.t := fun j hj =>
    mem_erase.mpr ⟨fun h => hs.sep (h ▸ hj), hs.sub hj⟩
  rw [← prod_sdiff hsub]
  refine congrArg₂ (· * ·) (prod_congr rfl ?_) (prod_congr rfl ?_)
  · intro j hj
    obtain ⟨hj, hjJ⟩ := mem_sdiff.mp hj
    exact (h.fixed j (mem_erase.mp hj).2 (mem_erase.mp hj).1 hjJ).2
  · exact fun j hj => (h.dummy j hj).symm

theorem mass (h : Inputs s d e u) (hs : s.Proper G) (ha : apex t = s.t) (hl : t.leafSet = s.S) :
    e.mass t = factor d s * ∏ j ∈ ports s, u j := by
  simp only [Data.mass, Data.op, Data.agg, h.mul, ha, hl, ↓reduceIte, h.product hs,
    ports, prod_insert hs.sep, h.term]
  ring

theorem weight (h : Inputs s d e u) (hs : s.Proper G) (hl : t.leafSet = s.S) :
    e.weight t = e.q s.t * factor d s * ∏ j ∈ s.J, u j := by
  simp only [Data.weight, Data.agg, h.mul, hl, ↓reduceIte]
  rw [← mul_prod_erase s.S e.q hs.term, h.product hs, mul_assoc]

theorem tail (h : Inputs s d e u) (i : V) : Inputs (s.tail i) d e u :=
  ⟨h.mul, h.term, h.dummy, fun j hj => h.fixed j (mem_erase.mp hj).2⟩

theorem cx (h : Inputs s d e u) (hi : s.Entrance G i) (hr : i ∉ s.J) :
    Inputs (s.cx G i) d e (evalMap (replace i (d.b i) ∅) u) := by
  have hit : i ≠ s.t := fun he => hi.2.2.1 (he ▸ G.self i)
  refine ⟨h.mul, ?_, ?_, ?_⟩
  · change evalMap _ _ i = e.b i
    rw [evalMap_replace, prod_empty, mul_one, (h.fixed i hi.1 hit hr).1]
  · intro j hj
    have hjJ := (mem_inter.mp hj).1
    rw [evalMap_replace_ne (show j ≠ i from fun he => hr (he ▸ hjJ)), h.dummy j hjJ]
  · intro j hj _ hn
    obtain ⟨hjS, hjC⟩ := mem_inter.mp hj
    exact h.fixed j hjS (fun he => hi.2.2.1 (he ▸ hjC)) (fun hjJ => hn (mem_inter.mpr ⟨hjJ, hjC⟩))

theorem cz (h : Inputs s d e u) (hi : s.Entrance G i) (hr : i ∉ s.J)
    (hx : (s.cx G i).Proper G) (hl : x.leafSet = (s.cx G i).S) :
    Inputs (s.cz G i) d (e.pack i x)
      (evalMap (replace i (d.q i * factor d (s.cx G i)) (s.cx G i).J) u) := by
  have hit : i ≠ s.t := fun he => hi.2.2.1 (he ▸ G.self i)
  refine ⟨h.mul, ?_, ?_, ?_⟩
  · simp only [State.cz, evalMap_replace_ne hit.symm, Data.pack, Function.update_of_ne hit.symm,
      h.term]
  · intro j hj
    rcases mem_insert.mp hj with hji | hj
    · subst j
      have hw := (h.cx hi hr).weight hx hl
      rw [evalMap_replace]
      simp only [Data.pack, Function.update_self]
      rw [hw]
      simp only [State.cx, (h.fixed _ hi.1 hit hr).2]
      apply congrArg (fun y : ℚ => d.q i * factor d (s.cx G i) * y)
      apply prod_congr rfl
      intro k hk
      exact (evalMap_replace_ne (show k ≠ i from fun he =>
        hr (he ▸ (mem_inter.mp hk).1)) _ _ _).symm
    · have hji : j ≠ i := fun he => (mem_sdiff.mp hj).2 (he ▸ G.self i)
      rw [evalMap_replace_ne hji, h.dummy _ (mem_sdiff.mp hj).1]
      exact (Function.update_of_ne hji _ _).symm
  · intro j hj ht hn
    have hji : j ≠ i := fun he => hn (mem_insert.mpr (.inl he))
    obtain ⟨hjS, hjC⟩ := mem_sdiff.mp ((mem_insert.mp hj).resolve_left hji)
    have hjJ : j ∉ s.J := fun hjJ => hn (mem_insert.mpr (.inr (mem_sdiff.mpr ⟨hjJ, hjC⟩)))
    simpa only [Data.pack, Function.update_of_ne hji] using h.fixed j hjS ht hjJ

theorem pz (h : Inputs s d e u) (G : Rooted V) (i : V) : Inputs (s.pz G i) d e u := by
  refine ⟨h.mul, h.term, fun j hj => h.dummy j (mem_sdiff.mp hj).1, ?_⟩
  intro j hj ht hn
  obtain ⟨hjS, hjC⟩ := mem_sdiff.mp hj
  exact h.fixed j hjS ht fun hjJ => hn (mem_sdiff.mpr ⟨hjJ, hjC⟩)

theorem px (h : Inputs s d e u) (hi : s.Entrance G i) (hz : (s.pz G i).Proper G)
    (ha : apex z = (s.pz G i).t) (hl : z.leafSet = (s.pz G i).S) :
    Inputs (s.px G i) d (e.pack (G.par i) z)
      (evalMap (replace (G.par i) (factor d (s.pz G i)) (ports (s.pz G i))) u) := by
  refine ⟨h.mul, ?_, ?_, ?_⟩
  · simp only [State.px, Data.pack, Function.update_self, evalMap_replace,
      (h.pz G i).mass hz ha hl]
  · intro j hj
    obtain ⟨hjJ, hjC⟩ := mem_inter.mp hj
    have hne : j ≠ G.par i := fun he => hi.2.2.2.2.1 (he ▸ hjC)
    rw [evalMap_replace_ne hne, h.dummy _ hjJ]
    exact (Function.update_of_ne hne _ _).symm
  · intro j hj ht hn
    have hne : j ≠ G.par i := ht
    obtain ⟨hjS, hjC⟩ := mem_inter.mp ((mem_insert.mp hj).resolve_left hne)
    have hjJ : j ∉ s.J := fun hjJ => hn (mem_inter.mpr ⟨hjJ, hjC⟩)
    have hjt : j ≠ s.t := fun he => hi.2.2.1 (he ▸ hjC)
    simpa only [Data.pack, Function.update_of_ne hne] using h.fixed j hjS hjt hjJ

end Inputs


/-- A single derivation works for all local port assignments, not just for the
particular numerical inputs at the root of a generated plan. -/
structure Realizes (G : Rooted V) (c : ℕ) (d : Data V) (s : State V) (t : JoinTree V)
    (D : Deriv V) : Prop where
  valid : D.Valid c
  depth : D.depth ≤ s.μ G + 1
  labels : D.ports = ports s
  exact : ∀ e u, Inputs s d e u → D.cost id u = e.cost t

private theorem charge_valid (hm : d.mul = true) (hd : d.Positive) (s : State V) :
    ∀ m ∈ charge d s, m.Valid (ports s) := by
  simp [charge, Monomial.Valid, factor_pos hm hd]

private theorem Inputs.charge_eq (h : Inputs s d e u) (hs : s.Proper G)
    (ha : apex t = s.t) (hl : t.leafSet = s.S) : tollCost (charge d s) u = e.mass t := by
  simp [tollCost, charge, Monomial.eval, h.mass hs ha hl]

/-- Both binary rules evaluate a preparation first, then consume it at a single
packed port. In C the port is a dummy, in P it is the second call’s terminal. -/
private theorem Realizes.graft {a b : State V} {A B : Deriv V} {f g : V → Monomial V}
    (ha : Realizes G c d a x A) (hb : Realizes G c d b z B) (i : V)
    (hcard : (ports s).card ≤ c + 1) (hla : a.μ G < s.μ G) (hlb : b.μ G < s.μ G)
    (hf : MapOK (ports s) (ports a) f) (hg : MapOK (ports s) (ports b) g)
    (hcost : ∀ e : Data V, e.cost (graft i x z) = e.cost x + (e.pack i x).cost z)
    (hargs : ∀ e u, Inputs s d e u →
      Inputs a d e (evalMap f u) ∧ Inputs b d (e.pack i x) (evalMap g u)) :
    Realizes G c d s (graft i x z) (.fork (ports s) [] f g A B) := by
  refine ⟨⟨hcard, by simp, ha.labels.symm ▸ hf, hb.labels.symm ▸ hg, ha.valid, hb.valid⟩,
    ?_, rfl, ?_⟩
  · rw [Deriv.depth]
    exact Nat.succ_le_succ (max_le (ha.depth.trans hla) (hb.depth.trans hlb))
  · intro e u h
    obtain ⟨h₁, h₂⟩ := hargs e u h
    rw [Deriv.cost_fork, Function.id_comp, ha.exact _ _ h₁, hb.exact _ _ h₂, hcost]
    simp [tollCost]

/-- Every arithmetic tree produced by the grammar realizes its associated plan,
uniformly in the eventual port assignment. The width bound `hc` is only used for
proper oriented states. All depth progress comes from the grammar rules. -/
theorem Compiled.realizes {D : Deriv V} (h : Compiled G ord d s t D)
    (hm : d.mul = true) (hd : d.Positive)
    (hc : ∀ s t, State.Proper s G → Oriented G t → apex t = s.t → t.leafSet = s.S → s.J.card ≤ c) :
    Realizes G c d s t D := by
  have width {s : State V} {t : JoinTree V} (h : Generates G ord s t) : (ports s).card ≤ c + 1 := by
    obtain ⟨ho, ha, hl⟩ := h.sound
    exact (card_insert_le _ _).trans (Nat.succ_le_succ (hc s t h.proper ho ha hl))
  induction h with
  | @done s hs he =>
    refine ⟨⟨width (.done hs he), by simp⟩, by simp [Deriv.depth], rfl, ?_⟩
    intro e u _
    simp [tollCost]
  | @dummy s hs i hi hp he =>
    have h : Generates G ord s (.join (.leaf s.t) (.leaf i)) := .dummy hs i hi hp he
    refine ⟨⟨width h, charge_valid hm hd s⟩, by simp [Deriv.depth], rfl, ?_⟩
    intro e u hu
    rw [Deriv.cost_leaf, Function.id_comp, hu.charge_eq hs h.sound.2.1 h.sound.2.2]
    simp
  | @tail s hs i hi hp ho x A hx ha =>
    have h : Generates G ord s (.join x (.leaf i)) := .tail hs i hi hp ho hx.generates
    have hw := width h
    have hcopy : MapOK (ports s) A.ports copy := by
      rw [ha.labels]
      exact copy_ok Subset.rfl
    unfold tailNode
    refine ⟨⟨hw, charge_valid hm hd s, hcopy, copy_ok Subset.rfl, ha.valid, hw, by simp⟩,
      ?_, rfl, ?_⟩
    · simp only [Deriv.depth]
      have hlt := hs.lt_tail hi
      have := ha.depth
      omega
    · intro e u hu
      rw [Deriv.cost_fork, Function.id_comp, evalMap_copy, ha.exact _ _ (hu.tail i),
        hu.charge_eq hs h.sound.2.1 h.sound.2.2]
      simp [tollCost]
  | @collapse s hs i hi hr x z X Z cx cz ha hb =>
    have hx := cx.generates
    have hz := cz.generates
    have hin : i ∉ insert s.t s.J := fun h => (mem_insert.mp h).elim
      (fun he => hi.2.2.1 (he ▸ G.self i)) hr
    obtain ⟨hf, hg⟩ := C_maps_ok (I := s.J ∩ G.cone i) inter_subset_left hs.sep hin
      ((hd hm).1 i) ((hd hm).2 i) (factor_pos hm hd (s.cx G i))
    rw [sdiff_inter_self_left] at hg
    refine ha.graft hb i (width (.collapse hs i hi hr hx hz)) (hs.lt_cx hi hr)
      (hs.lt_cz hi hr) hf hg (fun e => collapse_cost e hi hx hz) ?_
    exact fun _ _ hu => ⟨hu.cx hi hr, hu.cz hi hr hx.proper hx.sound.2.2⟩
  | @postpone s hs i hi ho x z X Z px pz hb ha =>
    have hx := px.generates
    have hz := pz.generates
    have hp : G.par i ∉ s.J ∩ G.cone i := fun h => hi.2.2.2.2.1 (mem_inter.mp h).2
    obtain ⟨hf, hg⟩ := P_maps_ok inter_subset_left hs.sep hp (factor_pos hm hd (s.pz G i))
    rw [sdiff_inter_self_left] at hf hg
    refine ha.graft hb (G.par i) (width (.postpone hs i hi ho hx hz)) (hs.lt_pz hi)
      (hs.lt_px hi ho) hf hg (fun e => postpone_cost e hi hx hz) ?_
    intro e u hu
    rw [evalMap_copy]
    exact ⟨hu.pz G i, hu.px hi hz.proper hz.sound.2.1 hz.sound.2.2⟩

/-- Each generated plan has a single derivation valid for all local port assignments. -/
theorem realizes (h : Generates G ord s t) (hm : d.mul = true) (hd : d.Positive)
    (hc : ∀ s t, State.Proper s G → Oriented G t → apex t = s.t → t.leafSet = s.S → s.J.card ≤ c) :
    ∃ D, Realizes G c d s t D := by
  obtain ⟨D, hh⟩ := compile d h
  exact ⟨D, hh.realizes hm hd hc⟩

/-- Specialization of the all-input compiler to the original unrounded data. -/
theorem of_generates (h : Generates G ord s t) (hm : d.mul = true) (hd : d.Positive)
    (hc : ∀ s t, State.Proper s G → Oriented G t → apex t = s.t → t.leafSet = s.S → s.J.card ≤ c) :
    ∃ D : Deriv V, D.Valid c ∧ D.depth ≤ s.μ G + 1 ∧ D.ports = insert s.t s.J ∧
      D.cost id (Function.update d.q s.t (d.b s.t)) = d.cost t := by
  obtain ⟨D, hh⟩ := realizes h hm hd hc
  exact ⟨D, hh.valid, hh.depth, hh.labels, hh.exact _ _ (Inputs.initial h.proper hm)⟩

end JoinOrder.TreeClsMT.FPTAS
