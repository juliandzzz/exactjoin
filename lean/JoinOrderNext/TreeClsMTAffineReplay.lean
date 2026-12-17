import JoinOrderNext.TreeClsMTAffine
import JoinOrderNext.TreeClsMTSound

/-!
# Replay of signed generated trees at arbitrary ports

A child of a graft can see different data even though the local labels of its real
sites and pendants are unchanged. `Affine.Fits` isolates exactly which entries must
remain fixed and which carry the two kinds of port input.
-/

namespace JoinOrder.TreeClsMT

open Finset JoinTree

variable {V : Type*} [DecidableEq V] {G : Rooted V} {s : State V} {t : JoinTree V}
  {i : V} {d w : Data V} {B : ℚ} {A : V → ℚ}

namespace Affine

/-- `d` supplies the fixed labels. `w` is any signed assignment realizing `(B,A)`;
its terminal entering weight, dummy bases, and all inactive labels are unrestricted. -/
structure Fits (s : State V) (d w : Data V) (B : ℚ) (A : V → ℚ) : Prop where
  signed : w.mul = false
  terminal : w.b s.t = B
  dummy : ∀ j ∈ s.J, w.q j = A j
  fixed : ∀ j ∈ s.S, j ≠ s.t → j ∉ s.J → w.b j = d.b j ∧ w.q j = d.q j

private def increment (s : State V) (d : Data V) : ℚ :=
  ∑ j ∈ s.S.erase s.t \ s.J, d.q j

namespace Fits

/-- Every input tuple has a signed assignment, independently of the baseline data. -/
theorem realize (s : State V) (d : Data V) (B : ℚ) (A : V → ℚ) : ∃ w, Fits s d w B A := by
  refine ⟨⟨false, Function.update d.b s.t B, fun j => if j ∈ s.J then A j else d.q j⟩,
    rfl, Function.update_self .., fun j hj => ite_eq_left hj, ?_⟩
  intro j _ ht hJ
  exact ⟨Function.update_of_ne ht _ _, ite_eq_right hJ⟩

private theorem sum_eq (h : Fits s d w B A) (hs : s.Proper G) :
    (∑ j ∈ s.S.erase s.t, w.q j) = increment s d + ∑ j ∈ s.J, A j := by
  have sub : s.J ⊆ s.S.erase s.t := fun j hj =>
    mem_erase.mpr ⟨ne_of_mem_of_not_mem hj hs.sep, hs.sub hj⟩
  have split := sum_union (f := w.q) (show Disjoint (s.S.erase s.t \ s.J) s.J from sdiff_disjoint)
  rw [sdiff_union_of_subset sub] at split
  rw [split]
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl h.dummy)
  intro j hj
  obtain ⟨hjt, hjS⟩ := mem_erase.mp (mem_sdiff.mp hj).1
  exact (h.fixed j hjS hjt (mem_sdiff.mp hj).2).2

private theorem mass (h : Fits s d w B A) (hs : s.Proper G) (ht : apex t = s.t)
    (hS : t.leafSet = s.S) : w.mass t = B + increment s d + ∑ j ∈ s.J, A j := by
  simp [Data.mass, Data.op, Data.agg, h.signed, ht, hS, h.terminal, h.sum_eq hs, add_assoc]

private theorem weight (h : Fits s d w B A) (hs : s.Proper G) (hS : t.leafSet = s.S)
    (hq : w.q s.t = d.q s.t) : w.weight t = d.q s.t + increment s d + ∑ j ∈ s.J, A j := by
  simp only [Data.weight, Data.agg, h.signed, Bool.false_eq_true, ↓reduceIte, hS]
  rw [← add_sum_erase _ w.q hs.term, h.sum_eq hs, hq, add_assoc]

private theorem tail (h : Fits s d w B A) (i : V) : Fits (s.tail i) d w B A :=
  ⟨h.signed, h.terminal, h.dummy, fun j hj => h.fixed j (mem_erase.mp hj).2⟩

private theorem cx (h : Fits s d w B A) (hi : s.Entrance G i) (hr : i ∉ s.J) :
    Fits (s.cx G i) d w (d.b i) A := by
  have hne := ne_of_mem_of_not_mem (G.self i) hi.2.2.1
  refine ⟨h.signed, (h.fixed i hi.1 hne hr).1, fun j hj => h.dummy j (mem_inter.mp hj).1, ?_⟩
  intro j hj _ hJ
  obtain ⟨hS, hc⟩ := mem_inter.mp hj
  exact h.fixed j hS (ne_of_mem_of_not_mem hc hi.2.2.1) (fun hj => hJ (mem_inter.mpr ⟨hj, hc⟩))

private theorem cz (h : Fits s d w B A) (hi : s.Entrance G i) (x : JoinTree V) :
    Fits (s.cz G i) d (w.pack i x) B (Function.update A i (w.weight x)) := by
  have hne := (ne_of_mem_of_not_mem (G.self i) hi.2.2.1).symm
  refine ⟨h.signed, ?_, ?_, ?_⟩
  · simpa only [State.cz, Data.pack, Function.update_of_ne hne] using h.terminal
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · simp [Data.pack]
    · have hji := (ne_of_mem_of_not_mem (G.self i) (mem_sdiff.mp hj).2).symm
      simpa only [Data.pack, Function.update_of_ne hji] using h.dummy j (mem_sdiff.mp hj).1
  · intro j hj ht hJ
    have hji : j ≠ i := fun e => hJ (mem_insert.mpr (.inl e))
    obtain ⟨hS, hc⟩ := mem_sdiff.mp ((mem_insert.mp hj).resolve_left hji)
    have hjJ : j ∉ s.J := fun hj => hJ (mem_insert_of_mem (mem_sdiff.mpr ⟨hj, hc⟩))
    simpa only [Data.pack, Function.update_of_ne hji] using h.fixed j hS ht hjJ

private theorem pz (h : Fits s d w B A) (G : Rooted V) (i : V) : Fits (s.pz G i) d w B A := by
  refine ⟨h.signed, h.terminal, fun j hj => h.dummy j (mem_sdiff.mp hj).1, ?_⟩
  intro j hj ht hJ
  obtain ⟨hS, hc⟩ := mem_sdiff.mp hj
  exact h.fixed j hS ht (fun hj => hJ (mem_sdiff.mpr ⟨hj, hc⟩))

private theorem px (h : Fits s d w B A) (hi : s.Entrance G i) (z : JoinTree V) :
    Fits (s.px G i) d (w.pack (G.par i) z) (w.mass z) A := by
  refine ⟨h.signed, Function.update_self .., ?_, ?_⟩
  · intro j hj
    obtain ⟨hjJ, hc⟩ := mem_inter.mp hj
    have hne := ne_of_mem_of_not_mem hc hi.2.2.2.2.1
    simpa only [Data.pack, Function.update_of_ne hne] using h.dummy j hjJ
  · intro j hj ht hJ
    change j ≠ G.par i at ht
    obtain ⟨hS, hc⟩ := mem_inter.mp ((mem_insert.mp hj).resolve_left ht)
    have hjJ : j ∉ s.J := fun hj => hJ (mem_inter.mpr ⟨hj, hc⟩)
    have hne := ne_of_mem_of_not_mem hc hi.2.2.1
    simpa only [Data.pack, Function.update_of_ne ht] using h.fixed j hS hne hjJ

end Fits

private theorem cost_singleton (hw : w.mul = false) (hi : i ∉ t.leafSet) :
    w.cost (.join t (.leaf i)) = w.cost t + (w.q i + w.mass t) := by
  have hne := (ne_of_mem_of_not_mem (apex_mem t) hi).symm
  have hn : i ∉ t.leafSet.erase (apex t) := fun h => hi (mem_erase.mp h).2
  simp only [Data.cost, Data.mass, Data.op, Data.agg, hw, Bool.false_eq_true, ↓reduceIte,
    apex, leafSet_join, leafSet_leaf, union_singleton, erase_insert_of_ne hne, sum_insert hn]
  ring

end Affine

open Affine

variable {ord : V → ℕ}

/-- One arithmetic derivation evaluates the generated tree at *every* assignment
of the input ports, using only the local real-site and pendant data of `d`. -/
theorem Generates.affine_replay (h : Generates G ord s t) (d : Data V) :
    ∃ F, Derives s.J (s.S.card - 1) F ∧
      ∀ w B A, Fits s d w B A → w.cost t = F B A := by
  induction h with
  | @done s hs he =>
    have hj : s.J = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun j h => ?_
      have hj := hs.sub h
      rw [he, mem_singleton] at hj
      exact hs.sep (hj ▸ h)
    refine ⟨fun _ _ => 0, ?_, by simp⟩
    simpa [he, hj] using Derives.word (V := V) 0 0
  | @dummy s hs i hi _ he =>
    have hne := ne_of_mem_of_not_mem hi hs.sep
    have hj : s.J = {i} := by
      refine Subset.antisymm (fun j hj => ?_) (singleton_subset_iff.mpr hi)
      have hS := hs.sub hj
      rw [he] at hS
      exact (mem_insert.mp hS).resolve_left (ne_of_mem_of_not_mem hj hs.sep)
    refine ⟨fun B A => B + A i, ?_, ?_⟩
    · rw [hj, he, card_pair hne.symm]
      exact Derives.dummy i
    · intro w B A hw
      have hn : i ∉ (leaf s.t).leafSet := by simp [hne]
      rw [cost_singleton hw.signed hn]
      simp [Data.mass, Data.op, Data.agg, hw.signed, hw.terminal, hw.dummy i hi, add_comm]
  | @tail s hs i hi _ _ x hx ih =>
    obtain ⟨X, hX, eX⟩ := ih
    have cnt : (s.tail i).S.card - 1 + 1 = s.S.card - 1 := by
      rw [Nat.sub_add_cancel hx.proper.nonzero]
      exact card_erase_of_mem (mem_inter.mp hi).1
    have der := Derives.tail (increment (s.tail i) d) (d.q i) hX
    rw [cnt] at der
    refine ⟨_, der, ?_⟩
    intro w B A hw
    obtain ⟨hS, hp⟩ := mem_inter.mp hi
    have hq := (hw.fixed i hS (ne_of_mem_of_not_mem hp hs.core)
      (disjoint_left.mp hs.disj.symm hp)).2
    have hn : i ∉ x.leafSet := hx.sound.2.2.symm ▸ notMem_erase i s.S
    have hm := (hw.tail i).mass hx.proper hx.sound.2.1 hx.sound.2.2
    rw [cost_singleton hw.signed hn, hq, hm, eX w B A (hw.tail i)]
    simp [toll]
  | @collapse s hs i hi hr x z hx hz ihx ihz =>
    obtain ⟨X, hX, eX⟩ := ihx
    obtain ⟨Z, hZ, eZ⟩ := ihz
    have hn : i ∉ s.J \ G.cone i := fun h => (mem_sdiff.mp h).2 (G.self i)
    have der := Derives.collapse i (d.b i) (d.q i) (increment (s.cx G i) d) 0 0 0
      (disjoint_sdiff_inter s.J (G.cone i)).symm hn hX hZ
    rw [union_comm, sdiff_union_inter, Nat.add_zero, hs.count_c hi] at der
    refine ⟨_, der, ?_⟩
    intro w B A hw
    have hq := (hw.fixed i hi.1 (ne_of_mem_of_not_mem (G.self i) hi.2.2.1) hr).2
    have he := (hw.cx hi hr).weight hx.proper hx.sound.2.2 hq
    rw [collapse_cost w hi hx hz, eX _ _ _ (hw.cx hi hr), eZ _ _ _ (hw.cz hi x), he]
    simp [toll, State.cx]
  | @postpone s hs i hi _ x z hx hz ihx ihz =>
    obtain ⟨X, hX, eX⟩ := ihx
    obtain ⟨Z, hZ, eZ⟩ := ihz
    have der := Derives.postpone (increment (s.pz G i) d) 0 0 0
      (disjoint_sdiff_inter s.J (G.cone i)).symm hX hZ
    rw [union_comm, sdiff_union_inter, Nat.add_zero, hs.count_p hi] at der
    refine ⟨_, der, ?_⟩
    intro w B A hw
    have he := (hw.pz G i).mass hz.proper hz.sound.2.1 hz.sound.2.2
    rw [postpone_cost w hi hx hz, eZ _ _ _ (hw.pz G i), eX _ _ _ (hw.px hi z), he]
    simp [toll, State.pz]

/-- At the original signed data the generated tree realizes the same derivation,
with exactly one fewer charged join than leaves in the state. -/
theorem Generates.derives (h : Generates G ord s t) {d : Data V} (hm : d.mul = false) :
    ∃ F, Derives s.J (s.S.card - 1) F ∧ d.cost t = F (d.b s.t) d.q := by
  obtain ⟨F, hF, eF⟩ := h.affine_replay d
  exact ⟨F, hF, eF d (d.b s.t) d.q ⟨hm, rfl, fun _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩⟩⟩

/-- One subset of actual generated trees suffices for every port assignment. -/
theorem prune_generated {T : Finset (JoinTree V)} {N c : ℕ} (d : Data V) (ht : T.Nonempty)
    (h : ∀ t ∈ T, Generates G ord s t) (hn : s.S.card - 1 ≤ N) (hc : s.J.card ≤ c) :
    ∃ R ⊆ T, R.card ≤ (N + 1) ^ (c + 1) ∧ ∃ hr : R.Nonempty,
      ∀ w B A, Affine.Fits s d w B A → R.inf' hr w.cost = T.inf' ht w.cost := by
  choose! F hF eF using fun t ht => (h t ht).affine_replay d
  obtain ⟨_, R, _, p, bound, hmin⟩ := Affine.Derives.prune hF hn hc
  refine ⟨R, p.subset, bound, p.nonempty ht, ?_⟩
  intro w B A hw
  calc
    _ = R.inf' (p.nonempty ht) (fun t => F t B A) :=
      inf'_congr _ rfl fun t ht => eF t (p.subset ht) w B A hw
    _ = T.inf' ht (fun t => F t B A) := hmin ht B A
    _ = _ := inf'_congr _ rfl fun t ht => (eF t ht w B A hw).symm

end JoinOrder.TreeClsMT
