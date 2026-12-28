import JoinOrderNext.BottleneckLabels
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-! Exact-cover decoding from the two bottleneck inequalities. -/

namespace JoinOrder.Bottleneck.X3C.Trace

open Finset

variable {m r : ℕ} {I : X3C m r}

/-- Distinct completion times give distinct reverse ranks. If the total label
weight is triangular, the pointwise deadlines must all be tight. -/
private theorem rigid_labels {α : Type} (s : Finset α) (P label : α → ℕ)
    (hinj : Set.InjOn P s)
    (hpeak : ∀ e ∈ s, label e + (s.filter fun f => P f ≤ P e).card ≤ s.card)
    (hsum : (∑ e ∈ s, label e) * 2 = s.card * (s.card - 1)) :
    Set.InjOn label s := by
  let later (e : α) := s.filter fun f => ¬ P f ≤ P e
  let rank (e : α) := (later e).card
  have hlt (e f : α) (hf : f ∈ s) (h : P e < P f) : rank f < rank e := by
    apply card_lt_card
    constructor
    · intro a ha
      obtain ⟨ha, haP⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨ha, fun hle => haP (hle.trans h.le)⟩
    · intro hsub
      have hfe : f ∈ later e := mem_filter.mpr ⟨hf, not_le.mpr h⟩
      exact (mem_filter.mp (hsub hfe)).2 le_rfl
  have hrank : Set.InjOn rank s := by
    intro e he f hf h
    apply hinj he hf
    rcases lt_trichotomy (P e) (P f) with hlt' | heq | hgt
    · exact False.elim ((hlt e f hf hlt').ne h.symm)
    · exact heq
    · exact False.elim ((hlt f e he hgt).ne h)
  have himage : s.image rank = range s.card := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨e, he, rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (card_lt_card (filter_ssubset.mpr ⟨e, he, not_not.mpr le_rfl⟩))
    · rw [card_image_of_injOn hrank, card_range]
  have heq : ∑ e ∈ s, label e = ∑ e ∈ s, rank e := by
    have h := sum_range_id_mul_two s.card
    rw [← himage, sum_image hrank] at h
    omega
  have hle (e : α) (he : e ∈ s) : label e ≤ rank e := by
    have h := card_filter_add_card_filter_not (s := s) (fun f => P f ≤ P e)
    exact Nat.le_of_add_le_add_left (by rw [add_comm, h]; exact hpeak e he)
  have htight := (sum_eq_sum_iff_of_le hle).mp heq
  intro e he f hf h
  exact hrank he hf ((htight e he).symm.trans (h.trans (htight f hf)))

private def byTime {α : Type} [Fintype α] (T : α → ℕ) (u : ℕ) : Finset α :=
  univ.filter fun a => T a ≤ u

private theorem byTime_mono {α : Type} [Fintype α] (T : α → ℕ) : Monotone (byTime T) := by
  intro u v huv a ha
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.trans huv⟩

private theorem peak_bound (t : I.Trace) (e) (h : t.L e.1 < t.P e) :
    I.label e + (byTime t.P (t.P e)).card ≤ (byTime t.L (t.P e)).card + 5*r := by
  have := t.peak e h
  unfold byTime
  omega

/-- At the last public completion, every arm launched so far has paid all six
times. Its peak therefore bounds the number of such arms by `r`. The gate
forces the opposite inequality, with no room for even one earlier payment. -/
private theorem gate_counts (t : I.Trace) :
    (byTime t.L t.G).card = r ∧ byTime t.P t.G = ∅ ∧
      ∀ e, t.L e.1 < t.P e → (byTime t.L (t.P e)).card ≤ r := by
  have hgate : r + (byTime t.P t.G).card ≤ (byTime t.L t.G).card := t.gate
  have hmore : (byTime t.P t.G).card < (byTime t.L t.G ×ˢ (univ : Finset (Fin 6))).card := by
    rw [card_product, card_univ, Fintype.card_fin]
    have := I.hr
    omega
  obtain ⟨f, hf, hlate⟩ := exists_mem_notMem_of_card_lt_card hmore
  have hL : t.L f.1 ≤ t.G := (mem_filter.mp (mem_product.mp hf).1).2
  have hG : t.G < t.P f := lt_of_not_ge fun h => hlate (mem_filter.mpr ⟨mem_univ _, h⟩)
  let pub := univ.filter fun e => t.L e.1 < t.P e
  have hfpub : f ∈ pub := mem_filter.mpr ⟨mem_univ _, hL.trans_lt hG⟩
  obtain ⟨e, he, hlast⟩ := pub.exists_max_image t.P ⟨f, hfpub⟩
  have hdone : byTime t.L (t.P e) ×ˢ (univ : Finset (Fin 6)) ⊆ byTime t.P (t.P e) := by
    intro a ha
    have hLa : t.L a.1 ≤ t.P e := (mem_filter.mp (mem_product.mp ha).1).2
    refine mem_filter.mpr ⟨mem_univ _, le_of_not_gt fun h => ?_⟩
    exact (hlast a (mem_filter.mpr ⟨mem_univ _, hLa.trans_lt h⟩)).not_gt h
  have hbound : (byTime t.L (t.P e)).card ≤ r := by
    have hcount := card_le_card hdone
    rw [card_product, card_univ, Fintype.card_fin] at hcount
    have hpeak := t.peak_bound e (mem_filter.mp he).2
    omega
  have hGle := card_le_card (byTime_mono t.L (hG.le.trans (hlast f hfpub)))
  refine ⟨by omega, card_eq_zero.mp (by omega), fun a ha => ?_⟩
  exact (card_le_card (byTime_mono t.L (hlast a (mem_filter.mpr ⟨mem_univ _, ha⟩)))).trans hbound

/-- On the first three slots, a label is determined by the corresponding
triple element. Label injectivity gives `3r` distinct elements of `Fin (3*r)`. -/
private theorem cover_of_injOn {A : Finset (Fin m)} (hA : A.card = r)
    (hinj : Set.InjOn I.label ↑(A ×ˢ (univ : Finset (Fin 6)))) : I.Cover A := by
  let S := A ×ˢ (univ : Finset (Fin 3))
  let elem (e : Fin m × Fin 3) := I.x e.1 e.2
  let pos (e : Fin m × Fin 3) : Fin m × Fin 6 := (e.1, ⟨e.2.val, by omega⟩)
  have hpos (e) (he : e ∈ S) : pos e ∈ A ×ˢ (univ : Finset (Fin 6)) :=
    mem_product.mpr ⟨(mem_product.mp he).1, mem_univ _⟩
  have hlabel (e) : I.label (pos e) = 6*r - 1 - (elem e).val := by
    simp [label, pos, elem, e.2.isLt]
  have helem : Set.InjOn elem S := by
    intro e he f hf h
    have hslots := hinj (hpos e he) (hpos f hf) (by rw [hlabel, hlabel, h])
    exact Prod.ext (congrArg (fun p : Fin m × Fin 6 => p.1) hslots)
      (Fin.ext (congrArg (fun p : Fin m × Fin 6 => p.2.val) hslots))
  have hall : S.image elem = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn helem, Fintype.card_fin]
    simp [S, hA, Nat.mul_comm]
  refine ⟨hA, fun x => ?_⟩
  obtain ⟨e, he, hx⟩ := mem_image.mp (hall.symm ▸ mem_univ x : x ∈ S.image elem)
  refine ⟨e, ⟨(mem_product.mp he).1, hx⟩, ?_⟩
  rintro f ⟨hf, hfx⟩
  exact helem (mem_product.mpr ⟨hf, mem_univ _⟩) he (hfx.trans hx.symm)

/-- The gate and payment peaks of a trace already imply an exact cover. -/
theorem decode (t : I.Trace) : ∃ A, I.Cover A := by
  let A := byTime t.L t.G
  let S := A ×ˢ (univ : Finset (Fin 6))
  obtain ⟨hA, hnone, hbound⟩ := t.gate_counts
  have hcard : S.card = 6*r := by simp [S, A, hA, Nat.mul_comm]
  have hpub (e) (he : e ∈ S) : t.L e.1 < t.P e := by
    have hL : t.L e.1 ≤ t.G := (mem_filter.mp (mem_product.mp he).1).2
    apply hL.trans_lt
    by_contra! h
    have hmem : e ∈ byTime t.P t.G := mem_filter.mpr ⟨mem_univ _, h⟩
    exact notMem_empty e (hnone ▸ hmem)
  refine ⟨A, cover_of_injOn hA (rigid_labels S t.P I.label ?_ ?_ ?_)⟩
  · exact fun e he f hf => t.unique e f (hpub e he) (hpub f hf)
  · intro e he
    have htotal := hbound e (hpub e he)
    have hpeak := t.peak_bound e (hpub e he)
    have hsub : (S.filter fun f => t.P f ≤ t.P e) ⊆ byTime t.P (t.P e) := by
      intro f hf
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2⟩
    have := card_le_card hsub
    omega
  · rw [hcard, sum_product]
    simp only [I.sum_label, sum_const, smul_eq_mul, A, hA]
    rw [← Nat.mul_assoc, Nat.mul_right_comm, Nat.mul_assoc r, Nat.mul_comm r]

end JoinOrder.Bottleneck.X3C.Trace
