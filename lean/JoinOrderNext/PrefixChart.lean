import JoinOrderNext.PrefixBasic
import JoinOrder.XPComplete

/-!
# The budget interface of the prefix theorem

A split is indexed by a ternary coloring of the core and two polynomial-size
tags. Each tag specifies a singleton, no pendants, or the last selected pendant.
The chart may try extra splits: legality is always checked on the actual supports.
The cardinal bound counts candidate transitions, not the cost of data structures.
-/

namespace JoinOrder.CrossAnchorPrefix

open Finset QueryGraph JoinTree XPComplete XPBounds

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {p : Problem V} {rk : V → ℕ}

/-- The selected pendants on a nonsingleton are determined by its core and one cutoff. -/
private noncomputable def decode (p : Problem V) (rk : V → ℕ) (I : Finset V) :
    V ⊕ Option V → Finset V
  | .inl v => {v}
  | .inr none => I
  | .inr (some A) => by
    classical
    exact I ∪ univ.filter (fun v => rk v ≤ rk A ∧ ∃ a ∈ I, IsPendant p v a)

private theorem represent (hc : (queryGraph p).Connected) (hn : 3 ≤ Fintype.card V)
    (hr : Ranked p rk) {t : JoinTree V} (ht : On p t.leafSet t) (hp : PrefixClosed p rk t) :
    ∃ c, decode p rk (t.leafSet ∩ core p) c = t.leafSet := by
  cases t with
  | leaf v => exact ⟨.inl v, by simp [decode]⟩
  | join x y =>
    let S := (join x y).leafSet
    have hs : ConnectedSupport p S := by
      obtain ⟨he, h₁, h₂⟩ := legalCard (joinChildren ht).2.2
      exact ⟨connected_support ht.2.1 ht.2.2, by unfold S; omega⟩
    by_cases h : (S ∩ pendants p).Nonempty
    · obtain ⟨A, hA, hmax⟩ := exists_max_image _ rk h
      obtain ⟨haS, haP⟩ := mem_inter.mp hA
      obtain ⟨a, ha⟩ := mem_pendants.mp haP
      refine ⟨.inr (some A), ?_⟩
      ext v
      simp only [decode, mem_union, mem_inter, mem_filter, mem_univ, true_and]
      constructor
      · rintro (⟨hv, _⟩ | ⟨hle, b, ⟨hbS, _⟩, hb⟩)
        · exact hv
        rcases hle.eq_or_lt with he | hlt
        · have hv : v = A := hr (mem_pendants.mpr ⟨b, hb⟩) haP he
          exact hv.symm ▸ haS
        · exact hp (.refl _) hs.2 ha hb hlt haS hbS
      · intro hv
        by_cases hP : v ∈ pendants p
        · obtain ⟨b, hb⟩ := mem_pendants.mp hP
          exact .inr ⟨hmax v (mem_inter.mpr ⟨hv, hP⟩), b,
            ⟨hb.anchor_mem hs hv, hb.anchor_core hc hn⟩, hb⟩
        · exact .inl ⟨hv, mem_sdiff.mpr ⟨mem_univ _, hP⟩⟩
    · refine ⟨.inr none, inter_eq_left.mpr ?_⟩
      exact fun v hv => mem_sdiff.mpr
        ⟨mem_univ _, fun hvp => h ⟨v, mem_inter.mpr ⟨hv, hvp⟩⟩⟩

private def colorClass (K : Finset V) (f : ↥K → Fin 3) (i : Fin 3) : Finset V :=
  (K.attach.filter (fun v => f v = i)).image Subtype.val

/-- Universe of concrete child pairs, deduplicated before the legality check. -/
noncomputable def splitChart (p : Problem V) (rk : V → ℕ) : Finset (Finset V × Finset V) :=
  let K := core p
  (univ : Finset ((↥K → Fin 3) × (V ⊕ Option V) × (V ⊕ Option V))).image fun key =>
    (decode p rk (colorClass K key.1 1) key.2.1, decode p rk (colorClass K key.1 2) key.2.2)

theorem splitChart_card (p : Problem V) (rk : V → ℕ) :
    (splitChart p rk).card ≤ 3 ^ (core p).card * (2 * Fintype.card V + 1) ^ 2 := by
  apply card_image_le.trans
  simp only [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    Fintype.card_sum, Fintype.card_option]
  exact le_of_eq (by ring)

theorem mem_splitChart (hc : (queryGraph p).Connected) (hn : 3 ≤ Fintype.card V)
    (hr : Ranked p rk) {x y : JoinTree V} (ht : On p (join x y).leafSet (join x y))
    (hp : PrefixClosed p rk (join x y)) : (x.leafSet, y.leafSet) ∈ splitChart p rk := by
  obtain ⟨hx, hy, _, hd, _⟩ := joinChildren ht
  obtain ⟨l, hl⟩ := represent hc hn hr hx (fun _ hs => hp (.left hs))
  obtain ⟨r, hr⟩ := represent hc hn hr hy (fun _ hs => hp (.right hs))
  let f : ↥(core p) → Fin 3 := fun v =>
    if v.val ∈ x.leafSet then 1 else if v.val ∈ y.leafSet then 2 else 0
  have h₁ : colorClass (core p) f 1 = x.leafSet ∩ core p := by
    ext v; simp [colorClass, f]; grind
  have h₂ : colorClass (core p) f 2 = y.leafSet ∩ core p := by
    ext v
    have he : v ∈ x.leafSet → v ∉ y.leafSet := fun h => disjoint_left.mp hd h
    simp [colorClass, f]; grind
  exact mem_image.mpr ⟨(f, l, r), mem_univ _, by simp only [h₁, h₂, hl, hr]⟩

theorem Isotone.edgeDominating (iso : Isotone p) : EdgeDominating p := by
  intro S e hc he
  have hs := he.subset
  obtain ⟨x, _, y, _, hxy, adj, rfl⟩ := he
  have ht : NoCrossProducts p (join (leaf x) (leaf y)) :=
    ⟨⟨x, by simp, y, by simp, adj⟩, trivial, trivial⟩
  have he : ConnectedSupport p {x, y} := by
    refine ⟨?_, by simp [hxy]⟩
    have h := connected_support (by simp [hxy]) ht
    have e : (join (leaf x) (leaf y)).leafSet = {x, y} := by simp
    rw [e] at h
    exact h
  exact iso he ⟨hc, he.2.trans (card_le_card hs)⟩ hs

/-- The matching bound applies to the actual complement of the original pendants. -/
theorem core_bound [DecidableRel p.Adj] (hc : (queryGraph p).Connected)
    (hn : 3 ≤ Fintype.card V) (iso : Isotone p) (h0 : ∀ S, 0 ≤ p.card S)
    {U : ℚ} {t : JoinTree V} (ht : IsValidPlan p t) (hu : COut p t < U) :
    (core p).card ≤ 2 * hD p U + 2 * cyclomatic p := by
  apply le_trans _ (strict_improver_nonLeaves_bound iso.edgeDominating h0 hn ht hu)
  apply card_le_card
  intro v hv
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, ha⟩ := hc.preconnected.exists_adj_of_nontrivial v
  rw [mem_nonLeaves]
  by_contra h
  have he : (queryGraph p).degree v = 1 := by
    have hpos := ha.reachable.degree_pos_left ha.ne
    omega
  obtain ⟨u, hu, unique⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp he
  exact (mem_sdiff.mp hv).2 (mem_pendants.mpr ⟨u, hu, unique⟩)

/-- The cut bucket indexed by its output support. -/
noncomputable def cuts (p : Problem V) (rk : V → ℕ) (S : Finset V) :=
  (splitChart p rk).filter fun z => z.1 ∪ z.2 = S

theorem total_cuts (p : Problem V) (rk : V → ℕ) :
    ∑ S : Finset V, (cuts p rk S).card = (splitChart p rk).card := by
  unfold cuts
  rw [sum_card_fiberwise_eq_card_filter]
  simp

private noncomputable def selectPlan (p : Problem V) (ts : Finset (JoinTree V)) :
    Finset (JoinTree V) :=
  if h : ts.Nonempty then {(exists_min_image ts (COut p) h).choose} else ∅

private theorem select_spec {u : JoinTree V} {ts : Finset (JoinTree V)}
    (hu : u ∈ selectPlan p ts) : u ∈ ts ∧ ∀ t ∈ ts, COut p u ≤ COut p t := by
  unfold selectPlan at hu
  split at hu
  · rename_i h
    rw [mem_singleton] at hu
    exact hu.symm ▸ (exists_min_image ts (COut p) h).choose_spec
  · simp at hu

private theorem select_le (p : Problem V) {t : JoinTree V} {ts : Finset (JoinTree V)} (ht : t ∈ ts) :
    ∃ u ∈ selectPlan p ts, COut p u ≤ COut p t := by
  have h : ts.Nonempty := ⟨_, ht⟩
  let u := (exists_min_image ts (COut p) h).choose
  have hu : u ∈ selectPlan p ts := by rw [selectPlan, dite_eq_left h]; exact mem_singleton_self _
  exact ⟨u, hu, (select_spec hu).2 t ht⟩

private noncomputable def proposals (p : Problem V) (rk : V → ℕ)
    (prev : Finset V → Finset (JoinTree V)) (S : Finset V) : Finset (JoinTree V) := by
  classical
  exact (if S.card = 1 then S.image leaf else ∅) ∪
    ((cuts p rk S).biUnion fun z =>
      if Disjoint z.1 z.2 ∧ HasCrossingEdge p z.1 z.2 then
        (prev z.1 ×ˢ prev z.2).image (fun xy => join xy.1 xy.2)
      else ∅)

/-- Bellman recurrence by support size. Each cell stores at most one plan. A cut
is used only in the layer of its output, and only its two concrete child cells are read. -/
noncomputable def chart (p : Problem V) (rk : V → ℕ) : ℕ → Finset V → Finset (JoinTree V)
  | 0 => fun _ => ∅
  | n + 1 =>
    let prev := chart p rk n
    fun S => if S.card = n + 1 then selectPlan p (proposals p rk prev S) else prev S

variable {S : Finset V} {n : ℕ} {t : JoinTree V}

theorem chart_card (p : Problem V) (rk : V → ℕ) (n : ℕ) (S : Finset V) :
    (chart p rk n S).card ≤ 1 := by
  induction n with
  | zero => simp [chart]
  | succ n ih =>
    simp only [chart]
    split
    · unfold selectPlan; split <;> simp
    · exact ih

theorem chart_sound (ht : t ∈ chart p rk n S) : On p S t := by
  classical
  induction n generalizing S t with
  | zero => simp [chart] at ht
  | succ n ih =>
    simp only [chart] at ht
    split at ht
    · have h := (select_spec ht).1
      unfold proposals at h
      rcases mem_union.mp h with hl | hj
      · split at hl
        · rename_i hc
          obtain ⟨v, hv, rfl⟩ := mem_image.mp hl
          exact ⟨eq_of_subset_of_card_le (by simpa using hv : (leaf v).leafSet ⊆ S)
            (by simp [hc]), by simp, trivial⟩
        · simp at hl
      · obtain ⟨⟨L, R⟩, hcut, hjoin⟩ := mem_biUnion.mp hj
        split at hjoin
        · rename_i he
          obtain ⟨⟨x, y⟩, hm, rfl⟩ := mem_image.mp hjoin
          have hx := ih (mem_product.mp hm).1
          have hy := ih (mem_product.mp hm).2
          exact glue ⟨(mem_filter.mp hcut).2, he.1, he.2, ⟨_, hx⟩, ⟨_, hy⟩⟩ hx hy
        · simp at hjoin
    · exact ih ht

/-- Every prefix plan is dominated at its own support. -/
theorem chart_complete (hc : (queryGraph p).Connected) (hn : 3 ≤ Fintype.card V)
    (hr : Ranked p rk) (ht : On p t.leafSet t) (hp : PrefixClosed p rk t)
    (hs : t.leafSet.card ≤ n) : ∃ u ∈ chart p rk n t.leafSet, COut p u ≤ COut p t := by
  classical
  induction n generalizing t with
  | zero => exact ((card_pos.mpr (leafSet_nonempty t)).not_ge hs).elim
  | succ n ih =>
    simp only [chart]
    split
    · cases t with
      | leaf v =>
        apply select_le
        unfold proposals
        apply mem_union_left
        simp
      | join x y =>
        obtain ⟨hx, hy, hl⟩ := joinChildren ht
        obtain ⟨he, h₁, h₂⟩ := legalCard hl
        obtain ⟨l, hL, hle⟩ := ih hx (fun _ h => hp (.left h)) (by omega)
        obtain ⟨r, hR, hre⟩ := ih hy (fun _ h => hp (.right h)) (by omega)
        have hm : join l r ∈ proposals p rk (chart p rk n) (join x y).leafSet := by
          unfold proposals
          apply mem_union_right
          apply mem_biUnion.mpr
          refine ⟨(x.leafSet, y.leafSet), mem_filter.mpr ⟨mem_splitChart hc hn hr ht hp, hl.1⟩, ?_⟩
          rw [ite_eq_left (show Disjoint x.leafSet y.leafSet ∧ HasCrossingEdge p x.leafSet y.leafSet
            from ⟨hl.2.1, hl.2.2.1⟩)]
          exact mem_image.mpr ⟨(l, r), mem_product.mpr ⟨hL, hR⟩, rfl⟩
        obtain ⟨u, hu, hcost⟩ := select_le p hm
        refine ⟨u, hu, hcost.trans ?_⟩
        rw [COut_join, COut_join, (chart_sound hL).1, (chart_sound hR).1]
        exact add_le_add (add_le_add le_rfl hle) hre
    · exact ih ht hp (by omega)

end JoinOrder.CrossAnchorPrefix
