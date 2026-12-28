import JoinOrderNext.PrefixBasic
import JoinOrder.XPBounds
import JoinOrder.AlgebraComplete
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic

/-! Global pendant orders for additive charges and expanding products with a common floor. -/

namespace JoinOrder.CrossAnchorPrefix

open Finset QueryGraph

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {p : Problem V}

/-- Rank all vertices by weight, breaking ties by an injection into a finite ordinal. -/
theorem exists_weight_rank (p : Problem V) (w : V → ℚ) :
    ∃ rk : V → ℕ, Ranked p rk ∧ ∀ ⦃B A⦄, rk B < rk A → w B ≤ w A := by
  let key := fun v => toLex (w v, Fintype.equivFin V v)
  let keys := univ.image key
  let f : V → keys := fun v => ⟨key v, mem_image_of_mem key (mem_univ v)⟩
  let pos := (keys.orderIsoOfFin rfl).symm
  refine ⟨fun v => (pos (f v)).val, ?_, ?_⟩
  · intro x _ y _ h
    have hxy : f x = f y := pos.injective (Fin.ext h)
    have hk : key x = key y := congrArg Subtype.val hxy
    exact (Fintype.equivFin V).injective (congrArg Prod.snd (toLex_inj.mp hk))
  · intro x y h
    have hxy : f x < f y := pos.lt_iff_lt.mp h
    have hk : key x < key y := hxy
    exact (Prod.Lex.toLex_lt_toLex'.mp hk).1

/-- Only the values of the charge on connected nonsingletons are prescribed.
The outer function need only be monotone on nonnegative arguments. -/
theorem monotone_sum_hypotheses (w : V → ℚ) (hw : ∀ v, 0 ≤ w v)
    (H : ℚ → ℚ) (hH : MonotoneOn H (Set.Ici 0))
    (hcard : ∀ S, ConnectedSupport p S → p.card S = H (∑ v ∈ S, w v))
    {rk : V → ℕ} (hsort : ∀ ⦃B A⦄, rk B < rk A → w B ≤ w A) :
    Isotone p ∧ OrderedSubstitution p rk := by
  have hsum (S : Finset V) : 0 ≤ ∑ v ∈ S, w v := sum_nonneg fun v _ => hw v
  constructor
  · intro D S hD hS hDS
    rw [hcard D hD, hcard S hS]
    exact hH (hsum D) (hsum S) (sum_le_sum_of_subset_of_nonneg hDS fun v _ _ => hw v)
  · intro A a B b ha hb hr S hS hA hbS hB
    have hc := substitution_connected ha hb hS hA hbS hB
    rw [hcard _ hc, hcard S hS]
    apply hH (hsum _) (hsum S)
    rw [sum_insert (fun h => hB (mem_of_mem_erase h)), ← add_sum_erase _ w hA]
    exact add_le_add (hsort hr) le_rfl

theorem exists_rank_monotone_sum (w : V → ℚ) (hw : ∀ v, 0 ≤ w v)
    (H : ℚ → ℚ) (hH : MonotoneOn H (Set.Ici 0))
    (hcard : ∀ S, ConnectedSupport p S → p.card S = H (∑ v ∈ S, w v)) :
    ∃ rk : V → ℕ, Ranked p rk ∧ Isotone p ∧ OrderedSubstitution p rk := by
  obtain ⟨rk, hr, hsort⟩ := exists_weight_rank p w
  exact ⟨rk, hr, monotone_sum_hypotheses w hw H hH hcard hsort⟩

theorem exists_rank_additive (w : V → ℚ) (hw : ∀ v, 0 ≤ w v)
    (hcard : ∀ S, ConnectedSupport p S → p.card S = ∑ v ∈ S, w v) :
    ∃ rk : V → ℕ, Ranked p rk ∧ Isotone p ∧ OrderedSubstitution p rk :=
  exists_rank_monotone_sum w hw id (monotone_id.monotoneOn _) hcard

theorem monotone_sum_nonneg (w : V → ℚ) (hw : ∀ v, 0 ≤ w v)
    (H : ℚ → ℚ) (hH : ∀ x, 0 ≤ x → 0 ≤ H x)
    (hcard : ∀ S, ConnectedSupport p S → p.card S = H (∑ v ∈ S, w v))
    {S : Finset V} (hc : ConnectedSupport p S) : 0 ≤ p.card S := by
  rw [hcard _ hc]
  exact hH _ (sum_nonneg fun v _ => hw v)

theorem additive_nonneg (w : V → ℚ) (hw : ∀ v, 0 ≤ w v)
    (hcard : ∀ S, ConnectedSupport p S → p.card S = ∑ v ∈ S, w v)
    {S : Finset V} (hc : ConnectedSupport p S) : 0 ≤ p.card S :=
  monotone_sum_nonneg w hw id (fun _ hx => hx) hcard hc

-- Both libraries factor on exactly the unordered query edges, before taking the floor.
private def algebraFactors (d : XPBounds.Factors p) : AlgebraComplete.Factors p :=
  ⟨d.base, d.sel, d.floor, d.base_nn, d.sel_nn, d.floor_nn, d.card_eq⟩

theorem factorized_nonneg (d : XPBounds.Factors p) (S : Finset V) : 0 ≤ p.card S :=
  (algebraFactors d).card_nn S

/-- Sort by the one-edge multiplier of the pendant at its own anchor, globally across anchors. -/
theorem exists_q_rank (d : XPBounds.Factors p) :
    ∃ rk : V → ℕ, Ranked p rk ∧ ∀ ⦃A a B b⦄, IsPendant p A a → IsPendant p B b →
      rk B < rk A → d.base B * d.sel {B, b} ≤ d.base A * d.sel {A, a} := by
  have score (v : V) : ∃ q : ℚ, ∀ a, IsPendant p v a → q = d.base v * d.sel {v, a} := by
    by_cases h : ∃ a, IsPendant p v a
    · obtain ⟨a, ha⟩ := h
      exact ⟨d.base v * d.sel {v, a}, fun b hb => by rw [ha.2 b hb.1]⟩
    · exact ⟨0, fun a ha => (h ⟨a, ha⟩).elim⟩
  obtain ⟨rk, hr, hsort⟩ := exists_weight_rank p (fun v => (score v).choose)
  refine ⟨rk, hr, ?_⟩
  intro A a B b ha hb hlt
  rw [← (score B).choose_spec b hb, ← (score A).choose_spec a ha]
  exact hsort hlt

/-- Substitution alone needs no expansion: the common residual product can even vanish. -/
theorem orderedSubstitution_factorized (d : XPBounds.Factors p) {rk : V → ℕ}
    (hsort : ∀ ⦃A a B b⦄, IsPendant p A a → IsPendant p B b → rk B < rk A →
      d.base B * d.sel {B, b} ≤ d.base A * d.sel {A, a}) : OrderedSubstitution p rk := by
  intro A a B b ha hb hr S hS hA hbS hB
  have hla : AlgebraComplete.LeafAt p S A a :=
    ⟨hA, ha.anchor_mem hS hA, ha.1, fun x _ => ha.2 x⟩
  have hb' : b ∈ S.erase A := mem_erase.mpr ⟨ha.other_anchor_ne hb hS hA hB, hbS⟩
  have hlb : AlgebraComplete.LeafAt p (insert B (S.erase A)) B b :=
    ⟨mem_insert_self .., mem_insert_of_mem hb', hb.1, fun x _ => hb.2 x⟩
  let f := algebraFactors d
  rw [f.card_eq, f.card_eq, hlb.raw, hla.raw, erase_insert (fun h => hB (mem_of_mem_erase h))]
  exact max_le_max le_rfl (mul_le_mul_of_nonneg_left (hsort ha hb hr) (f.raw_nn _))

theorem exists_rank_factorized (d : XPBounds.Factors p) (hi : Isotone p) :
    ∃ rk : V → ℕ, Ranked p rk ∧ Isotone p ∧ OrderedSubstitution p rk := by
  obtain ⟨rk, hr, hsort⟩ := exists_q_rank d
  exact ⟨rk, hr, hi, orderedSubstitution_factorized d hsort⟩

/-- Uniform expansion via the clipped incident product, on an arbitrary query graph. -/
theorem exists_rank_clipped (d : XPBounds.Factors p)
    (hc : ∀ x, 1 ≤ d.base x * ∏ e ∈ (queryEdges p).filter (x ∈ ·), min 1 (d.sel e)) :
    ∃ rk : V → ℕ, Ranked p rk ∧ Isotone p ∧ OrderedSubstitution p rk :=
  exists_rank_factorized d (fun ⦃_ _⦄ _ _ h => XPBounds.clipped_monotone d hc h)

private theorem tree_step (d : XPBounds.Factors p) (ht : (queryGraph p).IsAcyclic)
    (hq : ∀ x y, (queryGraph p).Adj x y → 1 ≤ d.base x * d.sel {x, y})
    {A : Finset V} (hc : ((queryGraph p).induce (↑A : Set V)).Connected)
    {x y : V} (hx : x ∉ A) (hy : y ∈ A) (hxy : (queryGraph p).Adj x y) :
    ((queryGraph p).induce (↑(insert x A) : Set V)).Connected ∧
      p.card A ≤ p.card (insert x A) := by
  have hs : ((queryGraph p).induce ({x} : Set V)).Connected :=
    SimpleGraph.Connected.of_subsingleton
  constructor
  · rw [← singleton_union, coe_union, coe_singleton]
    exact SimpleGraph.connected_induce_union hs.preconnected hc.preconnected rfl hy hxy
  · have hl : AlgebraComplete.LeafAt p (insert x A) x y := by
      refine ⟨mem_insert_self .., mem_insert_of_mem hy, hxy, ?_⟩
      intro z hz hxz
      have hzA := (mem_insert.mp hz).resolve_left hxz.ne.symm
      have hd : Disjoint ({x} : Set V) (↑A : Set V) := by simpa using hx
      exact (connected_crossing_unique ht hs hc hd rfl hy hxy rfl hzA hxz).2
    exact AlgebraComplete.expanding_card_factorized (algebraFactors d) hl (hq x y hxy)
      (by rw [erase_insert hx]) hy

/-- In a forest, growth along a connected extension activates one oriented factor at a time.
Unlike edge dominance, this compares arbitrary nested connected nonsingletons. -/
theorem isotone_tree (d : XPBounds.Factors p) (ht : (queryGraph p).IsAcyclic)
    (hq : ∀ x y, (queryGraph p).Adj x y → 1 ≤ d.base x * d.sel {x, y}) : Isotone p := by
  classical
  intro D S hD hS hDS
  let good := S.powerset.filter fun A : Finset V =>
    ((queryGraph p).induce (↑A : Set V)).Connected ∧ p.card D ≤ p.card A
  have seed : D ∈ good := mem_filter.mpr ⟨mem_powerset.mpr hDS, hD.1, le_rfl⟩
  obtain ⟨A, hA, hmax⟩ := exists_max_image good Finset.card ⟨D, seed⟩
  obtain ⟨hs, hc, hle⟩ := mem_filter.mp hA
  have hAS := mem_powerset.mp hs
  obtain ⟨a⟩ := hc.nonempty
  -- A maximum good support is closed under adjacency inside S, hence covers S.
  have cover (x : (↑S : Set V)) : x.val ∈ A := by
    have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (hS.1 ⟨a.val, hAS a.property⟩ x)
    induction hr with
    | refl => exact a.property
    | @tail y z _ hyz hy =>
      by_contra hn
      obtain ⟨hconn, hstep⟩ := tree_step d ht hq hc hn hy (SimpleGraph.induce_adj.mp hyz).symm
      have hz : insert z.val A ⊆ S := insert_subset_iff.mpr ⟨z.property, hAS⟩
      exact (card_lt_card (ssubset_insert hn)).not_ge (hmax _ (mem_filter.mpr
        ⟨mem_powerset.mpr hz, hconn, hle.trans hstep⟩))
  exact hle.trans_eq (congrArg p.card (Subset.antisymm hAS (fun x hx => cover ⟨x, hx⟩)))

theorem exists_rank_tree (d : XPBounds.Factors p) (ht : (queryGraph p).IsAcyclic)
    (hq : ∀ x y, (queryGraph p).Adj x y → 1 ≤ d.base x * d.sel {x, y}) :
    ∃ rk : V → ℕ, Ranked p rk ∧ Isotone p ∧ OrderedSubstitution p rk :=
  exists_rank_factorized d (isotone_tree d ht hq)

end JoinOrder.CrossAnchorPrefix
