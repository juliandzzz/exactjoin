import JoinOrderNext.CherryHub

/-! # Exact prices for supports in the expanded spider -/

namespace JoinOrder.CherryUniqueness

open Finset QueryGraph StrongHardnessComplete
noncomputable section
open scoped Classical

variable (u : ThreePartitionInstance) {A : Type} [Fintype A] [DecidableEq A]
  (W : SimpleGraph A) (o : A)

private theorem price_port : (spider_factors u).base (.inl 0) = M u := by
  change baseNat ((toNMTS u).bases 1) ((toNMTS u).steps 1) (.inl 0) = _
  simp [baseNat, NMTSInstance.bases, penalty, M]

private theorem price_pos : 0 < (M u : ℚ) := by
  rw [← price_port]
  exact_mod_cast ((spider_factors u).base_bounds (.inl 0)).1

omit [Fintype A] [DecidableEq A] in
private theorem price_base (x : HubV A u) :
    hubBase u x = (spider_factors u).base (collapse u x) := by
  cases x with
  | inl a => exact (price_port u).symm
  | inr d => rfl

private theorem price_cross {x y : HubV A u} (h : CrossAdj (expanded u W o) x y)
    (he : ¬ ({x, y} : Finset _) ⊆ core A u) :
    (queryGraph (spiderProblem u)).Adj (collapse u x) (collapse u y) := by
  change hubAdj u W o x y ∨ hubAdj u W o y x at h
  change _ ≠ _ ∧ (edge (fun _ => 0) (collapse u x) (collapse u y) ∨
    edge (fun _ => 0) (collapse u y) (collapse u x))
  rcases x with a | ⟨i, b⟩ <;> rcases y with c | ⟨j, d⟩ <;>
    simp [hubAdj, core, collapse, edge] at h he ⊢ <;> grind

/-- The extra selectivity `1/M` already occurs in the unary bounds, at the
spider port (whose penalty and step are both zero). -/
def hubFactors (N : ℕ) (hN : unaryBound u.k u.B ≤ N) : Factorization (expanded u W o) N where
  base := hubBase u
  selectivity := hubFactor u
  base_bounds x := by
    rw [price_base]
    exact ⟨((spider_factors u).base_bounds _).1, ((spider_factors u).base_bounds _).2.trans hN⟩
  factor_bounds e he := by
    have lift {q : ℚ} (h : 0 < q ∧ q ≤ 1 ∧ Small (unaryBound u.k u.B) q) :
        0 < q ∧ q ≤ 1 ∧ Small N q :=
      ⟨h.1, h.2.1, h.2.2.1.trans hN, h.2.2.2.trans hN⟩
    unfold hubFactor
    split
    · have hp := (spider_unary u).factor (.inl 0)
      have hs : sel ((toNMTS u).bases 1) ((toNMTS u).steps 1) (.inl 0) = 1 / (M u : ℚ) := by
        have hbase : baseNat ((toNMTS u).bases 1) ((toNMTS u).steps 1) (.inl 0) = M u :=
          price_port u
        rw [sel, hbase]
        change ((M u : ℚ) + ((0 : ℤ) : ℚ)) / ((M u : ℚ) * M u) = _
        rw [Int.cast_zero, add_zero, div_mul_eq_div_div, div_self (price_pos u).ne']
      rw [hs] at hp
      exact lift hp
    · rename_i h
      obtain ⟨x, y, _, hxy, rfl⟩ := mem_queryEdges.mp he
      have adj := price_cross u W o hxy h
      apply lift
      apply (spider_factors u).factor_bounds
      exact mem_queryEdges.mpr ⟨_, _, adj.1, adj.2, by simp⟩
  exact_card _ := rfl

section Bridge

variable {V : Type} [Fintype V] [DecidableEq V] {p : Problem V} {N : ℕ}
  (f : Factorization p N)

private theorem price_raw (S : Finset V) : p.card S =
    (∏ x ∈ S, (f.base x : ℚ)) * ∏ e ∈ edgesIn (queryEdges p) S, f.selectivity e := by
  rw [f.exact_card, max_eq_right]
  exact mul_nonneg (prod_nonneg fun _ _ => Nat.cast_nonneg _)
    (prod_nonneg fun e he => (f.factor_bounds e (mem_filter.mp he).1).1.le)

private theorem price_singleton (x : V) : p.card {x} = (f.base x : ℚ) := by
  rw [price_raw f, edgesIn_singleton (fun _ he => (queryEdges_card he).ge),
    prod_empty, mul_one, prod_singleton]

/-- Any crossing adjacency names the unique bridge in an acyclic query. -/
private theorem price_join (hg : (queryGraph p).IsAcyclic) {l r : JoinTree V}
    (h : On p (l.leafSet ∪ r.leafSet) (.join l r))
    {x y : V} (hx : x ∈ l.leafSet) (hy : y ∈ r.leafSet) (ha : CrossAdj p x y) :
    p.card (l.leafSet ∪ r.leafSet) = p.card l.leafSet * p.card r.leafSet * f.selectivity {x, y} := by
  have hd := children_leafSets_disjoint l r h.2.1
  have hxR := disjoint_left.mp hd hx
  have hyL := disjoint_right.mp hd hy
  obtain ⟨⟨e, _, hnL, hnR, he⟩, _⟩ := treeEdgeSplit_of_isAcyclic hg h.2.1 h.2.2
  have hxy : ({x, y} : Finset V) ∈ queryEdges p :=
    mem_queryEdges.mpr ⟨x, y, fun h => hxR (h ▸ hy), ha, rfl⟩
  have hm : ({x, y} : Finset V) ∈ edgesIn (queryEdges p) (l.leafSet ∪ r.leafSet) :=
    mem_filter.mpr ⟨hxy, by simp [insert_subset_iff, hx, hy]⟩
  rw [he, mem_insert] at hm
  have heq : ({x, y} : Finset V) = e :=
    hm.resolve_right (by simp [edgesIn, insert_subset_iff, hxR, hyL])
  subst e
  rw [price_raw f, price_raw f, price_raw f, he, prod_insert (by simp [hnL, hnR]),
    prod_union hd, prod_union (edgesIn_disjoint (fun _ he => (queryEdges_card he).ge) hd)]
  ring

end Bridge

private theorem price_core {x : HubV A u} (h : x ∈ core A u) : collapse u x = .inl 0 := by
  obtain ⟨a, _, rfl⟩ := mem_image.mp h
  rfl

/-- A surviving support is closed under collapse. In particular, if it
touches the core, it contains the port. The witness only certifies that
the trace admits a plan, so its prices also obey the bridge recurrence. -/
private def priceInvariant (S : Finset (HubV A u)) : Prop :=
  (traceSet u o S = ∅ ∧ (expanded u W o).card S = (M u : ℚ)) ∨
  ((∀ x ∈ S, collapse u x ∈ traceSet u o S) ∧
   (∃ s, On (spiderProblem u) (traceSet u o S) s) ∧
   (expanded u W o).card S = (spiderProblem u).card (traceSet u o S))

private theorem price_leaf (x : HubV A u) : priceInvariant u W o {x} := by
  have hp := price_singleton (hubFactors u W o _ le_rfl) x
  change (expanded u W o).card {x} = (hubBase u x : ℚ) at hp
  rw [price_base] at hp
  rcases eq_empty_or_nonempty (traceSet u o {x}) with he | hn
  · have hc := (trace_nil he).1 (mem_singleton_self x)
    rw [price_core u hc, price_port] at hp
    exact .inl ⟨he, hp⟩
  have he : traceSet u o {x} = {collapse u x} := by
    refine eq_singleton_iff_nonempty_unique_mem.mpr ⟨hn, ?_⟩
    intro v hv
    rw [← mem_singleton.mp (mem_trace.mp hv), collapse_embed]
  right
  rw [he, price_singleton (spider_factors u)]
  exact ⟨by simp, ⟨.leaf (collapse u x), by simp [On, NoCrossProducts]⟩, hp⟩

private theorem price_drop {L R : Finset (HubV A u)}
    (he : traceSet u o L = ∅) (hl : (expanded u W o).card L = (M u : ℚ))
    (hr : priceInvariant u W o R) {x y : HubV A u} (hx : x ∈ L) (hy : y ∈ R)
    (ha : CrossAdj (expanded u W o) x y)
    (hp : (expanded u W o).card (L ∪ R) =
      (expanded u W o).card L * (expanded u W o).card R * hubFactor u {x, y}) :
    priceInvariant u W o (L ∪ R) := by
  have hxK := (trace_nil he).1 hx
  have hxo : x ≠ .inl o := fun h => (trace_nil he).2 (h ▸ hx)
  have hyK : y ∈ core A u := by
    change hubAdj u W o x y ∨ hubAdj u W o y x at ha
    rcases x with a | ⟨i, b⟩ <;> rcases y with c | ⟨j, d⟩ <;>
      simp [hubAdj, core] at ha hxK hxo ⊢
    grind
  have hK : ({x, y} : Finset _) ⊆ core A u := by simp [insert_subset_iff, hxK, hyK]
  have hc : (expanded u W o).card (L ∪ R) = (expanded u W o).card R := by
    rw [hp, hl, hubFactor, ite_eq_left hK, mul_comm (M u : ℚ), mul_assoc,
      mul_one_div_cancel (price_pos u).ne', mul_one]
  unfold priceInvariant
  rw [trace_union, he, empty_union, hc]
  rcases hr with h | ⟨h, ht, hprice⟩
  · exact .inl h
  refine .inr ⟨?_, ht, hprice⟩
  intro z hz
  rcases mem_union.mp hz with hz | hz
  · rw [price_core u ((trace_nil he).1 hz), ← price_core u hyK]
    exact h y hy
  · exact h z hz

private theorem price_induction (hg : (queryGraph (expanded u W o)).IsTree)
    {t : JoinTree (HubV A u)} (h : On (expanded u W o) t.leafSet t) :
    priceInvariant u W o t.leafSet := by
  induction t with
  | leaf x => exact price_leaf u W o x
  | join l r ihl ihr =>
    obtain ⟨hl, hr, _, hd, ⟨x, hx, y, hy, ha⟩, _⟩ := joinChildren h
    rw [JoinTree.leafSet_join] at h ⊢
    have hp : (expanded u W o).card (l.leafSet ∪ r.leafSet) =
        (expanded u W o).card l.leafSet * (expanded u W o).card r.leafSet * hubFactor u {x, y} :=
      price_join (hubFactors u W o _ le_rfl) hg.isAcyclic h hx hy ha
    rcases ihl hl with ⟨he, hcost⟩ | hleft
    · exact price_drop u W o he hcost (ihr hr) hx hy ha hp
    rcases ihr hr with ⟨he, hcost⟩ | hright
    · rw [union_comm]
      apply price_drop u W o he hcost (.inr hleft) hy hx ha.symm
      rw [union_comm, hp, pair_comm, mul_comm ((expanded u W o).card l.leafSet)]
    obtain ⟨hL, ⟨s, hs⟩, hcL⟩ := hleft
    obtain ⟨hR, ⟨t, ht⟩, hcR⟩ := hright
    have hd' : Disjoint (traceSet u o l.leafSet) (traceSet u o r.leafSet) :=
      disjoint_left.mpr fun _ hv hw =>
        disjoint_left.mp hd (mem_trace.mp hv) (mem_trace.mp hw)
    have hK : ¬ ({x, y} : Finset _) ⊆ core A u := by
      intro hk
      have he : collapse u x = collapse u y :=
        (price_core u (hk (by simp))).trans (price_core u (hk (by simp))).symm
      exact disjoint_left.mp hd' (hL x hx) (he.symm ▸ hR y hy)
    have ha' := (price_cross u W o ha hK).2
    have hj := glue (S := traceSet u o l.leafSet ∪ traceSet u o r.leafSet)
      ⟨rfl, hd', ⟨_, hL x hx, _, hR y hy, ha'⟩, ⟨_, hs⟩, ⟨_, ht⟩⟩ hs ht
    right
    rw [trace_union]
    refine ⟨?_, ⟨_, hj⟩, ?_⟩
    · intro z hz
      exact mem_union.mpr ((mem_union.mp hz).imp (hL z) (hR z))
    · rw [hp, hcL, hcR, hubFactor, ite_eq_right hK, image_insert, image_singleton, ← hs.1, ← ht.1]
      rw [← hs.1, ← ht.1] at hj
      exact (price_join (spider_factors u) (spider_tree u).isAcyclic hj
        (hs.1.symm ▸ hL x hx) (ht.1.symm ▸ hR y hy) ha').symm

/-- On a leg, even after charging its full incoming selectivity, the
vertex contributes at least `1 + 1/M`. -/
private theorem price_gain {v : SpiderV u.n} (hne : v ≠ .inl 0) :
    (M u : ℚ) + 1 ≤ M u * ((baseNat ((toNMTS u).bases 1) ((toNMTS u).steps 1) v : ℚ) *
      sel ((toNMTS u).bases 1) ((toNMTS u).steps 1) v) := by
  have hw : (1 : ℤ) ≤ (toNMTS u).steps 1 v := by
    rcases v with i | ⟨e, b⟩
    · exact (hne (congrArg Sum.inl (Subsingleton.elim _ _))).elim
    · cases b <;> simp [NMTSInstance.steps, step, NMTSInstance.X, NMTSInstance.Y, NMTSInstance.K] <;>
        omega
  have hb : (0 : ℚ) < baseNat ((toNMTS u).bases 1) ((toNMTS u).steps 1) v := by
    exact_mod_cast ((spider_unary u).base v).1
  rw [← mul_assoc, sel, ← M, mul_div_cancel₀ _ (mul_pos (price_pos u) hb).ne']
  exact add_le_add_right (by exact_mod_cast hw) _

/-- The encoded product only charges children with a parent in the support.
Inserting every missing leg selectivity gives a lower bound, even without
assuming connectedness. -/
private theorem price_strict {S : Finset (SpiderV u.n)} (hz : .inl 0 ∈ S)
    {v : SpiderV u.n} (hv : v ∈ S) (hne : v ≠ .inl 0) :
    (M u : ℚ) + 1 ≤ (spiderProblem u).card S := by
  let a := (toNMTS u).bases 1
  let w := (toNMTS u).steps 1
  let z : SpiderV u.n := .inl 0
  let q := fun i => (baseNat a w i : ℚ) * sel a w i
  let children := S.filter fun i => ∃ j ∈ S, edge (fun _ => 0) j i
  have hsub : children ⊆ S.erase z := by
    intro i hi
    obtain ⟨hi, j, _, he⟩ := mem_filter.mp hi
    refine mem_erase.mpr ⟨?_, hi⟩
    rintro rfl
    rcases j with k | ⟨e, b⟩ <;> simp [z, edge] at he
  have hsel : (∏ i ∈ S.erase z, sel a w i) ≤ ∏ i ∈ children, sel a w i :=
    prod_le_prod_of_subset_of_le_one₀ hsub (fun i _ => ((spider_unary u).factor i).1.le)
      (fun i _ _ => ((spider_unary u).factor i).2.1)
  have hq (i) (hi : i ∈ S.erase z) : 1 ≤ q i := by
    apply le_of_mul_le_mul_left _ (price_pos u)
    rw [mul_one]
    exact (le_add_of_nonneg_right zero_le_one).trans (price_gain u (mem_erase.mp hi).1)
  have hv' : v ∈ S.erase z := mem_erase.mpr ⟨hne, hv⟩
  calc
    (M u : ℚ) + 1 ≤ M u * q v := price_gain u hne
    _ ≤ M u * ∏ i ∈ S.erase z, q i := by
      rw [← mul_prod_erase _ q hv']
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (zero_le_one.trans (hq _ hv'))
        (one_le_prod₀ fun i hi => hq i (mem_of_mem_erase hi))) (price_pos u).le
    _ = (∏ i ∈ S, (baseNat a w i : ℚ)) * ∏ i ∈ S.erase z, sel a w i := by
      unfold q
      rw [prod_mul_distrib, ← mul_assoc, ← mul_prod_erase S (fun i => (baseNat a w i : ℚ)) hz,
        show baseNat a w (.inl 0) = M u from price_port u]
    _ ≤ (spiderProblem u).card S :=
      mul_le_mul_of_nonneg_left hsel (prod_nonneg fun _ _ => Nat.cast_nonneg _)

/-- Replacing the port by a tree preserves every surviving price. A mixed
support containing the port costs at least one more than a pure core support. -/
theorem cardLaw (ht : (queryGraph (expanded u W o)).IsTree) : CardLaw u W o := by
  have retained {t} (h : On (expanded u W o) t.leafSet t) (hn : (traceSet u o t.leafSet).Nonempty) :
      (expanded u W o).card t.leafSet = (spiderProblem u).card (traceSet u o t.leafSet) := by
    rcases price_induction u W o ht h with ⟨he, _⟩ | ⟨_, _, hc⟩
    · exact (hn.ne_empty he).elim
    · exact hc
  refine ⟨?_, retained, ?_⟩
  · intro t h hk
    rcases price_induction u W o ht h with ⟨_, hc⟩ | ⟨hcl, _, hc⟩
    · exact hc
    obtain ⟨x, hx⟩ := leafSet_nonempty t
    have he : traceSet u o t.leafSet = {.inl 0} := by
      refine eq_singleton_iff_nonempty_unique_mem.mpr ⟨⟨_, hcl x hx⟩, ?_⟩
      intro v hv
      have he := price_core u (hk (mem_trace.mp hv))
      rwa [collapse_embed] at he
    rw [hc, he, price_singleton (spider_factors u), price_port]
  · intro t h ho hnot
    have hz : .inl 0 ∈ traceSet u o t.leafSet := mem_trace.mpr ho
    rw [retained h ⟨_, hz⟩]
    obtain ⟨x, hx, hnk⟩ := not_subset.mp hnot
    cases x with
    | inl a => exact (hnk (by simp [core])).elim
    | inr d => exact price_strict u hz (v := .inr d) (mem_trace.mpr hx) (by simp)

end
end JoinOrder.CherryUniqueness
