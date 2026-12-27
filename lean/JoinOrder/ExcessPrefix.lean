import JoinOrder.QueryGraph

/-!
# Floor-excess opening certificates

The postorder list counts join occurrences, not distinct supports. A one-cherry plan
orders these charges along a chain of connected singleton extensions. We stop on the
first marked proper prefix, or at the last proper join if no prefix was marked.
-/

namespace JoinOrder.ExcessPrefix

open QueryGraph

universe u

variable {α : Type u} [DecidableEq α]

/-- The excess over the common floor `F` on one support. -/
def floorExcess (F : Rat) (C : Finset α → Rat) (S : Finset α) : Rat := C S - F

/-- One support per join in postorder, including the root if it is a join. -/
def internalSupports : JoinTree α → List (Finset α)
  | .leaf _ => []
  | .join l r => internalSupports l ++ internalSupports r ++ [l.leafSet ∪ r.leafSet]

/-- Postorder support list of all joins strictly below the root. -/
def properInternal : JoinTree α → List (Finset α)
  | .leaf _ => []
  | .join l r => internalSupports l ++ internalSupports r

variable [Fintype α] {p : Problem α} {F : Rat} {t : JoinTree α} {S : Finset α}

/-- Total excess charged on the listed join occurrences. -/
def excessSum (p : Problem α) (F : Rat) (xs : List (Finset α)) : Rat :=
  (xs.map (floorExcess F p.card)).sum

private theorem internal_eq_proper (ht : On p S t) (hn : 3 ≤ S.card) :
    internalSupports t = properInternal t ++ [S] := by
  cases t with
  | leaf a => simp [← ht.1] at hn
  | join l r => rw [internalSupports, properInternal, (joinChildren ht).2.2.1]

private theorem internal_count (ht : On p S t) : (internalSupports t).length + 1 = S.card := by
  induction t generalizing S with
  | leaf a => simp [internalSupports, ← ht.1]
  | join l r ihl ihr =>
    obtain ⟨hl, hr, hc⟩ := joinChildren ht
    rw [internalSupports, List.length_append, List.length_append, List.length_singleton,
      (legalCard hc).1, ← ihl hl, ← ihr hr]
    omega

private theorem cost_internal (p : Problem α) (t : JoinTree α) :
    COut p t = ((internalSupports t).map p.card).sum := by
  induction t with
  | leaf a => simp [internalSupports]
  | join l r ihl ihr =>
    simp only [COut_join, internalSupports, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ihl, ihr]
    ac_rfl

private theorem cost_proper (ht : On p S t) (hn : 3 ≤ S.card) :
    COut p t = p.card S + ((properInternal t).map p.card).sum := by
  rw [cost_internal, internal_eq_proper ht hn, List.map_append, List.sum_append]
  simp [add_comm]

/-- Subtract one floor per proper join: there are exactly `n - 2` terms, each
nonnegative, in addition to the unmodified root charge and those floors. -/
theorem floor_excess_decomposition (hfloor : ∀ X, F ≤ p.card X)
    (hn : 3 ≤ (Finset.univ : Finset α).card) (ht : IsValidPlan p t) :
    (properInternal t).length = (Finset.univ : Finset α).card - 2 ∧
    COut p t = p.card Finset.univ + (((Finset.univ : Finset α).card - 2 : Nat) : Rat) * F +
      excessSum p F (properInternal t) ∧
    ∀ X ∈ properInternal t, 0 ≤ floorExcess F p.card X := by
  have hon := on_univ_iff_valid.mpr ht
  have hc := internal_count hon
  rw [internal_eq_proper hon hn, List.length_append, List.length_singleton] at hc
  have hlen : (properInternal t).length = (Finset.univ : Finset α).card - 2 := by omega
  refine ⟨hlen, ?_, fun X _ => sub_nonneg.mpr (hfloor X)⟩
  rw [cost_proper hon hn, add_assoc, ← hlen, excessSum, ← nsmul_eq_mul,
    ← List.sum_replicate, ← List.map_const', ← List.sum_map_add]
  simp [floorExcess]

/-- A lower bound checked on disjoint pairs of query edges only. -/
def PairLower (p : Problem α) (F b : Rat) : Prop :=
  ∀ e ∈ queryEdges p, ∀ f ∈ queryEdges p, Disjoint e f →
    b ≤ floorExcess F p.card e + floorExcess F p.card f

/-- Whenever a disjoint pair exists, some pair realizes a certified lower bound. -/
theorem exists_min_pair_excess (F : Rat)
    (h : ∃ e ∈ queryEdges p, ∃ f ∈ queryEdges p, Disjoint e f) :
    ∃ e ∈ queryEdges p, ∃ f ∈ queryEdges p, Disjoint e f ∧
      PairLower p F (floorExcess F p.card e + floorExcess F p.card f) := by
  classical
  let pairs := ((queryEdges p) ×ˢ (queryEdges p)).filter fun ef => Disjoint ef.1 ef.2
  have hne : pairs.Nonempty := by
    obtain ⟨e, he, f, hf, hd⟩ := h
    exact ⟨(e, f), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he, hf⟩, hd⟩⟩
  obtain ⟨⟨e, f⟩, hef, hmin⟩ := pairs.exists_min_image
    (fun ef => floorExcess F p.card ef.1 + floorExcess F p.card ef.2) hne
  obtain ⟨he, hd⟩ := Finset.mem_filter.mp hef
  obtain ⟨he, hf⟩ := Finset.mem_product.mp he
  exact ⟨e, he, f, hf, hd, fun x hx y hy d =>
    hmin (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, d⟩)⟩

/-- After clipping at `R`, only edges individually below `R` need pair checks. -/
theorem PairLower.of_budget {R b : Rat} (hfloor : ∀ X, F ≤ p.card X)
    (h : ∀ e ∈ queryEdges p, ∀ f ∈ queryEdges p, Disjoint e f →
      floorExcess F p.card e < R → floorExcess F p.card f < R →
      b ≤ floorExcess F p.card e + floorExcess F p.card f) :
    PairLower p F (min R b) := by
  intro e he f hf hd
  rcases le_or_gt R (floorExcess F p.card e) with hit | below
  · exact (min_le_left _ _).trans (hit.trans (le_add_of_nonneg_right (sub_nonneg.mpr (hfloor f))))
  rcases le_or_gt R (floorExcess F p.card f) with hit | below'
  · exact (min_le_left _ _).trans (hit.trans (le_add_of_nonneg_left (sub_nonneg.mpr (hfloor e))))
  exact (min_le_right _ _).trans (h e he f hf hd below below')

private theorem on_reprice (ht : On p S t) (cost : Finset α → Rat) :
    On { p with card := cost } S t := by
  refine ⟨ht.1, ht.2.1, ?_⟩
  have h := ht.2.2
  clear ht
  induction t with
  | leaf a => trivial
  | join l r ihl ihr => exact ⟨h.1, ihl h.2.1, ihr h.2.2⟩

/-- A bound for disjoint query edges transfers to proper excess for every plan
with at least two cherries. Reprice the same graph by excess, then remove its root. -/
theorem disjoint_pair_excess_le {b : Rat} (hfloor : ∀ X, F ≤ p.card X)
    (hn : 3 ≤ (Finset.univ : Finset α).card) (hp : PairLower p F b)
    (ht : IsValidPlan p t) (hch : 2 ≤ (cherries t).length) :
    b ≤ excessSum p F (properInternal t) := by
  let q : Problem α := { p with card := floorExcess F p.card }
  have hq : On q Finset.univ t := on_reprice (on_univ_iff_valid.mpr ht) _
  have hm : q.card Finset.univ + b ≤ COut q t := by
    apply matching_lower_of_cherryCount (fun X => sub_nonneg.mpr (hfloor X)) hn _ hq hch
    intro M hlen hdisj hedge
    obtain ⟨e, f, rfl⟩ := List.length_eq_two.mp hlen
    have mem : ∀ x ∈ [e, f], x ∈ queryEdges p := by
      intro x hx
      obtain ⟨a, _, b, _, hab, hadj, heq⟩ := hedge x hx
      exact mem_queryEdges.mpr ⟨a, b, hab, hadj, heq⟩
    have hd := (List.pairwise_cons.mp hdisj).1 f (by simp)
    simpa using hp e (mem e (by simp)) f (mem f (by simp)) hd
  rw [cost_proper hq hn] at hm
  exact le_of_add_le_add_left hm

/-- Start at a query edge, then add a fresh adjacent vertex only while the current
prefix is unmarked. `xs` records the charged supports, `S` the current support. -/
inductive Opening (p : Problem α) (stop : List (Finset α) → Finset α → Prop) :
    List (Finset α) → Finset α → Prop
  | seed {e} (he : e ∈ queryEdges p) : Opening p stop [e] e
  | step {xs S v} (h : Opening p stop xs S) (go : ¬ stop xs S)
      (fresh : v ∉ S) (edge : ∃ w ∈ S, CrossAdj p w v) :
      Opening p stop (xs ++ [insert v S]) (insert v S)

/-- In a one-cherry tree the actual postorder supports form an adjacent singleton
extension chain, regardless of which side holds the new leaf at each join. -/
theorem one_cherry_chain (ht : On p S t) (hch : (cherries t).length = 1) :
    Opening p (fun _ _ => False) (internalSupports t) S := by
  induction t generalizing S with
  | leaf a => simp [cherries] at hch
  | join l r ihl ihr =>
    obtain ⟨hl, hr, hu, hd, ⟨a, ha, b, hb, hab⟩, _⟩ := joinChildren ht
    rw [internalSupports, ← hu]
    cases l with
    | leaf x =>
      simp only [JoinTree.leafSet_leaf, Finset.mem_singleton] at ha
      subst a
      simp only [JoinTree.leafSet_leaf, Finset.disjoint_singleton_left] at hd
      simp only [internalSupports, JoinTree.leafSet_leaf, List.nil_append, Finset.singleton_union]
      cases r with
      | leaf y =>
        simp only [JoinTree.leafSet_leaf, Finset.mem_singleton] at hb hd
        subst b
        exact .seed (mem_queryEdges.mpr ⟨x, y, hd, hab, rfl⟩)
      | join u v =>
        exact .step (ihr hr hch) id hd ⟨b, hb, hab.symm⟩
    | join u v =>
      cases r with
      | leaf y =>
        simp only [JoinTree.leafSet_leaf, Finset.mem_singleton] at hb
        subst b
        simp only [JoinTree.leafSet_leaf, Finset.disjoint_singleton_right] at hd
        rw [show internalSupports (.leaf y) = [] from rfl, List.append_nil,
          JoinTree.leafSet_leaf, Finset.union_singleton]
        have hleft : (cherries (.join u v)).length = 1 := by
          change (cherries (.join u v) ++ []).length = 1 at hch
          rwa [List.append_nil] at hch
        exact .step (ihl hl hleft) id hd ⟨a, ha, hab⟩
      | join w z =>
        have htwin := (bushy_iff_two_cherries (.join (.join u v) (.join w z))).mp
          (.inl ⟨⟨u, v, rfl⟩, ⟨w, z, rfl⟩⟩)
        omega

private theorem last_proper {xs : List (Finset α)}
    (h : Opening p (fun _ _ => False) xs S) (hn : 3 ≤ S.card) :
    ∃ ys Y, xs = ys ++ [S] ∧ Opening p (fun _ _ => False) ys Y ∧ Y.card = S.card - 1 := by
  cases h with
  | seed he => rw [queryEdges_card he] at hn; omega
  | step h _ fresh _ => exact ⟨_, _, rfl, h, by rw [Finset.card_insert_of_notMem fresh]; omega⟩

private theorem first_stop {xs : List (Finset α)} (stop : List (Finset α) → Finset α → Prop)
    (h : Opening p (fun _ _ => False) xs S) :
    Opening p stop xs S ∨
      ∃ ys Y, Opening p stop ys Y ∧ ys <+: xs ∧ Y.card ≤ S.card ∧ stop ys Y := by
  induction h with
  | seed he => exact .inl (.seed he)
  | @step xs S v _ _ fresh edge ih =>
    rw [Finset.card_insert_of_notMem fresh]
    rcases ih with h | ⟨ys, Y, hy, hpre, hsize, hstop⟩
    · by_cases hs : stop xs S
      · exact .inr ⟨xs, S, h, List.prefix_append _ _, by omega, hs⟩
      · exact .inl (.step h hs fresh edge)
    · exact .inr ⟨ys, Y, hy, hpre.trans (List.prefix_append _ _), by omega, hstop⟩

private theorem prefix_excess_le {xs ys : List (Finset α)}
    (hfloor : ∀ X, F ≤ p.card X) (h : xs <+: ys) : excessSum p F xs ≤ excessSum p F ys := by
  obtain ⟨zs, rfl⟩ := h
  rw [excessSum, excessSum, List.map_append, List.sum_append]
  apply le_add_of_nonneg_right
  apply List.sum_nonneg
  intro x hx
  obtain ⟨X, _, rfl⟩ := List.mem_map.mp hx
  exact sub_nonneg.mpr (hfloor X)

/-- For any stopping predicate, reach its first hit or the last proper support of
size `n - 1`. The charged list is an actual prefix, and never includes the root. -/
theorem one_cherry_stopping_prefix (hfloor : ∀ X, F ≤ p.card X)
    (hn : 3 ≤ (Finset.univ : Finset α).card) (ht : IsValidPlan p t)
    (hch : (cherries t).length = 1) (stop : List (Finset α) → Finset α → Prop) :
    ∃ xs S, Opening p stop xs S ∧ xs <+: properInternal t ∧
      S.card < (Finset.univ : Finset α).card ∧
      (stop xs S ∨ S.card = (Finset.univ : Finset α).card - 1) ∧
      excessSum p F xs ≤ excessSum p F (properInternal t) := by
  have h := one_cherry_chain (on_univ_iff_valid.mpr ht) hch
  obtain ⟨ys, Y, heq, hy, hsize⟩ := last_proper h hn
  rw [internal_eq_proper (on_univ_iff_valid.mpr ht) hn] at heq
  obtain rfl := List.append_cancel_right heq
  rcases first_stop stop hy with hgo | ⟨xs, X, hx, hp, hxsize, hs⟩
  · exact ⟨_, _, hgo, List.prefix_refl _, by omega, .inr hsize, le_rfl⟩
  · exact ⟨_, _, hx, hp, by omega, .inl hs, prefix_excess_le hfloor hp⟩

/-- Mark the first budget hit or user-specified stopping prefix. -/
def budgetStop (p : Problem α) (F R : Rat) (stop : List (Finset α) → Finset α → Prop)
    (xs : List (Finset α)) (S : Finset α) : Prop :=
  R ≤ excessSum p F xs ∨ stop xs S

/-- With a size limit `2 ≤ k ≤ n - 1`, the first budget-or-size stop has exactly
`k` vertices unless the budget has already been reached. -/
theorem one_cherry_budget_or_size (hfloor : ∀ X, F ≤ p.card X)
    (hn : 3 ≤ (Finset.univ : Finset α).card) (ht : IsValidPlan p t)
    (hch : (cherries t).length = 1) (R : Rat) {k : Nat}
    (hk : 2 ≤ k) (hproper : k ≤ (Finset.univ : Finset α).card - 1) :
    ∃ xs S, Opening p (budgetStop p F R (fun _ T => k ≤ T.card)) xs S ∧
      xs <+: properInternal t ∧ S.card ≤ k ∧ (R ≤ excessSum p F xs ∨ S.card = k) ∧
      excessSum p F xs ≤ excessSum p F (properInternal t) := by
  obtain ⟨xs, X, h, hpre, _, hs, hle⟩ := one_cherry_stopping_prefix hfloor hn ht hch
    (budgetStop p F R (fun _ T => k ≤ T.card))
  have hsize : X.card ≤ k := by
    cases h with
    | seed he => rwa [queryEdges_card he]
    | step _ go fresh _ =>
      rw [Finset.card_insert_of_notMem fresh]
      exact Nat.succ_le_of_lt (lt_of_not_ge fun reached => go (.inr reached))
  refine ⟨_, _, h, hpre, hsize, ?_, hle⟩
  rcases hs with (hit | size) | last
  · exact .inl hit
  · exact .inr (le_antisymm hsize size)
  · exact .inr (by omega)

/-- Certify an incumbent using a disjoint-pair check and only the under-budget
stopping frontier. `stop` may depend on the entire history; e.g., take
`fun _ S => k ≤ S.card` for a size cutoff. No assumption on later costs other
than the common floor, and no plan attaining budget `R`, is required. -/
theorem excess_prefix_certificate_optimal {R lb pair_lb frontier_lb : Rat}
    (stop : List (Finset α) → Finset α → Prop)
    (hfloor : ∀ X, F ≤ p.card X) (hn : 3 ≤ (Finset.univ : Finset α).card)
    (hpair : PairLower p F pair_lb)
    (hfrontier : ∀ xs S, Opening p (budgetStop p F R stop) xs S →
      S.card < (Finset.univ : Finset α).card → excessSum p F xs < R →
      stop xs S ∨ S.card = (Finset.univ : Finset α).card - 1 → frontier_lb ≤ excessSum p F xs)
    (hlb : lb ≤ min R (min pair_lb frontier_lb)) (ht : IsValidPlan p t)
    (heq : COut p t = p.card Finset.univ + (((Finset.univ : Finset α).card - 2 : Nat) : Rat) * F + lb) :
    IsOptimalPlan p t := by
  refine ⟨ht, fun u hu => ?_⟩
  rw [heq, (floor_excess_decomposition hfloor hn hu).2.1]
  apply add_le_add_right
  obtain ⟨hR, hbounds⟩ := le_min_iff.mp hlb
  obtain ⟨hpair_lb, hfront_lb⟩ := le_min_iff.mp hbounds
  by_cases htwo : 2 ≤ (cherries u).length
  · exact hpair_lb.trans (disjoint_pair_excess_le hfloor hn hpair hu htwo)
  have hne : (cherries u).length ≠ 0 := by
    intro hzero
    obtain ⟨v, rfl⟩ := (cherries_eq_nil_iff u).mp (List.length_eq_zero_iff.mp hzero)
    simp [← hu.1.2] at hn
  obtain ⟨xs, X, hpath, _, hproper, hs, hle⟩ :=
    one_cherry_stopping_prefix hfloor hn hu (by omega) (budgetStop p F R stop)
  refine le_trans ?_ hle
  rcases le_or_gt R (excessSum p F xs) with hit | below
  · exact hR.trans hit
  · exact hfront_lb.trans (hfrontier xs X hpath hproper below
      (hs.imp_left fun h => h.resolve_left (not_le.mpr below)))

end JoinOrder.ExcessPrefix
