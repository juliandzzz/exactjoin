import JoinOrderNext.Wave13.SIP

/-!
# The two-color path: sharpness of the left-deep approximation factor (Z79)

Two adjacent middle tables have `N` copies of each color; every other table has
one. Equality of colors propagates along the path. Large connected prefixes force
both heavy tables to participate, whereas a single cut separates them until the root.
-/

namespace JoinOrder.Wave16.TwoColor

open Finset SimpleGraph QueryGraph JoinTree Wave13

variable {n : ℕ}

/-- Zero-based endpoints of the middle edge, with the smaller half on the left. -/
def left (hn : 2 ≤ n) : Fin n := ⟨n / 2 - 1, by omega⟩

def right (hn : 2 ≤ n) : Fin n := ⟨n / 2, by omega⟩

def heavy (hn : 2 ≤ n) : Finset (Fin n) := {left hn, right hn}

def copies (hn : 2 ≤ n) (N : ℕ) (v : Fin n) : ℕ := if v ∈ heavy hn then N else 1

/-- A row ID consists of a color and a private copy index. Both incident keys
read the same color. -/
def database (hn : 2 ≤ n) (N : ℕ) :
    SIP.Database (pathGraph n) (fun v => Bool × Fin (copies hn N v)) Bool where
  table _ := univ
  key := fun _ _ _ r => r.val.1

variable {hn : 2 ≤ n} {N : ℕ} {S : Finset (Fin n)} {t : JoinTree (Fin n)}

private def assign (c : Bool) (f : ∀ v : S, Fin (copies hn N v)) :
    (database hn N).Answer S :=
  ⟨fun v hv => ⟨(c, f ⟨v, hv⟩), mem_univ _⟩, fun _ _ _ _ _ => rfl⟩

/-- Every stored row extends to a full answer before any semijoin. -/
theorem noDangling (hn : 2 ≤ n) (hN : 1 ≤ N) : (database hn N).NoDangling := by
  intro v r
  let f (u : Fin n) : Fin (copies hn N u) := ⟨0, by unfold copies; split <;> omega⟩
  refine ⟨assign r.val.1 (fun u => Function.update f v r.val.2 u.val), ?_⟩
  apply Subtype.ext
  change (r.val.1, Function.update f v r.val.2 v) = r.val
  simp

private theorem constant_of_adj {V α : Type*} {G : SimpleGraph V} (hc : G.Connected)
    (f : V → α) (step : ∀ ⦃u v⦄, G.Adj u v → f u = f v) (u v : V) : f u = f v := by
  obtain ⟨w⟩ := hc.preconnected u v
  induction w with
  | nil => rfl
  | cons h _ ih => exact (step h).trans ih

/-- Exact cardinality on every nonempty connected support, counting row IDs. -/
theorem interval_card (hn : 2 ≤ n) (N : ℕ) (hc : SIP.Connected (pathGraph n) S) :
    (database hn N).card S = 2 * N ^ (S ∩ heavy hn).card := by
  obtain ⟨a⟩ := hc.nonempty
  let e : (database hn N).Answer S ≃ Bool × (∀ v : S, Fin (copies hn N v)) :=
    { toFun := fun x => ((x.val a.val a.property).val.1, fun v => (x.val v.val v.property).val.2)
      invFun := fun y => assign y.1 y.2
      left_inv := by
        intro x
        refine Subtype.ext (funext fun v => funext fun hv => Subtype.ext (Prod.ext ?_ rfl))
        exact constant_of_adj hc (fun u => (x.val u.val u.property).val.1)
          (fun u w h => x.property u.property w.property h) a ⟨v, hv⟩
      right_inv := fun _ => rfl }
  rw [SIP.Database.card, Nat.card_congr e, Nat.card_prod, Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, Fintype.card_bool, Fintype.card_fin]
  rw [prod_coe_sort S (copies hn N)]
  unfold copies
  rw [← prod_filter (fun v => v ∈ heavy hn) (fun _ => N), filter_mem_eq_inter, prod_const]

private theorem connected_on (h : On (database hn N).problem S t) :
    SIP.Connected (pathGraph n) S := by
  have hc := TreeCuts.connectedOn ⟨t, h⟩
  rw [AlgebraComplete.Connected, SIP.Database.queryGraph_problem] at hc
  exact hc

/-- A connected support missing a vertex stays on one side of it. -/
private theorem side_bound (hc : SIP.Connected (pathGraph n) S) {z : Fin n} (hz : z ∉ S) :
    S.card ≤ z.val ∨ S.card ≤ n - 1 - z.val := by
  obtain ⟨a⟩ := hc.nonempty
  have same (v : Fin n) (hv : v ∈ S) : a.val < z ↔ v < z := by
    apply Iff.of_eq
    refine constant_of_adj hc (fun u => u.val < z) ?_ a ⟨v, hv⟩
    intro x y he
    have e := pathGraph_adj.mp (show (pathGraph n).Adj x.val y.val from he)
    have hx : x.val ≠ z := fun h => hz (h ▸ x.property)
    have hy : y.val ≠ z := fun h => hz (h ▸ y.property)
    exact propext (by omega)
  by_cases ha : a.val < z
  · left
    rw [← Fin.card_Iio z]
    exact card_le_card fun v hv => mem_Iio.mpr ((same v hv).mp ha)
  · right
    rw [← Fin.card_Ioi z]
    apply card_le_card
    intro v hv
    exact mem_Ioi.mpr (lt_of_le_of_ne (le_of_not_gt (mt (same v hv).mpr ha))
      (fun h => hz (h.symm ▸ hv)))

private theorem middle_adj (hn : 2 ≤ n) : (pathGraph n).Adj (left hn) (right hn) := by
  apply pathGraph_adj.mpr
  left
  change n / 2 - 1 + 1 = n / 2
  omega

private theorem large_card (hc : SIP.Connected (pathGraph n) S) (hs : n - n / 2 < S.card)
    (hn : 2 ≤ n) (N : ℕ) : (database hn N).problem.card S = 2 * (N : ℚ) ^ 2 := by
  have all : heavy hn ⊆ S := by
    intro v hv
    by_contra h
    have side := side_bound hc h
    simp only [heavy, mem_insert, mem_singleton, left, right] at hv
    rcases hv with rfl | rfl <;> simp only at side <;> omega
  have ne := (middle_adj hn).ne
  change ((database hn N).card S : ℚ) = _
  rw [interval_card hn N hc, inter_eq_right.mpr all, heavy, card_pair ne]
  push_cast
  rfl

private theorem nonneg (hn : 2 ≤ n) (N : ℕ) (t : JoinTree (Fin n)) :
    0 ≤ COut (database hn N).problem t :=
  costNonneg _ (fun S => Nat.cast_nonneg ((database hn N).card S)) t

/-- On a left-deep spine, every size above `⌈n/2⌉` is charged at the full
answer size. Child order is immaterial: we only exclude bushy nodes. -/
private theorem prefix_lower (ht : On (database hn N).problem S t) (hd : ¬ IsBushy t) :
    ((S.card - (n - n / 2) : ℕ) : ℚ) * (2 * (N : ℚ) ^ 2) ≤ COut (database hn N).problem t := by
  induction t generalizing S with
  | leaf a => simp [← ht.1, Nat.sub_eq_zero_of_le (show 1 ≤ n - n / 2 by omega)]
  | join l r il ir =>
    by_cases hs : S.card ≤ n - n / 2
    · rw [Nat.sub_eq_zero_of_le hs, Nat.cast_zero, zero_mul]
      exact nonneg hn N _
    obtain ⟨hl, hr, cut⟩ := joinChildren ht
    have he := (legalCard cut).1
    have one : l.leafSet.card = 1 ∨ r.leafSet.card = 1 := by
      cases l with
      | leaf => simp
      | join =>
        cases r with
        | leaf => simp
        | join => exact (hd (.inl ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩)).elim
    rw [COut_join, cut.1, large_card (connected_on ht) (lt_of_not_ge hs) hn N]
    rcases one with h | h
    · have eq : S.card - (n - n / 2) = r.leafSet.card - (n - n / 2) + 1 := by omega
      rw [eq, Nat.cast_add, Nat.cast_one]
      linarith only [ir hr (fun b => hd (.inr (.inr b))), nonneg hn N l]
    · have eq : S.card - (n - n / 2) = l.leafSet.card - (n - n / 2) + 1 := by omega
      rw [eq, Nat.cast_add, Nat.cast_one]
      linarith only [il hl (fun b => hd (.inr (.inl b))), nonneg hn N r]

/-- All valid left-deep plans, even allowing arbitrary swaps along the spine. -/
theorem leftDeep_lower (ht : IsValidPlan (database hn N).problem t) (hd : ¬ IsBushy t) :
    ((n / 2 : ℕ) : ℚ) * (2 * (N : ℚ) ^ 2) ≤ COut (database hn N).problem t := by
  have h := prefix_lower (on_univ_iff_valid.mpr ht) hd
  rw [card_univ, Fintype.card_fin, show n - (n - n / 2) = n / 2 by omega] at h
  exact h

/-- In particular, the lower bound applies to the oriented caterpillars of
`TreeApprox`, whose added leaves are always right operands. -/
theorem caterpillar_not_bushy {V : Type*} (a : V) (xs : List V) :
    ¬ IsBushy (caterpillar (.leaf a) xs) := by
  suffices ∀ u : JoinTree V, ¬ IsBushy u → ¬ IsBushy (caterpillar u xs) from
    this (.leaf a) (by simp [IsBushy])
  induction xs with
  | nil => exact fun _ h => h
  | cons v vs ih =>
    intro u hu
    rw [caterpillar_cons]
    apply ih
    simp [IsBushy, hu]

/-- If one heavy vertex is absent, every charge in the subtree is at most `2N`. -/
private theorem side_cost (hN : 1 ≤ N) (ht : On (database hn N).problem S t)
    {z : Fin n} (hz : z ∈ heavy hn) (miss : z ∉ S) :
    COut (database hn N).problem t ≤ ((S.card : ℚ) - 1) * (2 * N) := by
  induction t generalizing S with
  | leaf => simp [← ht.1]
  | join l r il ir =>
    obtain ⟨hl, hr, cut⟩ := joinChildren ht
    have leftCost := il hl (fun h => miss (cut.1 ▸ mem_union_left _ h))
    have rightCost := ir hr (fun h => miss (cut.1 ▸ mem_union_right _ h))
    have small : (S ∩ heavy hn).card < (heavy hn).card :=
      card_lt_card ⟨inter_subset_right, fun h => miss (mem_inter.mp (h hz)).1⟩
    rw [heavy, card_pair (middle_adj hn).ne] at small
    have root : (database hn N).problem.card S ≤ 2 * (N : ℚ) := by
      change ((database hn N).card S : ℚ) ≤ _
      rw [interval_card hn N (connected_on ht)]
      have h := Nat.pow_le_pow_right hN (Nat.le_of_lt_succ small)
      rw [pow_one] at h
      exact_mod_cast Nat.mul_le_mul_left 2 h
    rw [COut_join, cut.1, (legalCard cut).1, Nat.cast_add]
    linarith only [leftCost, rightCost, root]

/-- A legal root split across the heavy edge, with the root charge included. -/
theorem exists_split (hn : 2 ≤ n) (hN : 1 ≤ N) :
    ∃ l r, IsValidPlan (database hn N).problem (.join l r) ∧
      left hn ∈ l.leafSet ∧ right hn ∈ r.leafSet ∧
      COut (database hn N).problem (.join l r) ≤ 2 * (N : ℚ) ^ 2 + 2 * (n - 2 : ℚ) * N := by
  have whole : AlgebraComplete.Connected (database hn N).problem univ := by
    rw [AlgebraComplete.Connected, SIP.Database.queryGraph_problem, coe_univ]
    exact (induceUnivIso _).connected_iff.mpr (connected_pathGraph.mpr (by omega))
  have pair : TreeCuts.Cut (database hn N).problem {left hn} {right hn} (left hn) (right hn) :=
    ⟨⟨.leaf _, rfl, by simp, trivial⟩, ⟨.leaf _, rfl, by simp, trivial⟩,
      by simpa using (middle_adj hn).ne, by simp, by simp, Or.inl (middle_adj hn)⟩
  obtain ⟨A, B, cover, cut, _, _⟩ := pair.extend whole (subset_univ _)
  obtain ⟨l, hl⟩ := cut.left
  obtain ⟨r, hr⟩ := cut.right
  have valid := glue cut.legal hl hr
  rw [cover] at valid
  refine ⟨l, r, on_univ_iff_valid.mp valid, hl.1.symm ▸ cut.fst, hr.1.symm ▸ cut.snd, ?_⟩
  have hL := side_cost hN hl (z := right hn) (by simp [heavy])
    (disjoint_left.mp cut.dis.symm cut.snd)
  have hR := side_cost hN hr (z := left hn) (by simp [heavy])
    (disjoint_left.mp cut.dis cut.fst)
  have root := large_card (connected_on valid) (by simp; omega) hn N
  have count := (legalCard cut.legal).1
  rw [cover, card_univ, Fintype.card_fin] at count
  have size : (n : ℚ) = (A.card : ℚ) + B.card := by exact_mod_cast count
  rw [COut_join, hl.1, hr.1, cover, root, size]
  linarith only [hL, hR]

/-- Costs are natural answer counts, so the nonempty set of valid costs has a
minimum without enumerating trees. -/
private theorem optimum (ht : IsValidPlan (database hn N).problem t) :
    ∃ s, IsOptimalPlan (database hn N).problem s := by
  classical
  let p := (database hn N).problem
  have integral (u : JoinTree (Fin n)) : ∃ k : ℕ, COut p u = k := by
    induction u with
    | leaf => exact ⟨0, by simp⟩
    | join l r il ir =>
      obtain ⟨a, ha⟩ := il
      obtain ⟨b, hb⟩ := ir
      refine ⟨(database hn N).card (l.leafSet ∪ r.leafSet) + a + b, ?_⟩
      rw [COut_join, ha, hb, Nat.cast_add, Nat.cast_add]
      rfl
  obtain ⟨k, hk⟩ := integral t
  have ex : ∃ m : ℕ, ∃ u, IsValidPlan p u ∧ COut p u = m := ⟨k, t, ht, hk⟩
  obtain ⟨s, hs, he⟩ := Nat.find_spec ex
  refine ⟨s, hs, fun u hu => ?_⟩
  obtain ⟨m, hm⟩ := integral u
  change COut p s ≤ COut p u
  rw [he, hm]
  exact Nat.cast_le.mpr (Nat.find_min' ex ⟨u, hu, hm⟩)

/-- No rational factor below `⌊n/2⌋` suffices, even against an actual optimum
on a reduced two-color path. The factor need not be attained at any finite `N`. -/
theorem no_smaller_factor (hn : 2 ≤ n) {q : ℚ} (hq : q < ((n / 2 : ℕ) : ℚ)) :
    ∃ N : ℕ, 1 ≤ N ∧ (database hn N).NoDangling ∧
      ∃ s, IsOptimalPlan (database hn N).problem s ∧
        ∀ u, IsValidPlan (database hn N).problem u → ¬ IsBushy u →
          q * COut (database hn N).problem s < COut (database hn N).problem u := by
  let r : ℚ := (n / 2 : ℕ)
  let c := max q 0
  have gap : 0 < r - c := sub_pos.mpr (max_lt hq (Nat.cast_pos.mpr (by omega)))
  let threshold := c * (n - 2 : ℚ) / (r - c)
  let N := threshold.num.natAbs + 1
  have one : 1 ≤ N := Nat.succ_pos _
  have npos : (0 : ℚ) < N := Nat.cast_pos.mpr one
  have big : threshold < (N : ℚ) := by
    have num : (threshold.num : ℚ) < N := by
      exact_mod_cast (show threshold.num < (N : ℤ) by unfold N; omega)
    have den : (1 : ℚ) ≤ threshold.den := by exact_mod_cast threshold.den_pos
    calc
      threshold = (threshold.num : ℚ) / threshold.den := (Rat.num_div_den _).symm
      _ < N := (div_lt_iff₀ (lt_of_lt_of_le zero_lt_one den)).mpr
        (num.trans_le (le_mul_of_one_le_right npos.le den))
  have strict := mul_lt_mul_of_pos_right ((div_lt_iff₀ gap).mp big) npos
  obtain ⟨l, a, hv, _, _, bound⟩ := exists_split hn one
  obtain ⟨s, hs⟩ := optimum hv
  refine ⟨N, one, noDangling hn one, s, hs, fun u hu hd => ?_⟩
  calc
    q * COut (database hn N).problem s
        ≤ c * COut (database hn N).problem s :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (nonneg hn N s)
    _ ≤ c * (2 * (N : ℚ) ^ 2 + 2 * (n - 2 : ℚ) * N) :=
          mul_le_mul_of_nonneg_left ((hs.2 _ hv).trans bound) (le_max_right _ _)
    _ < r * (2 * (N : ℚ) ^ 2) := by linarith only [strict]
    _ ≤ COut (database hn N).problem u := leftDeep_lower hu hd

end JoinOrder.Wave16.TwoColor
