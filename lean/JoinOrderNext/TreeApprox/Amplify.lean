import JoinOrderNext.BottleneckHardness
import JoinOrderNext.TreeCuts

/-!
Amplify the integer bottleneck gap into a gap for the sum of all internal
output charges. The gauge adds `M` to vertex logs and subtracts `M` from edge
logs: every connected support, not only the full tree, receives one copy of `M`.
This is a numerical reduction, not a formalization of complexity classes.
-/

namespace JoinOrder.TreeApprox

open Finset QueryGraph Bottleneck

variable {V : Type*} [Fintype V] [DecidableEq V] {d : TreeData V} {B : ℚ} {M k : ℤ}
  {S : Finset V} {t : JoinTree V}

/-- Keep the very same query and change only the rational factors. -/
noncomputable def amplified (d : TreeData V) (B : ℚ) (M : ℤ) : Problem V where
  Adj := d.problem.Adj
  card S := (∏ x ∈ S, B ^ (M + d.base x)) *
    ∏ e ∈ edgesIn (queryEdges d.problem) S, B ^ (d.edgeLog e - M)

theorem amplified_valid : IsValidPlan (amplified d B M) t ↔ IsValidPlan d.problem t :=
  TreeCuts.valid_iff (p := amplified d B M) (q := d.problem) rfl t

private theorem amplified_pos (d : TreeData V) (hB : 1 < B) (M : ℤ) (S : Finset V) :
    0 < (amplified d B M).card S := by
  have h := zero_lt_one.trans hB
  exact mul_pos (prod_pos fun _ _ => zpow_pos h _) (prod_pos fun _ _ => zpow_pos h _)

/-- The factorization on all supports is floor-free, including disconnected sets. -/
noncomputable def amplifiedFactors (d : TreeData V) (hB : 1 < B) (M : ℤ) :
    AlgebraComplete.Factors (amplified d B M) where
  base x := B ^ (M + d.base x)
  edge e := B ^ (d.edgeLog e - M)
  floor := 0
  base_nn _ := (zpow_pos (zero_lt_one.trans hB) _).le
  edge_nn _ _ := (zpow_pos (zero_lt_one.trans hB) _).le
  floor_nn := le_rfl
  formula S := (max_eq_right (amplified_pos d hB M S).le).symm

private theorem product_pow {α : Type*} (X : Finset α) (f : α → ℤ) (hb : B ≠ 0) :
    (∏ x ∈ X, B ^ f x) = B ^ ∑ x ∈ X, f x := by
  classical
  induction X using Finset.induction_on with
  | empty => simp
  | @insert x X hx ih => rw [prod_insert hx, sum_insert hx, ih, zpow_add₀ hb]

/-- The exponent may be negative; the price is exact in `ℚ`. -/
theorem amplified_card (hB : 1 < B) (M : ℤ) (hc : AlgebraComplete.Connected d.problem S) :
    (amplified d B M).card S = B ^ (M + d.weight S) := by
  have hb := (zero_lt_one.trans hB).ne'
  change (∏ x ∈ S, B ^ (M + d.base x)) *
    (∏ e ∈ edgesIn (queryEdges d.problem) S, B ^ (d.edgeLog e - M)) = _
  rw [product_pow _ _ hb, product_pow _ _ hb, ← zpow_add₀ hb]
  congr 1
  rw [← d.logWeight_eq, logWeight, sum_add_distrib, sum_sub_distrib, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, ← FixedSmoothedRange.support_edges d.isTree.isAcyclic hc,
    Nat.cast_add, Nat.cast_one]
  ring

/-- Every internal output, including the root, has log at most `k` before shifting. -/
theorem amplified_upper (hB : 1 < B) (M : ℤ) (ht : On d.problem S t)
    (hw : Within d.weight k t) :
    COut (amplified d B M) t ≤ ((S.card : ℚ) - 1) * B ^ (M + k) := by
  induction t generalizing S with
  | leaf a => simp [← ht.1]
  | join l r il ir =>
    obtain ⟨hl, hr, hc⟩ := joinChildren ht
    have left := il hl hw.2.1
    have right := ir hr hw.2.2
    have root : (amplified d B M).card (l.leafSet ∪ r.leafSet) ≤ B ^ (M + k) := by
      rw [← JoinTree.leafSet_join, amplified_card hB M (connected_support ht.2.1 ht.2.2)]
      exact zpow_le_zpow_right₀ hB.le (add_le_add_right hw.1 _)
    rw [COut_join, (legalCard hc).1, Nat.cast_add]
    linarith

/-- Failure of the cap forces a whole extra power at a single charged join. -/
theorem amplified_lower (hB : 1 < B) (M : ℤ) (ht : IsValidPlan d.problem t)
    (hw : ¬ Within d.weight k t) :
    B ^ (M + k + 1) ≤ COut (amplified d B M) t := by
  obtain ⟨l, r, hsub, hlog⟩ := not_within_gap hw
  have hc := connected_support (subtree_nodup hsub ht.1.1) (subtree_noCrossProducts hsub ht.2)
  have hn := (amplifiedFactors d hB M).card_nn
  refine le_trans ?_ (subtree_cost_le hn hsub)
  rw [COut_join, ← JoinTree.leafSet_join, amplified_card hB M hc, add_assoc M]
  exact (zpow_le_zpow_right₀ hB.le (add_le_add_right hlog M)).trans
    ((le_add_of_nonneg_right (costNonneg _ hn l)).trans
      (le_add_of_nonneg_right (costNonneg _ hn r)))

/-- A gap for actual valid plans, with strict separation after the proposed
approximation ratio `ρ`. `L` is the shifted YES cap. -/
structure PowerGap (P : Prop) (p : Problem V) (B : ℚ) (L : ℤ) (ρ : ℚ) : Prop where
  tree : (queryGraph p).IsTree
  factors : ∃ f : AlgebraComplete.Factors p, f.floor = 0 ∧
    (∀ x, 1 < f.base x) ∧ (∀ e ∈ queryEdges p, 0 < f.edge e ∧ f.edge e < 1)
  yes : P → ∃ t, IsValidPlan p t ∧ COut p t ≤ ((Fintype.card V : ℚ) - 1) * B ^ L
  no : ¬ P → ∀ t, IsValidPlan p t → B ^ (L + 1) ≤ COut p t
  separation : ρ * (((Fintype.card V : ℚ) - 1) * B ^ L) < B ^ (L + 1)

/-- An approximate feasible output would decide the predicate by one strict comparison. -/
theorem PowerGap.separates {P : Prop} {p : Problem V} {ρ : ℚ} (h : PowerGap P p B k ρ)
    (hρ : 0 ≤ ρ) (ht : IsValidPlan p t)
    (approx : ∀ u, IsValidPlan p u → COut p t ≤ ρ * COut p u) :
    P ↔ COut p t < B ^ (k + 1) := by
  constructor
  · intro hp
    obtain ⟨u, hu, hle⟩ := h.yes hp
    exact (approx u hu).trans_lt ((mul_le_mul_of_nonneg_left hle hρ).trans_lt h.separation)
  · intro hlt
    by_contra hn
    exact hlt.not_ge (h.no hn t ht)

/-- Amplification for any integer cap on a parent-map tree. The shift need only
make every vertex exponent positive and every edge exponent negative. -/
theorem amplify_gap {P : Prop} {ρ : ℚ}
    (gap : P ↔ ∃ t, IsValidPlan d.problem t ∧ Within d.weight k t)
    (hB : 1 < B) (hM : ∀ x, -M < d.base x ∧ d.q x - d.base x < M)
    (hρ : ρ * ((Fintype.card V : ℚ) - 1) < B) :
    PowerGap P (amplified d B M) B (M + k) ρ := by
  refine ⟨d.isTree, ⟨amplifiedFactors d hB M, rfl, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x
    have := (hM x).1
    change 1 < B ^ (M + d.base x)
    simpa only [zpow_zero] using zpow_lt_zpow_right₀ hB (show 0 < M + d.base x by omega)
  · intro e he
    obtain ⟨x, hx, rfl⟩ := (d.mem_queryEdges_iff e).mp he
    change 0 < B ^ (d.edgeLog {x, d.parent x} - M) ∧ B ^ (d.edgeLog {x, d.parent x} - M) < 1
    rw [d.edgeLog_eq x hx]
    refine ⟨zpow_pos (zero_lt_one.trans hB) _, ?_⟩
    simpa only [zpow_zero] using zpow_lt_zpow_right₀ hB (sub_neg.mpr (hM x).2)
  · intro hp
    obtain ⟨t, ht, hw⟩ := gap.mp hp
    refine ⟨t, amplified_valid.mpr ht, ?_⟩
    simpa only [card_univ] using amplified_upper hB M (on_univ_iff_valid.mpr ht) hw
  · intro hn t ht
    have hv := amplified_valid.mp ht
    exact amplified_lower hB M hv (fun hw => hn (gap.mpr ⟨t, hv, hw⟩))
  · rw [← mul_assoc, zpow_add₀ (zero_lt_one.trans hB).ne' (M + k) 1, zpow_one,
      mul_comm (B ^ (M + k))]
    exact mul_lt_mul_of_pos_right hρ (zpow_pos (zero_lt_one.trans hB) _)

private theorem scale_gap {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    (2 : ℚ) ^ (n ^ d) * ((n : ℚ) - 1) < 2 ^ (n ^ (d + 1)) := by
  have hsmall : (n : ℚ) - 1 < 2 ^ n := by
    apply lt_trans (sub_lt_self _ zero_lt_one)
    exact_mod_cast (Nat.lt_two_pow_self (n := n))
  calc
    _ < (2 : ℚ) ^ (n ^ d) * 2 ^ n := mul_lt_mul_of_pos_left hsmall (by positivity)
    _ = (2 : ℚ) ^ (n ^ d + n) := (pow_add _ _ _).symm
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      rw [pow_succ]
      nlinarith [Nat.le_self_pow (by omega : d ≠ 0) n]

/-- `path = false` is the radius-three gadget and `true` is the arm-13 spider.
The same exponent scale gives strict separation by `2^(n^d)` on both families. -/
theorem x3c_power_gap {m r d : ℕ} (I : X3C m r) (path : Bool) (hd : 1 ≤ d) :
    let n := Fintype.card (X3C.Vertex m)
    let B := (2 : ℚ) ^ (n ^ (d + 1))
    let M := 11 * (m : ℤ) + 8
    PowerGap (∃ A, I.Cover A) (amplified (I.gadget path) B M) B M (2 ^ (n ^ d)) := by
  intro n B M
  have hn : 2 ≤ n := by unfold n; rw [X3C.size]; omega
  have hB : 1 < B := one_lt_pow₀ (by norm_num) (by positivity)
  have hM : ∀ x, -M < (I.gadget path).base x ∧
      (I.gadget path).q x - (I.gadget path).base x < M := by
    intro x
    obtain ⟨hv, he⟩ := I.weight_bound x
    change -M < I.base x ∧ I.inc x - I.base x < M
    unfold M
    rw [abs_le] at hv he
    omega
  simpa only [add_zero] using amplify_gap (I.reduction path).decision hB hM (scale_gap hn hd)

/-- On the longer, bounded-log spider the same argument gives a polynomial gap
with a constant shift. The logs before shifting lie in `[0, 2]` on vertices and
`[-3, 0]` on edges (`Unary.tree_bounded`). -/
theorem x3c_unary_gap {m r : ℕ} (I : X3C m r) (d : ℕ) :
    let n := Fintype.card (Unary.Vertex I 1)
    let B := (n : ℚ) ^ (d + 2)
    PowerGap (∃ A, I.Cover A) (amplified (Unary.tree I 1) B 4) B 4 ((n : ℚ) ^ d) := by
  intro n B
  have hn : 1 < (n : ℚ) := by
    have := I.hr
    have h : 1 < n := by unfold n; rw [Unary.card_vertex]; omega
    exact_mod_cast h
  have hB : 1 < B := one_lt_pow₀ hn (by omega)
  have hM : ∀ x, -4 < (Unary.tree I 1).base x ∧
      (Unary.tree I 1).q x - (Unary.tree I 1).base x < 4 := by
    intro x
    have := Unary.tree_bounded I (by decide : 0 < 1) x
    omega
  have hs : (n : ℚ) ^ d * ((n : ℚ) - 1) < B := by
    unfold B
    rw [pow_add]
    exact mul_lt_mul_of_pos_left (by nlinarith) (pow_pos (zero_lt_one.trans hn) _)
  simpa only [add_zero] using amplify_gap (Unary.reduction I (by decide : 0 < 1)).decision hB hM hs

end JoinOrder.TreeApprox
