import JoinOrderNext.BottleneckBasic

/-! A deterministic, simultaneous margin theorem. A log box is expressed by exact
rational comparisons, with no computation of logarithms. Independent sampling and
a distributional tail bound are not needed for this part of the transfer. -/

namespace JoinOrder.FixedSmoothed

open Finset QueryGraph Bottleneck AlgebraComplete

variable {V : Type*} [Fintype V] [DecidableEq V] {p : Problem V}
  {α : V → ℤ} {β : Finset V → ℤ} {L B T : ℤ} {t : JoinTree V}

/-- A realized factor in the binary log box around exponent `L*x`. -/
def Box (L B x : ℤ) (y : ℚ) : Prop :=
  (2:ℚ) ^ (L*x - B) ≤ y ∧ y ≤ (2:ℚ) ^ (L*x + B)

/-- Floor-free realized data, with an error bound on each base and query edge. -/
structure Realization (d : Factors p) (α : V → ℤ) (β : Finset V → ℤ) (L B : ℤ) : Prop where
  nonneg : 0 ≤ B
  floor : d.floor = 0
  vertex : ∀ v, Box L B (α v) (d.base v)
  edge : ∀ e ∈ queryEdges p, Box L B (β e) (d.edge e)

/-- A graph-independent bound, valid for cliques as well as forests. -/
def error (n : ℕ) (B : ℤ) : ℤ := ((n:ℤ) + n*n)*B

def threshold (n : ℕ) (L B T : ℤ) : ℚ := (2:ℚ) ^ (L*T + error n B + n)

private theorem productBox {A : Type*} (S : Finset A) (x : A → ℤ) (y : A → ℚ)
    (h : ∀ i ∈ S, Box L B (x i) (y i)) :
    Box L (S.card*B) (∑ i ∈ S, x i) (∏ i ∈ S, y i) := by
  have lo : ∀ i ∈ S, 0 ≤ (2:ℚ)^(L*x i - B) := fun _ _ => zpow_nonneg (by norm_num) _
  have hi := prod_le_prod₀ (fun i hi => (lo i hi).trans (h i hi).1) (fun i hi => (h i hi).2)
  have hl := prod_le_prod₀ lo (fun i hi => (h i hi).1)
  rw [product_dyadic, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hl
  rw [product_dyadic, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hi
  exact ⟨hl,hi⟩

theorem edgeCount (p : Problem V) (S : Finset V) :
    (edgesIn (queryEdges p) S).card ≤ Fintype.card V * Fintype.card V := by
  have h : edgesIn (queryEdges p) S ⊆
      (univ : Finset (V × V)).image (fun xy => ({xy.1,xy.2} : Finset V)) := by
    intro e he
    obtain ⟨x,y,_,_,rfl⟩ := mem_queryEdges.mp (mem_filter.mp he).1
    exact mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩
  simpa using (card_le_card h).trans card_image_le

variable {d : Factors p}

theorem Realization.support (h : Realization d α β L B) (S : Finset V) :
    Box L (error (Fintype.card V) B) (logWeight p α β S) (p.card S) := by
  let E := edgesIn (queryEdges p) S
  have a := productBox S α d.base (fun v _ => h.vertex v)
  have b := productBox E β d.edge (fun e he => h.edge e (mem_filter.mp he).1)
  have hcard : (S.card:ℤ) + E.card ≤ (Fintype.card V:ℤ) + Fintype.card V * Fintype.card V := by
    exact_mod_cast Nat.add_le_add (card_le_univ S) (edgeCount p S)
  have hcut : (S.card:ℤ) * B + E.card * B ≤ error (Fintype.card V) B := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right hcard h.nonneg
  rw [d.card_eq, h.floor, max_eq_right (d.raw_nn _)]
  have nn := zpow_nonneg (by norm_num : (0:ℚ) ≤ 2)
  have lo := mul_le_mul a.1 b.1 (nn _) ((nn _).trans a.1)
  have hi := mul_le_mul a.2 b.2 ((nn _).trans b.1) (nn _)
  rw [← zpow_add₀ (by norm_num : (2:ℚ) ≠ 0)] at lo hi
  unfold Box logWeight
  rw [mul_add]
  exact ⟨le_trans (zpow_le_zpow_right₀ (by norm_num) (by unfold E at *; linarith)) lo,
    le_trans hi (zpow_le_zpow_right₀ (by norm_num) (by unfold E at *; linarith))⟩

private theorem costBound {U : ℚ} (t : JoinTree V)
    (ht : JoinSupports (fun S => p.card S ≤ U) t) : COut p t + U ≤ t.leaves.length * U := by
  induction t with
  | leaf => simp
  | join a b ia ib =>
    obtain ⟨hab,ha,hb⟩ := ht
    rw [COut_join, JoinTree.leaves_join, List.length_append, Nat.cast_add, add_mul]
    linarith [ia ha, ib hb]

/-- A common rational threshold strictly separates *every* feasible plan from
*every* violating plan. Thus an optimal noisy plan recovers an original certificate. -/
theorem margin (h : Realization d α β L B)
    (scale : 2 * error (Fintype.card V) B + Fintype.card V < L)
    (ht : IsValidPlan p t) (T : ℤ) :
    (Within (logWeight p α β) T t → COut p t < threshold (Fintype.card V) L B T) ∧
    (¬Within (logWeight p α β) T t → threshold (Fintype.card V) L B T < COut p t) := by
  let n := Fintype.card V
  let D := error n B
  have hD : 0 ≤ D := mul_nonneg (by positivity) h.nonneg
  change 2 * D + ↑n < L at scale
  have hL : 0 ≤ L := by omega
  have up : ∀ s, Within (logWeight p α β) T s →
      JoinSupports (fun S => p.card S ≤ (2:ℚ)^(L*T + D)) s := by
    intro s
    induction s with
    | leaf => exact fun _ => trivial
    | join a b ia ib =>
      rintro ⟨hab,ha,hb⟩
      rw [JoinTree.leafSet_join] at hab
      exact ⟨(h.support _).2.trans (zpow_le_zpow_right₀ (by norm_num)
        (add_le_add_left (mul_le_mul_of_nonneg_left hab hL) D)), ia ha, ib hb⟩
  constructor
  · intro yes
    have hn : t.leaves.length = n := by
      rw [← List.toFinset_card_of_nodup ht.1.1]
      change t.leafSet.card = n
      rw [ht.1.2, card_univ]
    have hnlt : (n : ℚ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
    have hp := zpow_pos (by norm_num : (0:ℚ) < 2) (L*T+D)
    have b := costBound t (up t yes)
    rw [hn] at b
    change COut p t < (2:ℚ)^(L*T+D+(n:ℤ))
    rw [zpow_add₀ (by norm_num : (2:ℚ) ≠ 0), zpow_natCast, mul_comm]
    exact lt_of_le_of_lt (by linarith : COut p t ≤ (n:ℚ)*2^(L*T+D))
      (mul_lt_mul_of_pos_right hnlt hp)
  · intro no
    obtain ⟨a,b,hs,hb⟩ := not_within_gap no
    have hg := mul_le_mul_of_nonneg_left hb hL
    rw [mul_add, mul_one] at hg
    have lo := (h.support (JoinTree.join a b).leafSet).1
    have gt : threshold n L B T < p.card (JoinTree.join a b).leafSet := by
      refine lt_of_lt_of_le ((zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℚ) < 2)).mpr ?_) lo
      change L*T + D + (n:ℤ) < L * logWeight p α β (JoinTree.join a b).leafSet - D
      omega
    apply gt.trans_le
    apply le_trans _ (subtree_cost_le d.card_nn hs)
    rw [JoinTree.leafSet_join, COut_join]
    linarith [costNonneg p d.card_nn a, costNonneg p d.card_nn b]

theorem recover (h : Realization d α β L B)
    (scale : 2 * error (Fintype.card V) B + Fintype.card V < L)
    (opt : IsOptimalPlan p t) (T : ℤ) :
    (∃ s, IsValidPlan p s ∧ Within (logWeight p α β) T s) ↔ Within (logWeight p α β) T t := by
  constructor
  · rintro ⟨s,hs,hy⟩
    by_contra hn
    exact (margin h scale opt.1 T).2 hn |>.not_ge
      ((opt.2 s hs).trans ((margin h scale hs T).1 hy).le)
  · exact fun ht => ⟨t,opt.1,ht⟩

/-- The gap gives a strict decision threshold on the attained optimum itself. -/
theorem optimum (h : Realization d α β L B)
    (scale : 2 * error (Fintype.card V) B + Fintype.card V < L)
    (opt : IsOptimalPlan p t) (T : ℤ) :
    let yes := ∃ s, IsValidPlan p s ∧ Within (logWeight p α β) T s
    let cap := threshold (Fintype.card V) L B T
    (yes → COut p t < cap) ∧ (¬yes → cap < COut p t) := by
  have e := recover h scale opt T
  exact ⟨fun hy => (margin h scale opt.1 T).1 (e.mp hy),
    fun hn => (margin h scale opt.1 T).2 (mt e.mpr hn)⟩

end JoinOrder.FixedSmoothed
