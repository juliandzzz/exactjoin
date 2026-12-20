import JoinOrder.Hardness

/-! Algebraic lemmas for the strong hardness reduction. Threshold `t` represents level `t+1`. -/

namespace JoinOrder.StrongHardness

open Finset

def suffixCount (zs : List ℕ) (t : ℕ) : ℕ :=
  (zs.filter (fun z => t < z)).length

/-- Twice the triangular potential, without rounding or division. -/
def twiceF (W : ℕ) (c : ℕ → ℕ) : ℕ :=
  ∑ t ∈ range W, c t * (c t + 1)

/-- Ordered spine cost, including the final join. Indices start at zero. -/
def spineCost (zs : List ℕ) : ℕ :=
  ∑ i ∈ range zs.length, (zs.length - i) * zs[i]?.getD 0

private theorem spineCost_cons (x : ℕ) (xs : List ℕ) :
    spineCost (x :: xs) = (xs.length + 1) * x + spineCost xs := by
  unfold spineCost
  rw [List.length_cons, sum_range_succ']
  simp [add_comm]

/-- At every level below the minimum job, the whole tail contributes. -/
theorem orderedSpine_twiceF (W : ℕ) (zs : List ℕ) (hs : zs.Pairwise (· ≤ ·))
    (hb : ∀ z ∈ zs, z ≤ W) : 2 * spineCost zs = twiceF W (suffixCount zs) := by
  induction zs with
  | nil => simp [spineCost, twiceF, suffixCount]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hs
    have hxW := hb x (by simp)
    have hfilter : (range W).filter (· < x) = range x := by
      ext t
      simp only [mem_filter, mem_range]
      exact and_iff_right_of_imp (fun h => h.trans_le hxW)
    rw [spineCost_cons, mul_add, ih hxs (fun z hz => hb z (by simp [hz]))]
    have hsum : 2 * ((xs.length + 1) * x) =
        ∑ t ∈ range W, if t < x then 2 * (xs.length + 1) else 0 := by
      rw [← sum_filter, hfilter, sum_const, card_range, smul_eq_mul]
      ring
    rw [hsum, twiceF, twiceF, ← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    by_cases h : t < x
    · have htail : xs.filter (fun z => t < z) = xs := by
        apply List.filter_eq_self.mpr
        exact fun z hz => decide_eq_true (h.trans_le (hx z hz))
      simp [suffixCount, h, htail]
      ring
    · simp [suffixCount, h]

theorem orderedSpine_cost (W : ℕ) (zs : List ℕ) (hs : zs.Pairwise (· ≤ ·))
    (hb : ∀ z ∈ zs, z ≤ W) :
    spineCost zs = ∑ t ∈ range W, suffixCount zs t * (suffixCount zs t + 1) / 2 := by
  apply Nat.mul_left_cancel (show 0 < 2 by decide)
  rw [orderedSpine_twiceF W zs hs hb, mul_sum]
  exact sum_congr rfl fun _ _ => (Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one _)).symm

/-- The linear term and exact nonnegative square remainder for arbitrary counts. -/
theorem twiceF_sub (W : ℕ) (c d : ℕ → ℕ) :
    (twiceF W c : ℤ) - twiceF W d =
      (∑ t ∈ range W, (2 * (d t : ℤ) + 1) * ((c t : ℤ) - d t)) +
      ∑ t ∈ range W, ((c t : ℤ) - d t) ^ 2 := by
  unfold twiceF
  push_cast
  rw [← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  ring

section Ports

variable {R : Type*}

/-- Sum of `s - subtree size` at all internal nodes, measured in leaves. -/
def portCost (s : ℤ) : JoinTree R → ℤ
  | .leaf _ => 0
  | .join l r => s - ((l.join r).leaves.length : ℤ) + portCost s l + portCost s r

private theorem leaves_pos (t : JoinTree R) : 1 ≤ (t.leaves.length : ℤ) := by
  induction t with
  | leaf => simp
  | join l r hl hr => simp; omega

-- Holding the ambient size fixed lets both subtrees use the same induction hypothesis.
private theorem portCost_aux (s : ℤ) (t : JoinTree R) :
    let n : ℤ := t.leaves.length
    (n - 1) * (2 * s - n - 2) ≤ 2 * portCost s t := by
  induction t with
  | leaf => simp [portCost]
  | join l r hl hr =>
    have h := mul_nonneg (sub_nonneg.mpr (leaves_pos l)) (sub_nonneg.mpr (leaves_pos r))
    simp only [portCost, JoinTree.leaves_join, List.length_append, Nat.cast_add]
    dsimp only at hl hr
    linarith

theorem portCost_lower (t : JoinTree R) :
    let s : ℤ := t.leaves.length
    (s - 1) * (s - 2) ≤ 2 * portCost s t := by
  dsimp only
  convert portCost_aux t.leaves.length t using 1
  ring

private theorem caterpillar_aux (s : ℤ) (x : R) (xs : List R) :
    let t := JoinTree.caterpillar (.leaf x) xs
    let n : ℤ := t.leaves.length
    2 * portCost s t = (n - 1) * (2 * s - n - 2) := by
  induction xs using List.reverseRecOn with
  | nil => simp [portCost]
  | append_singleton ys y ih =>
    simp only [JoinTree.caterpillar_append, JoinTree.caterpillar_cons,
      JoinTree.caterpillar_nil, portCost, JoinTree.leaves_join, List.length_append,
      JoinTree.leaves_leaf, List.length_singleton, Nat.cast_add, Nat.cast_one]
    dsimp only at ih
    linarith

theorem portCost_caterpillar (x : R) (xs : List R) :
    let t := JoinTree.caterpillar (.leaf x) xs
    let s : ℤ := t.leaves.length
    2 * portCost s t = (s - 1) * (s - 2) := by
  dsimp only
  rw [caterpillar_aux]
  ring

end Ports

section Linearization

variable {ι : Type*}

/-- A second-order product estimate for signed increments, requiring no exponential. -/
private theorem product_error (s : Finset ι) (x : ι → ℚ)
    (h : ∑ i ∈ s, |x i| ≤ 1) :
    |(∏ i ∈ s, (1 + x i)) - (1 + ∑ i ∈ s, x i)| ≤ (∑ i ∈ s, |x i|) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi] at h
    rw [prod_insert hi, sum_insert hi, sum_insert hi]
    let A := ∑ j ∈ s, |x j|
    let S := ∑ j ∈ s, x j
    let P := ∏ j ∈ s, (1 + x j)
    have ha : 0 ≤ A := sum_nonneg (fun _ _ => abs_nonneg _)
    have ha1 : A ≤ 1 := (le_add_of_nonneg_left (abs_nonneg (x i))).trans h
    have h1 : |1 + x i| ≤ 1 + |x i| := by simpa using abs_add_le (1 : ℚ) (x i)
    calc
      |(1 + x i) * P - (1 + (x i + S))| =
          |(1 + x i) * (P - (1 + S)) + x i * S| := by congr 1; ring
      _ ≤ |(1 + x i) * (P - (1 + S))| + |x i * S| := abs_add_le _ _
      _ ≤ (1 + |x i|) * A ^ 2 + |x i| * A := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul h1 (ih ha1) (abs_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs x s) (abs_nonneg _))
      _ ≤ (|x i| + A) ^ 2 := by
        linarith [sq_nonneg |x i|, mul_nonneg (abs_nonneg (x i))
          (mul_nonneg ha (sub_nonneg.mpr ha1))]

/-- Near-one linearization with a uniform error bound for each connected support. -/
theorem nearOne_linearization (s : Finset ι) (w : ι → ℚ) (M a Z : ℚ)
    (hM : 0 < M) (ha : 0 ≤ a) (hw : ∑ i ∈ s, |w i| ≤ Z) (hZ : Z ≤ M) :
    ∃ R : ℚ, (M + a) * (∏ i ∈ s, (1 + w i / M)) = M + a + (∑ i ∈ s, w i) + R ∧
      |R| ≤ (Z ^ 2 + 2 * a * Z) / M := by
  let x := fun i => w i / M
  let S := ∑ i ∈ s, x i
  let P := ∏ i ∈ s, (1 + x i)
  have hz : 0 ≤ Z := (sum_nonneg (fun _ _ => abs_nonneg _)).trans hw
  have hx : ∑ i ∈ s, |x i| ≤ Z / M := by
    simp only [x, abs_div, abs_of_pos hM]
    simpa only [div_eq_mul_inv, sum_mul] using div_le_div_of_nonneg_right hw hM.le
  have h1 : Z / M ≤ 1 := (div_le_one hM).mpr hZ
  have hs : |S| ≤ Z / M := (abs_sum_le_sum_abs x s).trans hx
  have hp : |P - (1 + S)| ≤ (Z / M) ^ 2 :=
    (product_error s x (hx.trans h1)).trans
      (pow_le_pow_left₀ (sum_nonneg (fun _ _ => abs_nonneg _)) hx 2)
  refine ⟨(M + a) * (P - (1 + S)) + a * S, ?_, ?_⟩
  · have hsum : M * S = ∑ i ∈ s, w i := by
      simp only [S, x, mul_sum, mul_div_cancel₀ _ hM.ne']
    change (M + a) * P = _
    rw [← hsum]
    ring
  · calc
      _ ≤ |(M + a) * (P - (1 + S))| + |a * S| := abs_add_le _ _
      _ ≤ (M + a) * (Z / M) ^ 2 + a * (Z / M) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (add_nonneg hM.le ha), abs_of_nonneg ha]
        exact add_le_add (mul_le_mul_of_nonneg_left hp (add_nonneg hM.le ha))
          (mul_le_mul_of_nonneg_left hs ha)
      _ ≤ (Z ^ 2 + 2 * a * Z) / M := by
        field_simp
        linarith [mul_nonneg (mul_nonneg ha hz) (sub_nonneg.mpr hZ)]

/-- The reduction scale makes the error strictly less than a quarter divided by `n`. -/
theorem nearOne_scaled (s : Finset ι) (w : ι → ℚ) (n a Z : ℚ)
    (hn : 1 ≤ n) (ha : 0 ≤ a) (haZ : a ≤ Z) (hw : ∑ i ∈ s, |w i| ≤ Z) :
    let M := 16 * n * (Z + 1) ^ 2
    |(M + a) * (∏ i ∈ s, (1 + w i / M)) - (M + a + ∑ i ∈ s, w i)| < 1 / (4 * n) := by
  intro M
  have hz := ha.trans haZ
  have hn0 : 0 < n := by linarith
  have hM : 0 < M := by unfold M; positivity
  have hZ : Z ≤ M := by
    unfold M
    linarith [sq_nonneg Z, mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg (Z + 1))]
  obtain ⟨R, heq, hR⟩ := nearOne_linearization s w M a Z hM ha hw hZ
  rw [heq, add_sub_cancel_left]
  apply hR.trans_lt
  unfold M
  field_simp
  linarith [sq_nonneg Z, mul_nonneg (sub_nonneg.mpr haZ) hz]

end Linearization

end JoinOrder.StrongHardness
