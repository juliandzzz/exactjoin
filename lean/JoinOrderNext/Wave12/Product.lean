import JoinOrder.Model
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Free product trees: rotations, sharp chain bound and a greedy counterexample

The single-EC normalization uses the leaf weights themselves as labels.
`List.Perm` keeps repeated weights with multiplicity; every full binary tree
on that multiset is feasible. Leaves are free; every join pays, including the root.
-/

namespace JoinOrder.Wave12.Product

open JoinTree

def weight (t : JoinTree ℚ) : ℚ := t.leaves.prod

def cost : JoinTree ℚ → ℚ
  | .leaf _ => 0
  | .join l r => cost l + cost r + weight l * weight r

def Optimal (t : JoinTree ℚ) : Prop :=
  (∀ x ∈ t.leaves, 0 < x) ∧ ∀ u, t.leaves.Perm u.leaves → cost t ≤ cost u

private theorem weight_leaf (x : ℚ) : weight (.leaf x) = x := by
  simp [weight]

private theorem weight_join (l r : JoinTree ℚ) : weight (.join l r) = weight l * weight r :=
  List.prod_append

private theorem positive {t : JoinTree ℚ} (ht : ∀ x ∈ t.leaves, 0 < x) :
    0 < weight t ∧ 0 ≤ cost t := by
  induction t with
  | leaf x => exact ⟨by rw [weight_leaf]; exact ht x (by simp), le_rfl⟩
  | join l r ihl ihr =>
    obtain ⟨hl, cl⟩ := ihl fun x hx => ht x (List.mem_append_left _ hx)
    obtain ⟨hr, cr⟩ := ihr fun x hx => ht x (List.mem_append_right _ hx)
    rw [weight_join, cost]
    exact ⟨mul_pos hl hr, add_nonneg (add_nonneg cl cr) (mul_pos hl hr).le⟩

/-! ## Local exchanges in a global optimum -/

theorem Optimal.swap {l r : JoinTree ℚ} (ht : Optimal (.join l r)) : Optimal (.join r l) := by
  have hp : (join l r).leaves.Perm (join r l).leaves := List.perm_append_comm
  refine ⟨fun x hx => ht.1 x (hp.mem_iff.mpr hx), fun u hu => ?_⟩
  have he : cost (.join r l) = cost (.join l r) := by
    rw [cost, cost, add_comm (cost r), mul_comm (weight r)]
  exact he.trans_le (ht.2 u (hp.trans hu))

private theorem Optimal.left {l r : JoinTree ℚ} (ht : Optimal (.join l r)) : Optimal l := by
  refine ⟨fun x hx => ht.1 x (List.mem_append_left _ hx), fun u hu => ?_⟩
  have hw : weight l = weight u := hu.prod_eq
  have hc := ht.2 (.join u r) (hu.append_right r.leaves)
  rw [cost, cost, hw] at hc
  exact le_of_add_le_add_right (le_of_add_le_add_right hc)

/-- Substitution preserves all payments above a node, so optimality descends. -/
theorem Optimal.children {l r : JoinTree ℚ} (ht : Optimal (.join l r)) : Optimal l ∧ Optimal r :=
  ⟨ht.left, ht.swap.left⟩

/-- Both possible changes of the single non-common payment (original minus rotated). -/
theorem rotation_delta (a b c : JoinTree ℚ) :
    cost (.join (.join a b) c) - cost (.join a (.join b c)) = weight b * (weight a - weight c) ∧
    cost (.join (.join a b) c) - cost (.join (.join a c) b) = weight a * (weight b - weight c) := by
  simp only [cost, weight_join]
  constructor <;> ring

/-- Apply `Optimal.children` down either branch, and `Optimal.swap` for a right fork. -/
theorem Optimal.grandchildren_le {a b c : JoinTree ℚ} (ht : Optimal (.join (.join a b) c)) :
    weight a ≤ weight c ∧ weight b ≤ weight c := by
  obtain ⟨ha, hb⟩ := ht.children.1.children
  have h₁ := ht.2 (.join a (.join b c)) (by simp)
  have h₂ := ht.2 (.join (.join a c) b) (by
    simp only [leaves_join, List.append_assoc]
    exact List.perm_append_comm.append_left _)
  obtain ⟨d₁, d₂⟩ := rotation_delta a b c
  constructor
  · apply le_of_mul_le_mul_left _ (positive hb.1).1
    linarith only [h₁, d₁]
  · apply le_of_mul_le_mul_left _ (positive ha.1).1
    linarith only [h₂, d₂]

/-! ## The sharp factor two for weights at least two -/

private theorem root_le {l r : JoinTree ℚ} (ht : ∀ x ∈ (join l r).leaves, 0 < x) :
    weight (.join l r) ≤ cost (.join l r) := by
  have hl := (positive (t := l) fun x hx => ht x (List.mem_append_left _ hx)).2
  have hr := (positive (t := r) fun x hx => ht x (List.mem_append_right _ hx)).2
  rw [weight_join, cost]
  exact le_add_of_nonneg_left (add_nonneg hl hr)

private theorem chain_step {s : JoinTree ℚ} {xs : List ℚ} (hw : 0 < weight s)
    (hc : cost s < 2 * weight s) (hx : ∀ x ∈ xs, 2 ≤ x) :
    cost (caterpillar s xs) < 2 * weight (caterpillar s xs) := by
  induction xs generalizing s with
  | nil => exact hc
  | cons x xs ih =>
    have h := hx x (by simp)
    rw [caterpillar_cons]
    apply ih _ _ (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    · rw [weight_join, weight_leaf]
      exact mul_pos hw (by linarith)
    · rw [cost, cost, weight_join, weight_leaf]
      linarith only [hc, mul_le_mul_of_nonneg_left h hw.le]

/-- The order need not even be sorted. This compares to *each* tree on the multiset. -/
theorem chain_lt_twice {x : ℚ} {xs : List ℚ} (hn : 2 ≤ (x :: xs).length)
    (hx : ∀ y ∈ x :: xs, 2 ≤ y) {t : JoinTree ℚ} (hp : (x :: xs).Perm t.leaves) :
    cost (caterpillar (.leaf x) xs) < 2 * cost t := by
  have ht : ∀ y ∈ t.leaves, 0 < y := fun y hy => lt_of_lt_of_le (by norm_num)
    (hx y (hp.mem_iff.mpr hy))
  have hr : weight t ≤ cost t := by
    cases t with
    | leaf => rw [hp.length_eq] at hn; simp at hn
    | join => exact root_le ht
  have hw : weight (caterpillar (.leaf x) xs) = weight t := by
    rw [weight, caterpillar_leaves, leaves_leaf]
    exact hp.prod_eq
  have h : 0 < weight (.leaf x) := by
    rw [weight_leaf]
    exact lt_of_lt_of_le (by norm_num) (hx x (by simp))
  have hc := chain_step (s := .leaf x) (xs := xs) h (by rw [cost]; linarith)
    (fun y hy => hx y (List.mem_cons_of_mem _ hy))
  rw [hw] at hc
  exact hc.trans_le (mul_le_mul_of_nonneg_left hr (by norm_num))

private def twos (n : ℕ) := caterpillar (.leaf (2 : ℚ)) (List.replicate n 2)

private theorem twos_leaves (n : ℕ) : (twos n).leaves = List.replicate (n + 1) 2 := by
  rw [twos, caterpillar_leaves, leaves_leaf, List.replicate_succ]
  rfl

private theorem twos_cost (n : ℕ) : cost (twos n) = 2 * weight (twos n) - 4 := by
  induction n with
  | zero => change cost (.leaf 2) = 2 * weight (.leaf 2) - 4; norm_num [cost, weight_leaf]
  | succ n ih =>
    have step : twos (n + 1) = join (twos n) (.leaf 2) := by
      rw [twos, List.replicate_succ', caterpillar_append]
      rfl
    rw [step, cost, cost, ih, weight_join, weight_leaf]
    ring

/-- Two equal half-chains suffice as a competitor: for half-product `q` the full chain
saves just `8q - 12` against *twice* the competitor, while the root alone pays `q²`. -/
theorem chain_sharp (c : ℚ) (hc : c < 2) :
    ∃ (xs : List ℚ) (t : JoinTree ℚ), 2 ≤ (2 :: xs).length ∧ (∀ x ∈ 2 :: xs, x = 2) ∧
      (2 :: xs).Pairwise (· ≤ ·) ∧ t.leaves = 2 :: xs ∧
      c * cost t < cost (caterpillar (.leaf 2) xs) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (8 / (2 - c)) (show (1 : ℚ) < 2 by norm_num)
  let k := n + (n + 1)
  let t := join (twos n) (twos n)
  have hl : t.leaves = 2 :: List.replicate k 2 := by
    unfold t
    rw [leaves_join, twos_leaves, ← List.replicate_add,
      show n + 1 + (n + 1) = k + 1 by unfold k; omega, List.replicate_succ]
  refine ⟨List.replicate k 2, t, ?_, ?_, ?_, hl, ?_⟩
  · simp only [List.length_cons, List.length_replicate]; unfold k; omega
  · intro x hx
    rw [← List.replicate_succ] at hx
    exact (List.mem_replicate.mp hx).2
  · rw [← List.replicate_succ]
    exact List.pairwise_replicate_of_refl
  · have hq : weight (twos n) = 2 ^ (n + 1) := by rw [weight, twos_leaves, List.prod_replicate]
    have hpos : 0 < weight (twos n) := by rw [hq]; exact pow_pos (by norm_num) _
    have hδ := sub_pos.mpr hc
    have hlarge : 8 < weight (twos n) * (2 - c) := by
      rw [hq, ← div_lt_iff₀ hδ]
      exact hn.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
    have hr : weight t ≤ cost t := by
      apply root_le
      rw [hl, ← List.replicate_succ]
      intro x hx
      rw [(List.mem_replicate.mp hx).2]
      norm_num
    have hsame : weight (twos k) = weight t := by
      rw [weight, weight, hl, twos_leaves, List.replicate_succ]
    have hgap : 2 * cost t - cost (twos k) = 8 * weight (twos n) - 12 := by
      rw [twos_cost k, hsame]
      unfold t
      rw [cost, twos_cost, weight_join]
      ring
    change c * cost t < cost (twos k)
    have hroot : weight t = weight (twos n) * weight (twos n) := weight_join _ _
    rw [hroot] at hr
    linarith only [hgap, mul_lt_mul_of_pos_left hlarge hpos, mul_le_mul_of_nonneg_left hr hδ.le]

/-! ## Smallest-pair merging, with ties left arbitrary -/

/-- A trace on current products. The first two entries after a permutation are two
minima, written in nondecreasing order; only their product goes back into the pool. -/
inductive Greedy : List ℚ → ℚ → Prop
  | done (x : ℚ) : Greedy [x] 0
  | merge {xs rest : List ℚ} {x y c : ℚ} (p : xs.Perm (x :: y :: rest))
      (hxy : x ≤ y) (hmin : ∀ z ∈ rest, y ≤ z) (next : Greedy (x * y :: rest) c) :
      Greedy xs (x * y + c)

private theorem min_eq {x y : ℚ} {xs ys : List ℚ} (p : (x :: xs).Perm (y :: ys))
    (hx : ∀ z ∈ xs, x ≤ z) (hy : ∀ z ∈ ys, y ≤ z) : x = y := by
  apply le_antisymm
  · rcases List.mem_cons.mp (p.mem_iff.mpr List.mem_cons_self) with h | h
    · exact h.ge
    · exact hx _ h
  · rcases List.mem_cons.mp (p.mem_iff.mp List.mem_cons_self) with h | h
    · exact h.ge
    · exact hy _ h

private theorem first_min {x y : ℚ} {rest : List ℚ} (hxy : x ≤ y) (hy : ∀ z ∈ rest, y ≤ z) :
    ∀ z ∈ y :: rest, x ≤ z := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact hxy
  · exact hxy.trans (hy z hz)

/-- Equal-weight choices cannot change the cost, even when tied products arise from
different shapes of subtree. The input list order need not agree either. -/
theorem Greedy.unique {xs ys : List ℚ} {c d : ℚ} (hc : Greedy xs c) (hd : Greedy ys d)
    (hp : xs.Perm ys) : c = d := by
  induction hc generalizing ys d with
  | done x =>
    cases hd with
    | done => rfl
    | merge p _ _ _ => have h := (hp.trans p).length_eq; simp at h
  | @merge xs rest x y c p hxy hy _ ih =>
    cases hd with
    | done => have h := (hp.symm.trans p).length_eq; simp at h
    | @merge _ rest' x' y' d p' hxy' hy' next =>
      have h := p.symm.trans (hp.trans p')
      obtain rfl := min_eq h (first_min hxy hy) (first_min hxy' hy')
      obtain rfl := min_eq h.cons_inv hy hy'
      rw [ih next (h.cons_inv.cons_inv.cons _)]

private theorem greedy_run : Greedy [2, 2, 4, 4] 84 := by
  have h₂ : Greedy [16, 4] 64 := by
    have h := Greedy.merge (List.Perm.swap (4 : ℚ) 16 []) (by norm_num) (by simp)
      (Greedy.done (4 * 16))
    norm_num at h
    exact h
  have h₁ : Greedy [4, 4, 4] 80 := by
    have h := Greedy.merge (List.Perm.refl [(4 : ℚ), 4, 4]) le_rfl (by simp)
      (show Greedy [4 * 4, 4] 64 by norm_num; exact h₂)
    norm_num at h
    exact h
  have h := Greedy.merge (List.Perm.refl [(2 : ℚ), 2, 4, 4]) le_rfl (by norm_num)
    (show Greedy [2 * 2, 4, 4] 80 by norm_num; exact h₁)
  norm_num at h
  exact h

theorem witness_greedy (c : ℚ) : Greedy [2, 2, 4, 4] c ↔ c = 84 :=
  ⟨fun h => h.unique greedy_run (.refl _), fun h => h.symm ▸ greedy_run⟩

/-! ## Exact four-leaf optimum -/

private theorem child_bound {t : JoinTree ℚ} (ht : ∀ x ∈ t.leaves, 0 < x ∧ x ≤ 4) :
    weight t ≤ 4 ∨ weight t ≤ cost t := by
  cases t with
  | leaf x => left; rw [weight_leaf]; exact (ht x (by simp)).2
  | join => exact Or.inr (root_le fun x hx => (ht x hx).1)

/-- If a root child is a leaf, its sibling already weighs at least 16. Otherwise
the two child products sum to at least 16 since their product is 64. -/
theorem witness_lower {t : JoinTree ℚ} (hp : t.leaves.Perm [2, 2, 4, 4]) : 80 ≤ cost t := by
  have hw : weight t = 64 := by rw [weight, hp.prod_eq]; norm_num
  have hm : ∀ x ∈ t.leaves, 0 < x ∧ x ≤ 4 := by
    intro x hx
    have h := hp.mem_iff.mp hx
    simp at h
    rcases h with rfl | rfl <;> norm_num
  cases t with
  | leaf => have h := hp.length_eq; simp at h
  | join l r =>
    have hl : ∀ x ∈ l.leaves, 0 < x ∧ x ≤ 4 := fun x hx => hm x (List.mem_append_left _ hx)
    have hr : ∀ x ∈ r.leaves, 0 < x ∧ x ≤ 4 := fun x hx => hm x (List.mem_append_right _ hx)
    obtain ⟨pl, cl⟩ := positive (t := l) fun x hx => (hl x hx).1
    obtain ⟨pr, cr⟩ := positive (t := r) fun x hx => (hr x hx).1
    rw [weight_join] at hw
    rw [cost, hw]
    rcases child_bound hl with bl | bl <;> rcases child_bound hr with br | br
    · linarith only [hw, mul_le_mul bl br pr.le (by norm_num)]
    · linarith only [hw, mul_le_mul_of_nonneg_right bl pr.le, cl, br]
    · linarith only [hw, mul_le_mul_of_nonneg_left br pl.le, cr, bl]
    · have h : 16 ≤ weight l + weight r := by
        apply le_of_mul_le_mul_left _ pl
        linarith only [hw, sq_nonneg (weight l - 8)]
      linarith only [h, bl, br]

def witness : JoinTree ℚ := .join (.join (.leaf 2) (.leaf 4)) (.join (.leaf 2) (.leaf 4))

theorem witness_optimal :
    witness.leaves.Perm [2, 2, 4, 4] ∧ cost witness = 80 ∧ Optimal witness := by
  have hp : witness.leaves.Perm [2, 2, 4, 4] := by decide
  have hc : cost witness = 80 := by norm_num [witness, cost, weight_leaf, weight_join]
  refine ⟨hp, hc, ?_, fun _ hu => hc.trans_le (witness_lower (hu.symm.trans hp))⟩
  norm_num [witness]

theorem witness_ratio {c : ℚ} (h : Greedy [2, 2, 4, 4] c) : c / cost witness = 21 / 20 := by
  rw [(witness_greedy c).mp h, witness_optimal.2.1]
  norm_num

/-- Returning to single-EC units divides the normalized cost by the common factor
`f`. With `f = 1/2` and base cardinalities `(4,4,8,8)` this doubles both costs. -/
theorem witness_half_scale :
    cost witness / (1 / 2) = 160 ∧
    (∀ t : JoinTree ℚ, t.leaves.Perm [2, 2, 4, 4] → 160 ≤ cost t / (1 / 2)) ∧
    ∀ c : ℚ, Greedy [2, 2, 4, 4] c → c / (1 / 2) = 168 ∧
      (c / (1 / 2)) / (cost witness / (1 / 2)) = 21 / 20 := by
  rw [witness_optimal.2.1]
  refine ⟨by norm_num, fun t hp => ?_, fun c hc => ?_⟩
  · rw [le_div_iff₀ (by norm_num)]
    linarith only [witness_lower hp]
  · rw [(witness_greedy c).mp hc]
    norm_num

end JoinOrder.Wave12.Product
