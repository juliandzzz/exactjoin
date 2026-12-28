module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Tree.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Order-statistic joins on directed paths and mixed stars

On a path, `BinaryTree Unit` retains only the ordered shape: `nil` represents a
leaf and `node ()` a join. Numbering leaves in order realizes every shape by
interval splits. Conversely each connected split cuts an interval in two, and
swapping children has no cost. For a common base the charge depends only on
length. Leaves are free and the root is charged.

On a star every join adds a singleton to the component containing the hub.
The state records both orientation counts and the product including the hub.
We take the continuous order-statistic cardinality laws as the cost model.
-/

namespace JoinOrder.Wave16.NonEqui

open BinaryTree

/-- Directed interval: one of the `k!` rank orders is admissible. -/
def card (b : ℚ) (k : ℕ) : ℚ := b ^ k / k.factorial

def cost (b : ℚ) : BinaryTree Unit → ℚ
  | .nil => 0
  | .node _ l r => cost b l + cost b r + card b (l.numLeaves + r.numLeaves)

inductive LeftDeep : BinaryTree Unit → Prop
  | leaf : LeftDeep .nil
  | snoc {t} : LeftDeep t → LeftDeep (.node () t .nil)
  | cons {t} : LeftDeep t → LeftDeep (.node () .nil t)

def Optimal (b : ℚ) (t : BinaryTree Unit) : Prop :=
  ∀ u : BinaryTree Unit, u.numLeaves = t.numLeaves → cost b t ≤ cost b u

/-- Sum of the charges for lengths `2, …, n`. -/
def leftCost (b : ℚ) : ℕ → ℚ
  | 0 | 1 => 0
  | n + 2 => leftCost b (n + 1) + card b (n + 2)

private theorem leftCost_succ (b : ℚ) {n : ℕ} (hn : 0 < n) :
    leftCost b (n + 1) = leftCost b n + card b (n + 1) := by
  cases n with
  | zero => omega
  | succ => rfl

theorem LeftDeep.cost_eq {t : BinaryTree Unit} (ht : LeftDeep t) (b : ℚ) :
    cost b t = leftCost b t.numLeaves := by
  induction ht with
  | leaf => rfl
  | @snoc t _ ih =>
    simp only [cost, ih, add_zero, numLeaves, leftCost_succ b t.numLeaves_pos]
  | @cons t _ ih =>
    simp only [cost, ih, zero_add, numLeaves, Nat.add_comm 1 t.numLeaves,
      leftCost_succ b t.numLeaves_pos]

private theorem decreasing {b : ℚ} (hb : 0 ≤ b) (h : b ≤ 3) :
    Antitone (fun k : ℕ => card b (k + 2)) := by
  apply antitone_nat_of_succ_le
  intro k
  change card b (k + 2 + 1) ≤ card b (k + 2)
  have hk : (3 : ℚ) ≤ ↑(k + 2 + 1) := by exact_mod_cast (show 3 ≤ k + 2 + 1 by omega)
  have hpos : (0 : ℚ) < ↑(k + 2 + 1) := Nat.cast_pos.mpr (Nat.succ_pos _)
  unfold card
  rw [pow_succ b (k + 2), Nat.factorial_succ (k + 2), Nat.cast_mul,
    mul_comm (↑(k + 2 + 1) : ℚ), ← div_div, mul_div_right_comm, div_le_iff₀ hpos]
  exact mul_le_mul_of_nonneg_left (h.trans hk)
    (div_nonneg (pow_nonneg hb _) (Nat.cast_nonneg _))

/-- Shifting the second child’s internal sizes up by `m` cannot increase cost. -/
private theorem shift_le {b : ℚ} (h : Antitone (fun k : ℕ => card b (k + 2))) (m n : ℕ) :
    leftCost b (m + n + 1) ≤ leftCost b (m + 1) + leftCost b (n + 1) := by
  induction n with
  | zero => simp [leftCost]
  | succ n ih =>
    change leftCost b (m + n + 2) ≤ leftCost b (m + 1) + leftCost b (n + 2)
    rw [leftCost, leftCost, ← add_assoc]
    exact add_le_add ih (h (Nat.le_add_left n m))

private theorem leftCost_le {b : ℚ} (h : Antitone (fun k : ℕ => card b (k + 2)))
    (t : BinaryTree Unit) : leftCost b t.numLeaves ≤ cost b t := by
  induction t with
  | nil => exact le_rfl
  | node _ l r il ir =>
    rw [numLeaves, cost]
    rw [numLeaves_eq_numNodes_succ l] at il ⊢
    rw [numLeaves_eq_numNodes_succ r] at ir ⊢
    rw [show l.numNodes + 1 + (r.numNodes + 1) = l.numNodes + r.numNodes + 2 by omega,
      leftCost, add_le_add_iff_right]
    exact (shift_le h _ _).trans (add_le_add il ir)

def balancedFour : BinaryTree Unit :=
  .node () (.node () .nil .nil) (.node () .nil .nil)

/-- Z78: the two-cherry split beats every four-leaf left-deep shape. -/
theorem z78 : balancedFour.numLeaves = 4 ∧ cost 4 balancedFour = 80 / 3 ∧
    leftCost 4 4 = 88 / 3 ∧ cost 4 balancedFour < leftCost 4 4 := by
  norm_num [balancedFour, cost, leftCost, card, Nat.factorial]

private theorem cheaper {b : ℚ} (hb : 3 < b) {n : ℕ} (hn : 4 ≤ n) :
    ∃ t : BinaryTree Unit, t.numLeaves = n ∧ cost b t < leftCost b n := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨balancedFour, rfl, ?_⟩
    have h := mul_pos (sq_pos_of_pos (show 0 < b by linarith)) (sub_pos.mpr hb)
    norm_num [balancedFour, cost, leftCost, card, Nat.factorial]
    linarith
  | succ n hn ih =>
    obtain ⟨t, ht, h⟩ := ih
    refine ⟨.node () t .nil, by simp [ht], ?_⟩
    simp only [cost, add_zero, ht, numLeaves,
      leftCost_succ b (show 0 < n by omega), add_lt_add_iff_right, h]

/-- At every length at least four, *each* left-deep shape has this cutoff. -/
theorem LeftDeep.optimal_iff {b : ℚ} (hb : 0 ≤ b) {t : BinaryTree Unit} (ht : LeftDeep t)
    (hn : 4 ≤ t.numLeaves) : Optimal b t ↔ b ≤ 3 := by
  constructor
  · intro opt
    by_contra! h
    obtain ⟨u, hu, hlt⟩ := cheaper h hn
    exact hlt.not_ge ((ht.cost_eq b).symm.trans_le (opt u hu))
  · intro h u hu
    rw [ht.cost_eq, ← hu]
    exact leftCost_le (decreasing hb h) u

/-- An optimal left-deep bracketing exists iff the common base is at most three. -/
theorem leftDeep_optimal_iff {b : ℚ} (hb : 0 ≤ b) {n : ℕ} (hn : 4 ≤ n) :
    (∃ t : BinaryTree Unit, t.numLeaves = n ∧ LeftDeep t ∧ Optimal b t) ↔ b ≤ 3 := by
  constructor
  · rintro ⟨t, ht, ld, opt⟩
    exact (ld.optimal_iff hb (ht ▸ hn)).mp opt
  · intro h
    have exists_ld : ∀ k : ℕ, 1 ≤ k → ∃ t : BinaryTree Unit, t.numLeaves = k ∧ LeftDeep t := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact ⟨.nil, rfl, .leaf⟩
      | succ k _ ih =>
        obtain ⟨t, ht, ld⟩ := ih
        exact ⟨.node () t .nil, by simp [ht], ld.snoc⟩
    obtain ⟨t, ht, ld⟩ := exists_ld n (by omega)
    exact ⟨t, ht, ld, (ld.optimal_iff hb (ht ▸ hn)).mpr h⟩

namespace Star

/-- Lower leaves have key below the hub, upper leaves above it. -/
inductive Leaf where
  | lower (base : ℚ)
  | upper (base : ℚ)

structure State where
  p : ℕ
  q : ℕ
  prod : ℚ

def State.step (s : State) : Leaf → State
  | .lower b => ⟨s.p + 1, s.q, s.prod * b⟩
  | .upper b => ⟨s.p, s.q + 1, s.prod * b⟩

/-- The rank is one-based and local to the chosen side. -/
def State.key (s : State) : Leaf → ℚ
  | .lower b => ↑(s.p + 1) * b
  | .upper b => ↑(s.q + 1) * b

def State.numerator (s : State) : ℚ := s.prod * s.p.factorial * s.q.factorial

def State.charge (s : State) : ℚ := s.numerator / (s.p + s.q + 1).factorial

/-- Common factor of the two possible next charges. -/
def State.coeff (s : State) : ℚ := s.numerator / (s.p + s.q + 2).factorial

def state (hub : ℚ) (xs : List Leaf) : State :=
  xs.foldl State.step ⟨0, 0, hub⟩

def run (s : State) : List Leaf → ℚ
  | [] => 0
  | x :: xs => (s.step x).charge + run (s.step x) xs

def cost (hub : ℚ) (xs : List Leaf) : ℚ := run ⟨0, 0, hub⟩ xs

private theorem step_comm (s : State) (x y : Leaf) :
    (s.step x).step y = (s.step y).step x := by
  cases x <;> cases y <;> simp only [State.step] <;> congr 1 <;> ring

private theorem charge_step (s : State) (x : Leaf) :
    (s.step x).charge = s.coeff * s.key x := by
  cases x <;>
    simp only [State.step, State.charge, State.coeff, State.numerator, State.key,
      Nat.factorial_succ s.p, Nat.factorial_succ s.q, Nat.cast_mul,
      show s.p + 1 + s.q + 1 = s.p + s.q + 2 by omega,
      show s.p + (s.q + 1) + 1 = s.p + s.q + 2 by omega] <;> ring

private theorem run_append (s : State) (xs ys : List Leaf) :
    run s (xs ++ ys) = run s xs + run (xs.foldl State.step s) ys := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons x xs ih => simp [run, ih, add_assoc]

/-- The state, hence also the charge, agrees at the end of the pair and after
every prefix of the remaining suffix. -/
theorem state_after_swap (hub : ℚ) (before after : List Leaf) (x y : Leaf) :
    state hub (before ++ x :: y :: after) = state hub (before ++ y :: x :: after) := by
  simp only [state, List.foldl_append, List.foldl_cons]
  rw [step_comm _ x y]

/-- Only the first new charge changes, even for an arbitrary surrounding order. -/
theorem swap_delta (hub : ℚ) (before after : List Leaf) (x y : Leaf) :
    cost hub (before ++ x :: y :: after) - cost hub (before ++ y :: x :: after) =
      (state hub before).coeff * ((state hub before).key x - (state hub before).key y) := by
  let s := state hub before
  unfold cost
  rw [run_append, run_append]
  change (cost hub before + run s (x :: y :: after)) -
    (cost hub before + run s (y :: x :: after)) = s.coeff * (s.key x - s.key y)
  simp only [run]
  rw [step_comm s x y, charge_step s x, charge_step s y]
  ring

/-- For positive prefix product, comparing full orders is exactly comparing
`i * bᵢ` at the two candidate side ranks. The equivalence includes ties. -/
theorem adjacent_exchange (hub : ℚ) (before after : List Leaf) (x y : Leaf)
    (hp : 0 < (state hub before).prod) :
    cost hub (before ++ x :: y :: after) ≤ cost hub (before ++ y :: x :: after) ↔
      (state hub before).key x ≤ (state hub before).key y := by
  have hf (k : ℕ) : (0 : ℚ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hc : 0 < (state hub before).coeff :=
    div_pos (mul_pos (mul_pos hp (hf _)) (hf _)) (hf _)
  rw [← sub_nonpos, swap_delta, ← mul_zero (state hub before).coeff,
    mul_le_mul_iff_right₀ hc, sub_nonpos]

end Star

end JoinOrder.Wave16.NonEqui
