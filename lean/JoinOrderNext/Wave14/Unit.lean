module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Unit-duration path joins with live outputs

An ordered binary tree is a bracketing of consecutive path vertices, numbered by
leaf order. Every split cuts one edge; exchanging children to put the left interval
first does not change times or prices. We work directly with these bracketings,
not a graph encoding or an optimizer on a prescribed tree. Each internal node has
its own real start, one uninterrupted unit of service and one reserved output
from start until parent start. Leaves are free and the root output counts. Workers
are identical; availability means at most `P` overlapping half-open service
intervals, with no explicit worker labels. No spilling,
recomputation, suspension, communication or input/output triple charge.

The lower bound samples arbitrary schedules backwards from a real deadline; it
does not assume integral starts. The matching construction groups adjacent pairs
into layers. Simultaneous starts are serialized by their input counts, including
the intermediate memory states, rather than charging only after the whole batch.
-/

namespace JoinOrderNext.Wave14.Unit

open Finset
noncomputable section

inductive Tree where
  | leaf
  | join (start : ℝ) (left right : Tree)

namespace Tree

def leaves : Tree → ℕ
  | leaf => 1
  | join _ a b => a.leaves + b.leaves

def jobs : Tree → ℕ
  | leaf => 0
  | join _ a b => 1 + a.jobs + b.jobs

theorem leaves_eq (T : Tree) : T.leaves = T.jobs + 1 := by
  induction T with
  | leaf => rfl
  | join s a b ia ib => simp only [leaves, jobs, ia, ib]; omega

/-- Precedence and a deadline. Children may finish exactly at the parent start. -/
def By (D : ℝ) : Tree → Prop
  | leaf => True
  | join s a b => 0 ≤ s ∧ s + 1 ≤ D ∧ a.By s ∧ b.By s

def busy (t : ℝ) : Tree → ℕ
  | leaf => 0
  | join s a b => (if s ≤ t ∧ t < s + 1 then 1 else 0) + a.busy t + b.busy t

open Classical in
/-- An output replaces both subtrees atomically. Use `s < t` before a batch
and `s ≤ t` after it. Finished, unconsumed outputs remain live. -/
def live (started : ℝ → Prop) : Tree → ℕ
  | leaf => 0
  | join s a b => if started s then 1 else a.live started + b.live started

def output : Tree → ℕ
  | leaf => 0
  | join .. => 1

/-- One entry per start at `t`: the number of internal child outputs consumed. -/
def batch (t : ℝ) : Tree → List ℕ
  | leaf => []
  | join s a b =>
    (if s = t then [a.output + b.output] else []) ++ a.batch t ++ b.batch t

variable {T : Tree} {D E t : ℝ}

private theorem By.mono (h : T.By D) (hDE : D ≤ E) : T.By E := by
  cases T with
  | leaf => trivial
  | join s a b => exact ⟨h.1, h.2.1.trans hDE, h.2.2⟩

private theorem finished (h : T.By D) (ht : D ≤ t) :
    T.busy t = 0 ∧ T.batch t = [] ∧ T.live (· < t) = T.output := by
  induction T generalizing D with
  | leaf => exact ⟨rfl, rfl, rfl⟩
  | join s a b ia ib =>
    obtain ⟨_, hs, ha, hb⟩ := h
    have hst : s < t := by linarith
    obtain ⟨wa, ea, _⟩ := ia ha hst.le
    obtain ⟨wb, eb, _⟩ := ib hb hst.le
    simp [busy, batch, live, output, wa, wb, ea, eb, hst, hst.ne, not_lt.mpr (hs.trans ht)]

private theorem busy_le_live (h : T.By D) (t : ℝ) : T.busy t ≤ T.live (· ≤ t) := by
  induction T generalizing D with
  | leaf => exact le_rfl
  | join s a b ia ib =>
    obtain ⟨_, _, ha, hb⟩ := h
    by_cases hst : s ≤ t
    · simp only [busy, live, ite_eq_left hst, (finished ha hst).1, (finished hb hst).1]
      split <;> omega
    · simpa [busy, live, hst] using Nat.add_le_add (ia ha) (ib hb)

private theorem balance (h : T.By D) (t : ℝ) :
    (T.batch t).sum ≤ T.live (· < t) ∧
    T.live (· < t) + (T.batch t).length = T.live (· ≤ t) + (T.batch t).sum := by
  induction T generalizing D with
  | leaf => simp [batch, live]
  | join s a b ia ib =>
    obtain ⟨_, _, ha, hb⟩ := h
    rcases lt_trichotomy s t with hst | rfl | hst
    · simp [batch, live, hst, hst.ne, hst.le, (finished ha hst.le).2.1,
        (finished hb hst.le).2.1]
    · obtain ⟨_, ea, la⟩ := finished ha le_rfl
      obtain ⟨_, eb, lb⟩ := finished hb le_rfl
      simp [batch, live, ea, eb, la, lb, add_comm]
    · obtain ⟨wa, ea⟩ := ia ha
      obtain ⟨wb, eb⟩ := ib hb
      simp only [batch, live, ite_eq_right hst.ne', ite_eq_right (not_lt.mpr hst.le),
        ite_eq_right (not_le.mpr hst), List.nil_append, List.sum_append, List.length_append]
      omega

end Tree

/-- `Serial h n xs m`: starting with `n` live outputs, the ordered starts `xs`
consume their respective inputs and produce one each, ending at `m` under cap `h`. -/
inductive Serial (h : ℕ) : ℕ → List ℕ → ℕ → Prop where
  | nil {n} : n ≤ h → Serial h n [] n
  | step {n m x xs} : n ≤ h → x ≤ n → Serial h (n - x + 1) xs m → Serial h n (x :: xs) m

variable {h n m : ℕ} {xs : List ℕ}

private theorem Serial.last_le (e : Serial h n xs m) : m ≤ h := by
  induction e with
  | nil hn => exact hn
  | step _ _ _ ih => exact ih

private theorem Serial.snoc_zero (e : Serial h n xs m) (hm : m + 1 ≤ h) :
    Serial h n (xs ++ [0]) (m + 1) := by
  induction e with
  | nil hn => exact .step hn (Nat.zero_le _) (.nil hm)
  | step hn hx _ ih => exact .step hn hx (ih hm)

/-- Positive-input starts never increase memory; defer all zero-input starts. -/
private theorem order_batch (xs : List ℕ) (hs : xs.sum ≤ n)
    (he : n + xs.length = m + xs.sum) (hn : n ≤ h) (hm : m ≤ h) :
    ∃ ys, ys.Perm xs ∧ Serial h n ys m := by
  induction xs generalizing n m with
  | nil =>
    simp only [List.length_nil, List.sum_nil, add_zero] at he
    subst m
    exact ⟨[], .refl _, .nil hn⟩
  | cons x xs ih =>
    simp only [List.sum_cons, List.length_cons] at hs he
    by_cases hx : x = 0
    · subst x
      obtain ⟨ys, hp, hy⟩ := ih (n := n) (m := m - 1) (by omega) (by omega) hn (by omega)
      have e := hy.snoc_zero (by omega)
      rw [show m - 1 + 1 = m by omega] at e
      exact ⟨ys ++ [0], (hp.append (.refl [0])).trans List.perm_append_comm, e⟩
    · obtain ⟨ys, hp, hy⟩ := ih (n := n - x + 1) (m := m) (by omega) (by omega) (by omega) hm
      exact ⟨x :: ys, hp.cons x, .step hn (by omega) hy⟩

/-- Simultaneous nodes are incomparable by precedence, so their inputs are disjoint.
It suffices to bound both endpoints; a feasible order of individual starts exists. -/
theorem Tree.serialize {T : Tree} {D t : ℝ} (ht : T.By D)
    (hl : T.live (· < t) ≤ h) (hr : T.live (· ≤ t) ≤ h) :
    ∃ ys, ys.Perm (T.batch t) ∧ Serial h (T.live (· < t)) ys (T.live (· ≤ t)) :=
  order_batch _ (Tree.balance ht t).1 (Tree.balance ht t).2 hl hr

/-- A schedule on some path bracketing, with real deadline and real size cap.
The size cap gives `⌊H⌋₊` slots, since every reserved size is exactly one. -/
def Feasible (n P : ℕ) (H D : ℝ) : Prop :=
  0 ≤ H ∧ 0 ≤ D ∧ ∃ T : Tree, T.leaves = n ∧ T.By D ∧ ∀ t : ℝ,
    T.busy t ≤ P ∧ ∃ ys, ys.Perm (T.batch t) ∧
      Serial ⌊H⌋₊ (T.live (· < t)) ys (T.live (· ≤ t))

/-! ## Converse by backward sampling -/

namespace Tree

variable {T : Tree} {D : ℝ}

/-- A job still running at `t` can have at most `i` strict ancestors when
the deadline is at most `i+1` units away. Earlier forks can only reduce the count. -/
private theorem width (ht : T.By D) (t : ℝ) (i : ℕ) (hd : D ≤ t + i + 1) :
    T.busy t ≤ 2 ^ i := by
  induction T generalizing D i with
  | leaf => exact Nat.zero_le _
  | join s a b ia ib =>
    by_cases hst : s ≤ t
    · exact (busy_le_live ht t).trans
        (by simpa [live, hst] using Nat.one_le_pow i 2 (by decide))
    · obtain ⟨_, hs, ha, hb⟩ := ht
      cases i with
      | zero => simp only [Nat.cast_zero] at hd; linarith
      | succ i =>
        rw [Nat.cast_succ] at hd
        have hi : s ≤ t + i + 1 := by linarith
        simpa [busy, hst, pow_succ, Nat.mul_two] using Nat.add_le_add (ia ha i hi) (ib hb i hi)

/-- Every uninterrupted unit interval meets the backward sample grid
`D-1, D-2, …, D-⌊D⌋`. Counting hits avoids an integrality hypothesis. -/
private theorem cover (ht : T.By D) :
    T.jobs ≤ ∑ i ∈ range ⌊D⌋₊, T.busy (D - i - 1) := by
  induction T with
  | leaf => exact Nat.zero_le _
  | join s a b ia ib =>
    obtain ⟨hs, he, ha, hb⟩ := ht
    have hsd : s ≤ D := by linarith
    have h1 := ia (ha.mono hsd)
    have h2 := ib (hb.mono hsd)
    let i := ⌊D - s - 1⌋₊
    have hi : (i : ℝ) ≤ D - s - 1 := Nat.floor_le (by linarith)
    have hj : D - s - 1 < (i : ℝ) + 1 := Nat.lt_floor_add_one _
    have hd := Nat.lt_floor_add_one D
    have hm : i ∈ range ⌊D⌋₊ := mem_range.mpr ((Nat.cast_lt (α := ℝ)).mp (by linarith))
    simp only [jobs, busy, sum_add_distrib]
    refine Nat.add_le_add (Nat.add_le_add ?_ h1) h2
    refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hm)
    have hn : s ≤ D - i - 1 ∧ D - i - 1 < s + 1 := by constructor <;> linarith
    simp [hn]

end Tree

/-- Reverse level `i` has at most `2^i` jobs and at most `p` occupied slots. -/
def capacity (p d : ℕ) : ℕ := ∑ i ∈ range d, min (2 ^ i) p

theorem Feasible.bound {P : ℕ} {H D : ℝ} (hf : Feasible n P H D) :
    n - 1 ≤ capacity (min P ⌊H⌋₊) ⌊D⌋₊ := by
  obtain ⟨_, _, T, rfl, ht, hw⟩ := hf
  rw [Tree.leaves_eq, Nat.add_sub_cancel]
  refine (Tree.cover ht).trans (sum_le_sum fun i _ => ?_)
  obtain ⟨hp, _, _, hs⟩ := hw (D - i - 1)
  exact le_min (Tree.width ht _ i (by linarith))
    (le_min hp ((Tree.busy_le_live ht _).trans hs.last_le))

/-! ## Construction: allocate internal nodes to consecutive child slots -/

/-- A non-leaf in layer `d+1` starts at time `d`. Every internal child
therefore finishes exactly when it is consumed. -/
inductive Layered : ℕ → Tree → Prop where
  | leaf (d) : Layered d .leaf
  | join {d : ℕ} {a b : Tree} : Layered d a → Layered d b → Layered (d + 1) (.join d a b)

theorem Layered.by_deadline {d : ℕ} {T : Tree} (h : Layered d T) : T.By d := by
  induction h with
  | leaf => trivial
  | join ha hb ia ib => exact ⟨Nat.cast_nonneg _, (Nat.cast_succ _).symm.le, ia, ib⟩

/-- Room for a forest of `k` ordered slots. A slot may be a free leaf. -/
private def room (p k d : ℕ) : ℕ := ∑ i ∈ range d, min (k * 2 ^ i) p

private theorem room_step (p k d : ℕ) :
    room p k (d + 1) = room p (min k p + min k p) d + min k p := by
  unfold room
  rw [sum_range_succ']
  simp only [pow_zero, mul_one]
  congr 1
  apply sum_congr rfl
  intro i _
  rcases le_total k p with hk | hp
  · rw [min_eq_left hk, pow_succ, mul_comm (2 ^ i), ← mul_assoc, Nat.mul_two]
  · rw [min_eq_right hp]
    have h1 := hp.trans (Nat.le_mul_of_pos_right k (Nat.pow_pos (n := i + 1) (by decide : 0 < 2)))
    have h2 := (Nat.le_add_right p p).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (n := i) (by decide : 0 < 2)))
    rw [min_eq_right h1, min_eq_right h2]

/-- The internal roots of a layer start together. For any cut, they are all live
or all absent: in the latter case the old forest supplies the live count. -/
private def Forest (p d k j : ℕ) : Prop :=
  ∃ xs : List Tree, xs.length = k ∧ (xs.map Tree.jobs).sum = j ∧
    (∀ x ∈ xs, Layered d x) ∧ ∀ cut : ℝ → Prop, (xs.map (Tree.live cut)).sum ≤ p

variable {p d k j : ℕ}

private theorem Forest.pad {l : ℕ} (hf : Forest p d k j) (hkl : k ≤ l) : Forest p d l j := by
  obtain ⟨xs, hk, hj, hl, hw⟩ := hf
  refine ⟨xs ++ List.replicate (l - k) .leaf, ?_, ?_, ?_, ?_⟩
  · simp [hk]; omega
  · simp [List.sum_replicate, Tree.jobs, hj]
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hl x hx
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hx
      exact .leaf d
  · intro cut
    simpa [List.sum_replicate, Tree.live] using hw cut

open Classical in
private theorem pair_slots (k : ℕ) (xs : List Tree) (hk : xs.length = k + k)
    (hl : ∀ x ∈ xs, Layered d x) :
    ∃ ys : List Tree, ys.length = k ∧ (ys.map Tree.jobs).sum = (xs.map Tree.jobs).sum + k ∧
      (∀ y ∈ ys, Layered (d + 1) y) ∧ ∀ cut : ℝ → Prop,
        (ys.map (Tree.live cut)).sum = if cut d then k else (xs.map (Tree.live cut)).sum := by
  induction k generalizing xs with
  | zero =>
    have : xs = [] := List.length_eq_zero_iff.mp hk
    subst xs
    exact ⟨[], by simp⟩
  | succ k ih =>
    match xs with
    | [] | [_] => simp only [List.length_cons, List.length_nil] at hk; omega
    | a :: b :: xs =>
      simp only [List.length_cons] at hk
      simp only [List.mem_cons, forall_eq_or_imp] at hl
      obtain ⟨ys, hlens, hj, hys, hw⟩ := ih xs (by omega) hl.2.2
      refine ⟨.join d a b :: ys, by simp [hlens], ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, Tree.jobs, hj]
        omega
      · simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨.join hl.1 hl.2.1, hys⟩
      · intro cut
        by_cases hc : cut d <;> simp [Tree.live, hw, hc, add_comm, add_left_comm]

private theorem Forest.join (hf : Forest p d (k + k) j) (hp : k ≤ p) :
    Forest p (d + 1) k (j + k) := by
  obtain ⟨xs, hk, hj, hl, hw⟩ := hf
  obtain ⟨ys, hn, hm, hy, hv⟩ := pair_slots k xs hk hl
  refine ⟨ys, hn, hm.trans (by rw [hj]), hy, fun cut => ?_⟩
  rw [hv cut]
  split
  · exact hp
  · exact hw cut

/-- Fill as many root slots as possible, recursively build their children, then
pair those children in path order and fill unused root slots with leaves. -/
private theorem forest_of_le (hj : j ≤ room p k d) : Forest p d k j := by
  induction d generalizing j k with
  | zero =>
    have hz : j = 0 := by simpa [room] using hj
    subst j
    exact Forest.pad (k := 0) ⟨[], by simp⟩ (Nat.zero_le k)
  | succ d ih =>
    rw [room_step] at hj
    let r := min j (min k p)
    have hr : j - r ≤ room p (r + r) d := by
      by_cases h : j ≤ min k p
      · simp [r, min_eq_left h]
      · dsimp [r]
        rw [min_eq_right (le_of_not_ge h)]
        omega
    have hf := (ih hr).join (show r ≤ p by dsimp [r]; omega)
    rw [Nat.sub_add_cancel (show r ≤ j from min_le_left _ _)] at hf
    exact hf.pad (by dsimp [r]; omega)

/-- The witness has binary splits, integral starts and no waiting child outputs.
The live bound works on either side of every simultaneous-start batch. -/
theorem layer_schedule (hj : j ≤ capacity p d) :
    ∃ T : Tree, T.jobs = j ∧ Layered d T ∧ ∀ cut : ℝ → Prop, T.live cut ≤ p := by
  have hr : j ≤ room p 1 d := by simpa [room, capacity] using hj
  obtain ⟨xs, hk, he, hl, hw⟩ := forest_of_le hr
  obtain ⟨T, rfl⟩ := List.length_eq_one_iff.mp hk
  exact ⟨T, by simpa using he, hl T (by simp), fun cut => by simpa using hw cut⟩

/-! ## Exact optimum -/

/-- Exact deadline test, including real deadlines between consecutive integers. -/
theorem feasible_iff {P : ℕ} {H D : ℝ} :
    Feasible n P H D ↔ 0 < n ∧ 0 ≤ H ∧ 0 ≤ D ∧ n - 1 ≤ capacity (min P ⌊H⌋₊) ⌊D⌋₊ := by
  constructor
  · intro hf
    refine ⟨?_, hf.1, hf.2.1, hf.bound⟩
    obtain ⟨_, _, T, rfl, _⟩ := hf
    rw [Tree.leaves_eq]
    exact Nat.succ_pos _
  · rintro ⟨hn, hh, hd, hc⟩
    obtain ⟨T, hj, hl, hw⟩ := layer_schedule hc
    have ht := hl.by_deadline.mono (Nat.floor_le hd)
    refine ⟨hh, hd, T, by rw [Tree.leaves_eq, hj]; omega, ht, fun t => ?_⟩
    have ha := hw (· ≤ t)
    exact ⟨(Tree.busy_le_live ht t).trans (ha.trans (min_le_left _ _)),
      Tree.serialize ht ((hw (· < t)).trans (min_le_right _ _)) (ha.trans (min_le_right _ _))⟩

/-- A singleton needs neither time nor slots. With no worker or less than
one unit of storage it is the only feasible path. -/
theorem no_slot {P : ℕ} {H D : ℝ} (hs : P = 0 ∨ H < 1) :
    Feasible n P H D ↔ n = 1 ∧ 0 ≤ H ∧ 0 ≤ D := by
  rw [feasible_iff]
  by_cases hh : 0 ≤ H
  · have hz : min P ⌊H⌋₊ = 0 := by
      rcases hs with rfl | hs
      · simp
      · have : ⌊H⌋₊ < 1 := (Nat.floor_lt_one hh).mpr hs
        omega
    rw [hz]
    simp only [capacity, Nat.min_zero, sum_const_zero]
    constructor
    · rintro ⟨hn, hH, hD, hc⟩
      exact ⟨by omega, hH, hD⟩
    · rintro ⟨rfl, hH, hD⟩
      exact ⟨Nat.one_pos, hH, hD, le_rfl⟩
  · simp [hh]

/-- The least integer passing the layer test is *attained* and minimizes
the real deadline over all path plans and nonpreemptive start times. -/
theorem makespan {P : ℕ} {H : ℝ} (hn : 0 < n) (hp : 0 < P) (hh : 1 ≤ H) :
    ∃ d : ℕ, IsLeast {k : ℕ | n - 1 ≤ capacity (min P ⌊H⌋₊) k} d ∧
      IsLeast {D : ℝ | Feasible n P H D} (d : ℝ) := by
  have hh0 : 0 ≤ H := by linarith
  have hs : 1 ≤ min P ⌊H⌋₊ := le_min hp (Nat.le_floor (by simpa using hh))
  have ex : ∃ k, n - 1 ≤ capacity (min P ⌊H⌋₊) k := by
    refine ⟨n - 1, ?_⟩
    calc
      n - 1 = ∑ _i ∈ range (n - 1), 1 := by simp
      _ ≤ _ := sum_le_sum fun i _ => le_min (Nat.one_le_pow i 2 (by decide)) hs
  refine ⟨Nat.find ex, ⟨Nat.find_spec ex, fun _ h => Nat.find_min' ex h⟩, ?_, ?_⟩
  · exact feasible_iff.mpr ⟨hn, hh0, Nat.cast_nonneg _, by simpa using Nat.find_spec ex⟩
  · intro D hf
    change Feasible n P H D at hf
    exact (Nat.cast_le.mpr (Nat.find_min' ex hf.bound)).trans (Nat.floor_le hf.2.1)

end

end JoinOrderNext.Wave14.Unit
