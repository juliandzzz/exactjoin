import JoinOrder.Model
import JoinOrderNext.Wave14.Prerequisites

/-!
# Strict separation of parallel objectives on paths (Z77)

We use actual `IsValidPlan`s, including both child orders. A small certificate closed
under every legal join records work, span and the number of unit-time jobs. The last
coordinate detects indivisibility on two workers. Time is real; migratory executions
have finitely many pieces. All objectives charge the root and omit leaves.
-/

namespace JoinOrderNext.Wave14.ParallelWitness

open JoinOrder JoinOrder.JoinTree

variable {n : ℕ}

/-- Unlimited-worker makespan: start each join as soon as both children finish. -/
def span (p : Problem (Fin n)) : JoinTree (Fin n) → ℚ
  | .leaf _ => 0
  | .join l r => p.card (l.leafSet ∪ r.leafSet) + max (span p l) (span p r)

private def units (p : Problem (Fin n)) : JoinTree (Fin n) → ℕ
  | .leaf _ => 0
  | .join l r => units p l + units p r + (if p.card (l.leafSet ∪ r.leafSet) = 1 then 1 else 0)

private abbrev Row (n : ℕ) := Finset (Fin n) × ℚ × ℚ × ℕ

private def row (p : Problem (Fin n)) (t : JoinTree (Fin n)) : Row n :=
  (t.leafSet, COut p t, span p t, units p t)

private def combine (p : Problem (Fin n)) (a b : Row n) : Row n :=
  let S := a.1 ∪ b.1
  let w := p.card S
  (S, w + a.2.1 + b.2.1, w + max a.2.2.1 b.2.2.1,
    a.2.2.2 + b.2.2.2 + (if w = 1 then 1 else 0))

/-- A monotone cutoff can discard a whole subtree once its span is too large. -/
private def Closed (p : Problem (Fin n)) (cut : ℚ → Prop) (rows : List (Row n)) : Prop :=
  (∀ i, ({i}, 0, 0, 0) ∈ rows) ∧
  ∀ a ∈ rows, ∀ b ∈ rows, Disjoint a.1 b.1 → HasCrossingEdge p a.1 b.1 →
    cut (p.card (a.1 ∪ b.1)) ∨ combine p a b ∈ rows

private instance (p : Problem (Fin n)) [DecidableRel p.Adj] (cut : ℚ → Prop)
    [DecidablePred cut] (rows : List (Row n)) : Decidable (Closed p cut rows) := by
  unfold Closed HasCrossingEdge CrossAdj
  infer_instance

private theorem cover {p : Problem (Fin n)} {cut : ℚ → Prop} {rows : List (Row n)}
    (pos : ∀ S, 0 ≤ p.card S) (mono : Monotone cut) (cert : Closed p cut rows)
    {t : JoinTree (Fin n)} (h : IsValidPlan p t) : cut (span p t) ∨ row p t ∈ rows := by
  suffices ∀ u, u.leaves.Nodup → NoCrossProducts p u →
      0 ≤ span p u ∧ (cut (span p u) ∨ row p u ∈ rows) from (this t h.1.1 h.2).2
  intro u hn hc
  induction u with
  | leaf i => exact ⟨le_rfl, .inr (cert.1 i)⟩
  | join l r ihl ihr =>
    obtain ⟨hl, hr, _⟩ := List.nodup_append.mp hn
    obtain ⟨pl, xl⟩ := ihl hl hc.2.1
    obtain ⟨pr, xr⟩ := ihr hr hc.2.2
    have pw := pos (l.leafSet ∪ r.leafSet)
    have el := le_max_left (span p l) (span p r)
    have er := le_max_right (span p l) (span p r)
    rw [span]
    refine ⟨add_nonneg pw (pl.trans el), ?_⟩
    rcases xl with xl | xl
    · exact .inl (mono (el.trans (le_add_of_nonneg_left pw)) xl)
    rcases xr with xr | xr
    · exact .inl (mono (er.trans (le_add_of_nonneg_left pw)) xr)
    rcases cert.2 _ xl _ xr (children_leafSets_disjoint l r hn) hc.1 with hcut | hrow
    · exact .inl (mono (le_add_of_nonneg_right (pl.trans el)) hcut)
    · right
      simpa only [row, combine, leafSet_join, COut_join, span, units] using! hrow

/-! ## Two-worker schedules -/

inductive Mode
  | preemptive | nonpreemptive
  deriving DecidableEq

/-- Start time and duration. Consecutive pieces may meet at an endpoint. -/
abbrev Piece := ℝ × ℝ

def Fits : ℝ → ℝ → List Piece → Prop
  | a, b, [] => a ≤ b
  | a, b, s :: xs => a ≤ s.1 ∧ 0 < s.2 ∧ Fits (s.1 + s.2) b xs

noncomputable def service (xs : List Piece) : ℝ := (xs.map Prod.snd).sum

private noncomputable def singles (xs : List Piece) : ℕ :=
  (xs.map fun s => if s.2 = 1 then 1 else 0).sum

/-- Permute the *occurrences* of pieces onto two ordered lanes. -/
def TwoLanes (d : ℝ) (xs : List Piece) : Prop :=
  ∃ l r, xs.Perm (l ++ r) ∧ Fits 0 d l ∧ Fits 0 d r

/-- For positive job times, finish by `d`, listing the pieces in postorder.
The two child executions finish
by a common barrier `a`; all their pieces together must fit on two workers. The new
job runs serially after that barrier. Assignments of pieces to workers are free at
each merge (migration); in nonpreemptive mode each job is one piece. -/
inductive Runs (p : Problem (Fin n)) (m : Mode) : JoinTree (Fin n) → ℝ → List Piece → Prop
  | leaf {i d} (hd : 0 ≤ d) : Runs p m (.leaf i) d []
  | join {l r a d xs ys zs} (left : Runs p m l a xs) (right : Runs p m r a ys)
      (lanes : TwoLanes a (xs ++ ys)) (job : Fits a d zs)
      (paid : service zs = (p.card (l.leafSet ∪ r.leafSet) : ℝ))
      (single : m = .nonpreemptive → zs.length = 1) :
      Runs p m (.join l r) d (xs ++ ys ++ zs)

def deadlines (p : Problem (Fin n)) (m : Mode) : Set ℝ :=
  {d | ∃ t xs, IsValidPlan p t ∧ Runs p m t d xs}

private theorem fits_budget {a d : ℝ} {xs : List Piece} (h : Fits a d xs) :
    a + service xs ≤ d ∧ (singles xs : ℝ) ≤ service xs := by
  induction xs generalizing a with
  | nil => simpa [Fits, service, singles] using h
  | cons s xs ih =>
    obtain ⟨ha, hp, ht⟩ := h
    obtain ⟨hd, hk⟩ := ih ht
    have hc : ((if s.2 = 1 then 1 else 0 : ℕ) : ℝ) ≤ s.2 := by
      split
      · rename_i h; rw [h, Nat.cast_one]
      · exact_mod_cast hp.le
    simp only [service, singles, List.map_cons, List.sum_cons, Nat.cast_add] at *
    exact ⟨by linarith only [ha, hd], add_le_add hc hk⟩

private theorem capacity {d : ℝ} {xs : List Piece} (h : TwoLanes d xs) :
    service xs ≤ 2 * d ∧ (d < 2 → singles xs ≤ 2) := by
  obtain ⟨l, r, hp, hl, hr⟩ := h
  obtain ⟨hsl, hkl⟩ := fits_budget hl
  obtain ⟨hsr, hkr⟩ := fits_budget hr
  have hs : service xs = service l + service r := by
    unfold service
    rw [(hp.map Prod.snd).sum_eq, List.map_append, List.sum_append]
  have hk : singles xs = singles l + singles r := by
    unfold singles
    rw [(hp.map (fun s => if s.2 = 1 then 1 else 0 : Piece → ℕ)).sum_eq,
      List.map_append, List.sum_append]
  refine ⟨by linarith only [hs, hsl, hsr], fun hd => ?_⟩
  have bl : singles l < 2 := by
    exact_mod_cast (show (singles l : ℝ) < 2 by linarith only [hkl, hsl, hd])
  have br : singles r < 2 := by
    exact_mod_cast (show (singles r : ℝ) < 2 by linarith only [hkr, hsr, hd])
  omega

variable {p : Problem (Fin n)} {m : Mode} {d : ℝ} {xs : List Piece}

private theorem runs_stats {t} (h : Runs p m t d xs) :
    (span p t : ℝ) ≤ d ∧ service xs = (COut p t : ℝ) ∧
      (m = .nonpreemptive → singles xs = units p t) := by
  induction h with
  | leaf hd => simp [span, service, singles, units, hd]
  | @join l r a d xs ys zs _ _ _ job paid single il ir =>
    have hb := (fits_budget job).1
    rw [paid] at hb
    refine ⟨?_, ?_, fun hm => ?_⟩
    · rw [span, Rat.cast_add, Rat.cast_max, add_comm]
      exact (add_le_add_left (max_le il.1 ir.1) _).trans hb
    · simp only [service, List.map_append, List.sum_append] at *
      rw [COut_join, Rat.cast_add, Rat.cast_add, il.2.1, ir.2.1, paid]
      exact add_comm _ _ |>.trans (add_assoc _ _ _).symm
    · have hzs : singles zs = if p.card (l.leafSet ∪ r.leafSet) = 1 then 1 else 0 := by
        obtain ⟨s, rfl⟩ := List.length_eq_one_iff.mp (single hm)
        simp only [service, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at paid
        have he : (p.card (l.leafSet ∪ r.leafSet) : ℝ) = 1 ↔
            p.card (l.leafSet ∪ r.leafSet) = 1 := by norm_cast
        simp [singles, paid, he]
      have ha := il.2.2 hm
      have hb' := ir.2.2 hm
      simp only [units, singles, List.map_append, List.sum_append] at ha hb' hzs ⊢
      rw [ha, hb', hzs]

/-- Work before the root must fit on two lanes; if it includes three indivisible
unit jobs, the barrier itself cannot be earlier than time two. -/
private theorem before_root {l r} (h : Runs p m (.join l r) d xs) :
    (COut p (.join l r) : ℝ) + (p.card (l.leafSet ∪ r.leafSet) : ℝ) ≤ 2 * d ∧
    (m = .nonpreemptive → 2 < units p l + units p r →
      2 + (p.card (l.leafSet ∪ r.leafSet) : ℝ) ≤ d) := by
  cases h with
  | @join _ _ a _ ls rs zs left right lanes job paid _ =>
    have hd := (fits_budget job).1
    rw [paid] at hd
    obtain ⟨_, hl, kl⟩ := runs_stats left
    obtain ⟨_, hr, kr⟩ := runs_stats right
    obtain ⟨hw, hk⟩ := capacity lanes
    constructor
    · simp only [service, List.map_append, List.sum_append] at hl hr hw
      rw [hl, hr] at hw
      rw [COut_join, Rat.cast_add, Rat.cast_add]
      linarith only [hw, hd]
    · intro hm hthree
      have ha : 2 ≤ a := by
        by_contra! hlt
        specialize hk hlt
        specialize kl hm
        specialize kr hm
        simp only [singles, List.map_append, List.sum_append] at kl kr hk
        rw [kl, kr] at hk
        exact hthree.not_ge hk
      exact (add_le_add_left ha _).trans hd

namespace P6

def x : Fin 6 → ℚ
  | 0 => 1 | 2 => 2 | 4 => 4 | _ => 100

def y : Fin 6 → ℚ
  | 1 => 1 | 3 => 1/2 | 5 => 1/4 | _ => 100

/-- Endpoint representation: base `x i * y i`, edge factor `1 / (y i * x (i+1))`.
Only connected sets (intervals) are charged on valid plans. -/
def path : Problem (Fin 6) where
  Adj i j := i.val + 1 = j.val
  card S := if h : S.Nonempty then x (S.min' h) * y (S.max' h) else 0

theorem parameters : (∀ i, 0 < x i ∧ 0 < y i) ∧
    ∀ i j, path.Adj i j → 0 < 1 / (y i * x j) ∧ 1 / (y i * x j) ≤ 1 := by
  unfold path; decide +kernel

private theorem nonneg (S) : 0 ≤ path.card S := by
  unfold path
  dsimp
  split
  · exact mul_nonneg (parameters.1 _).1.le (parameters.1 _).2.le
  · exact le_rfl

private def rows : List (Row 6) :=
  [({0}, 0, 0, 0), ({1}, 0, 0, 0), ({2}, 0, 0, 0),
   ({3}, 0, 0, 0), ({4}, 0, 0, 0), ({5}, 0, 0, 0),
   ({0, 1}, 1, 1, 1), ({2, 3}, 1, 1, 1), ({4, 5}, 1, 1, 1),
   ({0, 1, 2, 3}, 5/2, 3/2, 2), ({2, 3, 4, 5}, 5/2, 3/2, 2),
   (Finset.univ, 15/4, 7/4, 3)]

private instance : DecidableRel path.Adj := fun i j =>
  inferInstanceAs (Decidable (i.val + 1 = j.val))

private theorem closed : Closed path (25 ≤ ·) rows := by
  decide +kernel

private theorem alternatives {t : JoinTree (Fin 6)} (h : IsValidPlan path t) :
    25 ≤ span path t ∨ (COut path t = 15/4 ∧ span path t = 7/4 ∧ units path t = 3) := by
  rcases cover nonneg (fun _ _ hle hcut => hcut.trans hle) closed h with hbig | hrow
  · exact .inl hbig
  have last : ∀ a ∈ rows, a.1 = Finset.univ →
      a.2.1 = 15/4 ∧ a.2.2.1 = 7/4 ∧ a.2.2.2 = 3 := by decide +kernel
  exact .inr (last _ hrow h.1.2)

private theorem lower {t} (h : IsValidPlan path t) (run : Runs path m t d xs) :
    2 ≤ d ∧ (m = .nonpreemptive → 9/4 ≤ d) := by
  rcases alternatives h with big | ⟨work, _, count⟩
  · have hs : (25 : ℝ) ≤ span path t := by exact_mod_cast big
    have hg := hs.trans (runs_stats run).1
    exact ⟨by linarith only [hg], fun _ => by linarith only [hg]⟩
  cases t with
  | leaf i => norm_num at work
  | join l r =>
    have root : path.card (l.leafSet ∪ r.leafSet) = 1/4 := by
      rw [← leafSet_join, h.1.2]; decide +kernel
    obtain ⟨busy, pack⟩ := before_root run
    rw [work, root] at busy
    norm_num at busy
    refine ⟨by linarith only [busy], fun hm => ?_⟩
    norm_num [units, root] at count
    have hpack := pack hm (by omega)
    rw [root] at hpack
    norm_num at hpack
    linarith only [hpack]

def leftPair : JoinTree (Fin 6) := .join (.leaf 0) (.leaf 1)
def midPair : JoinTree (Fin 6) := .join (.leaf 2) (.leaf 3)
def rightPair : JoinTree (Fin 6) := .join (.leaf 4) (.leaf 5)

def plan := join (join leftPair midPair) rightPair

theorem valid : IsValidPlan path plan := by
  refine ⟨by unfold IsFullPlan; decide +kernel, ?_⟩
  simp only [plan, leftPair, midPair, rightPair, NoCrossProducts]
  unfold HasCrossingEdge CrossAdj
  decide +kernel

private theorem pair {i j : Fin 6} (price : path.card ({i} ∪ {j}) = 1)
    (job : Fits 0 d xs) (paid : service xs = 1)
    (single : m = .nonpreemptive → xs.length = 1) :
    Runs path m (.join (.leaf i) (.leaf j)) d xs := by
  refine Runs.join (.leaf le_rfl) (.leaf le_rfl) ⟨[], [], .refl _, le_rfl, le_rfl⟩ job ?_ single
  simp only [leafSet_leaf, price, Rat.cast_one, paid]

private theorem glue_paid : path.card (leftPair.leafSet ∪ midPair.leafSet) = 1/2 := by
  decide +kernel

private theorem root_paid :
    path.card ((join leftPair midPair).leafSet ∪ rightPair.leafSet) = 1/4 := by
  decide +kernel

/-- The middle job runs first on lane 2, then resumes on lane 1.
The half-unit join can start as soon as the middle job finishes at 5/4. -/
theorem preemptive : ∃ xs, Runs path .preemptive plan 2 xs := by
  let a : Piece := (0, 1)
  let b : Piece := (0, 3/4)
  let c : Piece := (1, 1/4)
  let g : Piece := (5/4, 1/2)
  let e : Piece := (3/4, 1)
  have hl : Runs path .preemptive leftPair (5/4) [a] :=
    pair (by decide +kernel) (by norm_num [Fits, a]) (by norm_num [service, a]) (by simp)
  have hm : Runs path .preemptive midPair (5/4) [b, c] :=
    pair (by decide +kernel) (by norm_num [Fits, b, c]) (by norm_num [service, b, c]) (by simp)
  have hr : Runs path .preemptive rightPair (7/4) [e] :=
    pair (by decide +kernel) (by norm_num [Fits, e]) (by norm_num [service, e]) (by simp)
  have hg : Runs path .preemptive (join leftPair midPair) (7/4) [a, b, c, g] := by
    refine Runs.join (zs := [g]) hl hm ⟨[a, c], [b], .cons _ (.swap _ _ _), ?_, ?_⟩ ?_ ?_ (by simp)
    · norm_num [Fits, a, c]
    · norm_num [Fits, b]
    · norm_num [Fits, g]
    · norm_num [service, g, glue_paid]
  refine ⟨_, Runs.join (zs := [(7/4, 1/4)]) hg hr ⟨[a, c, g], [b, e], ?_, ?_, ?_⟩ ?_ ?_ (by simp)⟩
  · exact .cons _ ((List.Perm.swap c b [g, e]).trans (.cons _ (.swap _ _ _)))
  · norm_num [Fits, a, c, g]
  · norm_num [Fits, b, e]
  · norm_num [Fits]
  · rw [root_paid]; norm_num [service]

/-- Overlap the half-unit join with the last unit job. -/
theorem nonpreemptive : ∃ xs, Runs path .nonpreemptive plan (9/4) xs := by
  let a : Piece := (0, 1)
  let g : Piece := (1, 1/2)
  let e : Piece := (1, 1)
  have hl : Runs path .nonpreemptive leftPair 1 [a] :=
    pair (by decide +kernel) (by norm_num [Fits, a]) (by norm_num [service, a]) (by simp)
  have hm : Runs path .nonpreemptive midPair 1 [a] :=
    pair (by decide +kernel) (by norm_num [Fits, a]) (by norm_num [service, a]) (by simp)
  have hr : Runs path .nonpreemptive rightPair 2 [e] :=
    pair (by decide +kernel) (by norm_num [Fits, e]) (by norm_num [service, e]) (by simp)
  have hg : Runs path .nonpreemptive (join leftPair midPair) 2 [a, a, g] := by
    refine Runs.join (zs := [g]) hl hm ⟨[a], [a], .refl _, ?_, ?_⟩ ?_ ?_ (by simp)
    · norm_num [Fits, a]
    · norm_num [Fits, a]
    · norm_num [Fits, g]
    · norm_num [service, g, glue_paid]
  refine ⟨_, Runs.join (zs := [(2, 1/4)]) hg hr ⟨[a, g], [a, e], .cons _ (.swap _ _ _), ?_, ?_⟩
    ?_ ?_ (by simp)⟩
  · norm_num [Fits, a, g]
  · norm_num [Fits, a, e]
  · norm_num [Fits]
  · rw [root_paid]; norm_num [service]

theorem optima :
    IsLeast {s | ∃ t, IsValidPlan path t ∧ span path t = s} (7/4) ∧
    IsLeast (deadlines path .preemptive) 2 ∧
    IsLeast (deadlines path .nonpreemptive) (9/4) ∧
    (7/4 : ℝ) < 2 ∧ (2 : ℝ) < 9/4 := by
  obtain ⟨_, hp⟩ := preemptive
  obtain ⟨_, hn⟩ := nonpreemptive
  refine ⟨⟨⟨plan, valid, by decide +kernel⟩, ?_⟩, ⟨⟨plan, _, valid, hp⟩, ?_⟩,
    ⟨⟨plan, _, valid, hn⟩, ?_⟩, by norm_num, by norm_num⟩
  · rintro _ ⟨t, h, rfl⟩
    rcases alternatives h with hbig | ⟨_, he, _⟩
    · exact le_trans (by norm_num) hbig
    · exact he.ge
  · rintro _ ⟨_, _, h, hr⟩; exact (lower h hr).1
  · rintro _ ⟨_, _, h, hr⟩; exact (lower h hr).2 rfl

end P6

namespace P4

/-- Unit bases and common edge selectivity `1/2` on a path. -/
def path : Problem (Fin 4) where
  Adj i j := i.val + 1 = j.val
  card S := (1 / 2 : ℚ) ^ (S.card - 1)

theorem contracting : (∀ i, path.card {i} = 1) ∧
    (∀ i j, CrossAdj path i j → path.card {i, j} = 1/2) ∧ (0 : ℚ) < 1/2 ∧ (1/2 : ℚ) < 1 := by
  unfold CrossAdj path; decide +kernel

def chain : JoinTree (Fin 4) := .join (.join (.join (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 3)
def balanced : JoinTree (Fin 4) := .join (.join (.leaf 0) (.leaf 1)) (.join (.leaf 2) (.leaf 3))

private def rows : List (Row 4) :=
  [({0}, 0, 0, 0), ({1}, 0, 0, 0), ({2}, 0, 0, 0), ({3}, 0, 0, 0),
   ({0, 1}, 1/2, 1/2, 0), ({1, 2}, 1/2, 1/2, 0), ({2, 3}, 1/2, 1/2, 0),
   ({0, 1, 2}, 3/4, 3/4, 0), ({1, 2, 3}, 3/4, 3/4, 0),
   (Finset.univ, 7/8, 7/8, 0), (Finset.univ, 9/8, 5/8, 0)]

private instance : DecidableRel path.Adj := fun i j =>
  inferInstanceAs (Decidable (i.val + 1 = j.val))

/-- No cutoff here: the table contains every attainable pair. -/
theorem profiles {t} (h : IsValidPlan path t) :
    (COut path t = 7/8 ∧ span path t = 7/8) ∨ (COut path t = 9/8 ∧ span path t = 5/8) := by
  have cert : Closed path (fun _ => False) rows := by decide +kernel
  have pos : ∀ S, 0 ≤ path.card S := fun _ => pow_nonneg (by norm_num) _
  have last : ∀ a ∈ rows, a.1 = Finset.univ →
      (a.2.1 = 7/8 ∧ a.2.2.1 = 7/8) ∨ (a.2.1 = 9/8 ∧ a.2.2.1 = 5/8) := by decide +kernel
  exact last _ ((cover pos (fun _ _ _ hf => hf) cert h).resolve_left id) h.1.2

/-- Both incomparable points are attained; no work optimum minimizes span. -/
theorem conflict :
    IsOptimalPlan path chain ∧ COut path chain = 7/8 ∧ span path chain = 7/8 ∧
    IsValidPlan path balanced ∧ COut path balanced = 9/8 ∧ span path balanced = 5/8 ∧
    (∀ t, IsValidPlan path t → span path balanced ≤ span path t) ∧
    ∀ t, IsOptimalPlan path t → span path balanced < span path t := by
  have hc : IsValidPlan path chain := by
    refine ⟨by unfold IsFullPlan; decide +kernel, ?_⟩
    simp only [chain, NoCrossProducts]
    unfold HasCrossingEdge CrossAdj
    decide +kernel
  have hb : IsValidPlan path balanced := by
    refine ⟨by unfold IsFullPlan; decide +kernel, ?_⟩
    simp only [balanced, NoCrossProducts]
    unfold HasCrossingEdge CrossAdj
    decide +kernel
  have hw : COut path chain = 7/8 := by decide +kernel
  have hs : span path balanced = 5/8 := by decide +kernel
  refine ⟨⟨hc, ?_⟩, hw, by decide +kernel, hb, by decide +kernel, hs, ?_, ?_⟩
  · intro t ht
    rcases profiles ht with ⟨h, _⟩ | ⟨h, _⟩ <;> norm_num [hw, h]
  · intro t ht
    rcases profiles ht with ⟨_, h⟩ | ⟨_, h⟩ <;> norm_num [hs, h]
  · intro t ht
    have h := ht.2 chain hc
    rcases profiles ht.1 with ⟨_, hc'⟩ | ⟨hb', _⟩
    · rw [hs, hc']; norm_num
    · rw [hb', hw] at h; norm_num at h

end P4

end JoinOrderNext.Wave14.ParallelWitness
