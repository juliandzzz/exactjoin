module

public import Mathlib.Data.List.Chain
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strict pooling and optimal shuffles of independent chains

The charge model includes the initial parameter of the component. A block stores the
whole nonempty word, not just its aggregate. Shuffles keep the chain tag on every task;
identical tasks and ties in numerical rank require no choice of tie order.
-/

namespace JoinOrder.TreeClsMT.PAV

variable {α ι : Type*}

/-- The nonempty words on which ranks are defined. -/
structure Block (α : Type*) where
  word : List α
  ne : word ≠ []

def single (a : α) : Block α := ⟨[a], List.cons_ne_nil _ _⟩

def pool (x y : Block α) : Block α :=
  ⟨x.word ++ y.word, fun h => x.ne (List.append_eq_nil_iff.mp h).1⟩

/-- Running charges after each step; preparation costs are excluded. -/
def addCost (q : α → ℚ) (z : ℚ) : List α → ℚ
  | [] => 0
  | a :: w => z + q a + addCost q (z + q a) w

def mulCost (q : α → ℚ) (z : ℚ) : List α → ℚ
  | [] => 0
  | a :: w => z * q a + mulCost q (z * q a) w

theorem addCost_append (q : α → ℚ) (z : ℚ) (u v : List α) :
    addCost q z (u ++ v) = addCost q z u + addCost q (z + (u.map q).sum) v := by
  induction u generalizing z with
  | nil => simp [addCost]
  | cons a u ih =>
    simp only [List.cons_append, addCost, List.map_cons, List.sum_cons, ih, add_assoc]

theorem mulCost_append (q : α → ℚ) (z : ℚ) (u v : List α) :
    mulCost q z (u ++ v) = mulCost q z u + mulCost q (z * (u.map q).prod) v := by
  induction u generalizing z with
  | nil => simp [mulCost]
  | cons a u ih =>
    simp only [List.cons_append, mulCost, List.map_cons, List.prod_cons, ih, mul_assoc, add_assoc]

theorem addCost_affine (q : α → ℚ) (z : ℚ) (w : List α) :
    addCost q z w = addCost q 0 w + w.length * z := by
  induction w generalizing z with
  | nil => simp [addCost]
  | cons a w ih =>
    rw [addCost, addCost, ih (z + q a), ih (0 + q a), List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

theorem mulCost_linear (q : α → ℚ) (z : ℚ) (w : List α) :
    mulCost q z w = z * mulCost q 1 w := by
  induction w generalizing z with
  | nil => simp [mulCost]
  | cons a w ih =>
    rw [mulCost, mulCost, ih (z * q a), ih (1 * q a)]
    ring

private theorem prod_pos (q : α → ℚ) (hq : ∀ a, 0 < q a) (w : List α) :
    0 < (w.map q).prod := by
  apply List.prod_pos
  intro x hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  exact hq a

private theorem mulCost_pos (q : α → ℚ) (hq : ∀ a, 0 < q a) (z : ℚ) (hz : 0 < z)
    (w : List α) (hw : w ≠ []) : 0 < mulCost q z w := by
  induction w generalizing z with
  | nil => exact (hw rfl).elim
  | cons a w ih =>
    rw [mulCost]
    have ha := mul_pos hz (hq a)
    by_cases h : w = []
    · simpa [h, mulCost] using ha
    · exact add_pos ha (ih _ ha h)

/-- No sign condition on either the increments or initial charge in the additive case. -/
inductive Model (α : Type*) where
  | additive (q : α → ℚ) (z : ℚ)
  | multiplicative (q : α → ℚ) (hq : ∀ a, 0 < q a) (z : ℚ) (hz : 0 < z)

namespace Model

def cost : Model α → List α → ℚ
  | .additive q z => addCost q z
  | .multiplicative q _ z _ => mulCost q z

def weight : Model α → Block α → ℚ
  | .additive _ _, x => x.word.length
  | .multiplicative q _ _ _, x => mulCost q 1 x.word

def rank : Model α → Block α → ℚ
  | .additive q _, x => (x.word.map q).sum / x.word.length
  | .multiplicative q _ _ _, x => ((x.word.map q).prod - 1) / mulCost q 1 x.word

/-- Multiplier of the second weight when taking a weighted average. -/
def scale : Model α → List α → ℚ
  | .additive _ _, _ => 1
  | .multiplicative q _ _ _, w => (w.map q).prod

/-- Positive prefactor of the swap difference, including the preceding word. -/
def factor : Model α → List α → ℚ
  | .additive _ _, _ => 1
  | .multiplicative q _ z _, p => z * (p.map q).prod

variable (m : Model α)

theorem weight_pos (x : Block α) : 0 < m.weight x := by
  cases m with
  | additive => exact Nat.cast_pos.mpr (List.length_pos_iff.mpr x.ne)
  | multiplicative q hq => exact mulCost_pos q hq _ zero_lt_one _ x.ne

theorem scale_pos (w : List α) : 0 < m.scale w := by
  cases m with
  | additive => exact zero_lt_one
  | multiplicative q hq => exact prod_pos q hq w

theorem factor_pos (w : List α) : 0 < m.factor w := by
  cases m with
  | additive => exact zero_lt_one
  | multiplicative q hq z hz => exact mul_pos hz (prod_pos q hq w)

theorem singleton_rank_lt (a b : α) :
    m.rank (single a) < m.rank (single b) ↔
    match m with
    | .additive q _ | .multiplicative q _ _ _ => q a < q b := by
  cases m with
  | additive => simp [rank, single]
  | multiplicative q hq =>
    simp only [rank, single, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, mulCost, one_mul, add_zero, div_lt_div_iff₀ (hq a) (hq b)]
    constructor <;> intro h <;> linarith

private theorem additive_rank_mul (q : α → ℚ) (z : ℚ) (x : Block α) :
    (additive q z).rank x * (additive q z).weight x = (x.word.map q).sum :=
  div_mul_cancel₀ _ (weight_pos (.additive q z) x).ne'

private theorem multiplicative_rank_mul (q : α → ℚ) (hq : ∀ a, 0 < q a)
    (z : ℚ) (hz : 0 < z) (x : Block α) :
    (multiplicative q hq z hz).rank x * (multiplicative q hq z hz).weight x =
      (x.word.map q).prod - 1 :=
  div_mul_cancel₀ _ (weight_pos (.multiplicative q hq z hz) x).ne'

theorem weight_pool (x y : Block α) :
    m.weight (pool x y) = m.weight x + m.scale x.word * m.weight y := by
  cases m with
  | additive => simp [weight, pool, scale]
  | multiplicative q _ =>
    simp only [weight, pool, scale, mulCost_append, one_mul]
    rw [mulCost_linear q (x.word.map q).prod]

/-- Both weights in this average are strictly positive. -/
theorem rank_average (x y : Block α) :
    m.rank (pool x y) = (m.rank x * m.weight x + m.scale x.word * (m.rank y * m.weight y)) /
      (m.weight x + m.scale x.word * m.weight y) := by
  rw [← m.weight_pool, eq_div_iff (m.weight_pos _).ne']
  cases m with
  | additive =>
    simp only [additive_rank_mul, pool, scale, List.map_append, List.sum_append, one_mul]
  | multiplicative =>
    simp only [multiplicative_rank_mul, pool, scale, List.map_append, List.prod_append]
    ring

theorem rank_pool_strict {x y : Block α} (h : m.rank y < m.rank x) :
    m.rank y < m.rank (pool x y) ∧ m.rank (pool x y) < m.rank x := by
  have hp := mul_pos (m.scale_pos x.word) (m.weight_pos y)
  have hd := add_pos (m.weight_pos x) hp
  rw [m.rank_average, lt_div_iff₀ hd, div_lt_iff₀ hd]
  constructor
  · linarith only [mul_lt_mul_of_pos_right h (m.weight_pos x)]
  · linarith only [mul_lt_mul_of_pos_right h hp]

/-- Exact exchange difference, including an arbitrary preceding and following context. -/
theorem rank_swap (p s : List α) (x y : Block α) :
    m.cost (p ++ (x.word ++ (y.word ++ s))) - m.cost (p ++ (y.word ++ (x.word ++ s))) =
      (m.rank x - m.rank y) * (m.factor p * m.weight x * m.weight y) := by
  rw [show (m.rank x - m.rank y) * (m.factor p * m.weight x * m.weight y) =
      m.factor p * (m.rank x * m.weight x * m.weight y - m.rank y * m.weight y * m.weight x)
      from by ring]
  cases m with
  | additive q z =>
    rw [additive_rank_mul, additive_rank_mul]
    simp only [cost, addCost_append, weight, factor]
    rw [add_right_comm (z + (p.map q).sum) (x.word.map q).sum (y.word.map q).sum]
    rw [addCost_affine q (z + (p.map q).sum) x.word,
        addCost_affine q (z + (p.map q).sum) y.word,
        addCost_affine q (z + (p.map q).sum + (x.word.map q).sum) y.word,
        addCost_affine q (z + (p.map q).sum + (y.word.map q).sum) x.word]
    ring
  | multiplicative q hq z hz =>
    rw [multiplicative_rank_mul, multiplicative_rank_mul]
    simp only [cost, mulCost_append, weight, factor]
    rw [mul_right_comm (z * (p.map q).prod) (x.word.map q).prod (y.word.map q).prod]
    rw [mulCost_linear q (z * (p.map q).prod) x.word,
        mulCost_linear q (z * (p.map q).prod) y.word,
        mulCost_linear q (z * (p.map q).prod * (x.word.map q).prod) y.word,
        mulCost_linear q (z * (p.map q).prod * (y.word.map q).prod) x.word]
    ring

theorem swap_le_iff (p s : List α) (x y : Block α) :
    m.cost (p ++ (x.word ++ (y.word ++ s))) ≤ m.cost (p ++ (y.word ++ (x.word ++ s))) ↔
      m.rank x ≤ m.rank y := by
  have hp := mul_pos (mul_pos (m.factor_pos p) (m.weight_pos x)) (m.weight_pos y)
  rw [← sub_nonpos, m.rank_swap, ← sub_nonpos (a := m.rank x),
      ← mul_le_mul_iff_left₀ (b := m.rank x - m.rank y) hp, zero_mul]

end Model

private theorem ordered_iff_adjacent {β : Type*} (f : β → ℚ) (w : List β) :
    w.Pairwise (fun a b => f a ≤ f b) ↔
      ∀ ⦃a b : β⦄ ⦃p s : List β⦄, w = p ++ a :: b :: s → f a ≤ f b := by
  rw [← List.pairwise_map (R := (· ≤ ·)) (f := f), ← List.isChain_iff_pairwise,
      List.isChain_map, List.isChain_iff_forall_rel_of_append_cons_cons]

variable (m : Model α)

def Ordered (w : List (Block α)) : Prop :=
  w.Pairwise (fun a b => m.rank a ≤ m.rank b)

/-- One step replaces an adjacent strict numerical descent by the concatenated word. -/
def Step (u v : List (Block α)) : Prop :=
  ∃ (p : List (Block α)) (x y : Block α) (s : List (Block α)),
    u = p ++ x :: y :: s ∧ v = p ++ pool x y :: s ∧ m.rank y < m.rank x

abbrev Pools := Relation.ReflTransGen (Step m)

def Normalizes (u v : List (Block α)) : Prop := Pools m u v ∧ Ordered m v

variable {m} {u v : List (Block α)}

theorem Step.length_lt (h : Step m u v) : v.length < u.length := by
  obtain ⟨p, x, y, s, rfl, rfl, _⟩ := h
  simp

/-- Every sequence of strict descents terminates. -/
theorem step_wellFounded (m : Model α) : WellFounded (fun v u => Step m u v) :=
  (measure List.length).wf.mono fun _ _ h => h.length_lt

theorem ordered_iff_no_step : Ordered m u ↔ ¬ ∃ v, Step m u v := by
  rw [Ordered, ordered_iff_adjacent]
  constructor
  · rintro h ⟨v, p, x, y, s, hu, _, hlt⟩
    exact (h hu).not_gt hlt
  · intro hn x y p s hu
    exact le_of_not_gt fun h => hn ⟨_, p, x, y, s, hu, rfl, h⟩

theorem normalization_exists (m : Model α) (u : List (Block α)) :
    ∃ v, Normalizes m u v := by
  induction u using (step_wellFounded m).induction with
  | h u ih =>
    by_cases h : ∃ v, Step m u v
    · obtain ⟨v, hv⟩ := h
      obtain ⟨w, hw, hs⟩ := ih v hv
      exact ⟨w, hw.head hv, hs⟩
    · exact ⟨u, .refl, ordered_iff_no_step.mpr h⟩

theorem Pools.word_eq (h : Pools m u v) : u.flatMap Block.word = v.flatMap Block.word := by
  induction h with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨p, x, y, s, rfl, rfl, _⟩ := step
    rw [ih]
    simp [pool, List.append_assoc]

/-- Already established internal poolings can be replayed inside any chain. -/
theorem Pools.context (h : Pools m u v) (l r : List (Block α)) :
    Pools m (l ++ u ++ r) (l ++ v ++ r) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨p, x, y, s, rfl, rfl, hlt⟩ := step
    exact ih.tail ⟨l ++ p, x, y, s ++ r, by simp, by simp, hlt⟩

/-- A surviving block can be reconstructed by strict steps on its own constituent tasks,
even after the surrounding chain order has changed. -/
theorem Pools.member {w : List α} (h : Pools m (w.map single) v) :
    ∀ x ∈ v, Pools m (x.word.map single) [x] := by
  induction h with
  | refl =>
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact .refl
  | tail _ step ih =>
    obtain ⟨p, x, y, s, rfl, rfl, hlt⟩ := step
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact ih z (List.mem_append_left _ hz)
    rcases List.mem_cons.mp hz with rfl | hz
    · have hx := ih x (by simp)
      have hy := ih y (by simp)
      have hx' : Pools m ((pool x y).word.map single) (x :: y.word.map single) := by
        simpa [pool] using hx.context [] (y.word.map single)
      have hy' : Pools m (x :: y.word.map single) [x, y] := by
        simpa using hy.context [x] []
      exact (hx'.trans hy').tail ⟨[], x, y, [], rfl, rfl, hlt⟩
    · exact ih z (by simp [hz])

private theorem step_front {x : Block α} {s : List (Block α)} (hs : Ordered m s)
    (h : Step m (x :: s) v) :
    ∃ y t, s = y :: t ∧ v = pool x y :: t ∧ m.rank y < m.rank x := by
  obtain ⟨p, a, b, t, hu, rfl, hlt⟩ := h
  cases p with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hu
    exact ⟨_, _, rfl, rfl, hlt⟩
  | cons c p =>
    have he := (List.cons.inj hu).2
    exact ((ordered_iff_adjacent m.rank s).mp hs he).not_gt hlt |>.elim

/-- With a sorted tail, even a partial run only absorbs a prefix. Its first block contains
the entire absorbed word and has strictly higher rank than *every* block absorbed. -/
theorem front_pooling {x : Block α} {s : List (Block α)} (hs : Ordered m s)
    (h : Pools m (x :: s) v) :
    ∃ (taken rest : List (Block α)) (z : Block α),
      s = taken ++ rest ∧ v = z :: rest ∧ z.word = x.word ++ taken.flatMap Block.word ∧
      Pools m (x :: taken) [z] ∧ ∀ y ∈ taken, m.rank y < m.rank z := by
  induction h with
  | refl => exact ⟨[], s, x, rfl, rfl, by simp, .refl, by simp⟩
  | tail _ step ih =>
    obtain ⟨taken, rest, z, hspl, rfl, hz, run, _⟩ := ih
    rw [hspl] at hs
    obtain ⟨_, hr, cross⟩ := List.pairwise_append.mp hs
    obtain ⟨y, t, rfl, rfl, hlt⟩ := step_front hr step
    refine ⟨taken ++ [y], t, pool z y, by simpa using hspl, rfl, ?_, ?_, ?_⟩
    · simp [pool, hz]
    · have run' : Pools m (x :: (taken ++ [y])) [z, y] := by
        simpa using run.context [] [y]
      exact run'.tail ⟨[], z, y, [], rfl, rfl, hlt⟩
    · intro a ha
      apply lt_of_le_of_lt _ (m.rank_pool_strict hlt).1
      rcases List.mem_append.mp ha with ha | ha
      · exact cross a ha y (by simp)
      · exact le_of_eq (congrArg m.rank (List.mem_singleton.mp ha))

section Shuffles

def tag (i : ι) (w : List α) := w.map (Prod.mk i)

/-- Expand a proposed merge back to the full tagged task sequence. -/
def expand (w : List (ι × Block α)) : List (ι × α) :=
  w.flatMap fun a => tag a.1 a.2.word

@[simp] theorem map_snd_tag (i : ι) (w : List α) : (tag i w).map Prod.snd = w := by
  simp [tag, Function.comp_def]

@[simp] theorem expand_cons (i : ι) (x : Block α) (w : List (ι × Block α)) :
    expand ((i, x) :: w) = tag i x.word ++ expand w := rfl

@[simp] theorem expand_append (u v : List (ι × Block α)) :
    expand (u ++ v) = expand u ++ expand v := List.flatMap_append

theorem expand_eq_nil {w : List (ι × Block α)} : expand w = [] ↔ w = [] := by
  cases w with
  | nil => simp [expand]
  | cons a w =>
    obtain ⟨i, x⟩ := a
    simp [tag, x.ne]

private def atomize (w : List (ι × α)) : List (ι × Block α) :=
  w.map fun a => (a.1, single a.2)

private theorem expand_atomize (w : List (ι × α)) : expand (atomize w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨i, x⟩ := a
    change expand ((i, single x) :: atomize w) = _
    simp [ih, single, tag]

variable [DecidableEq ι]

/-- Recover a chain by filtering on the tag and then erasing the tags. -/
def project (i : ι) (w : List (ι × α)) : List α :=
  (w.filter fun a => decide (a.1 = i)).map Prod.snd

def Shuffle (chains : ι → List α) (w : List (ι × α)) : Prop :=
  ∀ i, project i w = chains i

/-- Independent preparations contribute a constant and hence are absent on both sides. -/
def Optimal (m : Model α) (chains : ι → List α) (w : List (ι × α)) : Prop :=
  Shuffle chains w ∧ ∀ v, Shuffle chains v → m.cost (w.map Prod.snd) ≤ m.cost (v.map Prod.snd)

@[simp] theorem project_nil (i : ι) : project (α := α) i [] = [] := rfl

@[simp] theorem project_cons (i : ι) (a : α) (w : List (ι × α)) :
    project i ((i, a) :: w) = a :: project i w := by simp [project]

@[simp] theorem project_cons_ne {i j : ι} (h : j ≠ i) (a : α) (w : List (ι × α)) :
    project i ((j, a) :: w) = project i w := by simp [project, h]

@[simp] theorem project_append (i : ι) (u v : List (ι × α)) :
    project i (u ++ v) = project i u ++ project i v := by simp [project]

@[simp] theorem project_tag (i : ι) (w : List α) : project i (tag i w) = w := by
  induction w <;> simp_all [tag]

@[simp] theorem project_tag_ne {i j : ι} (h : j ≠ i) (w : List α) :
    project i (tag j w) = [] := by
  induction w <;> simp_all [tag]

theorem project_expand (i : ι) (w : List (ι × Block α)) :
    project i (expand w) = (project i w).flatMap Block.word := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨j, x⟩ := a
    by_cases h : j = i
    · subst j; simp [ih]
    · simp [ih, h]

/-- Split at the specified occurrence even when the chain has repeated values. -/
private theorem project_split {i : ι} {w : List (ι × α)} {p s : List α} {x : α}
    (h : project i w = p ++ x :: s) :
    ∃ l r, w = l ++ (i, x) :: r ∧ project i l = p ∧ project i r = s := by
  induction w generalizing p with
  | nil => simp at h
  | cons a w ih =>
    obtain ⟨j, a⟩ := a
    by_cases hj : j = i
    · subst j
      rw [project_cons] at h
      cases p with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact ⟨[], _, rfl, rfl, rfl⟩
      | cons b p =>
        obtain ⟨rfl, hw⟩ := List.cons.inj h
        obtain ⟨l, r, rfl, hl, hr⟩ := ih hw
        exact ⟨(i, a) :: l, r, rfl, by simp [hl], hr⟩
    · rw [project_cons_ne hj] at h
      obtain ⟨l, r, rfl, hl, hr⟩ := ih h
      exact ⟨(j, a) :: l, r, rfl, by simp [hj, hl], hr⟩

variable {chains : ι → List α}

/-- Adjacent words with disjoint sets of chain tags may be exchanged. -/
theorem Optimal.swap_rank {p a b s : List (ι × α)}
    (h : Optimal m chains (p ++ (a ++ (b ++ s))))
    (indep : ∀ i, project i a = [] ∨ project i b = [])
    {x y : Block α} (ha : a.map Prod.snd = x.word) (hb : b.map Prod.snd = y.word) :
    m.rank x ≤ m.rank y := by
  have hs : Shuffle chains (p ++ (b ++ (a ++ s))) := by
    intro i
    rw [← h.1 i]
    rcases indep i with hi | hi <;> simp [hi]
  apply (m.swap_le_iff (p.map Prod.snd) (s.map Prod.snd) x y).mp
  simpa only [List.map_append, ha, hb] using h.2 _ hs

/-- A nonempty gap of other chains would have to rank between two descending ranks. -/
theorem Optimal.no_gap {p gap s : List (ι × α)} {i : ι} {x y : Block α}
    (h : Optimal m chains (p ++ (tag i x.word ++ (gap ++ (tag i y.word ++ s)))))
    (hg : project i gap = []) (hlt : m.rank y < m.rank x) : gap = [] := by
  by_contra hn
  let z : Block α := ⟨gap.map Prod.snd, fun he => hn (List.map_eq_nil_iff.mp he)⟩
  have hd (w : List α) (j : ι) : project j (tag i w) = [] ∨ project j gap = [] := by
    by_cases hij : i = j
    · exact .inr (hij ▸ hg)
    · exact .inl (project_tag_ne hij w)
  have h₁ : m.rank x ≤ m.rank z := h.swap_rank (hd _) (map_snd_tag i x.word) rfl
  have h' : Optimal m chains ((p ++ tag i x.word) ++ (gap ++ (tag i y.word ++ s))) := by
    simpa only [List.append_assoc] using h
  have h₂ : m.rank z ≤ m.rank y :=
    h'.swap_rank (fun j => (hd _ j).symm) rfl (map_snd_tag i y.word)
  exact hlt.not_ge (h₁.trans h₂)

/-- One chain step lifts to the same optimal *task* shuffle, with no change to any
other projected block sequence. -/
theorem Optimal.lift_step {w : List (ι × Block α)} {i : ι}
    (h : Optimal m chains (expand w)) (step : Step m (project i w) v) :
    ∃ t, expand t = expand w ∧ project i t = v ∧
      (∀ j, j ≠ i → project j t = project j w) ∧ t.length < w.length := by
  obtain ⟨p, x, y, s, hxy, rfl, hlt⟩ := step
  obtain ⟨l, r, rfl, hl, hr⟩ := project_split hxy
  obtain ⟨gap, t, rfl, hg, ht⟩ := project_split (p := []) hr
  have he : expand gap = [] := by
    rw [expand_append, expand_cons, expand_append, expand_cons] at h
    apply h.no_gap _ hlt
    simp [project_expand, hg]
  obtain rfl := expand_eq_nil.mp he
  refine ⟨l ++ (i, pool x y) :: t, ?_, ?_, ?_, ?_⟩
  · simp [pool, tag]
  · simp [hl, ht]
  · intro j hj
    simp [Ne.symm hj]
  · simp

/-- Lift independently prescribed runs, in particular on all chains simultaneously.
Induction on global length needs no bound or enumeration of the set of tags. -/
theorem Optimal.lift_pools {w : List (ι × Block α)} {target : ι → List (Block α)}
    (h : Optimal m chains (expand w)) (hp : ∀ i, Pools m (project i w) (target i)) :
    ∃ t, expand t = expand w ∧ Shuffle target t := by
  induction w using (measure List.length).wf.induction with
  | h w ih =>
    by_cases done : Shuffle target w
    · exact ⟨w, rfl, done⟩
    obtain ⟨i, hi⟩ := not_forall.mp done
    obtain ⟨v, step, rest⟩ := (hp i).cases_head.resolve_left hi
    obtain ⟨t, he, ht, hj, hlen⟩ := h.lift_step step
    have hp' (j : ι) : Pools m (project j t) (target j) := by
      by_cases hji : j = i
      · subst j; rwa [ht]
      · rw [hj j hji]; exact hp j
    obtain ⟨u, hu, hs⟩ := ih t hlen (he.symm ▸ h) hp'
    exact ⟨u, hu.trans he, hs⟩

/-- Once every projected chain is ordered, the global merge is ordered. -/
theorem Optimal.ordered {w : List (ι × Block α)} (h : Optimal m chains (expand w))
    (hs : ∀ i, Ordered m (project i w)) : Ordered m (w.map Prod.snd) := by
  rw [Ordered, List.pairwise_map, ordered_iff_adjacent (fun a : ι × Block α => m.rank a.2)]
  rintro ⟨i, x⟩ ⟨j, y⟩ p s rfl
  by_cases hij : i = j
  · subst j
    have hi := hs i
    rw [project_append, project_cons, project_cons] at hi
    exact (ordered_iff_adjacent m.rank _).mp hi rfl
  · rw [expand_append, expand_cons, expand_cons] at h
    apply h.swap_rank _ (map_snd_tag i x.word) (map_snd_tag j y.word)
    intro k
    by_cases hik : i = k
    · subst k; exact .inr (project_tag_ne (Ne.symm hij) _)
    · exact .inl (project_tag_ne hik _)

private theorem project_atomize (i : ι) (w : List (ι × α)) :
    project i (atomize w) = (project i w).map single := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨j, x⟩ := a
    change project i ((j, single x) :: atomize w) = _
    by_cases h : j = i
    · subst j; simp [ih]
    · simp [ih, h]

/-- Interleaving lemma. For **every** optimal tagged task shuffle and **any** choices
of strict pooling runs to normal form, the same tagged list expands from a globally
rank-ordered shuffle of the resulting blocks. In particular no block is split. -/
theorem interleaving {w : List (ι × α)} {queues : ι → List (Block α)}
    (h : Optimal m chains w)
    (hn : ∀ i, Normalizes m ((chains i).map single) (queues i)) :
    ∃ b, expand b = w ∧ Shuffle queues b ∧ Ordered m (b.map Prod.snd) := by
  have h₀ : Optimal m chains (expand (atomize w)) := by rwa [expand_atomize]
  have hp (i : ι) : Pools m (project i (atomize w)) (queues i) := by
    rw [project_atomize, h.1 i]
    exact (hn i).1
  obtain ⟨b, hb, hs⟩ := h₀.lift_pools hp
  rw [expand_atomize] at hb
  refine ⟨b, hb, hs, Optimal.ordered (chains := chains) (by rwa [hb]) ?_⟩
  intro i
  rw [hs i]
  exact (hn i).2

/-- Normalization and simultaneous representation require no hypotheses on the number,
sizes or nonemptiness of the participating chains. -/
theorem interleaving_exists {w : List (ι × α)} (h : Optimal m chains w) :
    ∃ (queues : ι → List (Block α)) (b : List (ι × Block α)),
      (∀ i, Normalizes m ((chains i).map single) (queues i)) ∧
      expand b = w ∧ Shuffle queues b ∧ Ordered m (b.map Prod.snd) := by
  choose queues hn using fun i => normalization_exists m ((chains i).map single)
  obtain ⟨b, hb⟩ := interleaving h hn
  exact ⟨queues, b, hn, hb⟩

end Shuffles

end JoinOrder.TreeClsMT.PAV
