import JoinOrder.Hardness

/-!
# The unit-floor spider reduction

Raw products are never rounded between joins. A schedule charges the maximum
of one and each new raw product, including the final one. Marker indices in
`Fin (k - 1)` represent the paper’s labels `1, …, k - 1`.
-/

namespace JoinOrder.FloorPhase

open Finset

/-! ## Rational estimates -/

private theorem prod_bounds {ι : Type*} (s : Finset ι) (z : ι → ℚ)
    (hz : ∀ i, 0 ≤ z i) (hs : ∑ i ∈ s, z i ≤ 1) :
    1 + ∑ i ∈ s, z i ≤ ∏ i ∈ s, (1 + z i) ∧
    ∏ i ∈ s, (1 + z i) ≤ 1 + ∑ i ∈ s, z i + (∑ i ∈ s, z i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi] at hs
    rw [sum_insert hi, prod_insert hi]
    have h0 := hz i
    have ht : 0 ≤ ∑ j ∈ s, z j := sum_nonneg (fun j _ => hz j)
    have h1 : ∑ j ∈ s, z j ≤ 1 := by linarith
    obtain ⟨hl, hu⟩ := ih h1
    have hp : 0 ≤ 1 + z i := by linarith
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hp)
      nlinarith
    · refine le_trans (mul_le_mul_of_nonneg_left hu hp) ?_
      have h := mul_nonneg (mul_nonneg h0 ht) (sub_nonneg.mpr h1)
      linarith [sq_nonneg (z i)]

/-- First-order product estimate with an exact one-sided quadratic remainder. -/
theorem product_linearization {m : ℕ} (z : Fin m → ℚ) (hz : ∀ i, 0 ≤ z i)
    (hs : ∑ i, z i ≤ 1) :
    1 + ∑ i, z i ≤ ∏ i, (1 + z i) ∧
    ∏ i, (1 + z i) ≤ 1 + ∑ i, z i + (∑ i, z i) ^ 2 :=
  prod_bounds univ z hz hs

def hinge (Y X : ℚ) : ℚ := max 1 (X / Y) - X

theorem hinge_self {Y : ℚ} (hY : 1 / 2 < Y) : hinge Y Y = 1 - Y := by
  simp [hinge, div_self (show Y ≠ 0 by linarith)]

theorem hinge_bounds {Y : ℚ} (hY : 1 / 2 < Y) (hY' : Y < 2 / 3) (X : ℚ) :
    1 / 2 * |X - Y| ≤ hinge Y X - (1 - Y) ∧ hinge Y X - (1 - Y) ≤ |X - Y| := by
  have h : 0 < Y := by linarith
  unfold hinge
  rcases le_total X Y with hx | hx
  · rw [max_eq_left ((div_le_one h).mpr hx), abs_of_nonpos (sub_nonpos.mpr hx)]
    constructor <;> linarith
  · rw [max_eq_right ((one_le_div h).mpr hx), abs_of_nonneg (sub_nonneg.mpr hx)]
    have he : X / Y - X - (1 - Y) = (1 / Y - 1) * (X - Y) := by
      field_simp
    rw [he]
    have hl : 3 / 2 ≤ 1 / Y := (le_div_iff₀ h).mpr (by linarith)
    have hu : 1 / Y ≤ 2 := (div_le_iff₀ h).mpr (by linarith)
    constructor <;> nlinarith

/-! ## Left-deep exchanges -/

/-- Charges for attaching leaves with the given directed multipliers to raw state `X`. -/
def charges : ℚ → List ℚ → ℚ
  | _, [] => 0
  | X, q :: qs => max 1 (X * q) + charges (X * q) qs

def seededCost (qs : List ℚ) : ℚ := 1 + charges (1 / 2) qs

theorem charges_append (X : ℚ) (qs rs : List ℚ) :
    charges X (qs ++ rs) = charges X qs + charges (X * qs.prod) rs := by
  induction qs generalizing X with
  | nil => simp [charges]
  | cons q qs ih => simp [charges, ih, add_assoc, mul_assoc]

private theorem charges_mono {X Y : ℚ} (h : X ≤ Y) (qs : List ℚ)
    (hq : ∀ q ∈ qs, 0 < q) : charges X qs ≤ charges Y qs := by
  induction qs generalizing X Y with
  | nil => exact le_rfl
  | cons q qs ih =>
    have hm := mul_le_mul_of_nonneg_right h (hq q (by simp)).le
    exact add_le_add (max_le_max le_rfl hm) (ih hm (fun x hx => hq x (by simp [hx])))

/-- The dummy crosses any intervening leaves without changing their raw states. -/
theorem pull_dummy (qs rs : List ℚ) :
    seededCost (1 :: (qs ++ rs)) ≤ seededCost (qs ++ 1 :: rs) := by
  unfold seededCost
  rw [charges, mul_one, charges_append, charges_append _ qs (1 :: rs), charges, mul_one,
    max_eq_left (show (1 : ℚ) / 2 ≤ 1 by norm_num)]
  linarith [le_max_left (1 : ℚ) (1 / 2 * qs.prod)]

/-- Strict raw-state comparison after every prefix of the bypassed leaves. -/
theorem pull_tip_raw {X a t : ℚ} (hX : 0 < X) (ha : 0 < a) (ht : t / a < 1)
    (qs : List ℚ) (hq : ∀ q ∈ qs, 0 < q) :
    X * a * (t / a) * qs.prod < X * a * qs.prod :=
  mul_lt_mul_of_pos_right (mul_lt_of_lt_one_right (mul_pos hX ha) ht) (List.prod_pos hq)

/-- Pull the tip next to its top after a completed prefix `pre`. The suffix `rs`
    sees identical raw states, even if some intermediate charges were floored. -/
theorem pull_tip (pre qs rs : List ℚ) {a t : ℚ} (ha : 0 < a) (ht : t / a < 1)
    (hX : 0 < 1 / 2 * pre.prod) (hclose : 1 / 2 * pre.prod * t < 1)
    (hq : ∀ q ∈ qs, 0 < q) :
    seededCost (pre ++ a :: (t / a) :: (qs ++ rs)) ≤
      seededCost (pre ++ a :: (qs ++ (t / a) :: rs)) := by
  unfold seededCost
  rw [charges_append, charges_append _ pre (a :: (qs ++ (t / a) :: rs))]
  refine add_le_add le_rfl (add_le_add le_rfl ?_)
  let X := 1 / 2 * pre.prod
  have htip : X * a * (t / a) = X * t := by field_simp
  have hsmall : X * a * (t / a) < X * a := mul_lt_of_lt_one_right (mul_pos hX ha) ht
  have hm := charges_mono hsmall.le qs hq
  have hend : X * a * qs.prod * (t / a) = X * a * (t / a) * qs.prod := by ring
  change charges X _ ≤ charges X _
  rw [charges, charges, charges, charges_append,
    charges_append _ qs ((t / a) :: rs), charges, hend,
    max_eq_left (htip.trans_lt hclose).le]
  linarith [le_max_left (1 : ℚ) (X * a * (t / a) * qs.prod)]

/-! ## Construction from 3-Partition -/

structure Instance where
  k : ℕ
  B : ℕ
  hk : 2 ≤ k
  hB : 1 ≤ B
  p : Fin (3 * k) → ℕ
  lo : ∀ i, B < 4 * p i
  hi : ∀ i, 2 * p i < B
  total : ∑ i, p i = k * B

namespace Instance

variable (P : Instance)

abbrev Item := Fin (3 * P.k)
abbrev Marker := Fin (P.k - 1)
abbrev Arm := P.Item ⊕ P.Marker

def T : ℚ := P.k * (P.B : ℚ)
def ε : ℚ := 1 / (128 * P.k * (P.T + 1) ^ 2)
def α : ℚ := 128 * (P.k : ℚ) ^ 2 / P.ε
def H : ℚ := 128 * (P.k : ℚ) ^ 2 * P.T
def N : ℚ := 4 * (P.k : ℚ) - 1
def M : ℚ := 16 * (P.N + 2) * (P.H + 1) ^ 2

def target (j : P.Marker) : ℕ := (j.val + 1) * P.B
def Y (j : P.Marker) : ℚ := (1 + P.ε * P.target j) / 2

def a : P.Arm → ℚ
  | .inl i => P.α * P.ε * P.p i
  | .inr j => 1 / P.Y j

def z : P.Arm → ℚ
  | .inl i => P.ε * P.p i
  | .inr _ => 1 / P.α

def t (r : P.Arm) : ℚ := 1 + P.z r
def X (s : Finset P.Arm) : ℚ := 1 / 2 * ∏ r ∈ s, P.t r
def X_final : ℚ := P.X univ

private theorem k_ge : (2 : ℚ) ≤ P.k := by exact_mod_cast P.hk
private theorem B_ge : (1 : ℚ) ≤ P.B := by exact_mod_cast P.hB
private theorem k_pos : (0 : ℚ) < P.k := by linarith [P.k_ge]
private theorem T_ge : 2 ≤ P.T := by unfold T; nlinarith [P.k_ge, P.B_ge]
private theorem N_ge : 7 ≤ P.N := by unfold N; linarith [P.k_ge]

private theorem H_ge : 2 ≤ P.H := by
  have h : (1 : ℚ) ≤ (P.k : ℚ) ^ 2 := by nlinarith [P.k_ge]
  unfold H
  nlinarith [P.T_ge]

private theorem M_gt : P.H < P.M := by
  have h : 0 ≤ P.N * (P.H + 1) ^ 2 := mul_nonneg (by linarith [P.N_ge]) (sq_nonneg _)
  unfold M
  nlinarith [P.H_ge]

theorem eps_pos : 0 < P.ε := by
  have := P.k_pos
  have h : 0 < P.T := by linarith [P.T_ge]
  unfold ε
  positivity

private theorem alpha_pos : 0 < P.α := by
  have := P.k_pos
  have := P.eps_pos
  unfold α
  positivity

private theorem alpha_eps : P.α * P.ε = 128 * (P.k : ℚ) ^ 2 :=
  div_mul_cancel₀ _ P.eps_pos.ne'

private theorem eps_small : P.ε * (P.T + 1) < 1 / 4 := by
  have ht : 0 < P.T + 1 := by linarith [P.T_ge]
  have hk := P.k_pos
  unfold ε
  field_simp
  nlinarith [P.k_ge, P.T_ge]

private theorem marker_error : (P.k : ℚ) / P.α = P.ε / (128 * P.k) := by
  have := P.k_pos
  have := P.eps_pos
  unfold α
  field_simp

private theorem square_error : (P.ε * (P.T + 1)) ^ 2 = P.ε / (128 * P.k) := by
  have := P.k_pos
  have ht : 0 < P.T + 1 := by linarith [P.T_ge]
  unfold ε
  field_simp

private theorem error_le : P.ε / (128 * P.k) ≤ P.ε / 128 := by
  exact div_le_div_of_nonneg_left P.eps_pos.le (by norm_num) (by linarith [P.k_ge])

theorem Y_bounds (j : P.Marker) : 1 / 2 < P.Y j ∧ P.Y j < 2 / 3 := by
  have hj : (j.val : ℚ) + 1 ≤ P.k := by
    exact_mod_cast (show j.val + 1 ≤ P.k by omega)
  have ht : (P.target j : ℚ) ≤ P.T := by
    unfold target T
    push_cast
    exact mul_le_mul_of_nonneg_right hj (by positivity)
  have hp : (0 : ℚ) < P.target j := by
    have h := P.hB
    unfold target
    positivity
  unfold Y
  constructor
  · linarith [mul_pos P.eps_pos hp]
  · linarith [mul_le_mul_of_nonneg_left ht P.eps_pos.le, P.eps_small, P.eps_pos]

private theorem p_pos (i : P.Item) : 1 ≤ P.p i := by have := P.lo i; omega

private theorem p_le (i : P.Item) : (P.p i : ℚ) ≤ P.T := by
  have : P.p i ≤ ∑ j, P.p j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [P.total] at this
  unfold T
  exact_mod_cast this

private theorem item_bounds (i : P.Item) : 2 ≤ P.a (.inl i) ∧ P.a (.inl i) ≤ P.H := by
  have hi : (1 : ℚ) ≤ P.p i := by exact_mod_cast P.p_pos i
  rw [a, P.alpha_eps]
  constructor
  · have hk : (1 : ℚ) ≤ (P.k : ℚ) ^ 2 := by nlinarith [P.k_ge]
    nlinarith
  · exact mul_le_mul_of_nonneg_left (P.p_le i) (by positivity)

private theorem z_pos (r : P.Arm) : 0 < P.z r := by
  cases r with
  | inl i => exact mul_pos P.eps_pos (by exact_mod_cast P.p_pos i)
  | inr j => exact div_pos one_pos P.alpha_pos

private theorem marker_count : ((P.k - 1 : ℕ) : ℚ) = (P.k : ℚ) - 1 := by
  rw [Nat.cast_sub (show 1 ≤ P.k by have := P.hk; omega), Nat.cast_one]

private theorem z_sum : ∑ r, P.z r = P.ε * P.T + ((P.k : ℚ) - 1) / P.α := by
  rw [Fintype.sum_sum_type]
  simp only [z, ← mul_sum, ← Nat.cast_sum, P.total, Nat.cast_mul, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, P.marker_count, T]
  ring

private theorem z_small : ∑ r, P.z r ≤ P.ε * (P.T + 1) := by
  rw [P.z_sum]
  have h : ((P.k : ℚ) - 1) / P.α ≤ P.k / P.α :=
    div_le_div_of_nonneg_right (by linarith) P.alpha_pos.le
  linarith [P.marker_error, P.error_le, P.eps_pos]

private theorem z_bound (s : Finset P.Arm) : ∑ r ∈ s, P.z r ≤ P.ε * (P.T + 1) := by
  refine le_trans ?_ P.z_small
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun r _ _ => (P.z_pos r).le)

theorem arm_bounds (r : P.Arm) : 1 < P.t r ∧ P.t r < P.a r ∧ P.a r ≤ P.H := by
  have hz : P.z r < 1 / 4 := by simpa using (P.z_bound {r}).trans_lt P.eps_small
  refine ⟨by unfold t; linarith [P.z_pos r], ?_⟩
  unfold t
  cases r with
  | inl i => exact ⟨by linarith [(P.item_bounds i).1], (P.item_bounds i).2⟩
  | inr j =>
    obtain ⟨hl, hu⟩ := P.Y_bounds j
    have hp : 0 < P.Y j := by linarith
    rw [a]
    have hl' : 3 / 2 < 1 / P.Y j := (lt_div_iff₀ hp).mpr (by linarith)
    have hu' : 1 / P.Y j < 2 := (div_lt_iff₀ hp).mpr (by linarith)
    constructor <;> linarith [P.H_ge]

/-- Edge selectivities: seed, dummy, and every ordinary arm (top and tip). -/
theorem selectivity_bounds :
    (0 < 1 / (2 * P.M ^ 2) ∧ 1 / (2 * P.M ^ 2) ≤ 1) ∧
    (0 < 1 / P.M ∧ 1 / P.M ≤ 1) ∧
    ∀ r, (0 < P.a r / P.M ∧ P.a r / P.M ≤ 1) ∧
      (0 < P.t r / (P.a r * P.M) ∧ P.t r / (P.a r * P.M) ≤ 1) := by
  have hm : 2 < P.M := P.H_ge.trans_lt P.M_gt
  have hp : 0 < P.M := by linarith
  refine ⟨⟨by positivity, (div_le_one (by positivity)).mpr (by nlinarith)⟩,
    ⟨by positivity, (div_le_one hp).mpr (by linarith)⟩, ?_⟩
  intro r
  obtain ⟨ht, hta, ha⟩ := P.arm_bounds r
  have ha0 : 0 < P.a r := by linarith
  exact ⟨⟨div_pos ha0 hp, (div_le_one hp).mpr (ha.trans P.M_gt.le)⟩,
    ⟨div_pos (by linarith) (mul_pos ha0 hp),
      (div_le_one (mul_pos ha0 hp)).mpr (by nlinarith)⟩⟩

/-- Every non-seed pair is too expensive to be another starting edge. -/
theorem nonseed_pairs : P.M / P.H < P.M ∧
    ∀ r, P.M / P.H < P.M * P.a r ∧ P.M / P.H < P.M * P.t r / P.a r := by
  have hH : 0 < P.H := by linarith [P.H_ge]
  have hM : 0 < P.M := by linarith [P.M_gt]
  have hd : P.M / P.H < P.M := (div_lt_iff₀ hH).mpr (by nlinarith [P.H_ge])
  refine ⟨hd, fun r => ?_⟩
  obtain ⟨ht, hta, ha⟩ := P.arm_bounds r
  refine ⟨hd.trans (by nlinarith), ?_⟩
  apply (div_lt_div_iff₀ hH (show 0 < P.a r by linarith)).mpr
  rw [mul_assoc]
  exact mul_lt_mul_of_pos_left (by nlinarith) hM

private theorem X_linear (s : Finset P.Arm) :
    (1 + ∑ r ∈ s, P.z r) / 2 ≤ P.X s ∧
    P.X s ≤ (1 + ∑ r ∈ s, P.z r + (∑ r ∈ s, P.z r) ^ 2) / 2 := by
  have h := (P.z_bound s).trans_lt P.eps_small
  obtain ⟨hl, hu⟩ := prod_bounds s P.z (fun r => (P.z_pos r).le) (by linarith)
  unfold X t
  constructor <;> linarith

theorem X_bounds (s : Finset P.Arm) : 1 / 2 ≤ P.X s ∧ P.X s < 1 := by
  have h0 : 0 ≤ ∑ r ∈ s, P.z r := sum_nonneg (fun r _ => (P.z_pos r).le)
  have h1 := (P.z_bound s).trans_lt P.eps_small
  obtain ⟨hl, hu⟩ := P.X_linear s
  constructor <;> nlinarith

theorem X_final_lt_one : P.X_final < 1 := (P.X_bounds univ).2

/-- Extract the item set of a completed prefix, regardless of marker order. -/
def items (s : Finset P.Arm) : Finset P.Item := univ.filter (fun i => Sum.inl i ∈ s)

private theorem z_split (s : Finset P.Arm) :
    ∑ r ∈ s, P.z r = P.ε * (∑ i ∈ P.items s, P.p i : ℕ) +
      (univ.filter (fun j : P.Marker => Sum.inr j ∈ s)).card / P.α := by
  have eq : s = univ.filter (fun r => r ∈ s) := by ext; simp
  conv => lhs; rw [eq, sum_filter, Fintype.sum_sum_type]
  simp only [z, ← sum_filter, ← mul_sum, ← Nat.cast_sum, sum_const, nsmul_eq_mul, items]
  ring

/-- Uniform prefix error, with the full marker drift and product remainder included. -/
theorem prefix_error (s : Finset P.Arm) :
    0 ≤ P.X s - (1 + P.ε * (∑ i ∈ P.items s, P.p i : ℕ)) / 2 ∧
    P.X s - (1 + P.ε * (∑ i ∈ P.items s, P.p i : ℕ)) / 2 ≤ P.ε / (128 * P.k) := by
  let m := (univ.filter (fun j : P.Marker => Sum.inr j ∈ s)).card
  have hm : m ≤ P.k := by
    have h : m ≤ P.k - 1 := by
      simpa [Marker] using card_filter_le univ (fun j : P.Marker => Sum.inr j ∈ s)
    omega
  have hm0 : 0 ≤ (m : ℚ) / P.α := div_nonneg (by positivity) P.alpha_pos.le
  have hm1 : (m : ℚ) / P.α ≤ P.ε / (128 * P.k) := by
    rw [← P.marker_error]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hm) P.alpha_pos.le
  have h0 : 0 ≤ ∑ r ∈ s, P.z r := sum_nonneg (fun r _ => (P.z_pos r).le)
  have hsq := pow_le_pow_left₀ h0 (P.z_bound s) 2
  rw [P.square_error] at hsq
  obtain ⟨hl, hu⟩ := P.X_linear s
  have h := P.z_split s
  change _ = _ + (m : ℚ) / P.α at h
  constructor <;> linarith

/-! ## Whole arms, ordered by distinct ranks -/

/-- Only relative rank matters. Any permutation is represented, for example by
    ranks `(position, 0)`. Lexicographic ranks also permit explicit block schedules. -/
abbrev Order := P.Arm ↪ ℕ ×ₗ ℕ

def before (π : P.Order) (r : P.Arm) : Finset P.Arm := univ.filter (fun u => π u < π r)

def X_before (π : P.Order) (r : P.Arm) : ℚ := P.X (P.before π r)

def armSteps (r : P.Arm) : List ℚ := [P.a r, P.t r / P.a r]

def armCharge (π : P.Order) (r : P.Arm) : ℚ :=
  max 1 (P.X_before π r * P.a r) + max 1 (P.X_before π r * P.t r)

def wholeArmCost (π : P.Order) : ℚ := 2 + ∑ r, P.armCharge π r

private theorem not_before (π : P.Order) (r : P.Arm) : r ∉ P.before π r := by
  simp [before]

private theorem X_step (π : P.Order) (r : P.Arm) :
    P.X (insert r (P.before π r)) = P.X_before π r * P.t r := by
  unfold X_before X
  rw [prod_insert (P.not_before π r)]
  ring

/-- Induct along a permutation, appending its next arm to the initial segment. -/
private theorem order_induction (π : P.Order) {Q : Finset P.Arm → Prop} (base : Q ∅)
    (step : ∀ r, Q (P.before π r) → Q (insert r (P.before π r))) : Q univ := by
  suffices ∀ s : Finset P.Arm, (∀ x ∈ s, ∀ y, π y < π x → y ∈ s) → Q s from
    this univ (fun _ _ y _ => mem_univ y)
  intro s
  induction s using Finset.induction_on_max_value π with
  | empty => exact fun _ => base
  | insert r s hr hmax ih =>
    intro hdown
    have hlt : ∀ x ∈ s, π x < π r := by
      intro x hx
      exact lt_of_le_of_ne (hmax x hx) (fun h => hr (π.injective h ▸ hx))
    have eq : s = P.before π r := by
      ext x
      simp only [before, mem_filter, mem_univ, true_and]
      refine ⟨hlt x, fun h => ?_⟩
      exact (mem_insert.mp (hdown r (mem_insert_self _ _) x h)).resolve_left
        (fun e => (ne_of_lt h) (congrArg π e))
    rw [eq] at ih ⊢
    refine step r (ih ?_)
    simp only [before, mem_filter, mem_univ, true_and]
    exact fun _ hx _ hy => hy.trans hx

private theorem a_pos (r : P.Arm) : 0 < P.a r := by
  obtain ⟨h, h', _⟩ := P.arm_bounds r
  linarith

private theorem steps_prod (xs : List P.Arm) (hx : xs.Nodup) :
    (xs.flatMap P.armSteps).prod = ∏ r ∈ xs.toFinset, P.t r := by
  rw [List.prod_toFinset _ hx]
  clear hx
  induction xs with
  | nil => simp
  | cons r rs ih =>
    rw [List.flatMap_cons, List.prod_append, ih, List.map_cons, List.prod_cons]
    simp [armSteps, mul_div_cancel₀ _ (P.a_pos r).ne']

/-- In the constructed instance the two exchange hypotheses hold automatically
    after any list of distinct completed arms omitting `r`. -/
theorem pull_after_completed (xs : List P.Arm) (hx : xs.Nodup) (r : P.Arm) (hr : r ∉ xs)
    (qs rs : List ℚ) (hq : ∀ q ∈ qs, 0 < q) :
    seededCost ((1 :: xs.flatMap P.armSteps) ++ P.a r :: (P.t r / P.a r) :: (qs ++ rs)) ≤
      seededCost ((1 :: xs.flatMap P.armSteps) ++ P.a r :: (qs ++ (P.t r / P.a r) :: rs)) := by
  have ha := P.a_pos r
  apply pull_tip _ qs rs ha ((div_lt_one ha).mpr (P.arm_bounds r).2.1) _ _ hq
  · rw [List.prod_cons, one_mul, P.steps_prod xs hx]
    exact lt_of_lt_of_le (by norm_num : (0 : ℚ) < 1 / 2) (P.X_bounds xs.toFinset).1
  · rw [List.prod_cons, one_mul, P.steps_prod xs hx]
    have h := (P.X_bounds (insert r xs.toFinset)).2
    rw [X, prod_insert (by simpa using hr)] at h
    linarith

/-- The rank-indexed sum is exactly a seeded left-deep charge, not just a
    surrogate objective. Each ordinary arm occurs once, top followed by tip. -/
theorem wholeArmCost_realized (π : P.Order) :
    ∃ xs : List P.Arm, xs.toFinset = univ ∧ xs.Pairwise (fun r u => π r < π u) ∧
      seededCost (1 :: xs.flatMap P.armSteps) = P.wholeArmCost π := by
  suffices ∃ xs : List P.Arm, xs.toFinset = univ ∧ xs.Pairwise (fun r u => π r < π u) ∧
      charges (1 / 2) (xs.flatMap P.armSteps) = ∑ r, P.armCharge π r by
    obtain ⟨xs, hu, hp, hc⟩ := this
    refine ⟨xs, hu, hp, ?_⟩
    rw [seededCost, charges, mul_one, hc, wholeArmCost,
      max_eq_left (show (1 : ℚ) / 2 ≤ 1 by norm_num)]
    ring
  refine P.order_induction π (Q := fun s => ∃ xs : List P.Arm, xs.toFinset = s ∧
    xs.Pairwise (fun r u => π r < π u) ∧
    charges (1 / 2) (xs.flatMap P.armSteps) = ∑ r ∈ s, P.armCharge π r) ?_ ?_
  · exact ⟨[], by simp [charges]⟩
  · intro r ih
    obtain ⟨xs, hx, hp, hc⟩ := ih
    refine ⟨xs ++ [r], ?_, ?_, ?_⟩
    · ext; simp [← hx]
    · refine List.pairwise_append.mpr ⟨hp, by simp, ?_⟩
      intro u hu v hv
      have he : v = r := by simpa using hv
      subst v
      have : u ∈ P.before π r := hx ▸ List.mem_toFinset.mpr hu
      exact (mem_filter.mp this).2
    · have hnd : xs.Nodup := hp.imp fun h eq => (ne_of_lt h) (congrArg π eq)
      rw [List.flatMap_append, charges_append, hc, P.steps_prod xs hnd, hx,
        sum_insert (P.not_before π r), add_comm]
      congr 1
      change charges (P.X_before π r) _ = _
      have he : P.X_before π r * P.a r * (P.t r / P.a r) = P.X_before π r * P.t r := by
        have := P.a_pos r
        field_simp
      simp [armSteps, charges, he, armCharge]

/-- Conversely, every duplicate-free list covering the arms has a rank
    representation with the same floored cost. -/
theorem order_of_list (xs : List P.Arm) (hx : xs.Nodup) (hu : xs.toFinset = univ) :
    ∃ π : P.Order, xs.Pairwise (fun r u => π r < π u) ∧
      seededCost (1 :: xs.flatMap P.armSteps) = P.wholeArmCost π := by
  have hall (r : P.Arm) : r ∈ xs := List.mem_toFinset.mp (by rw [hu]; exact mem_univ _)
  let π : P.Order := ⟨fun r => toLex (xs.idxOf r, 0), fun {r u} h =>
    (List.idxOf_inj (hall r)).mp (congrArg Prod.fst (toLex_inj.mp h))⟩
  have hp : xs.Pairwise (fun r u => π r < π u) := by
    refine List.pairwise_iff_getElem.mpr (fun i j hi hj hij => ?_)
    change toLex (xs.idxOf xs[i], (0 : ℕ)) < toLex (xs.idxOf xs[j], 0)
    rw [hx.idxOf_getElem i hi, hx.idxOf_getElem j hj]
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hij)
  obtain ⟨ys, hy, hs, hc⟩ := P.wholeArmCost_realized π
  have hd : ys.Nodup := hs.imp fun h eq => (ne_of_lt h) (congrArg π eq)
  have hperm : xs.Perm ys := (List.perm_ext_iff_of_nodup hx hd).mpr (by
    intro r
    rw [← List.mem_toFinset, ← List.mem_toFinset (l := ys), hu, hy])
  have he := hperm.eq_of_pairwise (fun _ _ _ _ h g => (lt_asymm h g).elim) hp hs
  exact ⟨π, hp, he.symm ▸ hc⟩

private theorem telescoping (π : P.Order) :
    ∑ r, (P.X_before π r * P.t r - P.X_before π r) = P.X_final - 1 / 2 := by
  unfold X_final
  refine P.order_induction π (Q := fun s =>
    ∑ r ∈ s, (P.X_before π r * P.t r - P.X_before π r) = P.X s - 1 / 2) ?_ ?_
  · simp [X]
  · intro r ih
    rw [sum_insert (P.not_before π r), ih, P.X_step, X_before]
    ring

private def penalty (π : P.Order) : P.Arm → ℚ
  | .inl _ => 0
  | .inr j => hinge (P.Y j) (P.X_before π (.inr j))

private theorem charge_split (π : P.Order) (r : P.Arm) :
    P.armCharge π r = 1 + P.α * (P.X_before π r * P.t r - P.X_before π r) +
      P.penalty π r := by
  have htip := (P.X_bounds (insert r (P.before π r))).2
  rw [P.X_step] at htip
  rw [armCharge, max_eq_left htip.le]
  cases r with
  | inl i =>
    have hX : 1 / 2 ≤ P.X_before π (.inl i) := (P.X_bounds _).1
    have h : 1 ≤ P.X_before π (.inl i) * P.a (.inl i) := by
      nlinarith [(P.item_bounds i).1]
    rw [max_eq_right h, a, t, z, penalty]
    ring
  | inr j =>
    have ha := P.alpha_pos
    rw [a, t, z, penalty, hinge, ← mul_div_assoc, mul_one]
    have he : ∀ x : ℚ, P.α * (x * (1 + 1 / P.α) - x) = x := by
      intro x
      field_simp
      ring
    rw [he]
    ring

private theorem arm_count : ((univ : Finset P.Arm).card : ℚ) = P.N := by
  simp only [card_univ, Arm, Item, Marker, Fintype.card_sum, Fintype.card_fin,
    Nat.cast_add, Nat.cast_mul, P.marker_count, N]
  norm_num
  ring

/-- A whole-arm schedule always fits under the non-seed pair barrier. -/
theorem wholeArmCost_upper (π : P.Order) : P.wholeArmCost π ≤ 2 + P.N * (1 + P.H) := by
  have hle (r : P.Arm) : P.armCharge π r ≤ 1 + P.H := by
    have ht := (P.X_bounds (insert r (P.before π r))).2
    rw [P.X_step] at ht
    have hx : P.X_before π r < 1 := (P.X_bounds _).2
    have ha := mul_lt_of_lt_one_left (P.a_pos r) hx
    rw [armCharge, max_eq_left ht.le, add_comm]
    exact add_le_add le_rfl (max_le (by linarith [P.H_ge]) (ha.le.trans (P.arm_bounds r).2.2))
  unfold wholeArmCost
  refine add_le_add le_rfl ((sum_le_sum (fun r _ => hle r)).trans_eq ?_)
  rw [sum_const, nsmul_eq_mul, P.arm_count]

/-- Exact telescoping identity, with no restriction on the order of markers. -/
theorem wholeArmCost_eq (π : P.Order) :
    P.wholeArmCost π = 2 + P.N + P.α * (P.X_final - 1 / 2) +
      ∑ j : P.Marker, hinge (P.Y j) (P.X_before π (.inr j)) := by
  have hN : ∑ _ : P.Arm, (1 : ℚ) = P.N := by
    rw [sum_const, nsmul_eq_mul, P.arm_count, mul_one]
  have hpen : ∑ r, P.penalty π r = ∑ j : P.Marker, hinge (P.Y j) (P.X_before π (.inr j)) := by
    rw [Fintype.sum_sum_type]
    simp [penalty]
  unfold wholeArmCost
  simp_rw [P.charge_split]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hN, P.telescoping, hpen]
  ring

/-! ## Shared baseline and rounded threshold -/

def C₀ : ℚ := 2 + P.N + P.α * (P.X_final - 1 / 2) + ∑ j : P.Marker, (1 - P.Y j)

/-- Round upward on the `ε / 64` grid, then add the decision margin. -/
def U : ℚ := (⌈P.C₀ / (P.ε / 64)⌉ : ℤ) * (P.ε / 64) + P.ε / 8

def ε_app : ℚ := P.ε / (40 * (P.U + 1))

private theorem growth_bound : P.α * (P.X_final - 1 / 2) ≤ P.H + P.k - 1 := by
  have hs : ∑ r, P.z r < 1 / 4 := P.z_small.trans_lt P.eps_small
  have hp : 0 ≤ ∑ r, P.z r := sum_nonneg (fun r _ => (P.z_pos r).le)
  have hx : P.X_final - 1 / 2 ≤ ∑ r, P.z r := by
    unfold X_final
    nlinarith [(P.X_linear univ).2]
  refine (mul_le_mul_of_nonneg_left hx P.alpha_pos.le).trans_eq ?_
  rw [P.z_sum, mul_add, ← mul_assoc, P.alpha_eps, mul_div_cancel₀ _ P.alpha_pos.ne', H]
  ring

private theorem baseline_bounds : 2 < P.C₀ ∧ P.C₀ ≤ 2 + P.N + P.H + 2 * (P.k - 1 : ℚ) := by
  have hg : 0 ≤ P.α * (P.X_final - 1 / 2) :=
    mul_nonneg P.alpha_pos.le (sub_nonneg.mpr (P.X_bounds univ).1)
  have hl : 0 ≤ ∑ j : P.Marker, (1 - P.Y j) := by
    exact sum_nonneg (fun j _ => by linarith [(P.Y_bounds j).2])
  have hu : ∑ j : P.Marker, (1 - P.Y j) ≤ (P.k : ℚ) - 1 := by
    calc
      _ ≤ ∑ _ : P.Marker, (1 : ℚ) := sum_le_sum (fun j _ => by linarith [(P.Y_bounds j).1])
      _ = _ := by simp [Marker, P.marker_count]
  unfold C₀
  constructor <;> linarith [P.N_ge, P.growth_bound]

theorem rounding_bounds : P.C₀ + P.ε / 8 ≤ P.U ∧ P.U < P.C₀ + (9 / 64) * P.ε := by
  have he : 0 < P.ε / 64 := by linarith [P.eps_pos]
  have hl := (div_le_iff₀ he).mp (Int.le_ceil (P.C₀ / (P.ε / 64)))
  have hu := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (P.C₀ / (P.ε / 64))) he
  rw [add_mul, div_mul_cancel₀ _ he.ne'] at hu
  unfold U
  constructor <;> linarith

private theorem budget_bound : 2 + P.N * (1 + P.H) < P.M / P.H := by
  have hH : 0 < P.H := by linarith [P.H_ge]
  have hN : 0 < P.N := by linarith [P.N_ge]
  apply (lt_div_iff₀ hH).mpr
  unfold M
  linarith [mul_pos hN hH, mul_nonneg hN.le (sq_nonneg P.H), sq_nonneg P.H]

theorem threshold_bounds :
    2 < P.U ∧ P.U < P.U + P.ε / 20 ∧ P.U + P.ε / 20 < 2 + P.N * (1 + P.H) ∧
    2 + P.N * (1 + P.H) < P.M / P.H := by
  have he := P.eps_pos
  obtain ⟨hl, hu⟩ := P.rounding_bounds
  obtain ⟨h0, h1⟩ := P.baseline_bounds
  refine ⟨by linarith, by linarith, ?_, P.budget_bound⟩
  have hes : P.ε < 1 := by nlinarith [P.eps_small, P.T_ge]
  have h : 0 ≤ (P.N - 1) * (P.H - 2) :=
    mul_nonneg (by linarith [P.N_ge]) (by linarith [P.H_ge])
  linarith [show P.N = 4 * (P.k : ℚ) - 1 from rfl, P.k_ge]

/-- Even at the larger gap threshold, only the seed can be active. -/
theorem residual_budget :
    1 < P.U - max 1 P.X_final ∧ P.U + P.ε / 20 - max 1 P.X_final < P.M / P.H := by
  rw [max_eq_left P.X_final_lt_one.le]
  obtain ⟨hl, _, hu, hm⟩ := P.threshold_bounds
  constructor <;> linarith

theorem fptas_gap : 0 < P.ε_app ∧ (1 + P.ε_app) * P.U < P.U + P.ε / 20 := by
  have hu := P.threshold_bounds.1
  have he := P.eps_pos
  have hp : 0 < P.U + 1 := by linarith
  unfold ε_app
  refine ⟨by positivity, ?_⟩
  field_simp
  nlinarith

/-! ## Recovering triples without assuming any marker order -/

/-- A genuine 3-Partition: assign each item to exactly one of `k` labelled
    bins, each containing three items of total mass `B`. -/
def HasPartition : Prop :=
  ∃ b : P.Item → Fin P.k, ∀ n : Fin P.k,
    (univ.filter (fun i => b i = n)).card = 3 ∧
    ∑ i ∈ univ.filter (fun i => b i = n), P.p i = P.B

def A (π : P.Order) (j : P.Marker) : ℕ :=
  ∑ i ∈ P.items (P.before π (.inr j)), P.p i

/-- The marker-specific form of `prefix_error`, indexed by the exact item mass. -/
theorem marker_prefix_error (π : P.Order) (j : P.Marker) :
    0 ≤ P.X_before π (.inr j) - (1 + P.ε * P.A π j) / 2 ∧
    P.X_before π (.inr j) - (1 + P.ε * P.A π j) / 2 ≤ P.ε / (128 * P.k) :=
  P.prefix_error (P.before π (.inr j))

private def blocks (b : P.Item → Fin P.k) : P.Order where
  toFun
    | .inl i => toLex ((b i).val, i.val)
    | .inr j => toLex (j.val, 3 * P.k)
  inj' := by
    intro r u he
    cases r <;> cases u <;> simp only [toLex_inj, Prod.mk.injEq] at he
    · exact congrArg Sum.inl (Fin.ext he.2)
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext he.1)

private def firstBins (b : P.Item → Fin P.k) (n : ℕ) :=
  univ.filter (fun i => (b i).val < n)

private theorem bin_diff (b : P.Item → Fin P.k) (n : Fin P.k) :
    P.firstBins b (n.val + 1) \ P.firstBins b n.val = univ.filter (fun i => b i = n) := by
  ext i
  simp only [firstBins, mem_sdiff, mem_filter, mem_univ, true_and, Fin.ext_iff]
  omega

/-- Place each marker last within its bin. -/
theorem matching_order (h : P.HasPartition) : ∃ π : P.Order, ∀ j, P.A π j = P.target j := by
  obtain ⟨b, hb⟩ := h
  have hmass : ∀ n ≤ P.k, ∑ i ∈ P.firstBins b n, P.p i = n * P.B := by
    intro n hn
    induction n with
    | zero => simp [firstBins]
    | succ n ih =>
      have hsub : P.firstBins b n ⊆ P.firstBins b (n + 1) := by
        intro i hi
        exact mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_of_lt (mem_filter.mp hi).2⟩
      have he := sum_sdiff (f := P.p) hsub
      rw [P.bin_diff b ⟨n, hn⟩, (hb ⟨n, hn⟩).2, ih (by omega)] at he
      rw [← he, Nat.succ_mul n P.B, add_comm]
  refine ⟨P.blocks b, fun j => ?_⟩
  have he : P.items (P.before (P.blocks b) (.inr j)) = P.firstBins b (j.val + 1) := by
    ext i
    simp only [items, before, firstBins, mem_filter, mem_univ, true_and]
    change toLex ((b i).val, i.val) < toLex (j.val, 3 * P.k) ↔ _
    rw [Prod.Lex.toLex_lt_toLex]
    simp only [i.isLt, and_true]
    omega
  rw [A, he, hmass _ (by omega), target]

private theorem triple_card (s : Finset P.Item) (h : ∑ i ∈ s, P.p i = P.B) : s.card = 3 := by
  have hs : s.Nonempty := nonempty_iff_ne_empty.mpr (by
    intro he
    rw [he, sum_empty] at h
    have := P.hB
    omega)
  have h4 : ∑ _ ∈ s, P.B < ∑ i ∈ s, 4 * P.p i :=
    sum_lt_sum_of_nonempty hs (fun i _ => P.lo i)
  have h2 : ∑ i ∈ s, 2 * P.p i < ∑ _ ∈ s, P.B :=
    sum_lt_sum_of_nonempty hs (fun i _ => P.hi i)
  rw [sum_const, smul_eq_mul, ← mul_sum, h] at h4 h2
  have := Nat.lt_of_mul_lt_mul_right h4
  have := Nat.lt_of_mul_lt_mul_right h2
  omega

private def cut (π : P.Order) : ℕ → Finset P.Item
  | 0 => ∅
  | n + 1 => if h : n < P.k - 1 then P.items (P.before π (.inr ⟨n, h⟩)) else univ

private theorem cut_mass (π : P.Order) (h : ∀ j, P.A π j = P.target j)
    (n : ℕ) (hn : n ≤ P.k) : ∑ i ∈ P.cut π n, P.p i = n * P.B := by
  cases n with
  | zero => simp [cut]
  | succ n =>
    rw [cut]
    split
    · next hj => exact h ⟨n, hj⟩
    · rw [P.total, show n + 1 = P.k by omega]

/-- Every pair of labelled cuts is comparable as sets, even before we know
    which marker was visited first. -/
private theorem cuts_nested (π : P.Order) (m n : ℕ) :
    P.cut π m ⊆ P.cut π n ∨ P.cut π n ⊆ P.cut π m := by
  have mono : ∀ r u : P.Arm, π r ≤ π u → P.items (P.before π r) ⊆ P.items (P.before π u) := by
    intro r u h i hi
    simp only [items, before, mem_filter, mem_univ, true_and] at hi ⊢
    exact hi.trans_le h
  cases m with
  | zero => exact Or.inl (empty_subset _)
  | succ m =>
    cases n with
    | zero => exact Or.inr (empty_subset _)
    | succ n =>
      rw [cut, cut]
      split
      · next hm =>
        split
        · next hn =>
          exact (le_total (π (.inr ⟨m, hm⟩)) (π (.inr ⟨n, hn⟩))).imp (mono _ _) (mono _ _)
        · exact Or.inl (subset_univ _)
      · exact Or.inr (subset_univ _)

/-- Exact marker sums force the increasing chain of bin boundaries. Assign
    each item to the first cut containing it, then use both strict size bounds. -/
theorem partition_of_matching (π : P.Order) (h : ∀ j, P.A π j = P.target j) :
    P.HasPartition := by
  have mono : ∀ m n, m ≤ n → n ≤ P.k → P.cut π m ⊆ P.cut π n := by
    intro m n hmn hn
    rcases hmn.eq_or_lt with rfl | hlt
    · exact Subset.rfl
    rcases P.cuts_nested π m n with he | he
    · exact he
    have hle := sum_le_sum_of_subset (f := P.p) he
    rw [P.cut_mass π h n hn, P.cut_mass π h m (hmn.trans hn)] at hle
    exact False.elim ((Nat.mul_lt_mul_of_pos_right hlt P.hB).not_ge hle)
  have last (i : P.Item) : i ∈ P.cut π (P.k - 1 + 1) := by
    rw [cut, dite_eq_right (lt_irrefl _)]
    exact mem_univ _
  have hex (i : P.Item) : ∃ n, i ∈ P.cut π (n + 1) := ⟨P.k - 1, last i⟩
  let b : P.Item → Fin P.k := fun i => ⟨Nat.find (hex i), by
    have := Nat.find_min' (hex i) (last i)
    have := P.hk
    omega⟩
  have heq : ∀ n ≤ P.k, P.firstBins b n = P.cut π n := by
    intro n hn
    ext i
    simp only [firstBins, mem_filter, mem_univ, true_and]
    constructor
    · intro hi
      exact mono _ _ (Nat.succ_le_of_lt hi) hn (Nat.find_spec (hex i))
    · cases n with
      | zero => simp [cut]
      | succ n => exact fun hi => Nat.lt_succ_of_le (Nat.find_min' (hex i) hi)
  refine ⟨b, fun n => ?_⟩
  have hd := P.bin_diff b n
  rw [heq _ n.isLt, heq _ n.isLt.le] at hd
  have hm := sum_sdiff (f := P.p) (mono n.val (n.val + 1) (by omega) n.isLt)
  rw [hd, P.cut_mass π h _ n.isLt.le, P.cut_mass π h _ n.isLt, Nat.succ_mul n.val P.B] at hm
  have hsum : ∑ i ∈ univ.filter (fun i => b i = n), P.p i = P.B :=
    Nat.add_right_cancel (hm.trans (Nat.add_comm _ _))
  exact ⟨P.triple_card _ hsum, hsum⟩

/-! ## Quantitative separation -/

private def excess (π : P.Order) (j : P.Marker) : ℚ :=
  hinge (P.Y j) (P.X_before π (.inr j)) - (1 - P.Y j)

private theorem cost_excess (π : P.Order) :
    P.wholeArmCost π - P.C₀ = ∑ j, P.excess π j := by
  unfold excess C₀
  rw [P.wholeArmCost_eq]
  conv => rhs; rw [sum_sub_distrib]
  ring

private theorem excess_bounds (π : P.Order) (j : P.Marker) :
    1 / 2 * |P.X_before π (.inr j) - P.Y j| ≤ P.excess π j ∧
    P.excess π j ≤ |P.X_before π (.inr j) - P.Y j| :=
  hinge_bounds (P.Y_bounds j).1 (P.Y_bounds j).2 _

theorem matching_cost (π : P.Order) (h : ∀ j, P.A π j = P.target j) :
    P.wholeArmCost π - P.C₀ < P.ε / 128 := by
  have hle (j : P.Marker) : P.excess π j ≤ P.ε / (128 * P.k) := by
    have he := P.marker_prefix_error π j
    rw [h j] at he
    refine (P.excess_bounds π j).2.trans ?_
    rw [Y, abs_of_nonneg he.1]
    exact he.2
  rw [P.cost_excess]
  refine (sum_le_sum (fun j _ => hle j)).trans_lt ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, P.marker_count]
  have hk := P.k_pos
  have he := P.eps_pos
  field_simp
  linarith

/-- Integer item sums ensure a single mismatch has a macroscopic hinge penalty. -/
private theorem mismatch_distance (π : P.Order) (j : P.Marker) (h : P.A π j ≠ P.target j) :
    P.ε / 2 - P.ε / (128 * P.k) ≤ |P.X_before π (.inr j) - P.Y j| := by
  have he := P.marker_prefix_error π j
  have hpos : 0 ≤ P.ε / (128 * P.k) := div_nonneg P.eps_pos.le (by positivity)
  unfold Y
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hs : (P.A π j : ℚ) + 1 ≤ P.target j := by exact_mod_cast Nat.succ_le_of_lt hlt
    refine le_trans ?_ (neg_le_abs _)
    linarith [mul_le_mul_of_nonneg_left hs P.eps_pos.le]
  · have hs : (P.target j : ℚ) + 1 ≤ P.A π j := by exact_mod_cast Nat.succ_le_of_lt hgt
    refine le_trans ?_ (le_abs_self _)
    linarith [mul_le_mul_of_nonneg_left hs P.eps_pos.le]

theorem mismatching_cost (π : P.Order) (j : P.Marker) (h : P.A π j ≠ P.target j) :
    P.ε / 5 < P.wholeArmCost π - P.C₀ := by
  rw [P.cost_excess]
  have hn : ∀ i ∈ univ, 0 ≤ P.excess π i := fun i _ =>
    le_trans (mul_nonneg (by norm_num) (abs_nonneg _)) (P.excess_bounds π i).1
  refine lt_of_lt_of_le ?_ (single_le_sum hn (mem_univ j))
  linarith [(P.excess_bounds π j).1, P.mismatch_distance π j h, P.error_le, P.eps_pos]

theorem yes_cost (h : P.HasPartition) : ∃ π : P.Order, P.wholeArmCost π < P.U := by
  obtain ⟨π, hπ⟩ := P.matching_order h
  exact ⟨π, by linarith [P.matching_cost π hπ, P.rounding_bounds.1, P.eps_pos]⟩

/-- The quantifier ranges over all permutations, not only ordered markers. -/
theorem no_cost (h : ¬ P.HasPartition) (π : P.Order) : P.U + P.ε / 20 < P.wholeArmCost π := by
  have hn : ¬ ∀ j, P.A π j = P.target j := fun he => h (P.partition_of_matching π he)
  obtain ⟨j, hj⟩ := not_forall.mp hn
  linarith [P.mismatching_cost π j hj, P.rounding_bounds.2, P.eps_pos]

end Instance

end JoinOrder.FloorPhase
