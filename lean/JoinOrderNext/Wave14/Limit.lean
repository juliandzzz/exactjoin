import JoinOrderNext.H2Shape
import JoinOrderNext.TreeApprox.Contract
import JoinOrderNext.Wave14.Prerequisites

/-!
# Fractional demand on an oriented hash-join plan

The left input blocks; only the right input inherits demand. Zero demand
denotes the right-limit startup cost, not execution of an empty query.
The fixed-terminal transformation acts on charged supports (including scans).
Only without an active floor does it amount to shrinking one raw base.
-/

namespace JoinOrderNext.Wave14.Limit

open JoinOrder

open JoinTree QueryGraph TreeApprox
open TreeClsMT (Reorient)

variable {V : Type*} [Fintype V] [DecidableEq V]

structure Price where
  a : ℚ
  b : ℚ
  g : ℚ
  scan : ℚ := 0

def Price.Nonneg (c : Price) : Prop := 0 ≤ c.a ∧ 0 ≤ c.b ∧ 0 ≤ c.g ∧ 0 ≤ c.scan

def J (p : Problem V) (c : Price) : JoinTree V → ℚ → ℚ
  | .leaf i, t => c.scan * t * p.card {i}
  | .join l r, t => J p c l 1 + J p c r t + c.a * p.card l.leafSet +
      c.b * t * p.card r.leafSet + c.g * t * p.card (l.leafSet ∪ r.leafSet)

def Optimal (p : Problem V) (c : Price) (t : ℚ) (u : JoinTree V) : Prop :=
  IsValidPlan p u ∧ ∀ v, IsValidPlan p v → J p c u t ≤ J p c v t

variable {p : Problem V} {c : Price} {u v : JoinTree V} {t : ℚ}

/-- Both endpoints are evaluated on the *same* physically oriented tree. -/
theorem affine (p : Problem V) (c : Price) (u : JoinTree V) (t : ℚ) :
    J p c u t = J p c u 0 + t * (J p c u 1 - J p c u 0) := by
  induction u with
  | leaf i => simp only [J]; ring
  | join l r _ ih => simp only [J]; rw [ih]; ring

theorem endpoints (hp : ∀ S, 0 ≤ p.card S) (hc : c.Nonneg) (u : JoinTree V) :
    0 ≤ J p c u 0 ∧ J p c u 0 ≤ J p c u 1 := by
  induction u with
  | leaf i => simpa [J] using mul_nonneg hc.2.2.2 (hp {i})
  | join l r il ir =>
    simp only [J, mul_zero, zero_mul, mul_one, add_zero]
    exact ⟨add_nonneg (add_nonneg (il.1.trans il.2) ir.1) (mul_nonneg hc.1 (hp _)),
      by linarith only [ir.2, mul_nonneg hc.2.1 (hp r.leafSet),
        mul_nonneg hc.2.2.1 (hp (l.leafSet ∪ r.leafSet))]⟩

/-- Cross-multiplied; no assumption of positive optimum is needed. -/
theorem static_regret (hp : ∀ S, 0 ≤ p.card S) (hc : c.Nonneg)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hu : Optimal p c 1 u) (hv : IsValidPlan p v) :
    t * J p c u t ≤ J p c v t := by
  have h : J p c u t ≤ J p c u 1 := by
    rw [affine p c u t]
    linarith only [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr (endpoints hp hc u).2)]
  refine (mul_le_mul_of_nonneg_left (h.trans (hu.2 _ hv)) ht).trans ?_
  rw [affine p c v t]
  linarith only [mul_nonneg (sub_nonneg.mpr ht1) (endpoints hp hc v).1]

/-! ## One probe path and the terminal scan -/

def terminal : JoinTree V → V
  | .leaf i => i
  | .join _ r => terminal r

omit [Fintype V] in
theorem terminal_mem (u : JoinTree V) : terminal u ∈ u.leafSet := by
  induction u with
  | leaf i => simp [terminal]
  | join l r _ ih => rw [terminal, leafSet_join]; exact Finset.mem_union_right _ ih

def builds (p : Problem V) : JoinTree V → ℚ
  | .leaf _ => 0
  | .join l r => p.card l.leafSet + builds p l + builds p r

/-- Scale exactly the supports containing the chosen terminal. -/
def scale (p : Problem V) (s : V) (t : ℚ) : Problem V where
  Adj := p.Adj
  card S := if s ∈ S then t * p.card S else p.card S

theorem scale_valid (p : Problem V) (s : V) (t : ℚ) (u : JoinTree V) :
    IsValidPlan (scale p s t) u ↔ IsValidPlan p u := by
  unfold IsValidPlan
  refine and_congr Iff.rfl ?_
  induction u with
  | leaf i => rfl
  | join l r il ir => rw [NoCrossProducts, NoCrossProducts, il, ir]; rfl

/-- For a raw product table this changes just one base, not its incident edges. -/
theorem scale_raw (s : V) (t : ℚ) (b : V → ℚ) (factor : Finset V → ℚ)
    (raw : ∀ S, p.card S = (∏ i ∈ S, b i) * factor S) (S : Finset V) :
    (scale p s t).card S = (∏ i ∈ S, if i = s then t * b i else b i) * factor S := by
  have aux (U : Finset V) (hs : s ∉ U) :
      (∏ i ∈ U, if i = s then t * b i else b i) = ∏ i ∈ U, b i := by
    refine Finset.prod_congr rfl fun i hi => ite_eq_right ?_
    rintro rfl; exact hs hi
  by_cases hs : s ∈ S
  · simp only [scale, ite_eq_left hs, raw]
    rw [← Finset.prod_erase_mul _ b hs,
      ← Finset.prod_erase_mul _ (fun i => if i = s then t * b i else b i) hs,
      aux _ (Finset.notMem_erase _ _), ite_eq_left rfl]
    ring
  · simp only [scale, ite_eq_right hs, raw, aux S hs]

private theorem off_path (p : Problem V) (c : Price) (s : V) (t : ℚ) (u : JoinTree V)
    (hs : s ∉ u.leafSet) : J (scale p s t) c u 1 = J p c u 1 ∧
      COut (scale p s t) u = COut p u := by
  induction u with
  | leaf i => rw [leafSet_leaf] at hs; simp only [J, scale, ite_eq_right hs, COut_leaf, and_self]
  | join l r il ir =>
    rw [leafSet_join] at hs
    have hl := fun h => hs (Finset.mem_union_left _ h)
    have hr := fun h => hs (Finset.mem_union_right _ h)
    rw [J, J, COut_join, COut_join, (il hl).1, (ir hr).1, (il hl).2, (ir hr).2]
    simp only [scale, ite_eq_right hl, ite_eq_right hr, ite_eq_right hs, and_self]

/-- Full-demand evaluation after terminal reweighting, even for asymmetric prices. -/
theorem fixed_terminal (p : Problem V) (c : Price) (t : ℚ) (hn : u.leaves.Nodup) :
    J p c u t = J (scale p (terminal u) t) c u 1 := by
  induction u with
  | leaf i => simp [J, terminal, scale, mul_assoc]
  | join l r _ ih =>
    have hm := terminal_mem r
    have hl := Finset.disjoint_right.mp (children_leafSets_disjoint l r hn) hm
    have hr := (List.nodup_append.mp hn).2.1
    rw [terminal, J, J, (off_path p c _ t l hl).1, ih hr]
    simp only [scale, ite_eq_right hl, ite_eq_left hm, ite_eq_left (Finset.mem_union_right l.leafSet hm)]
    ring

/-- Equation (1): the weighted output sum is ordinary `COut` on the scaled table. -/
theorem terminal_gauge (p : Problem V) (c : Price) (t : ℚ) (hn : u.leaves.Nodup) :
    J p c u t = (c.b + c.scan) *
        ((∑ i ∈ u.leafSet, p.card {i}) - (1 - t) * p.card {terminal u}) -
      c.b * t * p.card u.leafSet + (c.a - c.b) * builds p u +
      (c.b + c.g) * COut (scale p (terminal u) t) u := by
  induction u generalizing t with
  | leaf i => simp [J, builds, terminal]; ring
  | join l r il ir =>
    have hd := children_leafSets_disjoint l r hn
    obtain ⟨hnl, hnr, _⟩ := List.nodup_append.mp hn
    have h1 : scale p (terminal l) 1 = p := by simp [scale]
    have hm := terminal_mem r
    have hl := Finset.disjoint_right.mp hd hm
    rw [J, il 1 hnl, ir t hnr, h1, leafSet_join, Finset.sum_union hd, builds,
      terminal, COut_join, (off_path p c _ t l hl).2]
    simp only [scale, ite_eq_left (Finset.mem_union_right l.leafSet hm)]
    ring

theorem gauge_shift (p : Problem V) (c : Price) (t : ℚ) (hn : u.leaves.Nodup) :
    J p ⟨c.a - c.b, 0, c.g + c.b, c.scan + c.b⟩ u t =
      J p c u t + c.b * t * p.card u.leafSet := by
  rw [terminal_gauge _ _ _ hn, terminal_gauge p c t hn]
  dsimp; ring

/-! ## Symmetric prices: solve ordinary output instances and orient toward `s`. -/

omit [Fintype V] in
private theorem orient_to (u : JoinTree V) (s : V) :
    ∃ v, Reorient u v ∧ (s ∈ u.leafSet → terminal v = s) := by
  induction u with
  | leaf i => exact ⟨_, .leaf i, fun h => (Finset.mem_singleton.mp h).symm⟩
  | join l r il ir =>
    obtain ⟨x, hx, ex⟩ := il
    obtain ⟨y, hy, ey⟩ := ir
    by_cases h : s ∈ l.leafSet
    · exact ⟨_, .reverse hx hy, fun _ => ex h⟩
    · refine ⟨_, .straight hx hy, fun hs => ey ?_⟩
      rw [leafSet_join] at hs
      exact (Finset.mem_union.mp hs).resolve_left h

/-- Only the last term depends on the shape once `s` is chosen. -/
def score (p : Problem V) (c : Price) (t : ℚ) (s : V) (u : JoinTree V) : ℚ :=
  (c.b + c.scan) * ((∑ i, p.card {i}) - (1 - t) * p.card {s}) -
    c.b * t * p.card Finset.univ + (c.b + c.g) * COut (scale p s t) u

theorem symmetric_score (hs : c.a = c.b) (hu : IsValidPlan p u) (t : ℚ) :
    J p c u t = score p c t (terminal u) u := by
  rw [terminal_gauge p c t hu.1.1, hu.1.2, hs, sub_self, zero_mul, add_zero]; rfl

/-- Exact comb reduction, in both directions. No assumption on the graph. -/
theorem symmetric_comb_reduction (p : Problem V) (hs : c.a = c.b) (t z : ℚ) :
    (∃ u, IsValidPlan p u ∧ ¬ IsBushy u ∧ J p c u t ≤ z) ↔
    ∃ s u, IsValidPlan (scale p s t) u ∧ ¬ IsBushy u ∧ score p c t s u ≤ z := by
  constructor
  · rintro ⟨u, hu, hb, hz⟩
    rw [symmetric_score hs hu] at hz
    exact ⟨_, u, (scale_valid _ _ _ _).mpr hu, hb, hz⟩
  · rintro ⟨s, u, hu, hb, hz⟩
    have hv := (scale_valid _ _ _ _).mp hu
    obtain ⟨v, h, he⟩ := orient_to u s
    have hv' := (H2.reorient_valid p h).mpr hv
    refine ⟨v, hv', ?_, ?_⟩
    · rwa [bushy_iff_two_cherries, H2.reorient_cherryCount h, ← bushy_iff_two_cherries]
    · rw [symmetric_score hs hv', he (by rw [hv.1.2]; simp)]
      unfold score
      rw [H2.reorient_COut _ h]; exact hz

/-- Shrinking supports containing `s` preserves contraction on connected joins. -/
theorem scale_contracting (hm : AntitoneOnJoins p) (hp : ∀ S, 0 ≤ p.card S)
    (s : V) (ht : 0 ≤ t) (ht1 : t ≤ 1) : AntitoneOnJoins (scale p s t) := by
  intro A S ha hS hn hsub
  have h := hm ha hS hn hsub
  by_cases hsa : s ∈ A
  · simpa only [scale, ite_eq_left hsa, ite_eq_left (hsub hsa)] using
      (show t * p.card S ≤ t * p.card A from mul_le_mul_of_nonneg_left h ht)
  · simp only [scale, ite_eq_right hsa]
    split
    · exact (mul_le_of_le_one_left (hp S) ht1).trans h
    · exact h

/-- Under contraction the same comb reduction covers *every* valid plan. -/
theorem symmetric_contracting (hm : AntitoneOnJoins p) (hp : ∀ S, 0 ≤ p.card S)
    (hs : c.a = c.b) (hc : 0 ≤ c.b + c.g) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hu : IsValidPlan p u) :
    ∃ v, IsValidPlan p v ∧ ¬ IsBushy v ∧ J p c v t ≤ J p c u t := by
  apply (symmetric_comb_reduction p hs t _).mpr
  obtain ⟨a, xs, ha, hle⟩ := linearize (scale_contracting hm hp (terminal u) ht ht1)
    ((scale_valid _ _ _ _).mpr hu)
  refine ⟨terminal u, _, ha, ?_, ?_⟩
  · cases xs with
    | nil => exact id
    | cons b ys =>
      rw [bushy_iff_two_cherries, caterpillar_cons, H2.cherries_caterpillar_join]
      exact Nat.not_succ_le_self 1
  · rw [symmetric_score hs hu]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hle hc) _

theorem symmetric_contracting_tree (d : AlgebraComplete.Factors p)
    (hg : (queryGraph p).IsTree) (hq : ∀ v w, (queryGraph p).Adj v w → d.q v w ≤ 1)
    (hs : c.a = c.b) (hc : 0 ≤ c.b + c.g) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hu : IsValidPlan p u) :
    ∃ v, IsValidPlan p v ∧ ¬ IsBushy v ∧ J p c v t ≤ J p c u t :=
  symmetric_contracting (fun _ _ ha hS _ => contracting_antitone d hg.isAcyclic hq ha hS)
    d.card_nn hs hc ht ht1 hu

/-! ## Z75: two minimal bushy witnesses on four-vertex paths -/

def H : Price := ⟨3, 1, 2, 0⟩

namespace Z75

/-- Bases `B,b,b,B` and induced edge factors `f,g,f`; no floor. -/
def path (B b f g : ℚ) : Problem (Fin 4) where
  Adj i j := i.val + 1 = j.val
  card S := (if 0 ∈ S then B else 1) * (if 1 ∈ S then b else 1) *
    (if 2 ∈ S then b else 1) * (if 3 ∈ S then B else 1) *
    (if 0 ∈ S ∧ 1 ∈ S then f else 1) * (if 1 ∈ S ∧ 2 ∈ S then g else 1) *
    (if 2 ∈ S ∧ 3 ∈ S then f else 1)

def small := path 2 1 (3/8) (3/4)
def equalFour := path 4 4 (1/16) 1

/-- The quantifier runs over both orientations of every path edge. -/
theorem strictly_contracting : ∀ i j, CrossAdj small i j →
    0 < small.card {i,j} ∧ small.card {i,j} < small.card {i} := by
  unfold CrossAdj small path
  decide +kernel

def bush : JoinTree (Fin 4) := .join (.join (.leaf 1) (.leaf 0)) (.join (.leaf 2) (.leaf 3))
def pipe : JoinTree (Fin 4) := .join (.leaf 0) (.join (.leaf 1) (.join (.leaf 2) (.leaf 3)))
def comb : JoinTree (Fin 4) := .join (.leaf 0) (.join (.join (.leaf 2) (.leaf 3)) (.leaf 1))

/-- Two independent Bellman lower bounds, at startup and full demand. The
    minimizing orientations need not be the same at the two endpoints. -/
private def Certificate (q : Problem (Fin 4)) (onlyComb : Bool)
    (B : Finset (Fin 4) → ℚ × ℚ) : Prop :=
  (∀ i, B {i} = (0, 0)) ∧ ∀ L R, Disjoint L R → HasCrossingEdge q L R →
    (onlyComb = true → L.card = 1 ∨ R.card = 1) →
    (B (L ∪ R)).1 ≤ (B L).2 + (B R).1 + 3 * q.card L ∧
    (B (L ∪ R)).2 ≤ (B L).2 + (B R).2 + 3 * q.card L + q.card R + 2 * q.card (L ∪ R)

private theorem lower {q : Problem (Fin 4)} {onlyComb : Bool} {B : Finset (Fin 4) → ℚ × ℚ}
    (cert : Certificate q onlyComb B) (w : JoinTree (Fin 4))
    (hn : w.leaves.Nodup) (hx : NoCrossProducts q w) (hc : onlyComb = true → ¬ IsBushy w) :
    (B w.leafSet).1 ≤ J q H w 0 ∧ (B w.leafSet).2 ≤ J q H w 1 := by
  induction w with
  | leaf i => simp [J, H, cert.1]
  | join l r il ir =>
    obtain ⟨hl, hr, _⟩ := List.nodup_append.mp hn
    have left := il hl hx.2.1 (fun h hb => hc h (.inr (.inl hb)))
    have right := ir hr hx.2.2 (fun h hb => hc h (.inr (.inr hb)))
    have step := cert.2 _ _ (children_leafSets_disjoint l r hn) hx.1 (by
      intro h
      cases l <;> cases r <;> simp
      exact (hc h (.inl ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩)).elim)
    simp only [H] at left right
    simp only [leafSet_join, J, H]
    constructor <;> linarith only [left.2, right.1, right.2, step.1, step.2]

/-- On disconnected masks the value is irrelevant: the same inequalities
    verify that such a mask cannot be reached from two legal subplans. -/
private def bounds (pair middle triple root : ℚ × ℚ) (S : Finset (Fin 4)) : ℚ × ℚ :=
  if S.card = 1 then (0, 0)
  else if S = {0, 1} ∨ S = {2, 3} then pair
  else if S = {1, 2} then middle
  else if S = {0, 1, 2} ∨ S = {1, 2, 3} then triple
  else if S = Finset.univ then root
  else (100, 100)

private def smallBounds (b : Bool) := bounds (3, 13/2) (3, 11/2) (6, 87/8)
  (if b then 12 else 47/4, 493/32)
private def equalBounds (b : Bool) := bounds (12, 18) (12, 48) (21, 33)
  (33, if b then 51 else 42)

private theorem small_cert : ∀ b, Certificate small b (smallBounds b) := by
  unfold Certificate HasCrossingEdge CrossAdj small path
  decide +kernel

private theorem equal_cert : ∀ b, Certificate equalFour b (equalBounds b) := by
  unfold Certificate HasCrossingEdge CrossAdj equalFour path
  decide +kernel

private theorem endpoints_lower {q : Problem (Fin 4)} {onlyComb : Bool}
    {B : Finset (Fin 4) → ℚ × ℚ} (cert : Certificate q onlyComb B)
    {w : JoinTree (Fin 4)} (hw : IsValidPlan q w) (hc : onlyComb = true → ¬ IsBushy w)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (B Finset.univ).1 + t * ((B Finset.univ).2 - (B Finset.univ).1) ≤ J q H w t := by
  have h := lower cert w hw.1.1 hw.2 hc
  rw [hw.1.2] at h
  rw [affine q H w t]
  linarith only [mul_le_mul_of_nonneg_left h.1 (sub_nonneg.mpr ht1),
    mul_le_mul_of_nonneg_left h.2 ht]

def CombOptimal (q : Problem (Fin 4)) (t : ℚ) (w : JoinTree (Fin 4)) : Prop :=
  IsValidPlan q w ∧ ¬ IsBushy w ∧ ∀ v, IsValidPlan q v → ¬ IsBushy v → J q H w t ≤ J q H v t

private theorem bushy : IsBushy bush := .inl ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩

/-- Both startup optima, including all admissible orientations of every comb. -/
theorem contracting_startup : Optimal small H 0 bush ∧ IsBushy bush ∧
    CombOptimal small 0 pipe ∧ J small H bush 0 = 47/4 ∧ J small H pipe 0 = 12 ∧
    J small H bush 0 < J small H pipe 0 := by
  refine ⟨⟨?_, ?_⟩, bushy, ⟨?_, by simp [pipe, IsBushy], ?_⟩, by decide +kernel⟩
  · simp only [bush, IsValidPlan, IsFullPlan, NoCrossProducts, HasCrossingEdge,
      CrossAdj, small, path]; decide +kernel
  · intro w hw
    have h := lower (small_cert false) w hw.1.1 hw.2 (by simp)
    rw [hw.1.2] at h
    exact le_trans (by decide +kernel : J small H bush 0 ≤ (smallBounds false Finset.univ).1) h.1
  · simp only [pipe, IsValidPlan, IsFullPlan, NoCrossProducts, HasCrossingEdge,
      CrossAdj, small, path]; decide +kernel
  · intro w hw hb
    have h := lower (small_cert true) w hw.1.1 hw.2 (fun _ => hb)
    rw [hw.1.2] at h
    exact le_trans (by decide +kernel : J small H pipe 0 ≤ (smallBounds true Finset.univ).1) h.1

/-- The candidate lines and their strict comparison extend beyond unit demand. -/
theorem equal_lines (t : ℚ) : J equalFour H bush t = 33 + 9 * t ∧
    J equalFour H comb t = 33 + 18 * t ∧ (0 < t → J equalFour H bush t < J equalFour H comb t) := by
  have h : J equalFour H bush 0 = 33 ∧ J equalFour H bush 1 = 42 ∧
      J equalFour H comb 0 = 33 ∧ J equalFour H comb 1 = 51 := by decide +kernel
  rw [affine equalFour H bush t, affine equalFour H comb t, h.1, h.2.1, h.2.2.1, h.2.2.2]
  exact ⟨by ring, by ring, fun ht => by linarith⟩

/-- Optimality holds throughout the physical interval, including both endpoints. -/
theorem equal_optimal (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Optimal equalFour H t bush ∧ IsBushy bush ∧ CombOptimal equalFour t comb := by
  refine ⟨⟨?_, ?_⟩, bushy, ?_, by simp [comb, IsBushy], ?_⟩
  · simp only [bush, IsValidPlan, IsFullPlan, NoCrossProducts, HasCrossingEdge,
      CrossAdj, equalFour, path]; decide +kernel
  · intro w hw
    have h := endpoints_lower (equal_cert false) hw (by simp) ht ht1
    rw [show equalBounds false Finset.univ = (33, 42) by decide +kernel] at h
    rw [(equal_lines t).1]
    refine le_trans ?_ h
    dsimp; exact le_of_eq (by ring)
  · simp only [comb, IsValidPlan, IsFullPlan, NoCrossProducts, HasCrossingEdge,
      CrossAdj, equalFour, path]; decide +kernel
  · intro w hw hb
    have h := endpoints_lower (equal_cert true) hw (fun _ => hb) ht ht1
    rw [show equalBounds true Finset.univ = (33, 51) by decide +kernel] at h
    rw [(equal_lines t).2.1]
    refine le_trans ?_ h
    dsimp; exact le_of_eq (by ring)

end Z75

/-! ## Sharpness on three relations, without adverse tie resolution -/

namespace Regret

/-- Bases `M,1,1` and induced edge factors `M⁻²,1`, in path order. -/
def path (M : ℚ) : Problem (Fin 3) where
  Adj i j := i.val + 1 = j.val
  card S := if 0 ∈ S then (if 1 ∈ S then M⁻¹ else M) else 1

theorem product_table {M : ℚ} (hm : 1 < M) (S : Finset (Fin 3)) :
    (path M).card S = (if 0 ∈ S then M else 1) *
      (if 0 ∈ S ∧ 1 ∈ S then (M⁻¹)^2 else 1) := by
  have h : M ≠ 0 := by linarith
  by_cases h0 : 0 ∈ S <;> by_cases h1 : 1 ∈ S <;> simp [path, h0, h1]
  field_simp

private def plan (i j k : Fin 3) (flip : Bool) : JoinTree (Fin 3) :=
  if flip then .join (.leaf k) (.join (.leaf i) (.leaf j))
  else .join (.join (.leaf i) (.leaf j)) (.leaf k)

def blocking := plan 1 0 2 false
def streaming := plan 1 0 2 true

variable {M a b g : ℚ} {w : JoinTree (Fin 3)}

private theorem shapes (hw : IsValidPlan (path M) w) :
    ∃ i j k d, w = plan i j k d ∧
      ((i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 2) ∨
       (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 1 ∧ k = 0)) := by
  have two {x : JoinTree (Fin 3)} (hx : On (path M) x.leafSet x) (h : x.leafSet.card = 2) :
      ∃ i j, x = .join (.leaf i) (.leaf j) := by
    cases x with
    | leaf i => simp at h
    | join l r =>
      obtain ⟨hl, hr, hc⟩ := joinChildren hx
      obtain ⟨he, hp, hq⟩ := legalCard hc
      obtain ⟨i, hi⟩ := (leafSet_card_eq_one_iff_leaf hl.2.1).mp (by omega)
      obtain ⟨j, hj⟩ := (leafSet_card_eq_one_iff_leaf hr.2.1).mp (by omega)
      exact ⟨i, j, by rw [hi, hj]⟩
  have shape : ∃ i j k d, w = plan i j k d := by
    have h : w.leafSet.card = 3 := by rw [hw.1.2]; simp
    cases w with
    | leaf i => simp at h
    | join l r =>
      obtain ⟨hl, hr, hc⟩ := joinChildren (on_univ_iff_valid.mpr hw)
      obtain ⟨he, hp, hq⟩ := legalCard hc
      rw [← hw.1.2] at he
      by_cases hl1 : l.leafSet.card = 1
      · obtain ⟨k, hk⟩ := (leafSet_card_eq_one_iff_leaf hl.2.1).mp hl1
        obtain ⟨i, j, hij⟩ := two hr (by omega)
        exact ⟨i, j, k, true, by rw [hk, hij]; rfl⟩
      · obtain ⟨k, hk⟩ := (leafSet_card_eq_one_iff_leaf hr.2.1).mp (by omega)
        obtain ⟨i, j, hij⟩ := two hl (by omega)
        exact ⟨i, j, k, false, by rw [hk, hij]; rfl⟩
  obtain ⟨i, j, k, d, rfl⟩ := shape
  refine ⟨i, j, k, d, rfl, ?_⟩
  cases d <;> simp [plan, IsValidPlan, IsFullPlan, NoCrossProducts, HasCrossingEdge,
    CrossAdj, path] at hw <;> omega

private theorem valid (M : ℚ) :
    IsValidPlan (path M) blocking ∧ IsValidPlan (path M) streaming := by
  simp only [blocking, streaming, plan, Bool.false_eq_true, ↓reduceIte, IsValidPlan,
    IsFullPlan, NoCrossProducts, HasCrossingEdge, CrossAdj, path]
  decide +kernel

/-- The cheaper pair is built against the final singleton. Both orientation
    choices are strict, even when comparing against the other path edge. -/
theorem full_unique (hm : 1 < M) (hab : b < a) (hb : 0 < b) (hg : 0 ≤ g) :
    ∀ w, Optimal (path M) ⟨a, b, g, 0⟩ 1 w ↔ w = blocking := by
  have gap (v) (hv : IsValidPlan (path M) v) : v = blocking ∨
      J (path M) ⟨a, b, g, 0⟩ blocking 1 < J (path M) ⟨a, b, g, 0⟩ v 1 := by
    have h1 := mul_pos (sub_pos.mpr hab) (sub_pos.mpr hm)
    have h2 := mul_pos (sub_pos.mpr hab) (sub_pos.mpr (inv_lt_one_of_one_lt₀ hm))
    have h3 := mul_pos (add_pos_of_pos_of_nonneg (hb.trans hab) hg)
      (sub_pos.mpr (inv_lt_one_of_one_lt₀ hm))
    obtain ⟨i, j, k, d, rfl, h⟩ := shapes hv
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      cases d <;> first | exact .inl rfl |
        (right; simp +decide [J, blocking, plan, path]; linarith only [h1, h2, h3])
  intro w
  constructor
  · intro hw
    exact (gap w hw.1).resolve_right (not_lt.mpr (hw.2 _ (valid M).1))
  · rintro rfl
    refine ⟨(valid M).1, fun v hv => ?_⟩
    rcases gap v hv with rfl | h
    · exact le_rfl
    · exact h.le

/-- Prices of the unique full optimum and its streaming competitor. -/
theorem lines (a b g M t : ℚ) :
    J (path M) ⟨a, b, g, 0⟩ blocking t =
      b * M + a + (a + g) * M⁻¹ + t * (b + g * M⁻¹) ∧
    J (path M) ⟨a, b, g, 0⟩ streaming t = 2 * a + t * (b * M + (b + 2 * g) * M⁻¹) := by
  simp +decide [J, blocking, streaming, plan, path]
  constructor <;> ring

private theorem exists_opt (M : ℚ) (c : Price) (t : ℚ) : ∃ w, Optimal (path M) c t w := by
  let F := {w | IsValidPlan (path M) w}
  have hf : F.Finite := by
    refine (Set.finite_range (fun e : Fin 3 × Fin 3 × Fin 3 × Bool =>
      plan e.1 e.2.1 e.2.2.1 e.2.2.2)).subset ?_
    intro w hw
    obtain ⟨i, j, k, d, he, _⟩ := shapes (M := M) hw
    exact ⟨⟨i, j, k, d⟩, he.symm⟩
  exact Set.exists_min_image F (fun w => J (path M) c w t) hf ⟨_, (valid M).1⟩

/-- For every fixed demand, no smaller constant works, even for the most
    favorable static tie policy. The denominator is an attained positive optimum. -/
theorem sharp (hab : b < a) (hb : 0 < b) (hg : 0 ≤ g) (ht : 0 < t) (ht1 : t ≤ 1)
    {r : ℚ} (hr : 0 ≤ r) (hr1 : r < 1 / t) :
    ∃ M, 1 < M ∧ (∃! u, Optimal (path M) ⟨a, b, g, 0⟩ 1 u) ∧
      ∃ v, Optimal (path M) ⟨a, b, g, 0⟩ t v ∧ 0 < J (path M) ⟨a, b, g, 0⟩ v t ∧
        ∀ u, Optimal (path M) ⟨a, b, g, 0⟩ 1 u →
          r < J (path M) ⟨a, b, g, 0⟩ u t / J (path M) ⟨a, b, g, 0⟩ v t := by
  let c : Price := ⟨a, b, g, 0⟩
  have den := mul_pos (sub_pos.mpr ((lt_div_iff₀ ht).mp hr1)) hb
  obtain ⟨M, hM⟩ := exists_gt (max 1 (r * (2 * a + (b + 2 * g)) / ((1 - r * t) * b)))
  obtain ⟨hm, large⟩ := max_lt_iff.mp hM
  have hm0 : 0 < M := lt_trans zero_lt_one hm
  have ha := hb.trans hab
  have hi := inv_pos.mpr hm0
  have hc : c.Nonneg := ⟨ha.le, hb.le, hg, le_rfl⟩
  have hp (S) : 0 ≤ (path M).card S := by
    simp only [path]; split_ifs <;> positivity
  have blocked : b * M ≤ J (path M) c blocking t := by
    rw [show J (path M) c blocking t = _ from (lines a b g M t).1]
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_right ha.le)
      (by positivity)) (by positivity)
  have cheap : r * J (path M) c streaming t < b * M := by
    rw [show J (path M) c streaming t = _ from (lines a b g M t).2]
    have hbg : 0 ≤ b + 2 * g := by positivity
    have bound := (mul_le_of_le_one_left (mul_nonneg hbg hi.le) ht1).trans
      (mul_le_of_le_one_right hbg (inv_lt_one_of_one_lt₀ hm).le)
    calc
      _ ≤ r * (2 * a + t * (b * M) + (b + 2 * g)) := by
        apply mul_le_mul_of_nonneg_left _ hr
        linarith only [bound]
      _ < _ := by linarith only [(div_lt_iff₀ den).mp large]
  have uniq := full_unique hm hab hb hg
  have stat := (uniq blocking).mpr rfl
  obtain ⟨v, hv⟩ := exists_opt M c t
  have pos := (mul_pos ht ((mul_pos hb hm0).trans_le blocked)).trans_le
    (static_regret hp hc ht.le ht1 stat hv.1)
  refine ⟨M, hm, ⟨blocking, stat, fun w hw => (uniq w).mp hw⟩, v, hv, pos, ?_⟩
  intro u hu
  rw [(uniq u).mp hu, lt_div_iff₀ pos]
  exact (mul_le_mul_of_nonneg_left (hv.2 _ (valid M).2) hr).trans_lt (cheap.trans_le blocked)

end Regret

end JoinOrderNext.Wave14.Limit
