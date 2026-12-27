import JoinOrder.Model
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distributed shuffles, tensor costs, shared plans and two-action uncertainty

The accounting theorem uses the original root-inclusive `COut`. All prices,
selectivity square roots, durations and mixing probabilities are exact rationals.
-/

namespace JoinOrder.Wave11

/-! ## Model A: one hash key per result -/

namespace Shuffle

variable {R K : Type*} [Fintype R] [DecidableEq R] [DecidableEq K]

/-- The selected crossing key can repeat, e.g. for equivalence-class joins. -/
structure Keys (R K : Type*) where
  initial : R → Option K
  crossing : Finset R → Finset R → K

def outputKey (k : Keys R K) : JoinTree R → Option K
  | .leaf v => k.initial v
  | .join l r => some (k.crossing l.leafSet r.leafSet)

def matched (p : Problem R) (k : Keys R K) (e : K) (t : JoinTree R) : ℚ :=
  if outputKey k t = some e then p.card t.leafSet else 0

def moved (p : Problem R) (k : Keys R K) (e : K) (t : JoinTree R) : ℚ :=
  if outputKey k t = some e then 0 else p.card t.leafSet

/-- S(T) counts both free singleton inputs and any already partitioned subplans. -/
def savings (p : Problem R) (k : Keys R K) : JoinTree R → ℚ
  | .leaf _ => 0
  | .join l r =>
    let e := k.crossing l.leafSet r.leafSet
    matched p k e l + matched p k e r + savings p k l + savings p k r

/-- J_A: shuffle the mismatched inputs and charge every join output, including the root. -/
def cost (p : Problem R) (k : Keys R K) (σ γ : ℚ) : JoinTree R → ℚ
  | .leaf _ => 0
  | .join l r =>
    let e := k.crossing l.leafSet r.leafSet
    σ * (moved p k e l + moved p k e r) + γ * p.card (l.leafSet ∪ r.leafSet) +
      cost p k σ γ l + cost p k σ γ r

private theorem moved_eq (p : Problem R) (k : Keys R K) (e : K) (t : JoinTree R) :
    moved p k e t = p.card t.leafSet - matched p k e t := by
  unfold moved matched
  split <;> simp

private theorem telescope (p : Problem R) (k : Keys R K) (σ γ : ℚ)
    (t : JoinTree R) (hn : t.leaves.Nodup) :
    cost p k σ γ t = (σ + γ) * COut p t +
      σ * ((∑ v ∈ t.leafSet, p.card {v}) - p.card t.leafSet - savings p k t) := by
  induction t with
  | leaf => simp [cost, savings]
  | join l r ihl ihr =>
    have hd := children_leafSets_disjoint l r hn
    obtain ⟨hl, hr, _⟩ := List.nodup_append.mp hn
    simp only [cost, savings, moved_eq, ihl hl, ihr hr, COut_join, JoinTree.leafSet_join,
      Finset.sum_union hd]
    ring

/-- No factorization, tree topology, or sign constraints are needed for accounting. -/
theorem accounting (p : Problem R) (k : Keys R K) (σ γ : ℚ) {t : JoinTree R}
    (ht : IsValidPlan p t) :
    cost p k σ γ t = (σ + γ) * COut p t +
      σ * ((∑ v : R, p.card {v}) - p.card Finset.univ - savings p k t) := by
  rw [telescope p k σ γ t ht.1.1, ht.1.2]

theorem optimal_iff_of_constant (p : Problem R) (k : Keys R K) {σ γ s : ℚ}
    (hpos : 0 < σ + γ) (hs : ∀ t, IsValidPlan p t → savings p k t = s) (t : JoinTree R) :
    (IsValidPlan p t ∧ ∀ u, IsValidPlan p u → cost p k σ γ t ≤ cost p k σ γ u) ↔
      IsOptimalPlan p t := by
  refine and_congr_right fun ht => forall_congr' fun u => imp_congr_right fun hu => ?_
  rw [accounting _ _ _ _ ht, accounting _ _ _ _ hu, hs _ ht, hs _ hu,
    add_le_add_iff_right, mul_le_mul_iff_right₀ hpos]

/-! Ordinary binary edges are their own keys. On a query tree the crossing edge
is unique; the proof works even with an arbitrary choice on a general graph. -/

noncomputable def edgeKeys (p : Problem R) (i : R → Option (Finset R)) : Keys R (Finset R) := by
  classical
  exact ⟨i, fun L U => if h : HasCrossingEdge p L U then
    {h.choose, h.choose_spec.2.choose} else ∅⟩

/-- A nonempty initial key must be incident and its owner has no second neighbor. -/
def LeafKeysOnly (p : Problem R) (i : R → Option (Finset R)) : Prop :=
  ∀ v e, i v = some e → ∃ w, v ≠ w ∧ CrossAdj p v w ∧ e = {v, w} ∧
    ∀ x, v ≠ x → CrossAdj p v x → x = w

variable {p : Problem R} {i : R → Option (Finset R)}

private theorem crossing_spec {L U : Finset R} (h : HasCrossingEdge p L U) :
    ∃ x ∈ L, ∃ y ∈ U, CrossAdj p x y ∧ (edgeKeys p i).crossing L U = {x, y} := by
  exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2.choose, h.choose_spec.2.choose_spec.1,
    h.choose_spec.2.choose_spec.2, dif_pos h⟩

private def credit (p : Problem R) (i : R → Option (Finset R)) : JoinTree R → ℚ
  | .leaf v => if (i v).isSome then p.card {v} else 0
  | .join _ _ => 0

private theorem matched_edge (hi : LeafKeysOnly p i) {t : JoinTree R} (ht : NoCrossProducts p t)
    {x y : R} (hx : x ∈ t.leafSet) (hy : y ∉ t.leafSet) (he : CrossAdj p x y) :
    matched p (edgeKeys p i) {x, y} t = credit p i t := by
  cases t with
  | leaf v =>
    obtain rfl : x = v := by simpa using hx
    have hne : x ≠ y := by simpa [ne_comm] using hy
    cases h : i x with
    | none => simp [matched, outputKey, edgeKeys, credit, h]
    | some e =>
      obtain ⟨w, _, _, rfl, huniq⟩ := hi x e h
      rw [huniq y hne he]
      simp [matched, outputKey, edgeKeys, credit, h]
  | join a b =>
    obtain ⟨v, hv, w, hw, _, hk⟩ := crossing_spec (i := i) ht.1
    have hne : ({v, w} : Finset R) ≠ {x, y} := by
      intro h
      have hmem : y ∈ ({v, w} : Finset R) := by rw [h]; simp
      apply hy
      rw [JoinTree.leafSet_join]
      rcases Finset.mem_insert.mp hmem with rfl | hyw
      · exact Finset.mem_union_left _ hv
      · exact Finset.mem_union_right _ ((Finset.mem_singleton.mp hyw).symm ▸ hw)
    simp [matched, outputKey, credit, hk, hne]

private theorem savings_credit (hi : LeafKeysOnly p i) (t : JoinTree R)
    (hn : t.leaves.Nodup) (ht : NoCrossProducts p t) :
    savings p (edgeKeys p i) t + credit p i t = ∑ v ∈ t.leafSet, credit p i (.leaf v) := by
  induction t with
  | leaf => simp [savings]
  | join l r ihl ihr =>
    have hd := children_leafSets_disjoint l r hn
    obtain ⟨hl, hr, _⟩ := List.nodup_append.mp hn
    obtain ⟨x, hx, y, hy, he, hk⟩ := crossing_spec (i := i) ht.1
    have hL := matched_edge hi ht.2.1 hx (Finset.disjoint_right.mp hd hy) he
    have hR := matched_edge hi ht.2.2 hy (Finset.disjoint_left.mp hd hx) he.symm
    rw [Finset.pair_comm] at hR
    simp only [savings, hk, hL, hR, credit, JoinTree.leafSet_join, Finset.sum_union hd]
    have hlc := ihl hl ht.2.1
    have hrc := ihr hr ht.2.2
    simp only [credit] at hlc hrc
    linarith

/-- Every keyed degree-one relation is saved exactly once, and no internal result is. -/
theorem savings_eq_leaf_sum (hi : LeafKeysOnly p i) {t : JoinTree R} (ht : IsValidPlan p t) :
    savings p (edgeKeys p i) t = ∑ v : R, if (i v).isSome then p.card {v} else 0 := by
  have h := savings_credit hi t ht.1.1 ht.2
  have hz : credit p i t = 0 := by
    cases t with
    | join => rfl
    | leaf v =>
      cases hk : i v with
      | none => simp [credit, hk]
      | some e =>
        obtain ⟨w, hne, _⟩ := hi _ _ hk
        have hw : w ∈ (JoinTree.leaf v).leafSet := ht.1.2.symm ▸ Finset.mem_univ w
        exact (hne (by simpa [eq_comm] using hw)).elim
  rw [hz, add_zero, ht.1.2] at h
  exact h

theorem edge_optimal_iff (hi : LeafKeysOnly p i) {σ γ : ℚ} (hpos : 0 < σ + γ) (t : JoinTree R) :
    (IsValidPlan p t ∧ ∀ u, IsValidPlan p u →
      cost p (edgeKeys p i) σ γ t ≤ cost p (edgeKeys p i) σ γ u) ↔ IsOptimalPlan p t :=
  optimal_iff_of_constant _ _ hpos (fun _ ht => savings_eq_leaf_sum hi ht) t

end Shuffle

/-! ## Tensor and reciprocal charges -/

/-- The five binary parenthesizations of a four-vertex interval, up to child swaps. -/
inductive Four where
  | leftComb | leftInner | balanced | rightInner | rightComb
  deriving DecidableEq

/-- Use the edge label at the split for each join. -/
def Four.fold {A E : Type*} (join : A → A → E → A) (a b c d : A) (f g h : E) : Four → A
  | .leftComb => join (join (join a b f) c g) d h
  | .leftInner => join (join a (join b c g) f) d h
  | .balanced => join (join a b f) (join c d h) g
  | .rightInner => join a (join (join b c g) d h) f
  | .rightComb => join a (join b (join c d h) g) f

namespace Tensor

/-- With selectivity `u²`, the result is `z = x y u²` and `√(xyz) = x y u`
for positive inputs. This needs no rational square roots of the base sizes. -/
def tensor (x y u : ℚ) : ℚ := x * y * u

def reciprocal (x y u : ℚ) : ℚ := -(x + y + x * y * u ^ 2) / tensor x y u

theorem tensor_root {x y u : ℚ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) :
    0 < tensor x y u ∧ tensor x y u ^ 2 = x * y * (x * y * u ^ 2) := by
  unfold tensor
  exact ⟨by positivity, by ring⟩

/-- `true` joins the left pair first; `false` joins the right pair first. -/
def p3 (price : ℚ → ℚ → ℚ → ℚ) (a b c u v : ℚ) (left : Bool) : ℚ :=
  if left then price a b u + price (a * b * u ^ 2) c v
  else price b c v + price a (b * c * v ^ 2) u

variable {a b c u v : ℚ}

/-- The scale is the center size times the full output size. -/
theorem p3_gap (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) :
    (p3 reciprocal a b c u v true - p3 reciprocal a b c u v false) *
      (b * (a * b * c * u ^ 2 * v ^ 2)) =
    p3 tensor a b c u v true - p3 tensor a b c u v false := by
  simp only [p3, Bool.false_eq_true, if_false, if_true, reciprocal, tensor]
  field_simp
  ring

theorem p3_sameOpt (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) (hv : 0 < v)
    (t : Bool) :
    (∀ s, p3 reciprocal a b c u v t ≤ p3 reciprocal a b c u v s) ↔
    (∀ s, p3 tensor a b c u v t ≤ p3 tensor a b c u v s) := by
  have hg := p3_gap ha hb hc hu hv
  have hs : 0 < b * (a * b * c * u ^ 2 * v ^ 2) := by positivity
  refine forall_congr' fun s => ?_
  rw [← mul_le_mul_iff_left₀ hs]
  cases t <;> cases s <;> constructor <;> intro h <;> linarith only [hg, h]

/-- Z60: bases `(1,1,4,1)`, selectivities `(1/4,1/4,1/9)`. Each fold carries
the size and cumulative bill of its interval. -/
def z60 (price : ℚ → ℚ → ℚ → ℚ) (t : Four) : ℚ :=
  (Four.fold (fun (l r : ℚ × ℚ) u =>
    (l.1 * r.1 * u ^ 2, l.2 + r.2 + price l.1 r.1 u))
    (1, 0) (1, 0) (4, 0) (1, 0) (1/2 : ℚ) (1/2) (1/3) t).2

theorem z60_reversal :
    z60 tensor .leftComb = 13/12 ∧ z60 tensor .rightComb = 29/18 ∧
    (13/12 : ℚ) < 29/18 ∧
    z60 reciprocal .rightComb = -379/12 ∧ z60 reciprocal .leftComb = -173/6 ∧
    (-379/12 : ℚ) < -173/6 ∧
    (∀ t, t ≠ .leftComb → z60 tensor .leftComb < z60 tensor t) ∧
    (∀ t, t ≠ .rightComb → z60 reciprocal .rightComb < z60 reciprocal t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try intro t; cases t
  all_goals norm_num [z60, Four.fold, reciprocal, tensor]

end Tensor

/-! ## Unlimited parallelism: one recipe per support -/

namespace Span

/-- A support has finitely many admissible recipes. `none` is a free leaf;
every binary split goes to smaller ranks (for joins, support cardinality).
One can take `S` to be just the connected nonempty supports. -/
structure Space (S : Type*) where
  rank : S → ℕ
  duration : S → ℚ
  cuts : (s : S) → Finset (Option ({t // rank t < rank s} × {t // rank t < rank s}))
  live : ∀ s, (cuts s).Nonempty

namespace Space

variable {S : Type*} (d : Space S)

def arrival (s : S) (time : {t // d.rank t < d.rank s} → ℚ) :
    Option ({t // d.rank t < d.rank s} × {t // d.rank t < d.rank s}) → ℚ
  | none => 0
  | some (l, r) => d.duration s + max (time l) (time r)

/-- Standalone plans may use independently chosen subplans at every occurrence. -/
inductive TreeSpan : S → ℚ → Prop where
  | leaf {s} (h : none ∈ d.cuts s) : TreeSpan s 0
  | join {s : S} {l r : {t // d.rank t < d.rank s}} {x y : ℚ}
      (h : some (l, r) ∈ d.cuts s) (hl : TreeSpan l.val x) (hr : TreeSpan r.val y) :
      TreeSpan s (d.duration s + max x y)

/-- A single consistent finish time and a witnessing recipe for each support.
Unused supports can be pruned. Ranks preclude cycles. -/
def IsDAG (time : S → ℚ) : Prop :=
  ∀ s, ∃ c ∈ d.cuts s, time s = d.arrival s (fun t => time t.val) c

def opt (s : S) : ℚ :=
  (d.cuts s).inf' (d.live s) (d.arrival s (fun t => opt t.val))
termination_by d.rank s
decreasing_by exact t.property

/-- Every support has an attaining split, all for the same time table. -/
theorem opt_isDAG : d.IsDAG d.opt := by
  intro s
  rw [opt]
  exact Finset.exists_mem_eq_inf' _ _

variable {d}

theorem IsDAG.unfold_tree {time : S → ℚ} (ht : d.IsDAG time) (s : S) :
    d.TreeSpan s (time s) := by
  induction s using (measure d.rank).wf.induction with
  | h s ih =>
    obtain ⟨c, hc, heq⟩ := ht s
    rw [heq]
    rcases c with _ | ⟨l, r⟩
    · exact .leaf hc
    · exact .join hc (ih l.val l.property) (ih r.val r.property)

theorem TreeSpan.opt_le {s : S} {x : ℚ} (h : d.TreeSpan s x) : d.opt s ≤ x := by
  induction h with
  | leaf hc =>
    rw [opt]
    exact Finset.inf'_le _ hc
  | join hc _ _ ihl ihr =>
    rw [opt]
    apply le_trans (Finset.inf'_le _ hc)
    exact add_le_add_right (max_le_max ihl ihr) _

variable (d)

theorem individual_optimum (s : S) : IsLeast {x | d.TreeSpan s x} (d.opt s) :=
  ⟨d.opt_isDAG.unfold_tree s, fun _ h => TreeSpan.opt_le h⟩

/-- The joint minimum makespan equals the maximum of the individual minima,
not the sum. The same DAG attains this for every nonempty target set. -/
theorem joint_optimum (Q : Finset S) (hQ : Q.Nonempty) :
    IsLeast {m | ∃ time, d.IsDAG time ∧ Q.sup' hQ time = m} (Q.sup' hQ d.opt) := by
  refine ⟨⟨d.opt, d.opt_isDAG, rfl⟩, ?_⟩
  rintro _ ⟨time, ht, rfl⟩
  exact Finset.sup'_mono_fun fun s _ => (ht.unfold_tree s).opt_le

end Space
end Span

/-! ## Work of two shared path targets -/

namespace Shared

/-- Endpoints identify a support. With fixed bases and factors its cardinality
does not depend on the split, so identical entries are paid only once. -/
structure Interval where
  lo : ℕ
  hi : ℕ
  size : ℚ
  paid : List ((ℕ × ℕ) × ℚ)

def base (i : ℕ) (b : ℚ) : Interval := ⟨i, i, b, []⟩

def merge (l r : Interval) (f : ℚ) : Interval :=
  let z := l.size * r.size * f
  ⟨l.lo, r.hi, z, ((l.lo, r.hi), z) :: (l.paid ++ r.paid)⟩

def work (l r : Interval) : ℚ :=
  ((l.paid ++ r.paid).eraseDups.map Prod.snd).sum

def z61 (t : Four) : ℚ :=
  work (merge (base 0 1) (base 1 1) (1/2))
    (Four.fold merge (base 0 1) (base 1 1) (base 2 1) (base 3 1) (1/2) (1/2) (1/10) t)

/-- Unit bases make these three factors the multipliers in either direction.
Only the balanced split is not left-deep up to swapping children. -/
theorem z61_ld_gap :
    (∀ f ∈ ([1/2, 1/2, 1/10] : List ℚ), 0 < f ∧ f < 1) ∧
    z61 .balanced = 5/8 ∧ z61 .rightComb = 27/40 ∧ (5/8 : ℚ) < 27/40 ∧
    ∀ t, t ≠ .balanced → 27/40 ≤ z61 t := by
  refine ⟨by norm_num, ?_, ?_, by norm_num, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro t; cases t <;> decide +kernel

def first : Four → Interval :=
  Four.fold merge (base 0 4) (base 1 16) (base 2 1) (base 3 8) (1/16) (1/8) (1/4)

def second : Four → Interval :=
  Four.fold merge (base 1 16) (base 2 1) (base 3 8) (base 4 2) (1/8) (1/4) (1/4)

def z62 (l r : Four) : ℚ := work (first l) (second r)

/-- Within the overlap `123`, the only crossing intervals are `12` and `23`. -/
def crossing (l r : Four) : Bool :=
  let paid := ((first l).paid ++ (second r).paid).map Prod.fst
  paid.contains (1, 2) && paid.contains (2, 3)

theorem z62_nonlaminar_gap :
    crossing .leftInner .rightInner = true ∧ z62 .leftInner .rightInner = 17/2 ∧
    crossing .rightInner .leftComb = false ∧ z62 .rightInner .leftComb = 9 ∧
    (17/2 : ℚ) < 9 ∧
    ∀ l r, 17/2 ≤ z62 l r ∧ (crossing l r = false → 9 ≤ z62 l r) := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num, ?_⟩
  all_goals try intro l r; cases l <;> cases r
  all_goals decide +kernel

end Shared

/-! ## Two-action minimax on a three-path

The first merge fixes the entire plan: after its observation only the root
remains. Thus the admissible first-action probabilities are `{0,1}` for both
deterministic policy classes (D,A), and `[0,1]` for both mixed classes (R,B).
The supremum is taken *after* mixing, and need not be attained. -/

namespace TwoAction

variable {S F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- The two columns are normalized excesses over the scenario optimum. -/
structure Game (S F : Type*) [Zero F] [LE F] where
  left : S → F
  right : S → F
  left_nonneg : ∀ s, 0 ≤ left s
  right_nonneg : ∀ s, 0 ≤ right s
  optimal : ∀ s, left s = 0 ∨ right s = 0

def Game.ratio (g : Game S F) (p : F) (s : S) : F :=
  1 + (p * g.left s + (1 - p) * g.right s)

def Game.risks (g : Game S F) (allow : F → Prop) : Set F :=
  {r | ∃ p, allow p ∧ IsLUB (Set.range (g.ratio p)) r}

variable [Nonempty S] {g : Game S F} {a b : F}

private theorem scale_bound {f : S → F} {x p z : F} (hx : IsLUB (Set.range f) x)
    (hp : 0 ≤ p) (h : ∀ s, p * f s ≤ z) : p * x ≤ z := by
  rcases hp.eq_or_lt with he | hp
  · obtain ⟨s⟩ := ‹Nonempty S›
    simpa [← he] using h s
  · rw [mul_comm, ← le_div_iff₀ hp]
    apply hx.2
    rintro _ ⟨s, rfl⟩
    rw [le_div_iff₀ hp, mul_comm]
    exact h s

/-- Risk of every mixture, for arbitrary scenario sets with existing suprema. -/
theorem worst_mix (ha : IsLUB (Set.range g.left) a) (hb : IsLUB (Set.range g.right) b)
    {p : F} (hp : p ∈ Set.Icc (0 : F) 1) :
    IsLUB (Set.range (g.ratio p)) (1 + max (p * a) ((1 - p) * b)) := by
  have hq := sub_nonneg.mpr hp.2
  constructor
  · rintro _ ⟨s, rfl⟩
    unfold Game.ratio
    apply add_le_add_right
    rcases g.optimal s with hs | hs
    · rw [hs, mul_zero, zero_add]
      exact (mul_le_mul_of_nonneg_left (hb.1 ⟨s, rfl⟩) hq).trans (le_max_right _ _)
    · rw [hs, mul_zero, add_zero]
      exact (mul_le_mul_of_nonneg_left (ha.1 ⟨s, rfl⟩) hp.1).trans (le_max_left _ _)
  · intro z hz
    change 1 + _ ≤ z
    rw [add_comm, ← le_sub_iff_add_le]
    apply max_le
    · apply scale_bound ha hp.1
      intro s
      have h : g.ratio p s ≤ z := hz ⟨s, rfl⟩
      unfold Game.ratio at h
      linarith only [h, mul_nonneg hq (g.right_nonneg s)]
    · apply scale_bound hb hq
      intro s
      have h : g.ratio p s ≤ z := hz ⟨s, rfl⟩
      unfold Game.ratio at h
      linarith only [h, mul_nonneg hp.1 (g.left_nonneg s)]

/-- D = A, including ties and zero excesses. -/
theorem deterministic_minimax (ha : IsLUB (Set.range g.left) a)
    (hb : IsLUB (Set.range g.right) b) :
    IsLeast (g.risks (fun p => p = 0 ∨ p = 1)) (1 + min a b) := by
  obtain ⟨s⟩ := ‹Nonempty S›
  have h0 := worst_mix ha hb (p := 0) ⟨le_rfl, zero_le_one⟩
  have h1 := worst_mix ha hb (p := 1) ⟨zero_le_one, le_rfl⟩
  have ha0 := (g.left_nonneg s).trans (ha.1 ⟨s, rfl⟩)
  have hb0 := (g.right_nonneg s).trans (hb.1 ⟨s, rfl⟩)
  simp only [zero_mul, one_mul, sub_zero, sub_self, max_eq_right hb0, max_eq_left ha0] at h0 h1
  constructor
  · rcases le_total a b with h | h
    · rw [min_eq_left h]; exact ⟨1, Or.inr rfl, h1⟩
    · rw [min_eq_right h]; exact ⟨0, Or.inl rfl, h0⟩
  · rintro _ ⟨p, hp, hr⟩
    rcases hp with rfl | rfl
    · rw [hr.unique h0]; exact add_le_add_right (min_le_right _ _) _
    · rw [hr.unique h1]; exact add_le_add_right (min_le_left _ _) _

/-- R = B. The displayed probability of choosing the left plan attains the minimum. -/
theorem randomized_minimax (ha : IsLUB (Set.range g.left) a)
    (hb : IsLUB (Set.range g.right) b) (hs : 0 < a + b) :
    b / (a + b) ∈ Set.Icc (0 : F) 1 ∧
    IsLUB (Set.range (g.ratio (b / (a + b)))) (1 + a * b / (a + b)) ∧
    IsLeast (g.risks (· ∈ Set.Icc (0 : F) 1)) (1 + a * b / (a + b)) := by
  obtain ⟨s⟩ := ‹Nonempty S›
  have ha0 := (g.left_nonneg s).trans (ha.1 ⟨s, rfl⟩)
  have hb0 := (g.right_nonneg s).trans (hb.1 ⟨s, rfl⟩)
  let p := b / (a + b)
  have hp : p ∈ Set.Icc (0 : F) 1 :=
    ⟨div_nonneg hb0 hs.le, (div_le_one hs).mpr (le_add_of_nonneg_left ha0)⟩
  have hl : p * a = a * b / (a + b) := by unfold p; ring
  have hr : (1 - p) * b = a * b / (a + b) := by unfold p; field_simp; ring
  have hm := worst_mix ha hb hp
  rw [hl, hr, max_self] at hm
  refine ⟨hp, hm, ⟨p, hp, hm⟩, ?_⟩
  rintro _ ⟨q, hq, hz⟩
  rw [hz.unique (worst_mix ha hb hq)]
  apply add_le_add_right
  rcases le_total p q with h | h
  · rw [← hl]
    exact (mul_le_mul_of_nonneg_right h ha0).trans (le_max_left _ _)
  · rw [← hr]
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left h 1) hb0).trans (le_max_right _ _)

theorem zero_excess (ha : IsLUB (Set.range g.left) 0) (hb : IsLUB (Set.range g.right) 0)
    {p : F} (hp : p ∈ Set.Icc (0 : F) 1) : IsLUB (Set.range (g.ratio p)) 1 := by
  simpa using worst_mix ha hb hp

end TwoAction

end JoinOrder.Wave11
