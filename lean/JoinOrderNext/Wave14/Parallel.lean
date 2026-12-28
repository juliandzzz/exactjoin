import JoinOrder.Model
import JoinOrderNext.Wave14.Prerequisites

/-!
# Fixed-tree makespan with two migratory preemptive workers

A job receives unit service on a finite union of disjoint time intervals. A
schedule records cumulative service, not worker names: after partitioning at
all endpoints, the total rate bound on each slab permits assigning its active
jobs to distinct workers, afresh on every slab. There is no memory cap.

The recurrence is rational; the time axis may be any ordered field, in
particular `ℚ` for construction and `ℝ` for comparison against real schedules.
The only price assumption for attainment is nonnegativity at the joins of the
given tree. No choice of tree or query graph is involved.
-/

namespace JoinOrderNext.Wave14.Parallel

open JoinOrder JoinTree

variable {R : Type*} [Fintype R] [DecidableEq R]
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The two-worker recurrence (leaves are free, root included). -/
def time (p : Problem R) : JoinTree R → ℚ
  | .leaf _ => 0
  | .join l r => p.card (l.leafSet ∪ r.leafSet) +
      max (max (time p l) (time p r)) ((COut p l + COut p r) / 2)

/-- Cumulative service of a busy interval `[a,b]`, including its constant extensions. -/
def ramp (a b t : K) : K := min t b - min t a

/-- One job, possibly suspended: a finite concatenation of idle and unit-rate
intervals on `[a,b]`, delivering `w` units with cumulative service `f`. -/
inductive Service : K → K → K → (K → K) → Prop
  | idle {a b : K} (hab : a ≤ b) : Service a b 0 (fun _ => 0)
  | busy {a b : K} (hab : a ≤ b) : Service a b (b - a) (ramp a b)
  | append {a b c u v : K} {f g : K → K} :
      Service a b u f → Service b c v g → Service a c (u + v) (fun t => f t + g t)

/-- Precedence and exact per-job service by `D`, with aggregate curve `F`.
The children have both finished by the release of their parent. Their curves
are added on the *same* time axis; they need not run contiguously. -/
inductive Executes (p : Problem R) : JoinTree R → K → (K → K) → Prop
  | leaf {i : R} {D : K} (hD : 0 ≤ D) : Executes p (.leaf i) D (fun _ => 0)
  | join {l r : JoinTree R} {B D : K} {f g h : K → K} :
      Executes p l B f → Executes p r B g → Service B D (p.card (l.leafSet ∪ r.leafSet) : K) h →
      Executes p (.join l r) D (fun t => f t + g t + h t)

/-- No more than two units of service per unit of elapsed time, on *every* interval. -/
def Capacity (F : K → K) : Prop := ∀ x y, x ≤ y → F y - F x ≤ 2 * (y - x)

/-- A feasible finite-piece preemptive schedule by deadline `D`. -/
def Feasible (p : Problem R) (t : JoinTree R) (D : K) : Prop :=
  ∃ F, Executes p t D F ∧ Capacity F

namespace Service

variable {a b u v w : K} {f : K → K}

omit [IsStrictOrderedRing K] in
private theorem ordered (h : Service a b w f) : a ≤ b := by
  induction h with
  | idle hab | busy hab => exact hab
  | append _ _ ih jh => exact ih.trans jh

omit [IsStrictOrderedRing K] in
private theorem pad {a' b' : K} (h : Service a b w f) (ha : a' ≤ a) (hb : b ≤ b') :
    Service a' b' w f := by
  simpa using (idle ha).append (h.append (idle hb))

/-- Cut at an arbitrary amount of delivered work, splitting a busy interval if needed. -/
private theorem cut (h : Service a b w f) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : w = u + v) :
    ∃ c F G, Service a c u F ∧ Service c b v G ∧ ∀ t, f t = F t + G t := by
  induction h generalizing u v with
  | @idle a b hab =>
    have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    subst u v
    exact ⟨a, _, _, idle le_rfl, idle hab, fun _ => (add_zero _).symm⟩
  | @busy a b hab =>
    refine ⟨a + u, ramp a (a + u), ramp (a + u) b, ?_, ?_, fun t => ?_⟩
    · convert busy (show a ≤ a + u by linarith) using 1; linarith
    · convert busy (show a + u ≤ b by linarith) using 1; linarith
    · unfold ramp; linarith
  | @append a b c x y f g hf hg ih jh =>
    rcases le_total u x with hux | hxu
    · obtain ⟨d, F, G, hF, hG, he⟩ := ih hu (sub_nonneg.mpr hux) (by linarith)
      refine ⟨d, F, fun t => G t + g t, hF, ?_, fun t => ?_⟩
      · convert hG.append hg using 1; linarith
      · simp only [he, add_assoc]
    · obtain ⟨d, F, G, hF, hG, he⟩ := jh (sub_nonneg.mpr hxu) hv (by linarith)
      refine ⟨d, fun t => f t + F t, G, ?_, hG, fun t => ?_⟩
      · convert hf.append hF using 1; linarith
      · simp only [he, add_assoc]

omit [IsStrictOrderedRing K] in
private theorem endpoints (h : Service a b w f) :
    (∀ t, t ≤ a → f t = 0) ∧ ∀ t, b ≤ t → f t = w := by
  induction h with
  | idle => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | busy hab =>
    constructor
    · intro t ht; simp [ramp, min_eq_left ht, min_eq_left (ht.trans hab)]
    · intro t ht; simp [ramp, min_eq_right ht, min_eq_right (hab.trans ht)]
  | append hf hg ih jh =>
    constructor
    · intro t ht; simp [ih.1 t ht, jh.1 t (ht.trans hf.ordered)]
    · intro t ht; simp [ih.2 t (hg.ordered.trans ht), jh.2 t ht]

private theorem ramp_rate (hab : a ≤ b) (huv : u ≤ v) :
    ramp a b u ≤ ramp a b v ∧ ramp a b v - ramp a b u ≤ v - u := by
  unfold ramp
  by_cases ha : u ≤ a
  · rw [min_eq_left ha, min_eq_left (ha.trans hab)]
    by_cases hv : v ≤ a
    · rw [min_eq_left hv, min_eq_left (hv.trans hab)]
      constructor <;> linarith
    · rw [min_eq_right (le_of_not_ge hv)]
      constructor <;> linarith [le_min (le_of_not_ge hv) hab, min_le_left v b]
  · rw [min_eq_right (le_of_not_ge ha), min_eq_right ((le_of_not_ge ha).trans huv)]
    rcases le_total u b with hb | hb
    · rw [min_eq_left hb]
      constructor <;> linarith [le_min huv hb, min_le_left v b]
    · rw [min_eq_right hb, min_eq_right (hb.trans huv)]
      constructor <;> linarith

/-- Bound increments by the busy curve on the same interval; these bounds
telescope under concatenation even when the observation straddles the cut. -/
private theorem increment (h : Service a b w f) (huv : u ≤ v) :
    f u ≤ f v ∧ f v - f u ≤ ramp a b v - ramp a b u := by
  induction h with
  | idle hab => exact ⟨le_rfl, by linarith [(ramp_rate hab huv).1]⟩
  | busy hab => exact ⟨(ramp_rate hab huv).1, le_rfl⟩
  | append _ _ ih jh =>
    refine ⟨add_le_add ih.1 jh.1, ?_⟩
    unfold ramp at *
    dsimp; linarith only [ih.2, jh.2]

private theorem zero (h : Service a b w f) (hw : w = 0) (t : K) : f t = 0 := by
  rcases le_total t a with ht | ht
  · exact h.endpoints.1 _ ht
  rcases le_total b t with ht' | ht'
  · exact (h.endpoints.2 _ ht').trans hw
  linarith only [h.endpoints.1 a le_rfl, h.endpoints.2 b le_rfl, hw,
    (h.increment ht).1, (h.increment ht').1]

end Service

variable {p : Problem R} {t : JoinTree R} {D : K} {F : K → K}

private theorem cast_time_join (l r : JoinTree R) :
    (time p (.join l r) : K) = (p.card (l.leafSet ∪ r.leafSet) : K) +
      max (max (time p l : K) (time p r : K)) (((COut p l : K) + COut p r) / 2) := by
  rw [time, Rat.cast_add, Rat.cast_mono.map_max, Rat.cast_mono.map_max]
  push_cast
  rfl

private theorem Executes.summary (e : Executes p t D F) :
    0 ≤ D ∧ F 0 = 0 ∧ (∀ x, D ≤ x → F x = (COut p t : K)) ∧ Monotone F := by
  induction e with
  | leaf hd => exact ⟨hd, rfl, fun _ _ => by simp, monotone_const⟩
  | join _ _ h ih jh =>
    refine ⟨ih.1.trans h.ordered, ?_, ?_, ?_⟩
    · simp [ih.2.1, jh.2.1, h.endpoints.1 _ ih.1]
    · intro x hx
      simp only [ih.2.2.1 x (h.ordered.trans hx), jh.2.2.1 x (h.ordered.trans hx),
        h.endpoints.2 x hx, COut_join, Rat.cast_add]
      linarith
    · intro x y hxy
      exact add_le_add (add_le_add (ih.2.2.2 hxy) (jh.2.2.2 hxy)) (h.increment hxy).1

/-- Projection to a subtree preserves the rate bound. The common child deadline
must pay for either child and half their combined work, before root service. -/
theorem Executes.lower (e : Executes p t D F) (cap : Capacity F) : (time p t : K) ≤ D := by
  induction e with
  | leaf hd => simpa [time] using hd
  | @join l r B D f g h el er eh ih jh =>
    obtain ⟨hB, fl, wl, ml⟩ := el.summary
    obtain ⟨_, fr, wr, mr⟩ := er.summary
    have pair : Capacity (fun x => f x + g x) := by
      intro x y hxy
      have hc := cap x y hxy
      dsimp at hc ⊢
      linarith only [hc, (eh.increment hxy).1]
    have cl : Capacity f := by
      intro x y hxy
      have hc := pair x y hxy
      dsimp at hc
      linarith only [hc, mr hxy]
    have cr : Capacity g := by
      intro x y hxy
      have hc := pair x y hxy
      dsimp at hc
      linarith only [hc, ml hxy]
    have work : ((COut p l : K) + COut p r) / 2 ≤ B := by
      have hc := pair 0 B hB
      dsimp at hc
      linarith only [hc, fl, fr, wl B le_rfl, wr B le_rfl]
    have root : (p.card (l.leafSet ∪ r.leafSet) : K) ≤ D - B := by
      have hs := (eh.increment eh.ordered).2.trans (Service.ramp_rate eh.ordered eh.ordered).2
      rw [eh.endpoints.1 _ le_rfl, eh.endpoints.2 _ le_rfl, sub_zero] at hs
      exact hs
    rw [cast_time_join]
    exact (add_le_add root (max_le (max_le (ih cl) (jh cr)) work)).trans_eq (sub_add_cancel _ _)

/-- The serial and full-utilization bounds ensure that the optimal prefix
and tail have nonnegative lengths, including at a zero-price join. -/
theorem time_bounds (ht : JoinSupports (fun S => 0 ≤ p.card S) t) :
    time p t ≤ COut p t ∧ COut p t ≤ 2 * time p t := by
  induction t with
  | leaf => simp [time]
  | join l r ih jh =>
    rw [JoinSupports] at ht
    obtain ⟨hz, hl, hr⟩ := ht
    obtain ⟨il, jl⟩ := ih hl
    obtain ⟨ir, jr⟩ := jh hr
    rw [time, COut_join]
    constructor
    · rw [add_assoc]
      apply add_le_add le_rfl
      exact max_le (max_le (by linarith) (by linarith)) (by linarith)
    · linarith only [hz, le_max_right (max (time p l) (time p r)) ((COut p l + COut p r) / 2)]

/-- Use as much of the double prefix as possible for a pair of serial
children. If one child lacks enough work, give the other a double piece
first. At most one of `x,y` is positive; `m` is the paired piece and `u,v`
are the serial remainders immediately preceding the root. -/
private theorem allocate {L R l r d s z : K}
    (hl : l ≤ L) (hl' : L ≤ 2 * l) (hr : r ≤ R) (hr' : R ≤ 2 * r)
    (hd : 0 ≤ d) (hw : 2 * d + s = z + L + R)
    (ht : z + max (max l r) ((L + R) / 2) ≤ d + s) :
    ∃ x y m u v : K, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ m ∧ 0 ≤ u ∧ 0 ≤ v ∧
      d = x + (y + m) ∧ s = u + (v + z) ∧
      2 * x + (m + u) = L ∧ l ≤ x + (m + u) ∧
      2 * y + (m + v) = R ∧ r ≤ y + (m + v) := by
  rw [← le_sub_iff_add_le', max_le_iff, max_le_iff] at ht
  obtain ⟨⟨tl, tr⟩, cap⟩ := ht
  rcases le_total d L with hL | hL
  · rcases le_total d R with hR | hR
    · refine ⟨0, 0, d, L - d, R - d, ?_⟩
      repeat' apply And.intro
      all_goals linarith
    · refine ⟨d - R, 0, R, L + R - 2 * d, 0, ?_⟩
      repeat' apply And.intro
      all_goals linarith
  · refine ⟨0, d - L, L, 0, L + R - 2 * d, ?_⟩
    repeat' apply And.intro
    all_goals linarith

/-- Strong prefix/tail invariant. The two calendars may contain *arbitrary
pauses*: fill both workers on the first and one worker on the second. Every
double length from zero to `work - time` is attainable. -/
theorem prefix_tail {B d s : K} {G : K → K} (ht : JoinSupports (fun S => 0 ≤ p.card S) t)
    (hd : 0 ≤ d) (hs : 0 ≤ s) (hw : 2 * d + s = (COut p t : K))
    (hT : (time p t : K) ≤ d + s) (hf : Service 0 B d F) (hg : Service B D s G) :
    Executes p t D (fun a => 2 * F a + G a) := by
  induction t generalizing B D d s F G with
  | leaf i =>
    simp only [COut_leaf, Rat.cast_zero] at hw
    have hd0 : d = 0 := by linarith
    have hs0 : s = 0 := by linarith
    simp only [hf.zero hd0, hg.zero hs0, mul_zero, add_zero]
    exact .leaf (hf.ordered.trans hg.ordered)
  | join l r ih jh =>
    rw [JoinSupports] at ht
    obtain ⟨hz, hl, hr⟩ := ht
    obtain ⟨il, jl⟩ := time_bounds hl
    obtain ⟨ir, jr⟩ := time_bounds hr
    have hL : (COut p l : K) ≤ 2 * (time p l : K) := by exact_mod_cast jl
    have hR : (COut p r : K) ≤ 2 * (time p r : K) := by exact_mod_cast jr
    have hz' : (0 : K) ≤ p.card (l.leafSet ∪ r.leafSet) := Rat.cast_nonneg.mpr hz
    rw [COut_join, Rat.cast_add, Rat.cast_add] at hw
    rw [cast_time_join] at hT
    obtain ⟨x, y, m, u, v, hx, hy, hm, hu, hv, ed, es, wl, tl, wr, tr⟩ :=
      allocate (Rat.cast_le.mpr il) hL (Rat.cast_le.mpr ir) hR hd hw hT
    obtain ⟨b₁, X, F', fx, ff, e₁⟩ := hf.cut hx (add_nonneg hy hm) ed
    obtain ⟨b₂, Y, M, fy, fm, e₂⟩ := ff.cut hy hm rfl
    obtain ⟨d₁, U, G', gu, gg, e₃⟩ := hg.cut hu (add_nonneg hv hz') es
    obtain ⟨d₂, V, Z, gv, gz, e₄⟩ := gg.cut hv hz' rfl
    have el := ih hl hx (add_nonneg hm hu) wl tl fx
      (((fm.pad fy.ordered le_rfl).append gu).pad le_rfl gv.ordered)
    have er := jh hr hy (add_nonneg hm hv) wr tr (fy.pad fx.ordered le_rfl)
      (fm.append (gv.pad gu.ordered le_rfl))
    convert el.join er gz using 1
    funext a
    linarith only [e₁ a, e₂ a, e₃ a, e₄ a]

private theorem calendar_capacity {B d s : K} {G : K → K}
    (hf : Service 0 B d F) (hg : Service B D s G) : Capacity (fun x => 2 * F x + G x) := by
  intro u v huv
  have h := ((hf.append hg).increment huv).2.trans
    (Service.ramp_rate (hf.ordered.trans hg.ordered) huv).2
  dsimp at h ⊢
  linarith only [h, (hg.increment huv).1]

/-- Feasible exactly at and above the recurrence. At equality the two busy
intervals have lengths `work - time` (both workers) and `2*time - work`
(one worker); any deadline slack can be left idle. -/
theorem feasible_iff (ht : JoinSupports (fun S => 0 ≤ p.card S) t) :
    Feasible p t D ↔ (time p t : K) ≤ D := by
  refine ⟨fun ⟨_, e, cap⟩ => e.lower cap, fun hD => ?_⟩
  obtain ⟨hw, ht'⟩ := time_bounds ht
  let B := (COut p t : K) - (time p t : K)
  have hB : 0 ≤ B := sub_nonneg.mpr (Rat.cast_le.mpr hw)
  have hBT : B ≤ (time p t : K) := by
    have hl : (COut p t : K) ≤ 2 * (time p t : K) := by exact_mod_cast ht'
    unfold B; linarith
  have hf := Service.busy hB
  have hg := (Service.busy hBT).pad le_rfl hD
  refine ⟨_, prefix_tail ht (sub_nonneg.mpr hB) (sub_nonneg.mpr hBT) ?_ ?_ hf hg,
    calendar_capacity hf hg⟩
  · unfold B; linarith
  · linarith

/-- The exact rational two-worker optimum is attained, even when compared to
arbitrary real breakpoints (`K = ℝ`). -/
theorem fixed_tree_optimum (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ht : JoinSupports (fun S => 0 ≤ p.card S) t) :
    IsLeast {D : K | Feasible p t D} (time p t : K) :=
  ⟨(feasible_iff ht).mpr le_rfl, fun _ h => (feasible_iff ht).mp h⟩

end JoinOrderNext.Wave14.Parallel
