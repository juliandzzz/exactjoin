import JoinOrderNext.H2Affine
import JoinOrderNext.H2Deletion
import JoinOrderNext.H2ChainSupport

/-! # The right-hand permutation ideals
Index free jobs by decreasing rank. The effective depth is the earliest
gap at or after the release where the remaining lower-job continuation
has no block below the job. The gap coordinate counts all tape entries;
it need not be the same as the number of mandatory trunk steps. -/

namespace JoinOrder.H2.Cutoff
open Chain
open scoped Classical
noncomputable section

variable {A : Type*}

/-- A flat arm: a mandatory path with free jobs released between steps.
The label function need be injective only on free occurrences. -/
structure Arm (A : Type*) where
  tape : List (Step A)
  n : ℕ
  id : Block A → ℕ
  job : ℕ → Block A
  loc : ℕ → ℕ
  atJob : ∀ i, i < n → tape = tape.take (loc i) ++ .free (job i) :: tape.drop (loc i + 1)
  label : ∀ i, i < n → id (job i) = i
  occurs : ∀ l b q, tape = l ++ .free b :: q →
    id b < n ∧ loc (id b) = l.length ∧ job (id b) = b
  ranked : ∀ i j, i < j → j < n → rank (job j) ≤ rank (job i)
  growth : ∀ i, i < n → 0 ≤ rank (job i)

/-- Filtering never removes a path step. -/
def retain (f : Block A → Bool) : Step A → Bool
  | .path _ => true
  | .free a => f a

namespace Arm

variable (d : Arm A) {i j k : ℕ}

def lower (i : ℕ) := retain (fun b => decide (i < d.id b))

def active (M : Mask) (i : ℕ) := retain (fun b => decide (i ≤ d.id b ∧ d.id b ∈ M))

def highAt (i k : ℕ) :=
  d.loc i < k ∧ High (rank (d.job i)) (norm ((d.tape.drop k).filter (d.lower i)))

theorem loc_lt (hi : i < d.n) : d.loc i < d.tape.length := by
  have h := congrArg List.length (d.atJob i hi)
  simp only [List.length_append, List.length_cons, List.length_take, List.length_drop] at h
  omega

theorem exists_gap (hi : i < d.n) : ∃ k, d.highAt i k :=
  ⟨d.tape.length, d.loc_lt hi, by simp [High]⟩

def gap (i : ℕ) : ℕ := if hi : i < d.n then Nat.find (d.exists_gap hi) else 0

theorem gap_spec (hi : i < d.n) : d.highAt i (d.gap i) := by
  rw [gap, dite_eq_left hi]; exact Nat.find_spec _

theorem gap_min (hi : i < d.n) (hk : d.highAt i k) : d.gap i ≤ k := by
  rw [gap, dite_eq_left hi]; exact Nat.find_min' _ hk

theorem gap_le (hi : i < d.n) : d.gap i ≤ d.tape.length :=
  d.gap_min hi ⟨d.loc_lt hi, by simp [High]⟩

def data : Chain.Data where
  n := d.n
  h := d.gap
  t i := (d.job i).t
  pos i _ := (d.job i).pos

theorem job_at (hb : Step.free b ∈ d.tape) : d.id b < d.n ∧ d.job (d.id b) = b := by
  obtain ⟨l,q,eq⟩ := List.mem_iff_append.mp hb
  exact ⟨(d.occurs l b q eq).1, (d.occurs l b q eq).2.2⟩

theorem lower_light (i : ℕ) {s : List (Step A)} (hs : s ⊆ d.tape) :
    Light (rank (d.job i)) (s.filter (d.lower i)) := by
  rintro (a | b) he
  · trivial
  obtain ⟨hb, hl⟩ := List.mem_filter.mp he
  obtain ⟨h,eq⟩ := d.job_at (hs hb)
  change rank b ≤ _
  exact eq ▸ d.ranked i (d.id b) (of_decide_eq_true hl) h

/-- Removing jobs of rank at least `r` has no effect on potentials at
thresholds ≤ `r`, even if they are released at different depths. -/
theorem agree_lower (hij : i < j) (hj : j < d.n) {s : List (Step A)} (hs : s ⊆ d.tape) :
    Agree (rank (d.job j)) (norm (s.filter (d.lower i))) (norm (s.filter (d.lower j))) := by
  induction s with
  | nil => exact fun _ _ => rfl
  | cons e s ih =>
    have h := ih (fun _ hm => hs (List.mem_cons_of_mem _ hm))
    simp only [List.filter_cons]
    cases e with
    | path a => exact h.act (norm_ordered _) (norm_ordered _) (.path a)
    | free b =>
      simp only [lower, retain, decide_eq_true_eq] at *
      by_cases ht : j < d.id b
      · rw [ite_eq_left (hij.trans ht), ite_eq_left ht]
        exact h.act (norm_ordered _) (norm_ordered _) (.free b)
      rw [ite_eq_right ht]
      by_cases hi : i < d.id b
      · rw [ite_eq_left hi]
        have he : rank (d.job j) ≤ rank b := by
          have eq := (d.job_at (hs List.mem_cons_self)).2
          rcases (not_lt.mp ht).eq_or_lt with e | lt
          · rw [← e, eq]
          · exact eq ▸ d.ranked (d.id b) j lt (by assumption)
        intro r hr
        exact (agree_insert b (norm_ordered _) r (hr.trans he)).trans (h r hr)
      rw [ite_eq_right hi]
      exact h

theorem forced_iff (hij : i < j) (hj : j < d.n) :
    d.gap j ≤ d.gap i ↔ d.loc j < d.gap i := by
  refine ⟨fun h => (d.gap_spec hj).1.trans_le h, fun h => d.gap_min hj ⟨h, ?_⟩⟩
  have b := (d.gap_spec (hij.trans hj)).2
  have e := d.agree_lower hij (hj := hj) (List.drop_subset (d.gap i) d.tape)
  rw [high_iff (norm_ordered _), ← e _ le_rfl]
  exact high_potential fun x hx => (d.ranked i j hij hj).trans (b x hx)


def afterCharge (M : Mask) (i : ℕ) := eval (norm (d.tape.filter (d.active M i)))

/-- The selected release modifies the price by one fixed insertion
constant, even when the jobs *after* its effective depth differ. -/
def offset (i : ℕ) :=
  (d.afterCharge (Finset.range d.n) i).C - (d.job i).t * (d.afterCharge (Finset.range d.n) (i+1)).C

theorem active_skip {M : Mask} (hm : i ∉ M) : d.afterCharge M i = d.afterCharge M (i+1) := by
  have eq : d.active M i = d.active M (i+1) := by
    funext e
    cases e with
    | path => rfl
    | free b =>
      simp only [active,retain,decide_eq_decide]
      by_cases h : d.id b = i
      · simp [h,hm]
      exact and_congr_left' (by omega)
  rw [afterCharge, afterCharge, eq]

theorem after_empty (M : Mask) : d.afterCharge M d.n = d.afterCharge ∅ 0 := by
  unfold afterCharge
  have eq : d.tape.filter (d.active M d.n) = d.tape.filter (d.active ∅ 0) := by
    apply List.filter_congr
    rintro (a | b) he
    · rfl
    · simp [active, retain, not_le.mpr (d.job_at he).1]
  rw [eq]

def prior (i : ℕ) := d.tape.take (d.loc i)
def later (i : ℕ) := d.tape.drop (d.loc i + 1)

theorem active_split {M : Mask} (hi : i < d.n) (hm : i ∈ M) :
    let l := (d.prior i).filter (d.active M (i+1))
    let s := (d.later i).filter (d.active M (i+1))
    d.tape.filter (d.active M i) = l ++ .free (d.job i) :: s ∧
    d.tape.filter (d.active M (i+1)) = l ++ s := by
  have go (X : List (Step A)) (h : ∀ b, Step.free b ∈ X → d.id b ≠ i) :
      X.filter (d.active M i) = X.filter (d.active M (i+1)) := by
    apply List.filter_congr
    rintro (a|b) he
    · rfl
    · have hne := h b he
      simp only [active, retain, decide_eq_decide]
      exact and_congr_left' (by omega)
  have h := d.atJob i hi
  change d.tape = d.prior i ++ .free (d.job i) :: d.later i at h
  have len : (d.prior i).length = d.loc i := by simp [prior, min_eq_left (d.loc_lt hi).le]
  have left : ∀ b, Step.free b ∈ d.prior i → d.id b ≠ i := by
    intro b hb he
    obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp hb
    have eq1 : d.tape = l ++ .free b :: (r ++ .free (d.job i) :: d.later i) := by
      rw [h,eq,List.append_assoc,List.cons_append]
    have e := (d.occurs _ _ _ eq1).2.1
    rw [he] at e
    rw [eq, List.length_append, List.length_cons] at len
    omega
  have right : ∀ b, Step.free b ∈ d.later i → d.id b ≠ i := by
    intro b hb he
    obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp hb
    have eq1 : d.tape = (d.prior i ++ .free (d.job i) :: l) ++ .free b :: r := by
      rw [h,eq,List.append_assoc,List.cons_append]
    have e := (d.occurs _ _ _ eq1).2.1
    rw [he,List.length_append, len,List.length_cons] at e
    omega
  dsimp only
  rw [h,List.filter_append,List.filter_append,List.filter_cons,List.filter_cons,go _ left,go _ right]
  simp [active, retain, d.label i hi, hm]

theorem selected_light (i : ℕ) (M : Mask) {s : List (Step A)} (hs : s ⊆ d.tape) :
    Light (rank (d.job i)) (s.filter (d.active M (i+1))) := by
  intro e he
  obtain ⟨hx,h⟩ := List.mem_filter.mp he
  apply d.lower_light i hs e
  refine List.mem_filter.mpr ⟨hx,?_⟩
  cases e with
  | path => rfl
  | free b =>
    simp only [active,retain,decide_eq_true_eq] at h
    exact decide_eq_true h.1

theorem prior_eq {M : Mask} (ha : d.data.Ideal M) (hi : i ∈ M) (k : ℕ) (hk : k ≤ d.gap i) :
    (d.tape.take k).filter (d.active M (i+1)) = (d.tape.take k).filter (d.lower i) := by
  apply List.filter_congr
  rintro (a|b) he
  · rfl
  · obtain ⟨l,r,h⟩ := List.mem_iff_append.mp he
    have eq : d.tape = l ++ .free b :: (r ++ d.tape.drop k) := by
      rw [← List.cons_append, ← List.append_assoc, ← h, List.take_append_drop]
    obtain ⟨hb,hl,_⟩ := d.occurs _ _ _ eq
    have hs : d.loc (d.id b) < d.gap i := by
      have len := List.length_take_le k d.tape
      rw [h,List.length_append,List.length_cons] at len
      omega
    simp only [active, lower, retain, decide_eq_decide]
    exact ⟨fun h => h.1, fun h => ⟨h, ha.force hi h hb ((d.forced_iff h hb).mpr hs)⟩⟩


theorem insert_congr {a : Block A} {l s t : List (Step A)}
    (hl : Light (rank a) l) (h : Agree (rank a) (norm s) (norm t)) :
    let delta := fun v => (eval (norm (l ++ .free a :: v))).C - a.t * (eval (norm (l ++ v))).C
    delta s = delta t := by
  induction l with
  | nil =>
    simp only [List.nil_append, norm_cons, Step.act, (eval_put a (norm_ordered _)).2, h _ le_rfl]
    ring
  | cons e l ih =>
    have eq := ih hl.tail
    dsimp only at eq ⊢
    cases e with
    | path b =>
      simp only [List.cons_append, norm_cons, Step.act, eval_pool, Spine.AffOp.mul_C]
      linarith only [congrArg (fun z => (affine b).T * z) eq]
    | free b =>
      have hr : rank b ≤ rank a := hl _ List.mem_cons_self
      have ins (v : List (Step A)) : Agree (rank a) (norm (.free a :: v)) (norm v) :=
        agree_insert a (norm_ordered _)
      simp only [List.cons_append, norm_cons, Step.act, (eval_put b (norm_ordered _)).2,
        ((ins s).before l) _ hr, ((ins t).before l) _ hr, (h.before l) _ hr]
      linarith only [congrArg (fun z => b.t * z) eq]

theorem active_high (M : Mask) (hi : i < d.n) :
    High (rank (d.job i)) (norm ((d.tape.drop (d.gap i)).filter (d.active M (i+1)))) := by
  have h := (d.gap_spec hi).2
  have hsub := List.drop_subset (d.gap i) d.tape
  suffices del : Deletes ((d.tape.drop (d.gap i)).filter (d.lower i))
      ((d.tape.drop (d.gap i)).filter (d.active M (i+1))) from
    del.compare.1.high (norm_ordered _) (d.growth i hi) h
  generalize d.tape.drop (d.gap i) = t at hsub ⊢
  clear h
  induction t with
  | nil => exact .nil
  | cons e t ih =>
    have ht := ih (fun _ hm => hsub (List.mem_cons_of_mem _ hm))
    cases e with
    | path b => exact Deletes.keep (.path b) ht
    | free b =>
      have hb : 0 ≤ rank b := by
        obtain ⟨hl,eq⟩ := d.job_at (hsub List.mem_cons_self)
        exact eq ▸ d.growth (d.id b) hl
      simp only [List.filter_cons, lower, active, retain, decide_eq_true_eq] at ht ⊢
      by_cases h : i < d.id b
      · rw [ite_eq_left h]
        split
        · exact Deletes.keep _ ht
        · exact Deletes.drop hb ht
      · rw [ite_eq_right h, ite_eq_right (fun m => h m.1)]; exact ht

theorem later_agree {M : Mask} (ha : d.data.Ideal M) (hi : i ∈ M) :
    Agree (rank (d.job i)) (norm ((d.later i).filter (d.active M (i+1))))
      (norm ((d.later i).filter (d.lower i))) := by
  have hn := Finset.mem_range.mp (ha.bound hi)
  have hl := (d.gap_spec hn).1
  have eq : d.later i = (d.tape.take (d.gap i)).drop (d.loc i + 1) ++ d.tape.drop (d.gap i) := by
    unfold later
    conv_lhs => rw [← List.take_append_drop (d.gap i) d.tape]
    rw [List.drop_append_of_le_length (by simp [d.gap_le hn]; omega)]
  have hh : ((d.tape.take (d.gap i)).drop (d.loc i + 1)).filter (d.active M (i+1)) =
      ((d.tape.take (d.gap i)).drop (d.loc i + 1)).filter (d.lower i) := by
    have h := d.prior_eq ha hi (d.gap i) le_rfl
    let l := d.tape.take (d.gap i)
    have ht : (l.take (d.loc i + 1)).filter (d.active M (i+1)) =
        (l.take (d.loc i + 1)).filter (d.lower i) := by
      rw [show l = d.tape.take (d.gap i) from rfl, List.take_take]
      exact d.prior_eq ha hi _ (min_le_right _ _)
    change l.filter _ = l.filter _ at h
    rw [← List.take_append_drop (d.loc i+1) l, List.filter_append, List.filter_append, ht] at h
    exact List.append_cancel_left h
  rw [eq, List.filter_append, List.filter_append, hh]
  intro r hr
  rw [agree_trunc _ (d.active_high M hn) r hr, agree_trunc _ (d.gap_spec hn).2 r hr]

theorem price_shift {M : Mask} (ha : d.data.Ideal M) (hi : i ∈ M) :
    (d.afterCharge M i).C = (d.job i).t * (d.afterCharge M (i+1)).C + d.offset i := by
  have hn : i < d.n := Finset.mem_range.mp (ha.bound hi)
  have full : d.data.Ideal (Finset.range d.n) := ⟨Finset.Subset.refl _,fun _ _ _ _ h _ => Finset.mem_range.mpr h⟩
  have hf := Finset.mem_range.mpr hn
  have witness (N : Mask) (h : d.data.Ideal N) (hm : i ∈ N) :
      (d.afterCharge N i).C - (d.job i).t * (d.afterCharge N (i+1)).C =
      (eval (norm (((d.prior i).filter (d.lower i)) ++ .free (d.job i) ::
        ((d.later i).filter (d.lower i))))).C - (d.job i).t *
        (eval (norm (((d.prior i).filter (d.lower i)) ++ ((d.later i).filter (d.lower i))))).C := by
    obtain ⟨h₁,h₂⟩ := d.active_split hn hm
    have ep : (d.prior i).filter (d.active N (i+1)) = (d.prior i).filter (d.lower i) :=
      d.prior_eq h hm _ (d.gap_spec hn).1.le
    rw [afterCharge, afterCharge, h₁, h₂, ep]
    exact insert_congr (d.lower_light i (List.take_subset _ _)) (d.later_agree h hm)
  unfold offset
  linarith only [(witness M ha hi).trans (witness _ full hf).symm]

private theorem insert_mass (a : Block A) (l s : List (Step A)) :
    (eval (norm (l ++ .free a :: s))).T = a.t * (eval (norm (l ++ s))).T := by
  induction l with
  | nil => exact (eval_put a (norm_ordered s)).1
  | cons e l ih =>
    cases e with
    | path b =>
      simp only [List.cons_append, norm_cons, Step.act, eval_pool, Spine.AffOp.mul_T, ih]
      ring
    | free b =>
      simp only [List.cons_append, norm_cons, Step.act, (eval_put b (norm_ordered _)).1, ih]
      ring

theorem mass_from (M : Mask) (k : ℕ) (hk : k ≤ d.n) :
    (d.afterCharge M 0).T = d.data.weight M k * (d.afterCharge M k).T := by
  induction k with
  | zero => simp [Chain.Data.weight]
  | succ k ih =>
    rw [ih (by omega), Chain.Data.weight]
    by_cases hm : k ∈ M
    · obtain ⟨withJob, withoutJob⟩ := d.active_split hk hm
      rw [ite_eq_left hm, afterCharge, afterCharge, withJob, withoutJob, insert_mass]
      change _ = (d.job k).t * _ * _
      ring
    · rw [ite_eq_right hm, d.active_skip hm]

/-- Sum of the already processed insertion constants, in deformed
coordinates. Coordinates past the last processed job are not inspected. -/
def terms : ℕ → d.data.Form
  | 0 => 0
  | i + 1 => terms i + d.offset i • d.data.coord i

def form : d.data.Form := d.terms d.n + (d.afterCharge ∅ 0).C • d.data.cap d.n

theorem price_from {M : Mask} (h : d.data.Ideal M) (k : ℕ) (hk : k ≤ d.n) :
    (d.afterCharge M 0).C = d.terms k (d.data.vertex M) +
      d.data.weight M k * (d.afterCharge M k).C := by
  induction k with
  | zero => simp [terms, Chain.Data.weight]
  | succ k ih =>
    rw [ih (by omega), terms, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      d.data.coord_vertex M hk, Chain.Data.weight]
    by_cases hm : k ∈ M
    · rw [ite_eq_left hm, ite_eq_left hm, d.price_shift h hm]
      change _ = _ + (d.job k).t * _ * _
      ring
    · rw [ite_eq_right hm, ite_eq_right hm, d.active_skip hm]; ring

/-- The actual optimized arm charge, not the affine extension to arbitrary
masks, is linear in the ideal vertex coordinates. -/
theorem price_ideal {M : Mask} (h : d.data.Ideal M) :
    d.form (d.data.vertex M) = (eval (norm (d.tape.filter (d.active M 0)))).C := by
  change _ = (d.afterCharge M 0).C
  rw [d.price_from h d.n le_rfl, d.after_empty, form, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, d.data.cap_vertex M (i := d.n) le_rfl, mul_comm]

/-- The right arm prepays its own inner negative word. This charge must
stay outside the synthetic gate: it is independent of the left mask. -/
def preForm (c : ℚ) : d.data.Form :=
  d.form + ((d.afterCharge ∅ 0).T * c) • d.data.cap d.n

theorem preForm_ideal {M : Mask} (h : d.data.Ideal M) (c : ℚ) :
    d.preForm c (d.data.vertex M) = (d.afterCharge M 0).C + (d.afterCharge M 0).T * c := by
  rw [preForm, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    d.data.cap_vertex M (i := d.n) le_rfl, d.price_ideal h, d.mass_from M d.n le_rfl, d.after_empty]
  congr 1; ring

theorem job_bound : d.n ≤ d.tape.length := by
  let f : Fin d.n → Fin d.tape.length := fun i => ⟨d.loc i, d.loc_lt i.isLt⟩
  suffices Function.Injective f by
    simpa using Fintype.card_le_of_injective f this
  intro i j h
  have e : d.loc i = d.loc j := congrArg Fin.val h
  have eq := (d.atJob i i.isLt).symm.trans (d.atJob j j.isLt)
  rw [e] at eq
  have a := (List.cons.inj (List.append_cancel_left eq)).1
  have b := congrArg d.id (Step.free.inj a)
  rw [d.label _ i.isLt,d.label _ j.isLt] at b
  exact Fin.ext b

end Arm
end
end JoinOrder.H2.Cutoff
