import JoinOrderNext.H2NegativePath

/-! # Exact physical insertion of one negative job

`Gate.solve` constructs the ungated prefix minimum `Z`, the old projected
optimum `C`, and a physical insertion attaining `min (t C + c Z) (C + c T)`.
A strictly better pre price is realized before the gate. Otherwise append
the new job at the very end, in particular on equality. No gate sign test,
continuity argument, perturbation or strict rank order is assumed.
-/

namespace JoinOrder.H2.Negative
open AlgebraComplete Spine
open scoped Classical
noncomputable section

variable {A : Type*}

variable {op : A → SpineOp} {r : ℚ} {P S : List A}

/-- The newly inserted affine job. Its pre shift is to be computed here,
not assumed to agree with the `s` field used by the envelope algorithm. -/
def job (a : Envelope.Block) : AffOp :=
  ⟨a.t, a.cost, a.pos.le, (mul_pos (sub_pos.mpr a.lt) a.apos).le⟩

theorem cost_pos (a : Envelope.Block) : 0 < a.cost := mul_pos (sub_pos.mpr a.lt) a.apos

theorem rank_neg (a : Envelope.Block) : a.rank < 0 :=
  div_neg_of_neg_of_pos (sub_neg.mpr a.lt) (cost_pos a)

def inserted (op : A → SpineOp) (a : Envelope.Block) (P S : List A) : ℚ :=
  (word op P * job a * word op S).C

theorem inserted_word (a : Envelope.Block) {x : A} (ht : (op x).T = a.t)
    (hc : (op x).C = a.cost) (P S : List A) :
    inserted op a P S = (word op (P ++ x :: S)).C := by
  simp [inserted, job, ht, hc]; ring

theorem inserted_eq (op : A → SpineOp) (a : Envelope.Block) (P S : List A) :
    inserted op a P S = a.t * (word op (P ++ S)).C + a.cost * H op a.rank P := by
  have h := (cost_pos a).ne'
  simp [inserted, job, H, Envelope.Block.rank]; field_simp; ring

namespace Stage

variable {B D : Stage A} {g : A} {pending : List A} {C Z : ℚ}

def total (D : Stage A) (op : A → SpineOp) : ℚ := (word op (D.prior ++ D.core.jobs)).T

theorem Cut.total_eq (op : A → SpineOp) (h : D.Cut P S) :
    (word op (P ++ S)).T = D.total op := word_perm op h.perm

/-- The old optimum before inserting the new job. -/
def MinCharge (D : Stage A) (op : A → SpineOp) (C : ℚ) : Prop :=
  (∃ P S, D.Cut P S ∧ (word op (P ++ S)).C = C) ∧
  ∀ P S, D.Cut P S → C ≤ (word op (P ++ S)).C

/-- The threshold uses only the ungated instance, including *all* legal
prefixes through the release; no gate or opposite cost is an input. -/
def MinScore (B : Stage A) (op : A → SpineOp) (r Z : ℚ) : Prop :=
  (∃ P S, B.Cut P S ∧ H op r P = Z) ∧ ∀ P S, B.Cut P S → Z ≤ H op r P

theorem MinScore.congr {op' : A → SpineOp} (h : B.MinScore op r Z)
    (eq : ∀ a ∈ B.prior ++ B.core.jobs, op a = op' a) : B.MinScore op' r Z := by
  have same (X Y : List A) (cut : B.Cut X Y) : H op' r X = H op r X := by
    have e : word op' X = word op X := by
      unfold word; congr 1; apply List.map_inj_left.mpr
      intro a ha; simp [eq a (cut.perm.subset (List.mem_append_left _ ha))]
    unfold H; rw [e]
  obtain ⟨p, s, cut, hp⟩ := h.1
  exact ⟨⟨p, s, cut, (same p s cut).trans hp⟩, fun x y c => (same x y c).symm ▸ h.2 x y c⟩

/-- In a path projection, the old minimum includes every legal permutation. -/
theorem MinCharge.orders {root : A} (h : D.MinCharge op C) (path : D.AtRelease root) :
    (∃ xs : List A, xs.Perm (D.prior ++ D.core.jobs) ∧
      xs.Pairwise (fun i j => ¬D.core.req i j) ∧ (word op xs).C = C) ∧
    ∀ xs : List A, xs.Perm (D.prior ++ D.core.jobs) →
      xs.Pairwise (fun i j => ¬D.core.req i j) → C ≤ (word op xs).C := by
  obtain ⟨p, s, cut, e⟩ := h.1
  refine ⟨⟨p ++ s, cut.perm, (path.cut_iff.mp cut).2.1, e⟩, ?_⟩
  intro xs pm le
  have c : D.Cut xs [] := path.cut_iff.mpr ⟨by simpa using pm, by simpa using le,
    pm.symm.subset (List.mem_append_left _ path.mark)⟩
  simpa using h.2 xs [] c

namespace Gate

variable (h : Gate B D g pending)
include h

theorem values (hr : r < 0) (early : D.EarlyLow op r) (feas : B.Cut P S) :
    ∃ C Z, D.MinCharge op C ∧ B.MinScore op r Z := by
  have eb : B.EarlyLow op r := by
    intro f e hf
    unfold Front at hf; rw [h.prior, h.allow] at hf
    exact early f e hf
  obtain ⟨x, y, cut, opt⟩ := simultaneous hr early (h.extend feas).1
  obtain ⟨u, v, ungated, best⟩ := simultaneous hr eb feas
  exact ⟨_, _, ⟨⟨x, y, cut, rfl⟩, fun a b c => (opt a b c).1⟩,
    ⟨⟨u, v, ungated, rfl⟩, fun a b c => (best a b c).2⟩⟩

theorem post_bound (hr : r < 0) (early : D.EarlyLow op r) (light : D.Light g op r)
    (hc : D.MinCharge op C) (cut : D.Cut P S) (hg : g ∈ P) :
    D.total op - r*C ≤ H op r P := by
  apply le_trans _ (H_low (h.low_suffix early light cut hg) P)
  unfold H; rw [cut.total_eq]
  exact sub_le_sub_left (mul_le_mul_of_nonpos_left (hc.2 _ _ cut) hr.le) _

/-- The minimum over all gated cuts is attained *on a charge minimizer*. -/
theorem joint (hr : r < 0) (early : D.EarlyLow op r) (light : D.Light g op r)
    (hc : D.MinCharge op C) (hz : B.MinScore op r Z) :
    ∃ U V, D.Cut U V ∧ (word op (U ++ V)).C = C ∧
      H op r U = min Z (D.total op - r*C) ∧ ∀ X Y, D.Cut X Y → H op r U ≤ H op r X := by
  obtain ⟨p, s, cut, pc⟩ := hc.1
  obtain ⟨u, v, uv, best⟩ := simultaneous hr early cut
  have cc := le_antisymm ((best p s cut).1.trans pc.le) (hc.2 _ _ uv)
  refine ⟨u, v, uv, cc, ?_, fun x y c => (best x y c).2⟩
  apply le_antisymm
  · obtain ⟨x, y, xy, e⟩ := hz.1
    refine le_min (((best _ _ (h.extend xy).1).2).trans e.le) ?_
    have b := (best _ _ cut.last).2
    unfold H at b; rw [cut.total_eq, pc] at b
    exact b
  · by_cases hg : g ∈ u
    · exact (min_le_right _ _).trans (h.post_bound hr early light hc uv hg)
    · obtain ⟨w, hw⟩ := h.project uv hg
      exact (min_le_left _ _).trans (hz.2 _ _ hw)

/-- Erasing a newly inserted job from *any* optimum gives an old optimizer.
In fact the two scalar minima are necessary and sufficient for optimality. -/
theorem optimal_iff (a : Envelope.Block) (early : D.EarlyLow op a.rank)
    (light : D.Light g op a.rank) (hc : D.MinCharge op C) (hz : B.MinScore op a.rank Z)
    (cut : D.Cut P S) :
    (∀ X Y, D.Cut X Y → inserted op a P S ≤ inserted op a X Y) ↔
    (word op (P ++ S)).C = C ∧ H op a.rank P = min Z (D.total op - a.rank*C) := by
  obtain ⟨u, v, uv, cc, sc, best⟩ := h.joint (rank_neg a) early light hc hz
  constructor
  · intro win
    have le := win u v uv
    rw [inserted_eq, inserted_eq, cc] at le
    have hm := best P S cut
    have cm := hc.2 _ _ cut
    constructor
    · apply le_antisymm _ cm
      apply le_of_mul_le_mul_left _ a.pos
      linarith only [le, mul_le_mul_of_nonneg_left hm (cost_pos a).le]
    · rw [← sc]
      apply le_antisymm _ hm
      apply le_of_mul_le_mul_left _ (cost_pos a)
      linarith only [le, mul_le_mul_of_nonneg_left cm a.pos.le]
  · rintro ⟨pc, ph⟩ x y xy
    rw [inserted_eq, inserted_eq, pc, ph, ← sc]
    exact add_le_add (mul_le_mul_of_nonneg_left (hc.2 _ _ xy) a.pos.le)
      (mul_le_mul_of_nonneg_left (best x y xy) (cost_pos a).le)

end Gate

/-- A physical insertion on an old optimal schedule, with an explicit placement
rule including ties. -/
structure Result (D : Stage A) (g : A) (op : A → SpineOp) (a : Envelope.Block)
    (C Z : ℚ) (U V : List A) : Prop where
  cut : D.Cut U V
  old : (word op (U ++ V)).C = C
  value : inserted op a U V = min (a.t*C + a.cost*Z) (C + a.cost*D.total op)
  optimal : ∀ X Y, D.Cut X Y → inserted op a U V ≤ inserted op a X Y
  pre : Z < D.total op - a.rank*C → g ∉ U ∧ H op a.rank U = Z
  post : D.total op - a.rank*C ≤ Z → g ∈ U ∧ V = []

namespace Gate

variable (h : Gate B D g pending)
include h

theorem insert (a : Envelope.Block) (early : D.EarlyLow op a.rank)
    (light : D.Light g op a.rank) (hc : D.MinCharge op C) (hz : B.MinScore op a.rank Z) :
    ∃ U V, D.Result g op a C Z U V := by
  obtain ⟨u, v, uv, cc, sc, best⟩ := h.joint (rank_neg a) early light hc hz
  have val : inserted op a u v = min (a.t*C + a.cost*Z) (C + a.cost*D.total op) := by
    rw [inserted_eq, cc, sc, mul_min_of_nonneg _ _ (cost_pos a).le, add_min]
    have hp := (cost_pos a).ne'
    congr 1; unfold Envelope.Block.rank; field_simp; ring
  have opt (X Y : List A) (cut : D.Cut X Y) : inserted op a u v ≤ inserted op a X Y := by
    rw [inserted_eq, inserted_eq, cc]
    exact add_le_add (mul_le_mul_of_nonneg_left (hc.2 _ _ cut) a.pos.le)
      (mul_le_mul_of_nonneg_left (best X Y cut) (cost_pos a).le)
  rcases lt_or_ge Z (D.total op - a.rank*C) with pre | post
  · rw [min_eq_left pre.le] at sc
    refine ⟨u, v, uv, cc, val, opt, fun _ => ⟨?_, sc⟩, fun l => (pre.not_ge l).elim⟩
    intro gu
    exact pre.not_ge ((h.post_bound (rank_neg a) early light hc uv gu).trans sc.le)
  · rw [min_eq_right post] at sc
    have eq : inserted op a (u ++ v) [] = inserted op a u v := by
      rw [inserted_eq, inserted_eq, List.append_nil, sc, cc]
      unfold H; rw [uv.total_eq, cc]
    have hg : g ∈ u ++ v := uv.perm.symm.subset (List.mem_append_right _
      (h.jobs.symm.subset (List.mem_append_right _ (by simp))))
    exact ⟨u ++ v, [], uv.last, by rw [List.append_nil, cc], eq.trans val,
      fun x y c => eq.le.trans (opt x y c), fun l => (l.not_ge post).elim, fun _ => ⟨hg, rfl⟩⟩

/-- Full insertion statement from any feasible ungated cut and the structural
rank restrictions on earlier free jobs, optional jobs and pending jobs. -/
theorem solve (a : Envelope.Block) (early : D.EarlyLow op a.rank)
    (light : D.Light g op a.rank) (feas : B.Cut P S) :
    ∃ C Z, D.MinCharge op C ∧ B.MinScore op a.rank Z ∧ ∃ U V, D.Result g op a C Z U V := by
  obtain ⟨C, Z, hc, hz⟩ := h.values (rank_neg a) early feas
  exact ⟨C, Z, hc, hz, h.insert a early light hc hz⟩

/-- A feasible order of the *old* projected instance suffices. No prefix
of an optimizer (gated or ungated) is required as input. -/
theorem ungated_of_order {root : A} (path : D.AtRelease root) {xs : List A}
    (perm : xs.Perm (D.prior ++ D.core.jobs))
    (leg : xs.Pairwise (fun i j => ¬D.core.req i j)) : ∃ f s, B.Cut f s := by
  have hroot := perm.symm.subset (List.mem_append_left D.core.jobs path.mark)
  have cut : D.Cut xs [] := path.cut_iff.mpr ⟨by simpa using perm, by simpa using leg, hroot⟩
  obtain ⟨f, x, _, hf, hv⟩ := cut
  have first : D.Cut f (x ++ []) := ⟨f, [], by simp, hf, hv⟩
  have ng : g ∉ f := by
    intro hg
    have early := h.free _ (hf.1.subset (List.mem_append_left _ hg))
    have late := List.filter_eq_self.mp D.core.fixed g
      (h.jobs.symm.subset (List.mem_append_right _ (by simp)))
    simp [early] at late
  exact ⟨f, h.project first ng⟩

/-- Native word version. Once the release has been identified, the optimum
is compared with *every* topological permutation of the enlarged instance,
not merely with the displayed insertions or normalized schedules. -/
theorem solve_physical (a : Envelope.Block) {root i : A} (path : D.AtRelease root)
    (fresh : i ∉ D.prior ++ D.core.jobs) (ht : (op i).T = a.t) (hc : (op i).C = a.cost)
    (prior : ∀ b ∈ D.prior, b = root ∨ Depends D.core.req D.prior root b ∨ Low op a.rank b)
    (light : D.Light g op a.rank) {old : List A} (perm : old.Perm (D.prior ++ D.core.jobs))
    (leg : old.Pairwise (fun i j => ¬D.core.req i j)) :
    ∃ C Z, D.MinCharge op C ∧ B.MinScore op a.rank Z ∧ ∃ U V,
      D.Result g op a C Z U V ∧ D.Physical root i (U ++ i :: V) ∧
      (word op (U ++ i :: V)).C = min (a.t*C + a.cost*Z) (C + a.cost*D.total op) ∧
      ∀ xs, D.Physical root i xs → (word op (U ++ i :: V)).C ≤ (word op xs).C := by
  obtain ⟨_, _, feas⟩ := h.ungated_of_order path perm leg
  obtain ⟨C, Z, mc, mz, u, v, res⟩ := h.solve a (path.early prior) light feas
  refine ⟨C, Z, mc, mz, u, v, res, (path.inserted_iff fresh).mp res.cut,
    (inserted_word a ht hc u v).symm.trans res.value, ?_⟩
  intro xs hxs
  have mem : i ∈ xs := hxs.1.symm.subset (by simp)
  obtain ⟨x, y, rfl⟩ := List.mem_iff_append.mp mem
  rw [← inserted_word a ht hc, ← inserted_word a ht hc]
  exact res.optimal x y ((path.inserted_iff fresh).mpr hxs)

end Gate
end Stage

end
end JoinOrder.H2.Negative
