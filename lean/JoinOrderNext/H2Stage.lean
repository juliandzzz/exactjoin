import JoinOrderNext.H2Projection
import JoinOrderNext.H2Projected
import JoinOrderNext.H2Envelope

/-! # Exact two-stage reduction once the arms have been compiled

Each split gives one negative instance, a pair of positive arms and the
forced tail. `gate` folds all the inner negative work into a single step;
`eval_le` and `realize` show that optimizing this projected tape exactly
eliminates the left mask. `reduce` eliminates both masks and the unpruned
negative words using `Projects`; `H2Scan` proves this trace property for
every stage, and `H2Assembly` constructs stages from physical tapes. -/

namespace JoinOrder.H2
open Chain Spine Cutoff Finset
open scoped Classical
noncomputable section

variable {V : Type*}

theorem Envelope.full_signs (s : Envelope.Seed) (js : List Envelope.Block)
    (base : ∀ i, 0 ≤ s.lin i) (shift : ∀ a ∈ js, 0 ≤ a.s) {p : Envelope.Plan}
    (hp : p ∈ Envelope.full s js) : (∀ i, 0 ≤ p.lin i) ∧ 0 < p.mix := by
  induction js generalizing p with
  | nil =>
    rw [Envelope.full, mem_singleton] at hp
    exact hp.symm ▸ (show (∀ i, 0 ≤ (Envelope.seedPlan s).lin i) ∧
      0 < (Envelope.seedPlan s).mix from ⟨base, s.pos⟩)
  | cons a js ih =>
    rw [Envelope.full] at hp
    obtain ⟨b, q, hq, rfl⟩ := Envelope.mem_extend.mp hp
    obtain ⟨lin, mix⟩ := ih (fun _ m => shift _ (List.mem_cons_of_mem _ m)) hq
    constructor
    · intro i
      simp only [Envelope.push]
      split
      · exact add_nonneg (mul_nonneg a.pos.le (lin i)) (shift _ List.mem_cons_self)
      · exact lin i
    · cases b
      · exact mul_pos a.pos mix
      · exact add_pos mix (mul_pos (Envelope.mass_pos s js) (mul_pos (sub_pos.mpr a.lt) a.apos))

structure Stage (V : Type*) where
  seed : Envelope.Seed
  neg : List Envelope.Block
  ranked : Envelope.Ranked neg
  base : ∀ i, 0 ≤ seed.lin i
  shift : ∀ a ∈ neg, 0 ≤ a.s
  left : Arm V
  right : Arm V
  fixed : List (Block V)

namespace Stage

variable (b : Stage V)

def kept := Envelope.envelope b.seed b.neg

abbrev Pick := {p // p ∈ b.kept}

def raw := Envelope.full b.seed b.neg

def tailTape (R : Mask) := b.right.postTape R (b.fixed.map Step.free)

def pending (L R : Mask) := eval (norm (b.left.postTape L (b.tailTape R)))

def output (L R : Mask) : Envelope.Point :=
  Envelope.point false (b.left.afterCharge L 0).T (b.right.afterCharge R 0).T

theorem output_pos (L R : Mask) : Envelope.Pos (b.output L R) :=
  Envelope.pos_point _ (eval_mass_pos _) (eval_mass_pos _)

/-- Only charges belonging to the projected left schedule. The right
inner pre-charge is not an event on this path. -/
def part (p : Envelope.Plan) (L R : Mask) : ℚ :=
  let X := b.output L R
  (b.left.afterCharge L 0).C + X false * p.lin false + X false * X true * p.mix +
    X false * X true * Envelope.mass b.seed b.neg * (b.pending L R).C

def price (p : Envelope.Plan) (L R : Mask) :=
  b.part p L R + ((b.right.afterCharge R 0).C + (b.right.afterCharge R 0).T * p.lin true)

theorem price_eq (p : Envelope.Plan) (L R : Mask) :
    b.price p L R = (b.left.afterCharge L 0).C + (b.right.afterCharge R 0).C +
      p.price (b.output L R) + (b.output L R) false * (b.output L R) true *
        Envelope.mass b.seed b.neg * (b.pending L R).C := by
  simp only [price, part, Envelope.Plan.price, output, Envelope.point, Bool.false_eq_true,
    ite_false, ite_true]
  ring

def admissible (L R : Mask) := L ⊆ range b.left.n ∧ b.right.data.Ideal R

/-- The gate consumes the right output once. Its multiplier includes all
negative jobs, while its charge includes the join and the deferred negatives
but **not** the right pre-charge. The gate is synthetic; it has no job text. -/
def gate (p : b.Pick) (R : Mask) : Block V where
  t := (b.right.afterCharge R 0).T * Envelope.mass b.seed b.neg
  c := p.val.lin false + (b.right.afterCharge R 0).T * p.val.mix
  pos := mul_pos (eval_mass_pos _) (Envelope.mass_pos _ _)
  cost := by
    obtain ⟨lin, mix⟩ := Envelope.full_signs b.seed b.neg b.base b.shift
      (Envelope.envelope_subset _ _ p.property)
    exact add_pos_of_nonneg_of_pos (lin false) (mul_pos (eval_mass_pos _) mix)
  word := []

def project (p : b.Pick) (R : Mask) := b.left.gateTape (b.gate p R) (b.tailTape R)

def oracle (p : b.Pick) (R : Mask) := (eval (norm (b.project p R))).C

def value (p : b.Pick) (R : Mask) :=
  b.oracle p R + b.right.preForm (p.val.lin true) (b.right.data.vertex R)

theorem part_eq (p : b.Pick) (L R : Mask) :
    b.part p.val L R = b.left.via (b.gate p R) (b.tailTape R) L := by
  simp only [part, output, Envelope.point, Bool.false_eq_true, ite_false, ite_true,
    Arm.via, AffOp.mul_C, affine, gate, pending]
  ring

def Projects : Prop := ∀ p : b.Pick, Projected.Certificate b.right.data (b.oracle p)

/-- A nested ideal family has no incomparable square. Here the projection
and LP are unconditional: neither endpoint traces nor a slope oracle are needed. -/
theorem projects_of_chain (h : ∀ i j, i < j → j < b.right.n → b.right.gap j ≤ b.right.gap i) :
    b.Projects := by
  intro _ A i j hij _ nj _ hi hj _
  have hjn : j < b.right.n := mem_range.mp (hj.bound (mem_insert_self _ _))
  have m := hi.force (mem_insert_self _ _) hij hjn (h i j hij hjn)
  exact (nj ((mem_insert.mp m).resolve_left hij.ne')).elim

variable {b} {p q : Envelope.Plan} {L R : Mask} {z : ℚ}

theorem part_order (h : p.price (b.output L R) ≤ q.price (b.output L R)) :
    b.price p L R ≤ b.price q L R := by
  rw [price_eq, price_eq]
  exact add_le_add (add_le_add le_rfl h) le_rfl

theorem Projects.square (h : b.Projects) (p : b.Pick) : b.right.data.Squares (b.value p) :=
  Projected.squares_add_form (h p) (b.right.preForm (p.val.lin true))

theorem eval_le (p : b.Pick) (ha : b.admissible L R) :
    b.value p R ≤ b.price p.val L R := by
  obtain ⟨w, hw, he⟩ := b.left.push (b.gate p R) (b.tailTape R) L
  rw [value, price, b.right.preForm_ideal ha.2, part_eq]
  exact add_le_add (hw.charge.trans_eq he) le_rfl

theorem realize (p : b.Pick) (ha : b.right.data.Ideal R) :
    ∃ L, b.admissible L R ∧ b.price p.val L R = b.value p R := by
  obtain ⟨w,hw,_,he⟩ := norm_realizable (b.project p R)
  obtain ⟨L,hl,hcost⟩ := b.left.pull (b.gate p R) (D := b.tailTape R) hw
  rw [he] at hcost
  refine ⟨L,⟨hl,ha⟩,le_antisymm ?_ (eval_le p ⟨hl,ha⟩)⟩
  rw [price, value, b.right.preForm_ideal ha, part_eq]
  exact add_le_add hcost le_rfl

def LP (b : Stage V) (z : ℚ) : Prop :=
  ∃ p : b.Pick, ∃ x, b.right.data.Epigraph (b.value p) x z

theorem reduce (h : b.Projects) : b.LP z ↔
    ∃ p ∈ b.raw, ∃ L R, b.admissible L R ∧ b.price p L R ≤ z := by
  constructor
  · rintro ⟨p,x,e⟩
    obtain ⟨_,ha,le⟩ := e.round
    obtain ⟨L,hm,eq⟩ := realize p ha
    exact ⟨p.val,Envelope.envelope_subset _ _ p.property,L,_,hm,eq.trans_le le⟩
  · rintro ⟨q,hq,L,R,ha,le⟩
    obtain ⟨p,hp,win⟩ := Envelope.envelope_cover b.seed b.neg (b.output_pos L R)
    let a : b.Pick := ⟨p,hp⟩
    have low := (eval_le a ha).trans ((part_order (win q hq).1).trans le)
    exact ⟨a,(Chain.Data.lp_iff (h.square a)).mpr ⟨R,ha.2,low⟩⟩

/-- Recover a left mask and a right ideal at an optimal epigraph point. -/
theorem optimizer (h : b.Projects) (p : b.Pick) {x : b.right.data.Point}
    (opt : b.right.data.Optimal (b.value p) x z) :
    let M := b.right.data.recover (b.value p) x
    ∃ L, b.admissible L M ∧ b.price p.val L M = z ∧
      ∀ l r, b.admissible l r → z ≤ b.price p.val l r := by
  obtain ⟨_,ha,eq,least⟩ := opt.recover (h.square p)
  obtain ⟨L,hm,he⟩ := realize p ha
  refine ⟨L,hm,he.trans eq,?_⟩
  exact fun l r hr => eq.symm.trans_le ((least r hr.2).trans (eval_le p hr))

/-- Count actual inputs, not scripts or epigraph cuts. -/
def Sized (b : Stage V) (n : ℕ) :=
  b.neg.length + b.left.tape.length + b.right.tape.length + b.fixed.length ≤ n

theorem Sized.negative {n : ℕ} (size : b.Sized n) : b.neg.length ≤ n := by
  unfold Sized at size; omega

theorem project_length {n : ℕ} (size : b.Sized n) (p : b.Pick) (R : Mask) :
    (b.project p R).length ≤ n + 1 := by
  simp only [project, Arm.gateTape, tailTape, Arm.postTape, List.length_append,
    List.length_cons, List.length_map]
  have h := List.length_filter_le (b.right.deferred R) b.right.tape
  unfold Sized at size; omega

theorem kept_card (b : Stage V) : b.kept.card ≤ (b.neg.length + 1)^4 :=
  Envelope.envelope_card b.seed b.neg b.ranked

theorem bounds {n : ℕ} (size : b.Sized n) (h : b.Projects) (p : b.Pick)
    {x : b.right.data.Point} (dom : b.right.data.Domain x) (unit : b.right.data.mass x = 1) :
    b.kept.card ≤ (n + 1)^4 ∧ b.right.data.rows.card ≤ (n + 1)^2 ∧
    (Chain.Data.queries ∅ (b.right.data.locate x)).length ≤ n + 1 ∧
    (∀ R ∈ Chain.Data.queries ∅ (b.right.data.locate x), (b.project p R).length ≤ n + 1) ∧
    (∀ G, (∀ R ∈ Chain.Data.queries ∅ (b.right.data.locate x), b.value p R = G R) →
      b.right.data.cut (b.value p) x = b.right.data.cut G x) ∧
    (∀ z, b.right.data.Epigraph (b.value p) x z ↔ b.right.data.cut (b.value p) x x ≤ z) := by
  obtain ⟨rows, len, _, support, _, sep⟩ := Chain.Data.separate (h.square p) dom unit
  have rn : b.right.data.n ≤ n := b.right.job_bound.trans (by unfold Sized at size; omega)
  exact ⟨b.kept_card.trans (Nat.pow_le_pow_left (Nat.succ_le_succ size.negative) _),
    rows.trans (Nat.pow_le_pow_left (Nat.succ_le_succ rn) _), len.trans_le (Nat.succ_le_succ rn),
    fun r _ => project_length size p r, support, sep⟩

end Stage
end
end JoinOrder.H2
