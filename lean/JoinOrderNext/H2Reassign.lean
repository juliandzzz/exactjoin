import JoinOrderNext.H2SplitPrice
import JoinOrderNext.H2ScanGreedy

/-! # Reassignment inside a split

First pass to a winning negative word at the current output point. Then
hold the right assignment fixed and reoptimize the left. Finally hold
the resulting left assignment fixed and take an ideal right response.
The negative word is now frozen; it need not win at either new point. -/

namespace JoinOrder.H2
open Chain Spine Cutoff Finset
open scoped Classical
noncomputable section
variable {A : Type*} {a b c d p f : Tape A} {u v : List (Block A)}

namespace Stage
variable (e : Stage A)

/-- Gate seen by the active side. The opposite inner *prepayment*
is deliberately not multiplied into this charge. -/
def activeGate (k : e.Pick) (side : Bool) (f : Tape A) : Block A where
  t := (run f).T * Envelope.mass e.seed e.neg
  c := k.val.lin side + (run f).T * k.val.mix
  word := []
  pos := mul_pos (run_pos _) (Envelope.mass_pos _ _)
  cost := by
    obtain ⟨hl, hm⟩ := Envelope.full_signs e.seed e.neg e.base e.shift
      (Envelope.envelope_subset _ _ k.property)
    exact add_pos_of_nonneg_of_pos (hl side) (mul_pos (run_pos _) hm)

theorem unindexed_left (k : e.Pick) (p f : Tape A) (u v : List (Block A)) :
    e.unindexed k.val p f u v =
      (run p * (affine (e.activeGate k false f) * run ((u ++ (v ++ e.fixed)).map Step.free))).C +
        ((run f).C + (run f).T * k.val.lin true) := by
  simp only [unindexed, input, Envelope.Plan.price, extras, Envelope.point, Bool.false_eq_true,
    ite_false, ite_true, AffOp.mul_C, affine, activeGate, List.append_assoc]
  ring

theorem unindexed_right (k : e.Pick) (p f : Tape A) (u v : List (Block A)) :
    e.unindexed k.val p f u v =
      (run f * (affine (e.activeGate k true p) * run ((v ++ (u ++ e.fixed)).map Step.free))).C +
        ((run p).C + (run p).T * k.val.lin false) := by
  have h : (u ++ v ++ e.fixed).Perm (v ++ (u ++ e.fixed)) := by
    rw [← List.append_assoc]; exact List.perm_append_comm.append_right _
  simp only [unindexed, input, Envelope.Plan.price, extras, Envelope.point, Bool.false_eq_true,
    ite_false, ite_true, AffOp.mul_C, affine, activeGate, run_free_perm h]
  ring

theorem numbered (k : Envelope.Plan) (L R : Mask) :
    e.unindexed k (e.left.keptTape L) (e.right.keptTape R) (e.left.rest L) (e.right.rest R) =
      e.price k L R := by
  rw [price_eq]
  simp only [unindexed, extras, List.map_append, Arm.rest_eq, List.append_assoc,
    pending, tailTape, Arm.postTape, run, Arm.keptTape, input, output, Envelope.point,
    Bool.false_eq_true, ite_false, ite_true, Arm.afterCharge]
  ring

private theorem via_eq (t : Arm A) (g : Block A) (v : List (Block A)) (M : Mask) :
    (run (t.keptTape M) * (affine g * run ((t.rest M ++ v).map Step.free))).C =
      t.via g (v.map Step.free) M := by
  rw [List.map_append, t.rest_eq]; rfl

variable {e}

theorem number {k : Envelope.Plan} (hk : k ∈ e.raw)
    (hp : Divide e.left.tape p u) (hf : Divide e.right.tape f v) :
    ∃ r ∈ e.kept, ∃ L R, e.admissible L R ∧ e.price r L R ≤ e.unindexed k p f u v := by
  obtain ⟨r, hr, win⟩ := Envelope.envelope_cover e.seed e.neg (input_pos p f)
  have cheaper : e.unindexed r p f u v ≤ e.unindexed k p f u v :=
    add_le_add (win k hk).1 le_rfl
  let t : e.Pick := ⟨r, hr⟩
  obtain ⟨L,hL,h⟩ := e.left.reassign hp (e.activeGate t false f) (v ++ e.fixed)
  have left : e.unindexed t.val (e.left.keptTape L) f (e.left.rest L) v ≤
      e.unindexed t.val p f u v := by
    rw [e.unindexed_left t, e.unindexed_left t, via_eq]
    exact add_le_add h le_rfl
  obtain ⟨R,hR,eq⟩ := e.right.reoptimize (e.activeGate t true (e.left.keptTape L)) (e.left.rest L ++ e.fixed)
  refine ⟨r,hr,L,R,⟨hL,hR⟩,le_trans ?_ (left.trans cheaper)⟩
  rw [← e.numbered t.val, e.unindexed_right t, e.unindexed_right t, via_eq, eq]
  exact add_le_add (hf.gate_le _ _) le_rfl

theorem Split.exact (h : e.Split a b c d) (z : ℚ) :
    CutPrice a b c d z ↔ ∃ k ∈ e.kept, ∃ L R, e.admissible L R ∧ e.price k L R ≤ z := by
  rw [h.assignments]
  constructor
  · rintro ⟨k,hk,p,u,f,v,hp,hf,le⟩
    obtain ⟨r,hr,L,R,ok,cost⟩ := number hk hp hf
    exact ⟨_,hr,_,_,ok,cost.trans le⟩
  · rintro ⟨k,hk,L,R,_,le⟩
    exact ⟨k,Envelope.envelope_subset _ _ hk,_,_,_,_,e.left.divide L,e.right.divide R,
      (e.numbered k L R).trans_le le⟩

/-- Any retained price decodes, even when the right mask is not an ideal. -/
theorem Split.decode (h : e.Split a b c d) {k : Envelope.Plan} (hk : k ∈ e.kept) (L R : Mask) :
    CutPrice a b c d (e.price k L R) :=
  (h.assignments _).mpr ⟨k,Envelope.envelope_subset _ _ hk,_,_,_,_,e.left.divide L,
    e.right.divide R,(e.numbered k L R).le⟩

end Stage
end
end JoinOrder.H2
