import JoinOrderNext.H2Poly
import JoinOrderNext.H2Reassign
import JoinOrderNext.H2Inner
import JoinOrderNext.H2Locked

/-! # The polynomial collection of split stages

Compile each pair of input gaps, including empty outer and inner parts.
Unused gap indices past an arm’s end simply repeat its final split. The
coefficient constructor has no schedule, threshold or optimum argument. -/

namespace JoinOrder.H2
open Chain Cutoff Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

/-- One pair of physical tapes, with the bridge price already scaled in. -/
structure Tapes (V : Type*) [Fintype V] where
  left : Tape V
  right : Tape V
  uniqueL : FreeUnique left
  uniqueR : FreeUnique right
  size : left.length + right.length ≤ Fintype.card V

namespace Tapes

def empty (V : Type*) [Fintype V] : Tapes V := ⟨[], [], .nil, .nil, Nat.zero_le _⟩

private def outer (s : Tape V) (hs : FreeUnique s) : Arm V :=
  indexTape (chunks s) (chunks_unique hs) (chunks_high s)

omit [Fintype V] in
private theorem compressed (s : Tape V) (hs : FreeUnique s) : Compresses s (outer s hs).tape where
  bound := chunks_length _
  inward _ _ h := by
    obtain ⟨_, k, e⟩ := h.to_chunks
    exact ⟨_, _, k, e.symm, .refl _⟩
  outward _ _ h := by
    obtain ⟨_, k, e⟩ := Divide.of_chunks h
    exact ⟨_, _, k, e, .refl _⟩

variable (t : Tapes V)

omit [Fintype V] in
private theorem take_unique {s : Tape V} (h : FreeUnique s) (i : ℕ) : FreeUnique (s.take i) :=
  FreeUnique.left (t := s.drop i) (by rwa [List.take_append_drop])

def stage (b : Stops V) : Stage V :=
  let l := t.left.drop b.1.val
  let r := t.right.drop b.2.val
  let n := Inner.compile (inner_neg l) (inner_neg r)
  ⟨n.seed, n.jobs, n.ranked, n.base, n.shifts,
    outer _ (take_unique t.uniqueL b.1.val), outer _ (take_unique t.uniqueR b.2.val),
    fixedPost l ++ fixedPost r⟩

theorem split (b : Stops V) :
    (t.stage b).Split (t.left.take b.1.val) (t.left.drop b.1.val)
      (t.right.take b.2.val) (t.right.drop b.2.val) := by
  let n := Inner.compile (inner_neg (t.left.drop b.1.val)) (inner_neg (t.right.drop b.2.val))
  exact ⟨compressed _ (take_unique t.uniqueL b.1.val), compressed _ (take_unique t.uniqueR b.2.val),
    rfl, n.length_le, n.mass, n.prices⟩

theorem sized (b : Stops V) : (t.stage b).Sized (Fintype.card V) :=
  (t.split b).sized (by rw [List.take_append_drop, List.take_append_drop]; exact t.size)

private theorem locate {a b c d : Tape V} (hl : t.left = a ++ b) (hr : t.right = c ++ d) :
    ∃ i : Stops V, (t.stage i).Split a b c d := by
  have size := t.size
  rw [hl, hr, List.length_append, List.length_append] at size
  let i : Stops V := (⟨a.length, by omega⟩, ⟨c.length, by omega⟩)
  exact ⟨i, by simpa [i, hl, hr] using t.split i⟩

theorem encode {z : ℚ} (h : Flat t.left t.right unitPoint z) :
    ∃ i : Stops V, ∃ q ∈ (t.stage i).kept, ∃ L R, (t.stage i).admissible L R ∧
      (t.stage i).price q L R ≤ z := by
  obtain ⟨a,b,c,d,hl,hr,pay⟩ := (cut_iff z).mp h
  obtain ⟨i,hi⟩ := t.locate hl hr
  exact ⟨i,(hi.exact z).mp pay⟩

theorem decode (i : Stops V) {q : Envelope.Plan} (hq : q ∈ (t.stage i).kept) (L R : Mask) :
    Flat t.left t.right unitPoint ((t.stage i).price q L R) :=
  (cut_iff _).mpr
    ⟨_,_,_,_,(List.take_append_drop ..).symm,(List.take_append_drop ..).symm,
      (t.split i).decode hq L R⟩

end Tapes
end
end JoinOrder.H2
