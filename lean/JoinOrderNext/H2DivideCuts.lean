import JoinOrderNext.H2TapeIndex
import JoinOrderNext.H2Boundary

/-! # Eliminating the cuts on two independent arms

Each boundary is an ordinary input gap. First optimize one projection
without changing the opposite assignment. Repeat on the other arm,
with the first boundary now fixed. Decoding only needs a feasible
concatenation, not that every minimizer cuts at a canonical gap. -/

namespace JoinOrder.H2.Cutoff
open Spine
open scoped Classical
noncomputable section
variable {A : Type*} {s t a b p q : Tape A} {u v w : List (Block A)}

theorem inner_neg (s : Tape A) (a : Block A) (h : Step.free a ∈ innerTape s) : rank a < 0 :=
  of_decide_eq_true (List.mem_filter.mp h).2

theorem fixed_high (s : Tape A) : High 0 (fixedPost s) := by
  intro x hx
  obtain ⟨e, _, he⟩ := List.mem_filterMap.mp hx
  cases e with
  | path _ => contradiction
  | free y =>
    dsimp only at he
    split at he
    · cases he; assumption
    · contradiction

theorem split_length (s : Tape A) : (innerTape s).length + (fixedPost s).length = s.length := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    cases e with
    | path a =>
      rw [show innerTape (.path a :: s) = .path a :: innerTape s by rfl,
        show fixedPost (.path a :: s) = fixedPost s by rfl, List.length_cons, List.length_cons]
      omega
    | free a =>
      rcases lt_or_ge (rank a) 0 with h | h
      · simp [innerTape, fixedPost, retain, h, h.not_ge] at *; omega
      · simp [innerTape, fixedPost, retain, h, h.not_gt] at *; omega

/-- Restore the compulsory deferrals, in occurrence order. -/
theorem restore_inner (h : Divide (innerTape b) q w) :
    ∃ r, Divide b q r ∧ r.Perm (fixedPost b ++ w) := by
  induction b generalizing q w with
  | nil => cases h; exact ⟨_, .nil, .nil⟩
  | cons e b ih =>
    cases e with
    | path a =>
      cases h with
      | path _ h =>
        obtain ⟨r, hr, hp⟩ := ih h
        exact ⟨_, .path a hr, hp⟩
    | free a =>
      rcases lt_or_ge (rank a) 0 with l | l
      · rw [show innerTape (.free a :: b) = .free a :: innerTape b by
          simp [innerTape, retain, l]] at h
        rw [show fixedPost (.free a :: b) = fixedPost b by simp [fixedPost, l.not_ge]]
        cases h with
        | pre _ h =>
          obtain ⟨_, hr, hp⟩ := ih h
          exact ⟨_, .pre a hr, hp⟩
        | post _ h =>
          obtain ⟨_, hr, hp⟩ := ih h
          exact ⟨_, .post a hr, (hp.cons a).trans List.perm_middle.symm⟩
      · rw [show innerTape (.free a :: b) = innerTape b by simp [innerTape, retain, l.not_gt]] at h
        obtain ⟨_, hr, hp⟩ := ih h
        rw [show fixedPost (.free a :: b) = a :: fixedPost b by simp [fixedPost, l]]
        exact ⟨_, .post a hr, hp.cons a⟩

/-- A pre-word summary and the unexecuted free jobs of one arm. -/
structure Delivery (A : Type*) where
  pre : AffOp
  pos : 0 < pre.T
  post : List (Block A)

namespace Delivery

def simple (p : Tape A) (u : List (Block A)) : Delivery A := ⟨run p, run_pos _, u⟩

def cut (b p q : Tape A) (u w : List (Block A)) : Delivery A :=
  ⟨run p * run q, mul_pos (run_pos _) (run_pos _), u ++ fixedPost b ++ w⟩

def price (x y : Delivery A) : ℚ :=
  x.pre.C + y.pre.C + x.pre.T * y.pre.T * (1 + (run ((x.post ++ y.post).map Step.free)).C)

theorem price_comm (x y : Delivery A) : price x y = price y x := by
  unfold price; rw [run_free_perm (List.perm_append_comm (l₁ := x.post))]; ring

theorem price_simple : price (simple p u) (simple q v) = pairPrice p q u v unitPoint := by
  simp only [price, simple, pairPrice, unitPoint, one_mul]

def gate (y : Delivery A) : Block A := ⟨⟨y.pre.T, y.pre.T, y.pos, y.pos⟩, []⟩

theorem via (x y : Delivery A) :
    price x y = (x.pre * (affine y.gate * run ((x.post ++ y.post).map Step.free))).C + y.pre.C := by
  simp only [price, AffOp.mul_C, gate, affine]; ring

theorem recombine (hp : Locked a p u) (hq : Divide (innerTape b) q w) (y : Delivery A) :
    ∃ f r, Divide (a ++ b) f r ∧ price (simple f r) y ≤ price (cut b p q u w) y := by
  obtain ⟨r, hr, perm⟩ := restore_inner hq
  refine ⟨_, _, hp.1.append hr, ?_⟩
  have h : (u ++ r).Perm (u ++ fixedPost b ++ w) := by
    rw [List.append_assoc]; exact perm.append_left _
  simp only [price, simple, cut, AffOp.mul_T, run_append_T]
  rw [run_free_perm (h.append_right y.post)]
  exact add_le_add (add_le_add (run_append_le p q) le_rfl) le_rfl

end Delivery

open Delivery

theorem Divide.improve (h : Divide s p u) (y : Delivery A) :
    ∃ a b f l i j, s = a ++ b ∧ Locked a f l ∧ Divide (innerTape b) i j ∧
      price (cut b f i l j) y ≤ price (simple p u) y := by
  obtain ⟨a,b,f,l,i,j,e,hf,hi,le⟩ := run_boundary s y.gate y.post
  refine ⟨a,b,f,l,i,j,e,hf,hi,?_⟩
  rw [via, via]; simp only [cut, simple, mul_assoc]
  exact add_le_add (le.trans (h.gate_le y.gate y.post)) le_rfl

def CutPrice (a b c d : Tape A) (z : ℚ) : Prop :=
  ∃ p u q w f v r j, Locked a p u ∧ Locked c f v ∧ Divide (innerTape b) q w ∧
    Divide (innerTape d) r j ∧ price (cut b p q u w) (cut d f r v j) ≤ z

theorem cut_iff (z : ℚ) :
    Flat s t unitPoint z ↔ ∃ a b c d, s = a ++ b ∧ t = c ++ d ∧ CutPrice a b c d z := by
  constructor
  · rintro ⟨p,u,q,v,hp,hq,le⟩
    obtain ⟨a,b,f,l,i,j,e,hf,hi,hl⟩ := hp.improve (simple q v)
    obtain ⟨c,d,g,m,r,w,e',hg,hr,hm⟩ := hq.improve (cut b f i l j)
    rw [price_comm, price_comm (simple q v)] at hm
    exact ⟨_,_,_,_,e,e',_,_,_,_,_,_,_,_,hf,hg,hi,hr,hm.trans (hl.trans (price_simple.trans_le le))⟩
  · rintro ⟨a,b,c,d,rfl,rfl,p,u,q,w,f,v,r,j,hp,hf,hq,hr,le⟩
    obtain ⟨s,u',hl,h⟩ := recombine hp hq (cut d f r v j)
    obtain ⟨_,_,hk,k⟩ := recombine hf hr (simple s u')
    rw [price_comm, price_comm (cut d f r v j)] at k
    exact ⟨_,_,_,_,hl,hk,price_simple.symm.trans_le (k.trans (h.trans le))⟩

end
end JoinOrder.H2.Cutoff
