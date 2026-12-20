import JoinOrderNext.H2Positive

/-! # Effective release cuts
The elementary contexts of a normalized arm are mandatory prefixing and
insertion of an independent released job. Pool strict inversions only. A
suffix whose blocks are all of rank at least `r` may change the *block*
containing the cut, but cannot change the earlier *word* when every free
job outside the cut has rank at most `r`. -/

namespace JoinOrder.H2.Cutoff
open JoinOrder.H2.Positive
noncomputable section

variable {A : Type*}

structure Block (A : Type*) extends Job where
  word : List A

def fuse (a b : Block A) : Block A where
  t := a.t * b.t
  c := a.c + a.t * b.c
  pos := mul_pos a.pos b.pos
  cost := add_pos a.cost (mul_pos a.pos b.cost)
  word := a.word ++ b.word

def rank (a : Block A) := (a.t - 1) / a.c

variable {x a b : Block A} {r : ℚ} {u v w : List (Block A)}

theorem le_rank : r ≤ rank a ↔ r * a.c ≤ a.t - 1 := le_div_iff₀ a.cost
theorem rank_le : rank a ≤ r ↔ a.t - 1 ≤ r * a.c := div_le_iff₀ a.cost
theorem lt_rank : r < rank a ↔ r * a.c < a.t - 1 := lt_div_iff₀ a.cost
theorem rank_lt : rank a < r ↔ a.t - 1 < r * a.c := div_lt_iff₀ a.cost

theorem high_fuse (ha : r ≤ rank a) (hb : r ≤ rank b) : r ≤ rank (fuse a b) := by
  rw [le_rank]; simp only [fuse]
  linarith only [le_rank.mp ha, mul_le_mul_of_nonneg_left (le_rank.mp hb) a.pos.le]

theorem strict_fuse (ha : r < rank a) (hb : r ≤ rank b) : r < rank (fuse a b) := by
  rw [lt_rank]; simp only [fuse]
  linarith only [lt_rank.mp ha, mul_le_mul_of_nonneg_left (le_rank.mp hb) a.pos.le]

theorem low_fuse (ha : rank a ≤ r) (hb : rank b ≤ r) : rank (fuse a b) ≤ r := by
  rw [rank_le]; simp only [fuse]
  linarith only [rank_le.mp ha, mul_le_mul_of_nonneg_left (rank_le.mp hb) a.pos.le]

def pool : Block A → List (Block A) → List (Block A)
  | a, [] => [a]
  | a, b :: bs => if rank b < rank a then pool (fuse a b) bs else a :: b :: bs

def put (a : Block A) : List (Block A) → List (Block A)
  | [] => [a]
  | b :: bs => if rank b < rank a then b :: put a bs else a :: b :: bs

def text (u : List (Block A)) := u.flatMap Block.word

@[simp] theorem text_cons : text (a :: u) = a.word ++ text u := by simp [text]
@[simp] theorem text_append : text (u ++ v) = text u ++ text v := by simp [text]
@[simp] theorem text_pool : text (pool a u) = a.word ++ text u := by
  induction u generalizing a with
  | nil => simp [pool, text]
  | cons b u ih =>
    rw [pool]; split
    · simp [ih, fuse]
    · simp

def Low (r : ℚ) (u : List (Block A)) := ∀ a ∈ u, rank a ≤ r
def High (r : ℚ) (u : List (Block A)) := ∀ a ∈ u, r ≤ rank a
def Above (r : ℚ) (u : List (Block A)) := ∀ a ∈ u, r < rank a

theorem Low.tail (h : Low r (a :: u)) : Low r u := fun _ hb => h _ (List.mem_cons_of_mem _ hb)
theorem High.tail (h : High r (a :: u)) : High r u := fun _ hb => h _ (List.mem_cons_of_mem _ hb)
theorem Above.tail (h : Above r (a :: u)) : Above r u := fun _ hb => h _ (List.mem_cons_of_mem _ hb)
theorem Above.high (h : Above r u) : High r u := fun _ hm => (h _ hm).le

theorem Low.cons (hu : Low r u) (ha : rank a ≤ r) : Low r (a :: u) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hm
  · exact ha
  · exact hu _ hm

theorem High.cons (hu : High r u) (ha : r ≤ rank a) : High r (a :: u) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hm
  · exact ha
  · exact hu _ hm

theorem High.pool_of_low (hu : High r u) (ha : rank a ≤ r) : pool a u = a :: u := by
  cases u with
  | nil => rfl
  | cons b u => exact ite_eq_right (not_lt.mpr (ha.trans (hu b List.mem_cons_self)))

theorem High.pool_of_high (hu : High r u) (ha : r ≤ rank a) : High r (pool a u) := by
  induction u generalizing a with
  | nil => simpa [High, pool]
  | cons b u ih =>
    rw [pool]; split
    · exact ih hu.tail (high_fuse ha (hu b List.mem_cons_self))
    · exact hu.cons ha

theorem High.put (hu : High r u) (ha : rank a ≤ r) : put a u = a :: u := by
  cases u with
  | nil => rfl
  | cons b u => exact ite_eq_right (not_lt.mpr (ha.trans (hu b List.mem_cons_self)))

theorem Low.put (hu : Low r u) (ha : rank a ≤ r) : Low r (put a u) := by
  induction u with
  | nil => simpa [Low, Cutoff.put]
  | cons b u ih =>
    rw [Cutoff.put]; split
    · exact (ih hu.tail).cons (hu _ List.mem_cons_self)
    · exact hu.cons ha

theorem High.put_append (hv : High r v) (ha : rank a ≤ r) (u : List (Block A)) :
    Cutoff.put a (u ++ v) = Cutoff.put a u ++ v := by
  induction u with
  | nil => simpa [Cutoff.put] using hv.put ha
  | cons b u ih =>
    simp only [List.cons_append, Cutoff.put]
    split <;> simp [ih]


inductive Step (A : Type*)
  | path (a : Block A)
  | free (a : Block A)

def Step.block : Step A → Block A
  | .path a | .free a => a

def Step.act : Step A → List (Block A) → List (Block A)
  | .path a => pool a
  | .free a => put a

def norm (l : List (Step A)) := l.foldr Step.act []

def Small (r : ℚ) : Step A → Prop
  | .path _ => True
  | .free a => rank a ≤ r

@[simp] theorem norm_nil : norm ([] : List (Step A)) = [] := rfl

@[simp] theorem norm_cons (e : Step A) (l : List (Step A)) :
    norm (e :: l) = e.act (norm l) := rfl

/-- Exact affine cost and multiplier of a stream of compound blocks. -/
def affine (a : Block A) : Spine.AffOp := ⟨a.t, a.c, a.pos.le, a.cost.le⟩

def eval (u : List (Block A)) : Spine.AffOp := (u.map affine).prod

@[simp] theorem eval_cons : eval (a :: u) = affine a * eval u := rfl

@[simp] theorem eval_append : eval (u ++ v) = eval u * eval v := by simp [eval]

theorem eval_mass_pos (w : List (Block A)) : 0 < (eval w).T := by
  induction w with
  | nil => exact zero_lt_one
  | cons a _ ih => exact mul_pos a.pos ih

@[simp] theorem affine_fuse : affine (fuse a b) = affine a * affine b := rfl

@[simp] theorem eval_pool : eval (pool a u) = affine a * eval u := by
  induction u generalizing a with
  | nil => simp [pool, eval]
  | cons b u ih =>
    rw [pool]; split
    · simp [ih, mul_assoc]
    · rfl

end
end JoinOrder.H2.Cutoff
