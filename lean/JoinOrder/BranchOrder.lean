module

public import Mathlib.Algebra.Order.Field.Rat

@[expose] public section

/-!
# Ordering a fixed collection of branches

Each branch contributes a fixed intrinsic cost and applies a multiplier to the
running cardinality. A monotone charge is applied to the resulting cardinality
at each step, but does not feed back into the accumulator.
-/

namespace JoinOrder.BranchOrder

variable {ι : Type*}

/-- Total cost starting from raw cardinality `b`, with intrinsic costs `g`,
multipliers `t`, and cardinality charge `φ`. -/
def cost (g t : ι → Rat) (φ : Rat → Rat) (b : Rat) : List ι → Rat
  | [] => 0
  | i :: is => g i + φ (b * t i) + cost g t φ (b * t i) is

/-- Put the smaller multiplier first. Both orders pass the same state to the suffix. -/
theorem cost_swap_le (g t : ι → Rat) (φ : Rat → Rat) (hφ : Monotone φ)
    {b : Rat} (hb : 0 ≤ b) {i j : ι} (hij : t i ≤ t j) (suffix : List ι) :
    cost g t φ b (i :: j :: suffix) ≤ cost g t φ b (j :: i :: suffix) := by
  have hcharge : φ (b * t i) ≤ φ (b * t j) := hφ (mul_le_mul_of_nonneg_left hij hb)
  have hstate := mul_right_comm b (t i) (t j)
  simp only [cost, ← hstate]
  let common := g i + g j + φ (b * t i * t j) + cost g t φ (b * t i * t j) suffix
  calc
    _ = φ (b * t i) + common := by dsimp [common]; ac_rfl
    _ ≤ φ (b * t j) + common := add_le_add_left hcharge common
    _ = _ := by dsimp [common]; ac_rfl

private theorem cost_move_to_front_le (g t : ι → Rat) (φ : Rat → Rat) (hφ : Monotone φ)
    (ht : ∀ i, 0 ≤ t i) {b : Rat} (hb : 0 ≤ b) (i : ι) (pre post : List ι)
    (hi : ∀ j ∈ pre, t i ≤ t j) :
    cost g t φ b (i :: (pre ++ post)) ≤ cost g t φ b (pre ++ i :: post) := by
  induction pre generalizing b with
  | nil => exact le_rfl
  | cons j pre ih =>
    change cost g t φ b (i :: j :: (pre ++ post)) ≤ cost g t φ b (j :: (pre ++ i :: post))
    calc
      _ ≤ cost g t φ b (j :: i :: (pre ++ post)) :=
        cost_swap_le g t φ hφ hb (hi j List.mem_cons_self) (pre ++ post)
      _ ≤ _ := by
        simp only [cost]
        exact add_le_add_right
          (ih (mul_nonneg hb (ht j)) (fun k hk => hi k (List.mem_cons_of_mem j hk))) _

/-- Any order sorted by ascending multiplier minimizes cost among its permutations. -/
theorem cost_sorted_le (g t : ι → Rat) (φ : Rat → Rat) (hφ : Monotone φ)
    (ht : ∀ i, 0 ≤ t i) {b : Rat} (hb : 0 ≤ b) {sorted branches : List ι}
    (hs : sorted.Pairwise (fun i j => t i ≤ t j)) (hp : sorted.Perm branches) :
    cost g t φ b sorted ≤ cost g t φ b branches := by
  induction sorted generalizing b branches with
  | nil => rw [← hp.nil_eq]
  | cons i sorted ih =>
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem (hp.subset List.mem_cons_self)
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    have hpre : ∀ j ∈ pre, t i ≤ t j := by
      intro j hj
      rcases List.mem_cons.mp (hp.symm.subset (List.mem_append_left _ hj)) with rfl | hj
      · exact le_rfl
      · exact hhead j hj
    have hperm : sorted.Perm (pre ++ post) := (hp.trans List.perm_middle).cons_inv
    calc
      _ ≤ cost g t φ b (i :: (pre ++ post)) := by
        simp only [cost]
        exact add_le_add_right (ih (mul_nonneg hb (ht i)) htail hperm) _
      _ ≤ _ := cost_move_to_front_le g t φ hφ ht hb i pre post hpre

/-- A floor on each cardinality charge preserves optimality of ascending multiplier order. -/
theorem cost_floor_sorted_le (g t : ι → Rat) (F : Rat)
    (ht : ∀ i, 0 ≤ t i) {b : Rat} (hb : 0 ≤ b) {sorted branches : List ι}
    (hs : sorted.Pairwise (fun i j => t i ≤ t j)) (hp : sorted.Perm branches) :
    cost g t (fun raw => max F raw) b sorted ≤ cost g t (fun raw => max F raw) b branches :=
  cost_sorted_le g t (fun raw => max F raw) (fun _ _ h => max_le_max_left F h) ht hb hs hp

end JoinOrder.BranchOrder
