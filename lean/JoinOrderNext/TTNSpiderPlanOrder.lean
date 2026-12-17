import JoinOrderNext.TTNBasic
import Mathlib.Data.List.Sort
import JoinOrderNext.TTNSpiderGapBase

/-!
# Hub moves on a length-two spider

The scaled charge is relative to the current hub component, excluding off-hub bills.
We compare an arbitrary permutation with a sorted one *without* assuming intermediate
permutations feasible. Feasibility is needed only for the final three-block schedule.
-/

namespace JoinOrder.TTN.Spider

variable {I : Type}

inductive Move (I : Type) where
  | start (i : I)
  | pack (i : I)
  | finish (i : I)
  deriving DecidableEq

open Move

variable (u c : I → ℚ)

def rank : Move I → ℚ
  | .start _ => 1
  | .pack _ => 2
  | .finish i => c i

def charge : Move I → ℚ
  | .start i => u i
  | .pack i => u i / (1 - u i)
  | .finish i => u i / c i / (1 - u i)

def scale (a : Move I) : ℚ := 1 + charge u c a * rank c a

def spineCost : List (Move I) → ℚ
  | [] => 0
  | a :: xs => charge u c a + scale u c a * spineCost xs

theorem scale_pack (i : I) (hi : u i < 1) :
    scale u c (.pack i) = (1 + u i) / (1 - u i) := by
  simp only [scale, charge, rank]
  have h := sub_ne_zero.mpr hi.ne'
  field_simp
  ring

theorem scale_finish (i : I) (hi : u i < 1) (hc : 2 < c i) :
    scale u c (.finish i) = 1 / (1 - u i) := by
  simp only [scale, charge, rank]
  have h := sub_ne_zero.mpr hi.ne'
  have hci : c i ≠ 0 := by linarith
  field_simp
  ring

section Exchange

variable (hu : ∀ i, 0 < u i) (hl : ∀ i, u i < 1) (hc : ∀ i, 2 < c i)
include hu hl hc

private theorem charge_pos (a : Move I) : 0 < charge u c a := by
  cases a with
  | start i => exact hu i
  | pack i => exact div_pos (hu i) (sub_pos.mpr (hl i))
  | finish i => exact div_pos (div_pos (hu i) (by linarith [hc i])) (sub_pos.mpr (hl i))

private theorem cost_cons_mono (a : Move I) {xs ys : List (Move I)}
    (h : spineCost u c xs ≤ spineCost u c ys) :
    spineCost u c (a :: xs) ≤ spineCost u c (a :: ys) := by
  have hq := charge_pos u c hu hl hc a
  have hr : 0 < rank c a := by
    cases a with
    | start => exact zero_lt_one
    | pack => norm_num [rank]
    | finish i => simp only [rank]; linarith [hc i]
  exact add_le_add_right (mul_le_mul_of_nonneg_left h (show 0 ≤ scale u c a by
    unfold scale; positivity)) _

private theorem cost_front (a : Move I) (xs ys : List (Move I))
    (h : ∀ b ∈ xs, rank c a ≤ rank c b) :
    spineCost u c (a :: (xs ++ ys)) ≤ spineCost u c (xs ++ a :: ys) := by
  induction xs with
  | nil => exact le_rfl
  | cons b xs ih =>
    refine le_trans ?_ (cost_cons_mono u c hu hl hc b (ih fun d hd => h d (by simp [hd])))
    have hq := mul_nonneg (charge_pos u c hu hl hc a).le (charge_pos u c hu hl hc b).le
    have he := mul_le_mul_of_nonneg_left (h b (by simp)) hq
    simp only [List.cons_append, spineCost, scale]
    linarith only [he]

/-- Pairwise rank order minimizes the full bill among all permutations, including the last move. -/
theorem cost_min {xs ys : List (Move I)}
    (hs : xs.Pairwise fun a b => rank c a ≤ rank c b) (hp : xs.Perm ys) :
    spineCost u c xs ≤ spineCost u c ys := by
  induction xs generalizing ys with
  | nil => rw [List.Perm.nil_eq hp]
  | cons a xs ih =>
    obtain ⟨l, r, rfl⟩ := List.append_of_mem (hp.mem_iff.mp List.mem_cons_self)
    have ht := hp.trans (List.perm_middle (a := a) (l₁ := l) (l₂ := r))
    have he := List.Perm.cons_inv ht
    obtain ⟨h, hs⟩ := List.pairwise_cons.mp hs
    refine le_trans (cost_cons_mono u c hu hl hc a (ih hs he)) (cost_front u c hu hl hc a l r ?_)
    exact fun b hb => h b (he.mem_iff.mpr (by simp [hb]))

end Exchange

noncomputable def tips (A : Finset I) : List I := A.toList.insertionSort fun i j => c i ≤ c j

theorem tips_perm (A : Finset I) : (tips c A).Perm A.toList := List.perm_insertionSort _ _

@[simp] theorem mem_tips (A : Finset I) (i : I) : i ∈ tips c A ↔ i ∈ A :=
  (tips_perm c A).mem_iff.trans Finset.mem_toList

theorem tips_nodup (A : Finset I) : (tips c A).Nodup :=
  (tips_perm c A).nodup_iff.mpr A.nodup_toList

section
variable [DecidableEq I] [Fintype I]

noncomputable def schedule (A : Finset I) : List (Move I) :=
  A.toList.map start ++ (Aᶜ.toList.map pack ++ (tips c A).map finish)

theorem schedule_sorted (hc : ∀ i, 2 < c i) (A : Finset I) :
    (schedule c A).Pairwise fun a b => rank c a ≤ rank c b := by
  let r : I → I → Prop := fun i j => c i ≤ c j
  let : Std.Total r := ⟨fun i j => le_total (c i) (c j)⟩
  let : IsTrans I r := ⟨fun _ _ _ hij hjk => le_trans hij hjk⟩
  have ht : (tips c A).Pairwise r := List.pairwise_insertionSort r _
  have triv (l : List I) : l.Pairwise (fun _ _ => True) := by
    induction l with
    | nil => exact .nil
    | cons _ _ ih => exact .cons (fun _ _ => trivial) ih
  simp only [schedule, List.pairwise_append, List.pairwise_map, rank, le_refl,
    triv, true_and, List.mem_append, List.mem_map]
  refine ⟨⟨ht, ?_⟩, ?_⟩
  · rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩
    exact (hc j).le
  · rintro _ ⟨i, _, rfl⟩ _ (⟨j, _, rfl⟩ | ⟨j, _, rfl⟩) <;> simp only <;> linarith [hc j]

theorem schedule_nodup (A : Finset I) : (schedule c A).Nodup := by
  have ha := A.nodup_toList.map
    (show Function.Injective (@Move.start I) from fun _ _ h => start.inj h)
  have hb := Aᶜ.nodup_toList.map
    (show Function.Injective (@Move.pack I) from fun _ _ h => pack.inj h)
  have hd := (tips_nodup c A).map
    (show Function.Injective (@Move.finish I) from fun _ _ h => finish.inj h)
  simp only [schedule, List.nodup_append', ha, hb, hd, true_and, List.disjoint_left,
    List.mem_append, List.mem_map]
  constructor
  · rintro _ ⟨i, _, rfl⟩ ⟨j, _, h⟩; cases h
  · rintro _ ⟨i, _, rfl⟩ (⟨j, _, h⟩ | ⟨j, _, h⟩) <;> cases h

@[simp] theorem start_mem_schedule {A : Finset I} {i : I} : start i ∈ schedule c A ↔ i ∈ A := by
  simp [schedule]

@[simp] theorem finish_mem_schedule {A : Finset I} {i : I} : finish i ∈ schedule c A ↔ i ∈ A := by
  simp [schedule]

@[simp] theorem pack_mem_schedule {A : Finset I} {i : I} : pack i ∈ schedule c A ↔ i ∉ A := by
  simp [schedule]

end

variable [DecidableEq I]

/-- The suffix product includes exactly the split tips strictly after this tip. -/
def later : List I → I → Finset I
  | [], _ => ∅
  | j :: js, i => if i = j then js.toFinset else later js i

def tailFactor (js : List I) (i : I) := ∏ j ∈ later js i, (1 - u j)

private theorem cost_starts {xs : List I} (hn : xs.Nodup) (ys : List (Move I)) :
    spineCost u c (xs.map start ++ ys) =
      ((∏ i ∈ xs.toFinset, (1 + u i)) - 1) + (∏ i ∈ xs.toFinset, (1 + u i)) * spineCost u c ys := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hn
    have hi' : i ∉ xs.toFinset := by simpa using hi
    simp only [List.map_cons, List.cons_append, List.toFinset_cons, Finset.prod_insert hi',
      spineCost, ih hn, scale, charge, rank]
    ring

private theorem cost_packs (hl : ∀ i, u i < 1) {xs : List I} (hn : xs.Nodup) (ys : List (Move I)) :
    spineCost u c (xs.map pack ++ ys) =
      ((∏ i ∈ xs.toFinset, (1 + u i) / (1 - u i)) - 1) / 2 +
      (∏ i ∈ xs.toFinset, (1 + u i) / (1 - u i)) * spineCost u c ys := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hn
    have hi' : i ∉ xs.toFinset := by simpa using hi
    have hq : charge u c (.pack i) = ((1 + u i) / (1 - u i) - 1) / 2 := by
      rw [← scale_pack u c i (hl i), scale, rank]; ring
    simp only [List.map_cons, List.cons_append, List.toFinset_cons, Finset.prod_insert hi',
      spineCost, ih hn, scale_pack u c i (hl i), hq]
    ring

private theorem cost_finishes (hl : ∀ i, u i < 1) (hc : ∀ i, 2 < c i)
    {xs : List I} (hn : xs.Nodup) :
    (∏ i ∈ xs.toFinset, (1 - u i)) * spineCost u c (xs.map finish) =
      ∑ i ∈ xs.toFinset, u i / c i * tailFactor u xs i := by
  induction xs with
  | nil => simp [spineCost]
  | cons i xs ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hn
    have hi' : i ∉ xs.toFinset := by simpa using hi
    rw [List.toFinset_cons, Finset.prod_insert hi', Finset.sum_insert hi']
    have he : ∀ j ∈ xs.toFinset, tailFactor u (i :: xs) j = tailFactor u xs j := by
      intro j hj
      have hji : j ≠ i := by rintro rfl; contradiction
      simp [tailFactor, later, hji]
    rw [Finset.sum_congr rfl (fun j hj => congrArg (u j / c j * ·) (he j hj)), ← ih hn]
    have h := sub_ne_zero.mpr (hl i).ne'
    simp only [List.map_cons, spineCost, scale_finish u c i (hl i) (hc i), charge,
      tailFactor, later, ite_true]
    field_simp

/-- Telescoping the first two blocks and charging the tips backwards gives §2.2 (1). -/
theorem schedule_cost [Fintype I] (hl : ∀ i, u i < 1) (hc : ∀ i, 2 < c i)
    (A : Finset I) (bill : ℚ) :
    spineCost u c (schedule c A) + bill = normalizedCost u c (tailFactor u (tips c A)) bill A := by
  have ht := cost_finishes u c hl hc (tips_nodup c A)
  have he : (tips c A).toFinset = A := by ext; simp
  rw [he] at ht
  have hp : (∏ i ∈ A, (1 + u i)) * (∏ i ∈ Aᶜ, (1 + u i) / (1 - u i)) =
      (∏ i, (1 + u i) / (1 - u i)) * (∏ i ∈ A, (1 - u i)) := by
    rw [← Finset.prod_mul_prod_compl A, mul_right_comm (∏ i ∈ A, _), ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ => (div_mul_cancel₀ _ (sub_ne_zero.mpr (hl i).ne')).symm
  rw [schedule, cost_starts u c A.nodup_toList, cost_packs u c hl Aᶜ.nodup_toList,
    Finset.toList_toFinset, Finset.toList_toFinset, normalizedCost]
  rw [← ht, ← mul_assoc (∏ i, (1 + u i) / (1 - u i)), ← hp]
  ring

end JoinOrder.TTN.Spider
