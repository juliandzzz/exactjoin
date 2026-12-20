module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Finset.Prod

@[expose] public section

/-! # Weighted squares and supporting forms on chains of permutation ideals

Coordinates and heights are rational. Homogenizing with a mass coordinate lets us
represent all affine functions by linear maps. To prove support we subtract the
interpolating plane, then propagate a zero residual down the chain. For the next
bit `i`, bits below and above `i` in an ideal omitting `i` cannot force each other.
This is what permits the two different marginal comparisons to be applied in
the right order, even when some multipliers are below one.
-/

namespace JoinOrder.H2.Chain

open Finset
noncomputable section

abbrev Mask := Finset ℕ

/-- Only indices strictly below `n` are used. -/
structure Data where
  n : ℕ
  h : ℕ → ℕ
  t : ℕ → ℚ
  pos : ∀ i, i < n → 0 < t i

namespace Data

variable (d : Data)

/-- Permutation ideals, with larger indices taken first on ties. -/
structure Ideal (A : Mask) : Prop where
  bound : A ⊆ range d.n
  force : ∀ ⦃i j⦄, i ∈ A → i < j → j < d.n → d.h j ≤ d.h i → j ∈ A

def Squares (F : Mask → ℚ) : Prop :=
  ∀ ⦃A : Mask⦄ ⦃i j : ℕ⦄, i < j → i ∉ A → j ∉ A →
    d.Ideal A → d.Ideal (insert i A) → d.Ideal (insert j A) → d.Ideal (insert i (insert j A)) →
    F (insert i (insert j A)) - F (insert i A) ≤ d.t i * (F (insert j A) - F A)

/-- Prefix product before job `k`. -/
def weight (A : Mask) : ℕ → ℚ
  | 0 => 1
  | k + 1 => if k ∈ A then d.t k * weight A k else weight A k

theorem weight_pos (A : Mask) {k : ℕ} (hk : k ≤ d.n) : 0 < d.weight A k := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    rw [weight]
    split
    · exact mul_pos (d.pos k hk) (ih (by omega))
    · exact ih (by omega)

private theorem weight_insert {A : Mask} {i : ℕ} (hi : i ∉ A) (k : ℕ) :
    d.weight (insert i A) k = if i < k then d.t i * d.weight A k else d.weight A k := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    rw [weight, weight, ih]
    rcases lt_trichotomy i k with h | h | h
    · simp [h, Nat.lt_succ_of_lt h, h.ne', mul_left_comm (d.t k) (d.t i)]
    · subst k; simp [hi]
    · simp [h.ne, not_lt.mpr h.le, not_lt.mpr (Nat.succ_le_of_lt h)]

abbrev Point := ℚ × (Fin d.n → ℚ)
abbrev Form := d.Point →ₗ[ℚ] ℚ

def mass : d.Form := LinearMap.fst ..

def coord (i : ℕ) : d.Form :=
  if hi : i < d.n then (LinearMap.proj (⟨i, hi⟩ : Fin d.n)).comp (LinearMap.snd ..)
  else 0

def cap : ℕ → d.Form
  | 0 => d.mass
  | i + 1 => cap i + (d.t i - 1) • d.coord i

def slack (i : ℕ) : d.Form := d.cap i - d.coord i

def vertex (A : Mask) : d.Point :=
  (1, fun i => if i.val ∈ A then d.weight A i.val else 0)

@[simp] theorem mass_vertex (A : Mask) : d.mass (d.vertex A) = 1 := rfl

theorem coord_vertex (A : Mask) {i : ℕ} (hi : i < d.n) :
    d.coord i (d.vertex A) = if i ∈ A then d.weight A i else 0 := by
  unfold coord
  rw [dite_eq_left hi]
  rfl

theorem cap_vertex (A : Mask) {i : ℕ} (hi : i ≤ d.n) :
    d.cap i (d.vertex A) = d.weight A i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [cap, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      d.coord_vertex A hi, ih (by omega), weight]
    split <;> ring

theorem slack_vertex (A : Mask) {i : ℕ} (hi : i < d.n) :
    d.slack i (d.vertex A) = if i ∈ A then 0 else d.weight A i := by
  simp only [slack, LinearMap.sub_apply, d.cap_vertex A hi.le, d.coord_vertex A hi]
  split <;> simp

theorem vertex_square {A : Mask} {i j : ℕ} (h : i < j) (hi : i ∉ A) (hj : j ∉ A) :
    d.vertex (insert i (insert j A)) - d.vertex (insert i A) =
      d.t i • (d.vertex (insert j A) - d.vertex A) := by
  have hij : i ∉ insert j A := by simp [h.ne, hi]
  apply Prod.ext
  · simp [vertex]
  funext k
  simp only [vertex, Prod.snd_sub, Pi.sub_apply, Prod.smul_snd, Pi.smul_apply,
    smul_eq_mul, mem_insert, d.weight_insert hij, d.weight_insert hi, d.weight_insert hj]
  rcases le_or_gt k.val i with hk | hk
  · simp [not_lt.mpr hk, not_lt.mpr (hk.trans h.le), (hk.trans_lt h).ne]
  · simp [hk, hk.ne']
    split_ifs <;> ring

variable {d} {A B : Mask} {i j : ℕ} {F : Mask → ℚ}

theorem Squares.residual (sq : d.Squares F) (g : d.Form) :
    d.Squares (fun A => F A - g (d.vertex A)) := by
  intro S i j hij hi hj hS hI hJ hIJ
  have eq := congrArg g (d.vertex_square hij hi hj)
  rw [map_sub, map_smul, smul_eq_mul, map_sub] at eq
  linarith only [sq hij hi hj hS hI hJ hIJ, eq]

theorem Ideal.insert_of_subset (ha : d.Ideal (insert i A)) (hb : d.Ideal B) (sub : A ⊆ B) :
    d.Ideal (insert i B) := by
  constructor
  · exact insert_subset (ha.bound (mem_insert_self ..)) hb.bound
  intro k j hk hkj hj h
  rcases mem_insert.mp hk with rfl | hk
  · exact insert_subset_insert _ sub (ha.force (mem_insert_self ..) hkj hj h)
  · exact mem_insert_of_mem (hb.force hk hkj hj h)

/-- An eligible bit separates its two sides inside any ideal omitting it. -/
private theorem independent (ha : d.Ideal (insert i A)) (hb : d.Ideal B) (hi : i ∉ B)
    {k l : ℕ} (hk : k ∈ B) (hl : l ∈ B) (hlA : l ∉ A) (hki : k < i) (hil : i < l) : d.h k < d.h l := by
  have lo : d.h k < d.h i := lt_of_not_ge fun bad =>
    hi (hb.force hk hki (mem_range.mp (ha.bound (mem_insert_self ..))) bad)
  have hh : d.h i < d.h l := lt_of_not_ge fun bad =>
    hlA ((mem_insert.mp (ha.force (mem_insert_self ..) hil
      (mem_range.mp (hb.bound hl)) bad)).resolve_left hil.ne')
  exact lo.trans hh

/-- Propagate a marginal bound while adding bits all on one side of `i`. -/
private theorem propagate (sq : d.Squares F) {c : ℚ} (ha : d.Ideal A)
    (hai : d.Ideal (insert i A)) (hb : d.Ideal B) (sub : A ⊆ B) (hi : i ∉ B)
    (side : ∀ j ∈ B, j ∉ A → c = if i < j then d.t i else 1)
    (start : F (insert i A) ≤ c * F A) : F (insert i B) ≤ c * F B := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases h : (B \ A).Nonempty
    · let j := (B \ A).min' h
      have hmem : j ∈ B \ A := min'_mem _ _
      obtain ⟨hj, hjA⟩ := mem_sdiff.mp hmem
      have hij : i ≠ j := ne_of_mem_of_not_mem hj hi |>.symm
      have sub' : A ⊆ B.erase j := by
        intro k hk
        exact mem_erase.mpr ⟨ne_of_mem_of_not_mem hk hjA, sub hk⟩
      have he : d.Ideal (B.erase j) := by
        refine ⟨(erase_subset ..).trans hb.bound, ?_⟩
        intro k l hk hkl hl hheight
        have hkB := (mem_erase.mp hk).2
        refine mem_erase.mpr ⟨?_, hb.force hkB hkl hl hheight⟩
        rintro rfl
        have hkA : k ∉ A := fun hA => hjA (ha.force hA hkl hl hheight)
        exact (not_le_of_gt hkl) (min'_le _ k (mem_sdiff.mpr ⟨hkB, hkA⟩))
      have heI := hai.insert_of_subset he sub'
      have hbI := hai.insert_of_subset hb sub
      have hi' : i ∉ B.erase j := fun H => hi (mem_of_mem_erase H)
      have prev := ih _ (erase_ssubset hj) he sub' hi'
        (fun k hk => side k (mem_of_mem_erase hk))
      have back : d.Ideal (insert j (B.erase j)) := by rwa [insert_erase hj]
      have both : d.Ideal (insert i (insert j (B.erase j))) := by rwa [insert_erase hj]
      have hc := side j hj hjA
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [ite_eq_left hlt] at hc
        have step := sq hlt hi' (notMem_erase _ _) he heI back both
        rw [insert_erase hj] at step
        rw [hc] at prev ⊢
        linarith only [prev, step]
      · rw [ite_eq_right hgt.not_gt] at hc
        rw [insert_comm] at both
        have step := sq hgt (notMem_erase _ _) hi' he back heI both
        rw [insert_comm j i, insert_erase hj] at step
        rw [hc, one_mul] at prev ⊢
        exact sub_nonpos.mp (step.trans (mul_nonpos_of_nonneg_of_nonpos
          (d.pos j (mem_range.mp (hb.bound hj))).le (sub_nonpos.mpr prev)))
    · have eq : B = A := Subset.antisymm (fun k hk => by
        by_contra hkA; exact h ⟨k, mem_sdiff.mpr ⟨hk, hkA⟩⟩) sub
      rwa [eq]

private theorem between_ideal (ha : d.Ideal A) (hai : d.Ideal (insert i A))
    (hb : d.Ideal B) (hi : i ∉ B) (p : ℕ → Prop) [DecidablePred p]
    (side : ∀ k l, k < l → l ≠ i → k ≠ i → p k → ¬p l → k < i ∧ i < l) :
    d.Ideal (A ∪ B.filter p) := by
  constructor
  · exact union_subset ha.bound ((filter_subset ..).trans hb.bound)
  intro k l hk hkl hl hheight
  rcases mem_union.mp hk with hk | hk
  · exact mem_union_left _ (ha.force hk hkl hl hheight)
  obtain ⟨hkB, hp⟩ := mem_filter.mp hk
  have hlB := hb.force hkB hkl hl hheight
  by_cases hlA : l ∈ A
  · exact mem_union_left _ hlA
  refine mem_union_right _ (mem_filter.mpr ⟨hlB, ?_⟩)
  by_contra notp
  obtain ⟨hki, hil⟩ := side k l hkl (ne_of_mem_of_not_mem hlB hi)
    (ne_of_mem_of_not_mem hkB hi) hp notp
  exact (independent hai hb hi hkB hlB hlA hki hil).not_ge hheight

private theorem zero_step (sq : d.Squares F) (ha : d.Ideal A) (hai : d.Ideal (insert i A))
    (hb : d.Ideal B) (sub : A ⊆ B) (hi : i ∉ B) (z : F A = 0) (zi : F (insert i A) = 0)
    (later : ∀ C, d.Ideal C → insert i A ⊆ C → 0 ≤ F C) : 0 ≤ F B := by
  let p := fun k => if d.t i ≤ 1 then i < k else k < i
  let C := A ∪ B.filter p
  have hC : d.Ideal C := between_ideal ha hai hb hi p (by
    intro k l hkl hl hk hp np
    unfold p at hp np
    split at hp <;> split at np <;> first | contradiction | omega)
  have sAC : A ⊆ C := subset_union_left
  have sCB : C ⊆ B := union_subset sub (filter_subset ..)
  have hci := hai.insert_of_subset hC sAC
  have nci : i ∉ C := fun h => hi (sCB h)
  have nn := later _ hci (insert_subset_insert _ sAC)
  have ht := d.pos i (mem_range.mp (hai.bound (mem_insert_self ..)))
  have first : F (insert i C) ≤ min (d.t i) 1 * F C := by
    apply propagate sq ha hai hC sAC nci _ (by rw [zi, z, mul_zero])
    intro j hj hjA
    have hp : p j := (mem_filter.mp ((mem_union.mp hj).resolve_left hjA)).2
    unfold p at hp
    split at hp
    · rw [ite_eq_left hp, min_eq_left (by assumption)]
    · rw [ite_eq_right hp.not_gt, min_eq_right (by exact le_of_not_ge (by assumption))]
  have nC := nonneg_of_mul_nonneg_right (nn.trans first) (lt_min ht zero_lt_one)
  have second : F (insert i B) ≤ max (d.t i) 1 * F B := by
    apply propagate sq hC hci hb sCB hi _ (first.trans
      (mul_le_mul_of_nonneg_right (min_le_max ..) nC))
    intro j hj hjC
    have hp : ¬p j := fun h => hjC (mem_union_right _ (mem_filter.mpr ⟨hj, h⟩))
    have hji := ne_of_mem_of_not_mem hj hi
    unfold p at hp
    split at hp
    · rw [ite_eq_right hp, max_eq_right (by assumption)]
    · rw [ite_eq_left (by omega), max_eq_left (by exact le_of_not_ge (by assumption))]
  exact nonneg_of_mul_nonneg_right ((later _ (hai.insert_of_subset hb sub)
    (insert_subset_insert _ sub)).trans second) (lt_max_of_lt_right zero_lt_one)

/-- `Walk A L` adds exactly the remaining bits, through ideals, in order `L`. -/
inductive Walk (d : Data) : Mask → List ℕ → Prop
  | finish : d.Walk (range d.n) []
  | step {A : Mask} {i : ℕ} {L : List ℕ} :
      d.Ideal A → i ∉ A → d.Walk (insert i A) L → d.Walk A (i :: L)

def queries (A : Mask) : List ℕ → List Mask
  | [] => [A]
  | i :: L => A :: queries (insert i A) L

variable {L : List ℕ}

theorem Walk.start (w : d.Walk A L) : d.Ideal A := by
  cases w with
  | finish => exact ⟨Subset.rfl, fun _ _ _ _ hj _ => mem_range.mpr hj⟩
  | step ha _ _ => exact ha

theorem Walk.query (w : d.Walk A L) (m : B ∈ queries A L) : d.Ideal B ∧ A ⊆ B := by
  induction w with
  | finish =>
    simp [queries] at m
    subst B
    exact ⟨(Walk.finish (d := d)).start, Subset.rfl⟩
  | @step A i L ha _ _ ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨ha, Subset.rfl⟩
    · obtain ⟨hb, sub⟩ := ih m
      exact ⟨hb, (subset_insert ..).trans sub⟩

theorem Walk.length (w : d.Walk A L) : L.length + A.card = d.n := by
  induction w with
  | finish => simp
  | step _ hi _ ih =>
    rw [card_insert_of_notMem hi] at ih
    rw [List.length_cons]; omega

theorem queries_length (A : Mask) (L : List ℕ) : (queries A L).length = L.length + 1 := by
  induction L generalizing A with
  | nil => rfl
  | cons i L ih => simp [queries, ih]

/-- Eliminate in reverse walk order. The slack of the next bit vanishes at
every later vertex and equals `weight A i` at the current vertex. -/
def plane (d : Data) (F : Mask → ℚ) (A : Mask) : List ℕ → d.Form
  | [] => F A • d.mass
  | i :: L =>
    let g := d.plane F (insert i A) L
    g + ((F A - g (d.vertex A)) / d.weight A i) • d.slack i

theorem plane_congr {G : Mask → ℚ} (d : Data) (eq : ∀ B ∈ queries A L, F B = G B) :
    d.plane F A L = d.plane G A L := by
  induction L generalizing A with
  | nil => rw [plane, plane, eq A (by simp [queries])]
  | cons i L ih =>
    rw [plane, plane, eq A (by simp [queries]),
      ih (A := insert i A) (fun B m => eq B (List.mem_cons_of_mem _ m))]

theorem Walk.interpolate (w : d.Walk A L) (F : Mask → ℚ) (m : B ∈ queries A L) :
    d.plane F A L (d.vertex B) = F B := by
  induction w with
  | finish =>
    simp [queries] at m
    subst B; simp [plane]
  | @step A i L ha hi tail ih =>
    have hin := mem_range.mp (tail.start.bound (mem_insert_self ..))
    simp only [plane, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      d.slack_vertex B hin]
    rcases List.mem_cons.mp m with rfl | m
    · rw [ite_eq_right hi, div_mul_cancel₀ _ (d.weight_pos _ hin.le).ne']
      ring
    · rw [ite_eq_left ((tail.query m).2 (mem_insert_self ..)), mul_zero, add_zero, ih m]

private theorem nonneg_of_zeros (sq : d.Squares F) (w : d.Walk A L)
    (z : ∀ C ∈ queries A L, F C = 0) (hb : d.Ideal B) (sub : A ⊆ B) : 0 ≤ F B := by
  induction w generalizing B with
  | finish =>
    have eq := Subset.antisymm hb.bound sub
    rw [eq, z _ (by simp [queries])]
  | @step A i L ha hi tail ih =>
    have zz : ∀ C ∈ queries (insert i A) L, F C = 0 :=
      fun C h => z _ (List.mem_cons_of_mem _ h)
    by_cases h : i ∈ B
    · exact ih zz hb (insert_subset h sub)
    · exact zero_step sq ha tail.start hb sub h (z A (by simp [queries]))
        (zz _ (by cases L <;> simp [queries])) (fun _ => ih zz)

/-- Weighted-square support on every feasible vertex, not just adjacent simplices. -/
theorem Walk.support (w : d.Walk A L) (sq : d.Squares F) (hb : d.Ideal B) (sub : A ⊆ B) :
    d.plane F A L (d.vertex B) ≤ F B := by
  exact sub_nonneg.mp (nonneg_of_zeros (sq.residual (d.plane F A L)) w
    (fun C m => sub_eq_zero.mpr (w.interpolate F m).symm) hb sub)

end Data
end
end JoinOrder.H2.Chain
