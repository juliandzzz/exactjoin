module

public import JoinOrderNext.H2ChainSupport

@[expose] public section

/-! # Rational sweep location in the permutation-ideal domain

Each permutation-order cover supplies a two-type linear wall. Starting from the
empty mask, peel off as much mass as possible from the current vertex.
Walls whose target has not been added are unchanged by this subtraction.
The remaining tight box constraints form an ideal, so the largest new tight index
can be added next. This works over the rationals, including on boundary faces.
-/

namespace JoinOrder.H2.Chain

open Finset
noncomputable section
namespace Data

variable (d : Data)

/-- Lower bound for coordinate `j`, propagated up to but not including `k`. -/
def wall (i j : ℕ) : ℕ → d.Form
  | 0 => 0
  | k + 1 =>
    if k = i then d.t i • d.coord i
    else if d.h k < d.h j then d.t k • wall i j k
    else wall i j k + (d.t k - 1) • d.coord k

/-- Together with `i < j` and `h j ≤ h i`, exactly the cover condition. -/
def NoMiddle (i j : ℕ) : Prop :=
  ¬∃ k, i < k ∧ k < j ∧ d.h j ≤ d.h k ∧ d.h k ≤ d.h i

/-- Ratio-box constraints and implication walls, homogenized. -/
structure Domain (p : d.Point) : Prop where
  mass : 0 ≤ d.mass p
  lo : ∀ i, i < d.n → 0 ≤ d.coord i p
  hi : ∀ i, i < d.n → 0 ≤ d.slack i p
  imp : ∀ i j, i < j → j < d.n → d.h j ≤ d.h i → d.NoMiddle i j → d.wall i j j p ≤ d.coord j p

variable {d} {A : Mask} {i j : ℕ} {p : d.Point}

private theorem wall_zero (hij : d.h j ≤ d.h i) {k : ℕ} (hik : i < k) (hk : k ≤ d.n)
    (none : ∀ l ∈ A, l < k → d.h j ≤ d.h l → False) : d.wall i j k (d.vertex A) = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [wall]
    by_cases h : k = i
    · subst k
      simp [d.coord_vertex A hk, show i ∉ A from fun m => none i m (by omega) hij]
    have z := ih (by omega) (by omega) (fun l m hl => none l m (by omega))
    rw [ite_eq_right h]
    split
    · simp [z]
    · rename_i hkj
      have n : k ∉ A := fun m => none k m (by omega) (le_of_not_gt hkj)
      simp [z, d.coord_vertex A hk, n]

private theorem wall_le (ha : d.Ideal A) (hij : d.h j ≤ d.h i)
    {k : ℕ} (hik : i < k) (hk : k ≤ d.n) : d.wall i j k (d.vertex A) ≤ d.cap k (d.vertex A) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [wall, cap, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    by_cases h : k = i
    · subst k
      rw [ite_eq_left rfl, LinearMap.smul_apply, smul_eq_mul, d.coord_vertex A hk,
        d.cap_vertex A (Nat.le_of_succ_le hk)]
      split <;> linarith only [d.weight_pos A (Nat.le_of_succ_le hk)]
    have le := ih (by omega) (by omega)
    rw [ite_eq_right h]
    split
    · rename_i low
      rw [LinearMap.smul_apply, smul_eq_mul, d.coord_vertex A hk]
      by_cases m : k ∈ A
      · rw [ite_eq_left m, d.cap_vertex A (Nat.le_of_succ_le hk)] at *
        linarith only [mul_le_mul_of_nonneg_left le (d.pos k hk).le]
      · have z := wall_zero (A := A) hij (show i < k by omega) (Nat.le_of_succ_le hk)
          (fun l ml hl hlj => m (ha.force ml hl hk (low.le.trans hlj)))
        rw [z, ite_eq_right m, d.cap_vertex A (Nat.le_of_succ_le hk)]
        linarith only [d.weight_pos A (Nat.le_of_succ_le hk)]
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      exact add_le_add_left le _

theorem Ideal.domain (ha : d.Ideal A) : d.Domain (d.vertex A) := by
  constructor
  · simp
  · intro i hi
    rw [d.coord_vertex A hi]; split <;> first | exact le_rfl | exact (d.weight_pos A hi.le).le
  · intro i hi
    rw [d.slack_vertex A hi]; split <;> first | exact le_rfl | exact (d.weight_pos A hi.le).le
  intro i j h hj hij _
  rw [d.coord_vertex A hj]
  split
  · simpa only [d.cap_vertex A hj.le] using wall_le ha hij h hj.le
  · rename_i n
    exact (wall_zero hij h hj.le (fun l m hl hh => n (ha.force m hl hj hh))).le

/-- On a residual face, omit walls with a target already in `A`. -/
private structure Face (d : Data) (A : Mask) (p : d.Point) : Prop where
  mass : 0 ≤ d.mass p
  lo : ∀ i, i < d.n → i ∉ A → 0 ≤ d.coord i p
  hi : ∀ i, i < d.n → 0 ≤ d.slack i p
  active : ∀ i ∈ A, d.slack i p = 0
  imp : ∀ i j, i < j → j < d.n → d.h j ≤ d.h i → d.NoMiddle i j → j ∉ A → d.wall i j j p ≤ d.coord j p

private theorem cap_tight (h : d.slack i p = 0) : d.cap (i+1) p = d.t i * d.cap i p := by
  rw [slack, LinearMap.sub_apply] at h
  rw [cap, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, sub_eq_zero.mp h]
  ring

private theorem wall_tight (hij : d.h j ≤ d.h i) (hi : d.slack i p = 0)
    (all : ∀ k, i < k → k < j → d.h k ≤ d.h i → d.slack k p = 0)
    {k : ℕ} (hik : i < k) (hkj : k ≤ j) : d.wall i j k p = d.cap k p := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [wall]
    by_cases h : k = i
    · subst k
      rw [ite_eq_left rfl, LinearMap.smul_apply, smul_eq_mul, cap_tight hi]
      rw [slack, LinearMap.sub_apply] at hi
      rw [sub_eq_zero.mp hi]
    rw [ite_eq_right h]
    have eq := ih (by omega) (by omega)
    split
    · rename_i low
      rw [LinearMap.smul_apply, smul_eq_mul, eq,
        cap_tight (all k (by omega) hkj (low.le.trans hij))]
    · rw [cap, LinearMap.add_apply, LinearMap.add_apply, eq]

private theorem Face.force (hp : d.Face A p) {i j : ℕ} (hi : d.slack i p = 0)
    (h : i < j) (hj : j < d.n) (hij : d.h j ≤ d.h i) : d.slack j p = 0 := by
  by_cases m : j ∈ A
  · exact hp.active _ m
  by_cases mid : ∃ k, i < k ∧ k < j ∧ d.h j ≤ d.h k ∧ d.h k ≤ d.h i
  · obtain ⟨k, hik, hkj, hjk, hki⟩ := mid
    have hk := hp.force hi hik (hkj.trans hj) hki
    exact hp.force hk hkj hj hjk
  have eq := wall_tight hij hi (fun k hik hkj hki =>
    hp.force hi hik (hkj.trans hj) hki) h le_rfl
  have le := hp.imp i j h hj hij mid m
  rw [eq] at le
  exact le_antisymm (sub_nonpos.mpr le) (hp.hi j hj)
termination_by j - i
decreasing_by all_goals omega

/-- At each step minimize the normalized slack, breaking ties by largest index. -/
def left (d : Data) (A : Mask) : Mask := range d.n \ A

def ratio (d : Data) (A : Mask) (p : d.Point) (i : ℕ) : ℚ :=
  d.slack i p / d.weight A i

def best (d : Data) (A : Mask) (p : d.Point) : Mask :=
  (d.left A).filter fun i => ∀ j ∈ d.left A, d.ratio A p i ≤ d.ratio A p j

def pick (d : Data) (A : Mask) (p : d.Point) : ℕ :=
  if h : (d.best A p).Nonempty then (d.best A p).max' h else 0

def peel (d : Data) (A : Mask) (p : d.Point) (i : ℕ) : d.Point :=
  p - d.ratio A p i • d.vertex A

private theorem pick_spec (p : d.Point) (h : (d.left A).Nonempty) :
    d.pick A p ∈ d.best A p ∧ ∀ j ∈ d.best A p, j ≤ d.pick A p := by
  obtain ⟨i, m, least⟩ := Finset.exists_min_image _ (d.ratio A p) h
  have hb : (d.best A p).Nonempty := ⟨i, mem_filter.mpr ⟨m, least⟩⟩
  rw [pick, dite_eq_left hb]
  exact ⟨max'_mem .., fun j mj => le_max' _ j mj⟩

private theorem in_left : i ∈ d.left A ↔ i < d.n ∧ i ∉ A := by
  simp [left]

private theorem cap_active (hp : d.Face A p) (all : ∀ k, k < i → k ∈ A) :
    d.cap i p = d.mass p * d.weight A i := by
  induction i with
  | zero => simp [cap, weight]
  | succ k ih =>
    have m := all k (by omega)
    rw [cap_tight (hp.active k m), ih (fun l h => all l (by omega)), weight, ite_eq_left m]
    ring

private theorem Face.ratio_le_mass (hp : d.Face A p) (m : i ∈ d.best A p) :
    d.ratio A p i ≤ d.mass p := by
  obtain ⟨mi, least⟩ := mem_filter.mp m
  let j := (d.left A).min' ⟨i, mi⟩
  have mj : j ∈ d.left A := min'_mem ..
  obtain ⟨hj, nj⟩ := in_left.mp mj
  have all : ∀ k, k < j → k ∈ A := by
    intro k hk
    by_contra nk
    exact hk.not_ge (min'_le _ k (in_left.mpr ⟨hk.trans hj, nk⟩))
  apply (least j mj).trans
  apply (div_le_iff₀ (d.weight_pos _ hj.le)).mpr
  rw [slack, LinearMap.sub_apply, cap_active hp all]
  exact sub_le_self _ (hp.lo j hj nj)

private theorem Face.peel (hp : d.Face A p) (ha : d.Ideal A) (m : i ∈ d.best A p) :
    d.Face A (d.peel A p i) := by
  obtain ⟨mi, least⟩ := mem_filter.mp m
  constructor
  · simpa [Data.peel] using sub_nonneg.mpr (hp.ratio_le_mass m)
  · intro j hj nj
    simpa [Data.peel, d.coord_vertex A hj, nj] using hp.lo j hj nj
  · intro j hj
    simp only [Data.peel, map_sub, map_smul, smul_eq_mul, d.slack_vertex A hj]
    split
    · simpa using hp.hi j hj
    · rename_i nj
      exact sub_nonneg.mpr ((le_div_iff₀ (d.weight_pos _ hj.le)).mp
        (least j (in_left.mpr ⟨hj, nj⟩)))
  · intro j mj
    have hj := mem_range.mp (ha.bound mj)
    simp [Data.peel, hp.active j mj, d.slack_vertex A hj, mj]
  · intro k j h hj hkj cover nj
    have z := wall_zero (A := A) hkj h hj.le (fun l ml hl hh => nj (ha.force ml hl hj hh))
    simpa [Data.peel, z, d.coord_vertex A hj, nj] using hp.imp k j h hj hkj cover nj

private theorem peel_tight (mi : i ∈ d.left A) :
    d.slack i (d.peel A p i) = 0 := by
  obtain ⟨hi, ni⟩ := in_left.mp mi
  simp [peel, ratio, d.slack_vertex A hi, ni, div_mul_cancel₀ _ (d.weight_pos A hi.le).ne']

private theorem advance (hp : d.Face A p) (ha : d.Ideal A) (m : i ∈ d.best A p)
    (last : ∀ j ∈ d.best A p, j ≤ i) :
    i ∉ A ∧ d.Ideal (insert i A) ∧ 0 ≤ d.ratio A p i ∧ d.Face (insert i A) (d.peel A p i) := by
  obtain ⟨mi, least⟩ := mem_filter.mp m
  obtain ⟨hi, ni⟩ := in_left.mp mi
  have hq := hp.peel ha m
  have tight := peel_tight (p := p) mi
  refine ⟨ni, ⟨insert_subset (mem_range.mpr hi) ha.bound, ?_⟩,
    div_nonneg (hp.hi i hi) (d.weight_pos A hi.le).le, hq.mass, ?_, hq.hi, ?_, ?_⟩
  · intro k j mk hkj hj hheight
    rcases mem_insert.mp mk with rfl | mk
    · by_cases mj : j ∈ A
      · exact mem_insert_of_mem mj
      have eq := hq.force tight hkj hj hheight
      rw [Data.peel, map_sub, map_smul, smul_eq_mul, d.slack_vertex A hj, ite_eq_right mj] at eq
      have tie : d.ratio A p j = d.ratio A p k :=
        (div_eq_iff (d.weight_pos A hj.le).ne').mpr (sub_eq_zero.mp eq)
      exact False.elim (hkj.not_ge (last j (mem_filter.mpr ⟨in_left.mpr ⟨hj, mj⟩,
        fun l hl => tie.le.trans (least l hl)⟩)))
    · exact mem_insert_of_mem (ha.force mk hkj hj hheight)
  · exact fun j hj n => hq.lo j hj (fun m => n (mem_insert_of_mem m))
  · intro j mj
    rcases mem_insert.mp mj with rfl | mj
    · exact tight
    · exact hq.active _ mj
  · exact fun k j h hj hkj cover n => hq.imp k j h hj hkj cover (fun m => n (mem_insert_of_mem m))

/-- Nonnegative linear combination in list order, retaining the zero weights. -/
inductive Mix (d : Data) : List Mask → d.Point → Prop
  | nil : d.Mix [] 0
  | cons {S : Mask} {M : List Mask} {a : ℚ} {q : d.Point} :
      0 ≤ a → d.Mix M q → d.Mix (S :: M) (a • d.vertex S + q)

/-- The locator makes no calls to the objective. Only its output walk will be priced. -/
def locateAux (d : Data) (A : Mask) (p : d.Point) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    let i := d.pick A p
    i :: d.locateAux (insert i A) (d.peel A p i) k

def locate (d : Data) (p : d.Point) : List ℕ := d.locateAux ∅ p d.n

private theorem full_point (hp : d.Face (range d.n) p) :
    d.mass p • d.vertex (range d.n) = p := by
  apply Prod.ext
  · change d.mass p * 1 = d.mass p
    rw [mul_one]
  funext k
  have h := hp.active k.val (mem_range.mpr k.isLt)
  rw [slack, LinearMap.sub_apply,
    cap_active hp (fun l hl => mem_range.mpr (hl.trans k.isLt)), coord, dite_eq_left k.isLt] at h
  simp only [vertex, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    ite_eq_left (mem_range.mpr k.isLt)]
  exact sub_eq_zero.mp h

private theorem locateAux_spec {r : ℕ} (size : r + A.card = d.n) (ha : d.Ideal A)
    (hp : d.Face A p) : d.Walk A (d.locateAux A p r) ∧
      d.Mix (queries A (d.locateAux A p r)) p := by
  induction r generalizing A p with
  | zero =>
    have eq := Finset.eq_of_subset_of_card_le ha.bound (by rw [card_range]; omega)
    subst A
    refine ⟨Walk.finish, ?_⟩
    have mix : d.Mix [range d.n] (d.mass p • d.vertex (range d.n) + 0) :=
      Mix.cons hp.mass Mix.nil
    rwa [add_zero, full_point hp] at mix
  | succ r ih =>
    have h : (d.left A).Nonempty := by
      by_contra e
      have sub : range d.n ⊆ A := by
        intro k hk
        by_contra nk
        exact e ⟨k, mem_sdiff.mpr ⟨hk, nk⟩⟩
      have le := card_le_card sub
      rw [card_range] at le
      omega
    obtain ⟨m, last⟩ := pick_spec p h
    obtain ⟨ni, hab, nn, hq⟩ := advance hp ha m last
    obtain ⟨w, mix⟩ := ih (by rw [card_insert_of_notMem ni]; omega) hab hq
    refine ⟨Walk.step ha ni w, ?_⟩
    have mix' := Mix.cons (S := A) nn mix
    rw [peel, add_sub_cancel] at mix'
    exact mix'

theorem Domain.locate (hp : d.Domain p) :
    d.Walk ∅ (d.locate p) ∧ d.Mix (queries ∅ (d.locate p)) p := by
  apply locateAux_spec (by simp) ⟨empty_subset _, by simp⟩
  exact ⟨hp.mass, fun i h _ => hp.lo i h, hp.hi, by simp, fun i j h hj hh cover _ => hp.imp i j h hj hh cover⟩

theorem Domain.query_length (hp : d.Domain p) :
    (queries ∅ (d.locate p)).length = d.n + 1 := by
  rw [queries_length]
  simpa using hp.locate.1.length

theorem Mix.compare {M : List Mask} {g f : d.Form} (mix : d.Mix M p)
    (le : ∀ S ∈ M, g (d.vertex S) ≤ f (d.vertex S)) : g p ≤ f p := by
  induction mix with
  | nil => simp
  | @cons S M a q nn _ ih =>
    simp only [map_add, map_smul, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le S (by simp)) nn)
      (ih (fun T m => le T (List.mem_cons_of_mem _ m)))

theorem domain_iff : d.Domain p ↔
    ∃ L, d.Walk ∅ L ∧ d.Mix (queries ∅ L) p := by
  refine ⟨fun hp => ⟨_, hp.locate⟩, ?_⟩
  rintro ⟨L, w, mix⟩
  have legal : ∀ S ∈ queries ∅ L, d.Domain (d.vertex S) := fun S m => (w.query m).1.domain
  exact ⟨mix.compare (g := 0) (fun S m => (legal S m).mass),
    fun i hi => mix.compare (g := 0) (fun S m => (legal S m).lo i hi),
    fun i hi => mix.compare (g := 0) (fun S m => (legal S m).hi i hi),
    fun i j h hj hh cover => mix.compare (fun S m => (legal S m).imp i j h hj hh cover)⟩

section Rows
open scoped Classical

def covers (d : Data) : Finset (ℕ × ℕ) :=
  ((range d.n) ×ˢ (range d.n)).filter fun ij => ij.1 < ij.2 ∧ d.h ij.2 ≤ d.h ij.1 ∧ d.NoMiddle ij.1 ij.2

/-- Explicit homogeneous inequality rows. The mass row is redundant at mass one. -/
def rows (d : Data) : Finset d.Form :=
  insert d.mass (((range d.n).image d.coord ∪ (range d.n).image d.slack) ∪
    d.covers.image fun ij => d.coord ij.2 - d.wall ij.1 ij.2 ij.2)

theorem rows_bound (d : Data) : d.rows.card ≤ (d.n + 1)^2 := by
  have pairBound : d.covers.card ≤ d.n * d.n := by
    simpa [covers] using card_le_card (filter_subset
      (fun ij : ℕ × ℕ => ij.1 < ij.2 ∧ d.h ij.2 ≤ d.h ij.1 ∧ d.NoMiddle ij.1 ij.2) (range d.n ×ˢ range d.n))
  unfold rows
  apply (card_insert_le ..).trans
  refine le_trans (b := d.n + d.n + d.n * d.n + 1) (Nat.succ_le_succ ?_) ?_
  · exact (card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add
        (card_image_le.trans (card_range _).le) (card_image_le.trans (card_range _).le)))
      (card_image_le.trans pairBound))
  · exact le_of_eq (by ring)

theorem domain_iff_rows : d.Domain p ↔ ∀ g ∈ d.rows, 0 ≤ g p := by
  simp only [rows, forall_mem_insert, forall_mem_union, forall_mem_image, mem_range,
    covers, Prod.forall, mem_filter, mem_product, LinearMap.sub_apply, sub_nonneg]
  constructor
  · intro hp
    exact ⟨hp.mass, ⟨hp.lo, hp.hi⟩, fun i j h => hp.imp i j h.2.1 h.1.2 h.2.2.1 h.2.2.2⟩
  · rintro ⟨hm, ⟨lo, hi⟩, imp⟩
    exact ⟨hm, lo, hi, fun i j h hj hh cover => imp i j ⟨⟨h.trans hj, hj⟩, h, hh, cover⟩⟩

end Rows

end Data
end
end JoinOrder.H2.Chain
