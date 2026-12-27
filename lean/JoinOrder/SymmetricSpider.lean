import JoinOrder.InventoryProduct
import JoinOrder.QueryGraph
import JoinOrder.SymmetricSpiderCounts

/-!
# Exact join ordering on symmetric spiders

An off-center component is one leg interval. A component containing the center
is a vector of leg prefixes; its value depends only on the histogram of their
lengths. A cut at depth `j` on a leg of length `t` detaches `[j,t)` and moves
one count from `t` to `j`. Thus neither recurrence indexes individual legs.

Depths are zero-based. Both endpoints in `[a,b)` are *boundaries* in `0..ℓ`;
the corresponding inclusive interval is `(a,b-1)`. The empty vector of legs
and legs of length zero both give a singleton center, with cost zero. For
`k = 0` the interval table is unused: its entries have no labeled representative.
-/

namespace JoinOrder.SymmetricSpider

open Finset QueryGraph

variable {k ℓ : ℕ}

abbrev Vertex (k ℓ : ℕ) := Option (Fin k × Fin ℓ)
abbrev Boundary (ℓ : ℕ) := Fin (ℓ + 1)
abbrev Lengths (k ℓ : ℕ) := Fin k → Boundary ℓ

/-- The factor indexed by `d` is on the incoming edge to depth `d`, including
the edge from the center when `d = 0`. The floor is applied once per join. -/
structure Spider (k ℓ : ℕ) where
  centerBase : Rat
  legBase : Fin ℓ → Rat
  legEdge : Fin ℓ → Rat
  floor : Rat
  center_nonneg : 0 ≤ centerBase
  base_nonneg : ∀ d, 0 ≤ legBase d
  edge_nonneg : ∀ d, 0 ≤ legEdge d

def parent (i : Fin k) (d : Fin ℓ) : Vertex k ℓ :=
  if d.val = 0 then none else some (i, ⟨d.val - 1, by omega⟩)

/-- Product over selected vertices and exactly those incoming edges whose two
endpoints are selected. `CrossAdj` symmetrizes the parent-to-child orientation. -/
def spiderProblem (w : Spider k ℓ) : Problem (Vertex k ℓ) where
  Adj x y := ∃ i d, x = parent i d ∧ y = some (i, d)
  card S := max w.floor ((if none ∈ S then w.centerBase else 1) *
    ∏ i : Fin k, ∏ d : Fin ℓ, if some (i, d) ∈ S then
      w.legBase d * (if parent i d ∈ S then w.legEdge d else 1) else 1)

theorem card_nonneg (w : Spider k ℓ) (S : Finset (Vertex k ℓ)) :
    0 ≤ (spiderProblem w).card S := by
  refine le_max_of_le_right (mul_nonneg ?_ (prod_nonneg fun i _ => prod_nonneg fun d _ => ?_))
  · split <;> first | exact w.center_nonneg | exact zero_le_one
  · split
    · refine mul_nonneg (w.base_nonneg d) ?_
      split <;> first | exact w.edge_nonneg d | exact zero_le_one
    · exact zero_le_one

def segment (i : Fin k) (a b : Boundary ℓ) : Finset (Vertex k ℓ) :=
  univ.filter fun v => (match v with
    | none => false
    | some (r, d) => decide (r = i ∧ a.val ≤ d.val ∧ d.val < b.val)) = true

def central (f : Lengths k ℓ) : Finset (Vertex k ℓ) :=
  univ.filter fun v => (match v with
    | none => true
    | some (i, d) => decide (d.val < (f i).val)) = true

@[simp] theorem center_notMem_segment (i : Fin k) (a b : Boundary ℓ) :
    none ∉ segment i a b := by simp [segment]

@[simp] theorem mem_segment {r i : Fin k} {a b : Boundary ℓ} {d : Fin ℓ} :
    some (r, d) ∈ segment i a b ↔ r = i ∧ a.val ≤ d.val ∧ d.val < b.val := by
  simp [segment]

@[simp] theorem center_mem_central (f : Lengths k ℓ) : none ∈ central f := by
  simp [central]

@[simp] theorem mem_central {i : Fin k} {f : Lengths k ℓ} {d : Fin ℓ} :
    some (i, d) ∈ central f ↔ d.val < (f i).val := by simp [central]

private theorem parent_mem_central {i : Fin k} {d : Fin ℓ} {f : Lengths k ℓ} :
    parent i d ∈ central f ↔ d.val ≤ (f i).val := by
  unfold parent
  split <;> simp <;> omega

private theorem parent_mem_segment {i r : Fin k} {d : Fin ℓ} {a b : Boundary ℓ} :
    parent i d ∈ segment r a b ↔ i = r ∧ a.val < d.val ∧ d.val ≤ b.val := by
  unfold parent
  split
  · simp [*]
  · simp only [mem_segment]
    exact and_congr_right fun _ => by omega

/-- The orbit coordinate of a labeled prefix vector. -/
def histogram (f : Lengths k ℓ) : Hist ℓ := fun t => #{i | f i = t}

theorem sum_histogram (f : Lengths k ℓ) : ∑ t, histogram f t = k := by
  simpa only [card_univ, Fintype.card_fin, histogram] using
    (card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := f) fun _ _ => mem_univ _).symm

theorem histogram_pos {f : Lengths k ℓ} {t : Boundary ℓ} :
    0 < histogram f t ↔ ∃ i, f i = t := by
  simp [histogram, Finset.card_pos, Finset.Nonempty]

/-- Two prefix vectors have the same orbit coordinate exactly when a leg
permutation carries one to the other. The matching is fiberwise by length. -/
theorem histogram_eq_iff_perm (f g : Lengths k ℓ) :
    histogram f = histogram g ↔ ∃ σ : Equiv.Perm (Fin k), ∀ i, g (σ i) = f i := by
  constructor
  · intro he
    let e (t : Boundary ℓ) : {i // f i = t} ≃ {i // g i = t} := Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact congrFun he t)
    refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g)), fun i => ?_⟩
    exact (e (f i) ⟨i, rfl⟩).property
  · rintro ⟨σ, hσ⟩
    funext t
    exact card_equiv σ fun i => by simp [hσ]

/-- No spurious center states: label the `h t` slots at each length by distinct legs. -/
theorem exists_histogram (h : CenterHist k ℓ) : ∃ f : Lengths k ℓ, histogram f = h.val := by
  have hc : Fintype.card (Σ t, Fin (h.val t)) = k := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using h.property
  let e := Fintype.equivFinOfCardEq hc
  refine ⟨fun i => (e.symm i).1, ?_⟩
  funext t
  change #{i | (e.symm i).1 = t} = h.val t
  symm
  calc
    h.val t = #(univ : Finset (Fin (h.val t))) := by simp
    _ = _ := by
      refine card_bij (fun j _ => e ⟨t, j⟩) (by simp) ?_ ?_
      · intro x _ y _ he
        exact eq_of_heq (Sigma.mk.inj (e.injective he)).2
      · intro i hi
        have hti := (mem_filter.mp hi).2
        cases he : e.symm i with | mk s j =>
          rw [he] at hti
          change s = t at hti
          subst s
          exact ⟨j, mem_univ _, by rw [← he, e.apply_symm_apply]⟩

def fullHist (k ℓ : ℕ) : Hist ℓ := fun t => if t = Fin.last ℓ then k else 0

theorem histogram_full (k ℓ : ℕ) :
    histogram (fun _ : Fin k => Fin.last ℓ) = fullHist k ℓ := by
  funext t
  by_cases ht : t = Fin.last ℓ
  · simp [histogram, fullHist, ht]
  · simp [histogram, fullHist, ht, Ne.symm ht]

def intervalCharge (w : Spider k ℓ) (a b : Boundary ℓ) : Rat :=
  max w.floor (∏ d : Fin ℓ, if a.val ≤ d.val ∧ d.val < b.val then
    w.legBase d * (if a.val < d.val then w.legEdge d else 1) else 1)

def prefixFactor (w : Spider k ℓ) (t : Boundary ℓ) : Rat :=
  ∏ d : Fin ℓ, if d.val < t.val then w.legBase d * w.legEdge d else 1

def centerCharge (w : Spider k ℓ) (h : Hist ℓ) : Rat :=
  max w.floor (w.centerBase * ∏ t, prefixFactor w t ^ h t)

theorem card_segment (w : Spider k ℓ) (i : Fin k) (a b : Boundary ℓ) :
    (spiderProblem w).card (segment i a b) = intervalCharge w a b := by
  simp only [spiderProblem, center_notMem_segment, ite_false, one_mul, intervalCharge]
  rw [prod_eq_single i]
  · congr 1
    refine prod_congr rfl fun d _ => ?_
    simp only [mem_segment, parent_mem_segment, true_and]
    split_ifs <;> first | rfl | omega
  · intro j _ hj
    simp [hj]
  · simp

theorem card_central (w : Spider k ℓ) (f : Lengths k ℓ) :
    (spiderProblem w).card (central f) = centerCharge w (histogram f) := by
  have hf : (∏ t, prefixFactor w t ^ histogram f t) = ∏ i, prefixFactor w (f i) := by
    exact prod_fiber_powers univ f _ _ (fun _ _ => rfl)
  simp only [spiderProblem, centerCharge, hf, center_mem_central, ite_true]
  congr 2
  refine prod_congr rfl fun i _ => prod_congr rfl fun d _ => ?_
  simp only [mem_central, parent_mem_central]
  split_ifs <;> first | rfl | omega

/-! ## Histogram transitions -/

/-- Remove one occurrence of `t`, then add one occurrence of `j`. -/
def move (h : Hist ℓ) (j t : Boundary ℓ) : Hist ℓ := fun r =>
  (h r - if t = r then 1 else 0) + if j = r then 1 else 0

theorem histogram_update (f : Lengths k ℓ) (i : Fin k) (j : Boundary ℓ) :
    histogram (Function.update f i j) = move (histogram f) j (f i) := by
  funext r
  simp only [move, histogram, card_filter]
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ (fun z =>
    if f z = r then 1 else 0) (mem_univ i), Function.update_self]
  have he : (∑ z ∈ univ.erase i, if Function.update f i j z = r then 1 else 0) =
      ∑ z ∈ univ.erase i, if f z = r then 1 else 0 := by
    exact sum_congr rfl fun z hz => by rw [Function.update_of_ne (mem_erase.mp hz).1]
  rw [he, Nat.add_sub_cancel_left, add_comm]

theorem sum_move (h : CenterHist k ℓ) {t : Boundary ℓ} (ht : 0 < h.val t) (j : Boundary ℓ) :
    ∑ r, move h.val j t r = k := by
  obtain ⟨f, hf⟩ := exists_histogram h
  rw [← hf] at ht ⊢
  obtain ⟨i, rfl⟩ := histogram_pos.mp ht
  rw [← histogram_update, sum_histogram]

/-- Number of noncentral vertices. Every center cut strictly reduces it. -/
def mass (h : Hist ℓ) : ℕ := ∑ t, t.val * h t

theorem mass_move {h : Hist ℓ} {j t : Boundary ℓ} (ht : 0 < h t) :
    mass (move h j t) + t.val = mass h + j.val := by
  have bal (r : Boundary ℓ) :
      r.val * move h j t r + (if t = r then r.val else 0) =
      r.val * h r + (if j = r then r.val else 0) := by
    have he : move h j t r + (if t = r then 1 else 0) =
        h r + (if j = r then 1 else 0) := by
      by_cases hr : t = r
      · subst r
        simp only [move, ite_true]
        omega
      · simp [move, hr]
    simpa only [Nat.mul_add, mul_ite, mul_one, mul_zero] using congrArg (r.val * ·) he
  simpa only [mass, sum_add_distrib, sum_ite_eq, mem_univ, ite_true] using
    sum_congr (s₁ := univ) rfl (fun r _ => bal r)

theorem mass_move_lt {h : Hist ℓ} {j t : Boundary ℓ} (hj : j < t) (ht : 0 < h t) :
    mass (move h j t) < mass h := by
  change j.val < t.val at hj
  have := mass_move (j := j) ht
  omega

/-! ## Orbit Bellman recurrences -/

abbrev IntervalCut (a b : Boundary ℓ) := {j : Boundary ℓ // a < j ∧ j < b}

abbrev PrefixCut (h : Hist ℓ) :=
  {jt : Boundary ℓ × Boundary ℓ // jt.1 < jt.2 ∧ 0 < h jt.2}

section Minimum

variable {α : Type} [Fintype α]

/-- No cut means a leaf, not a join with a root charge. -/
def best (charge : Rat) (f : α → Rat) : Rat :=
  if hn : (univ.image f).Nonempty then charge + (univ.image f).min' hn else 0

private theorem best_empty (z : Rat) (f : α → Rat) (he : ∀ _ : α, False) :
    best z f = 0 := by
  rw [best, dite_eq_right]
  rintro ⟨x, hx⟩
  obtain ⟨a, _, _⟩ := mem_image.mp hx
  exact he a

private theorem best_le (z : Rat) (f : α → Rat) (a : α) : best z f ≤ z + f a := by
  have ha := mem_image_of_mem f (mem_univ a)
  rw [best, dite_eq_left ⟨_, ha⟩]
  exact add_le_add_right (min'_le _ _ ha) z

private theorem best_eq (z : Rat) (f : α → Rat) (a : α) : ∃ b, best z f = z + f b := by
  have hn : (univ.image f).Nonempty := ⟨_, mem_image_of_mem f (mem_univ a)⟩
  obtain ⟨b, _, hb⟩ := mem_image.mp (min'_mem _ hn)
  exact ⟨b, by rw [best, dite_eq_left hn, hb]⟩

end Minimum

/-- Exact interval value for the depths `a, …, b-1`. -/
def I (w : Spider k ℓ) (a b : Boundary ℓ) : Rat :=
  best (intervalCharge w a b) fun j : IntervalCut a b => I w a j.val + I w j.val b
termination_by b.val - a.val
decreasing_by
  all_goals
    have h₁ : a.val < j.val.val := j.property.1
    have h₂ : j.val.val < b.val := j.property.2
    omega

/-- Center value: choose an occupied length `t` and a boundary `j < t`. -/
def H (w : Spider k ℓ) (h : Hist ℓ) : Rat :=
  best (centerCharge w h) fun c : PrefixCut h =>
    H w (move h c.val.1 c.val.2) + I w c.val.1 c.val.2
termination_by mass h
decreasing_by exact mass_move_lt c.property.1 c.property.2

theorem I_singleton (w : Spider k ℓ) {a b : Boundary ℓ} (h : b.val = a.val + 1) :
    I w a b = 0 := by
  rw [I]
  refine best_empty _ _ fun j => ?_
  have h₁ : a.val < j.val.val := j.property.1
  have h₂ : j.val.val < b.val := j.property.2
  omega

theorem H_singleton (w : Spider k ℓ) : H w (histogram fun _ : Fin k => 0) = 0 := by
  rw [H]
  refine best_empty _ _ fun ⟨⟨j, t⟩, hj, ht⟩ => ?_
  obtain ⟨_, rfl⟩ := histogram_pos.mp ht
  exact (not_lt_of_ge (Fin.zero_le j)) hj

theorem I_le (w : Spider k ℓ) {a j b : Boundary ℓ} (ha : a < j) (hb : j < b) :
    I w a b ≤ intervalCharge w a b + (I w a j + I w j b) := by
  rw [I]
  exact best_le _ _ (⟨j, ha, hb⟩ : IntervalCut a b)

theorem H_le (w : Spider k ℓ) {h : Hist ℓ} {j t : Boundary ℓ} (hj : j < t) (ht : 0 < h t) :
    H w h ≤ centerCharge w h + (H w (move h j t) + I w j t) := by
  rw [H]
  exact best_le _ _ (⟨(j, t), hj, ht⟩ : PrefixCut h)

/-! ## Labeled representatives and their cuts -/

inductive Shape (k ℓ : ℕ) where
  | center (f : Lengths k ℓ)
  | leg (i : Fin k) (a b : Boundary ℓ) (hab : a < b)

def Shape.support : Shape k ℓ → Finset (Vertex k ℓ)
  | .center f => central f
  | .leg i a b _ => segment i a b

def Shape.value (w : Spider k ℓ) : Shape k ℓ → Rat
  | .center f => H w (histogram f)
  | .leg _ a b _ => I w a b

theorem central_zero (k ℓ : ℕ) : central (fun _ : Fin k => (0 : Boundary ℓ)) = {none} := by
  ext (_ | ⟨i, d⟩) <;> simp

theorem central_full (k ℓ : ℕ) : central (fun _ : Fin k => Fin.last ℓ) = univ := by
  ext (_ | ⟨i, d⟩) <;> simp

theorem segment_singleton (i : Fin k) (d : Fin ℓ) :
    segment i d.castSucc d.succ = {some (i, d)} := by
  ext (_ | ⟨j, e⟩)
  · simp
  · simp only [mem_segment, Fin.val_castSucc, Fin.val_succ, mem_singleton, Option.some.injEq,
      Prod.mk.injEq]
    exact and_congr_right fun _ => by omega

private theorem central_subset {f g : Lengths k ℓ} (h : central f ⊆ central g) : f ≤ g := by
  intro i
  change (f i).val ≤ (g i).val
  by_contra! hlt
  let d : Fin ℓ := ⟨(g i).val, by omega⟩
  have hm := mem_central.mp (h (mem_central.mpr (show d.val < (f i).val from hlt)))
  exact lt_irrefl _ hm

private theorem segment_subset {i r : Fin k} {a b c d : Boundary ℓ} (hab : a < b)
    (h : segment i a b ⊆ segment r c d) : i = r ∧ c ≤ a ∧ b ≤ d := by
  change a.val < b.val at hab
  let x : Fin ℓ := ⟨a.val, by omega⟩
  let y : Fin ℓ := ⟨b.val - 1, by omega⟩
  have hx : some (i, x) ∈ segment i a b := mem_segment.mpr ⟨rfl, le_rfl, hab⟩
  have hy : some (i, y) ∈ segment i a b :=
    mem_segment.mpr ⟨rfl, by dsimp [y]; omega, by dsimp [y]; omega⟩
  obtain ⟨hir, hc, _⟩ := mem_segment.mp (h hx)
  have hd : b.val - 1 < d.val := (mem_segment.mp (h hy)).2.2
  exact ⟨hir, hc, show b.val ≤ d.val by omega⟩

theorem Shape.support_injective : Function.Injective (Shape.support (k := k) (ℓ := ℓ)) := by
  rintro (f | ⟨i, a, b, hab⟩) (g | ⟨r, c, d, hcd⟩) h
  · exact congrArg Shape.center (le_antisymm (central_subset h.le) (central_subset h.ge))
  · exact (center_notMem_segment r c d (h.le (center_mem_central f))).elim
  · exact (center_notMem_segment i a b (h.ge (center_mem_central g))).elim
  · obtain ⟨rfl, hc, hd⟩ := segment_subset hab h.le
    obtain ⟨_, ha, hb⟩ := segment_subset hcd h.ge
    cases le_antisymm ha hc
    cases le_antisymm hd hb
    rfl

private def Split (w : Spider k ℓ) (S L R : Finset (Vertex k ℓ)) : Prop :=
  L ∪ R = S ∧ Disjoint L R ∧ HasCrossingEdge (spiderProblem w) L R

private theorem split_segment (w : Spider k ℓ) (i : Fin k) {a j b : Boundary ℓ}
    (ha : a < j) (hb : j < b) :
    Split w (segment i a b) (segment i a j) (segment i j b) := by
  change a.val < j.val at ha
  change j.val < b.val at hb
  refine ⟨?_, disjoint_left.mpr ?_, ?_⟩
  · ext (_ | ⟨r, d⟩)
    · simp
    · by_cases hr : r = i <;> simp [hr]; omega
  · rintro (_ | ⟨r, d⟩) hx hy
    · exact center_notMem_segment _ _ _ hx
    · exact (not_lt_of_ge (mem_segment.mp hy).2.1) (mem_segment.mp hx).2.2
  · let d : Fin ℓ := ⟨j.val, by omega⟩
    exact ⟨parent i d, parent_mem_segment.mpr ⟨rfl, ha, le_rfl⟩, some (i, d),
      mem_segment.mpr ⟨rfl, le_rfl, hb⟩, Or.inl ⟨i, d, rfl, rfl⟩⟩

private theorem split_central (w : Spider k ℓ) (f : Lengths k ℓ) (i : Fin k)
    {j t : Boundary ℓ} (he : f i = j) (hj : j < t) :
    Split w (central (Function.update f i t)) (central f) (segment i j t) := by
  subst j
  change (f i).val < t.val at hj
  refine ⟨?_, disjoint_left.mpr ?_, ?_⟩
  · ext (_ | ⟨r, d⟩)
    · simp
    · by_cases hr : r = i <;> simp [hr, Function.update_of_ne]; omega
  · rintro (_ | ⟨r, d⟩) hx hy
    · exact center_notMem_segment _ _ _ hy
    · obtain ⟨rfl, hle, _⟩ := mem_segment.mp hy
      exact (not_lt_of_ge hle) (mem_central.mp hx)
  · let d : Fin ℓ := ⟨(f i).val, by omega⟩
    exact ⟨parent i d, parent_mem_central.mpr le_rfl, some (i, d),
      mem_segment.mpr ⟨rfl, le_rfl, hj⟩, Or.inl ⟨i, d, rfl, rfl⟩⟩

/-! ## Projection: every valid tree follows the recurrence -/

private theorem move_updated_histogram (f : Lengths k ℓ) (i : Fin k)
    {j : Boundary ℓ} (he : f i = j) (t : Boundary ℓ) :
    move (histogram (Function.update f i t)) j t = histogram f := by
  subst j
  have h := histogram_update (Function.update f i t) i (f i)
  rw [Function.update_self, Function.update_idem, Function.update_eq_self] at h
  exact h.symm

/-- Orient the crossing edge away from the center. Its child belongs to an
interval, necessarily at the interval's first depth. Its parent belongs to a
prefix or interval ending at exactly that depth. -/
private theorem directed_merge (w : Spider k ℓ) (x y : Shape k ℓ)
    (hd : Disjoint x.support y.support) (i : Fin k) (d : Fin ℓ)
    (hx : parent i d ∈ x.support) (hy : some (i, d) ∈ y.support) :
    ∃ z : Shape k ℓ, z.support = x.support ∪ y.support ∧
      z.value w ≤ (spiderProblem w).card (x.support ∪ y.support) + (x.value w + y.value w) := by
  have hn := disjoint_left.mp hd hx
  have hm := disjoint_right.mp hd hy
  cases y with
  | center f =>
    exact False.elim (hn (parent_mem_central.mpr (mem_central.mp hy).le))
  | leg r j t hj =>
    obtain ⟨rfl, hjd, hdt⟩ := mem_segment.mp hy
    have hpos : j.val = d.val := le_antisymm hjd (le_of_not_gt fun h =>
      hn (parent_mem_segment.mpr ⟨rfl, h, hdt.le⟩))
    cases x with
    | center f =>
      have hfi := parent_mem_central.mp hx
      have hif : ¬d.val < (f i).val := fun h => hm (mem_central.mpr h)
      have he : f i = j := Fin.ext (by omega)
      have hu := (split_central w f i he hj).1
      refine ⟨.center (Function.update f i t), hu.symm, ?_⟩
      have ht : 0 < histogram (Function.update f i t) t :=
        histogram_pos.mpr ⟨i, Function.update_self ..⟩
      have hle := H_le w hj ht
      rw [move_updated_histogram f i he] at hle
      simpa only [Shape.support, Shape.value, hu, card_central] using hle
    | leg r a b ha =>
      obtain ⟨rfl, _, hdb⟩ := parent_mem_segment.mp hx
      have hbd : ¬d.val < b.val := fun h =>
        hm (mem_segment.mpr ⟨rfl, by omega, h⟩)
      have he : b = j := Fin.ext (by omega)
      subst b
      have hu := (split_segment w i ha hj).1
      refine ⟨.leg i a t (ha.trans hj), hu.symm, ?_⟩
      simpa only [Shape.support, Shape.value, hu, card_segment] using I_le w ha hj

private theorem merge (w : Spider k ℓ) (x y : Shape k ℓ) (hd : Disjoint x.support y.support)
    (h : HasCrossingEdge (spiderProblem w) x.support y.support) :
    ∃ z : Shape k ℓ, z.support = x.support ∪ y.support ∧
      z.value w ≤ (spiderProblem w).card (x.support ∪ y.support) + (x.value w + y.value w) := by
  obtain ⟨u, hu, v, hv, huv | hvu⟩ := h
  · obtain ⟨i, d, rfl, rfl⟩ := huv
    exact directed_merge w x y hd i d hu hv
  · obtain ⟨i, d, rfl, rfl⟩ := hvu
    rw [union_comm, add_comm (x.value w)]
    exact directed_merge w y x hd.symm i d hv hu

/-- No shape hypothesis is needed: the tree itself yields the representative
of its connected support and certifies the orbit lower bound. -/
theorem project {w : Spider k ℓ} {S : Finset (Vertex k ℓ)} {t : JoinTree (Vertex k ℓ)}
    (ht : On (spiderProblem w) S t) :
    ∃ x : Shape k ℓ, x.support = S ∧ x.value w ≤ COut (spiderProblem w) t := by
  induction t generalizing S with
  | leaf v =>
    rw [← ht.1, JoinTree.leafSet_leaf, COut_leaf]
    cases v with
    | none => exact ⟨.center fun _ => 0, central_zero k ℓ, (H_singleton w).le⟩
    | some p =>
      obtain ⟨i, d⟩ := p
      exact ⟨.leg i d.castSucc d.succ Fin.castSucc_lt_succ, segment_singleton i d,
        (I_singleton w rfl).le⟩
  | join l r ihl ihr =>
    obtain ⟨hl, hr, hsplit⟩ := joinChildren ht
    obtain ⟨x, hx, hxl⟩ := ihl hl
    obtain ⟨y, hy, hyr⟩ := ihr hr
    rw [← hx, ← hy] at hsplit
    obtain ⟨z, hz, hle⟩ := merge w x y hsplit.2.1 hsplit.2.2.1
    refine ⟨z, hz.trans hsplit.1, ?_⟩
    rw [COut_join, ← hx, ← hy, add_assoc]
    exact hle.trans (add_le_add_right (add_le_add hxl hyr) _)

theorem lower (w : Spider k ℓ) (x : Shape k ℓ) : Lower (spiderProblem w) x.support (x.value w) := by
  intro t ht
  obtain ⟨y, hy, hle⟩ := project ht
  exact Shape.support_injective hy ▸ hle

/-! ## Lifting: every representative admits a minimizing split -/

private def Witness (w : Spider k ℓ) (S : Finset (Vertex k ℓ)) (z : Rat) : Prop :=
  ∃ t, On (spiderProblem w) S t ∧ COut (spiderProblem w) t = z

private theorem witness_leaf (w : Spider k ℓ) (v : Vertex k ℓ) : Witness w {v} 0 :=
  ⟨.leaf v, ⟨JoinTree.leafSet_leaf v, by simp, trivial⟩, rfl⟩

private theorem witness_join {w : Spider k ℓ} {S L R : Finset (Vertex k ℓ)} {z x y : Rat}
    (hs : Split w S L R) (hl : Witness w L x) (hr : Witness w R y)
    (hz : z = (spiderProblem w).card S + (x + y)) : Witness w S z := by
  obtain ⟨l, hL, hx⟩ := hl
  obtain ⟨r, hR, hy⟩ := hr
  obtain ⟨hu, hd, hc⟩ := hs
  refine ⟨.join l r, ⟨by rw [JoinTree.leafSet_join, hL.1, hR.1, hu], ?_, ?_⟩, ?_⟩
  · rw [JoinTree.leaves_join, List.nodup_append]
    refine ⟨hL.2.1, hR.2.1, fun u hu v hv he => ?_⟩
    subst v
    rw [← hL.1, ← hR.1] at hd
    exact disjoint_left.mp hd (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr hv)
  · exact ⟨by rw [hL.1, hR.1]; exact hc, hL.2.2, hR.2.2⟩
  · rw [COut_join, hL.1, hR.1, hu, hx, hy, add_assoc, hz]

private theorem realize_segment (w : Spider k ℓ) (i : Fin k) (a b : Boundary ℓ) (hab : a < b) :
    Witness w (segment i a b) (I w a b) := by
  have hlt : a.val < b.val := hab
  by_cases hone : b.val = a.val + 1
  · let d : Fin ℓ := ⟨a.val, by omega⟩
    have he : b = d.succ := Fin.ext hone
    rw [I_singleton w hone, he, show a = d.castSucc from rfl, segment_singleton]
    exact witness_leaf w _
  · let j : Boundary ℓ := ⟨a.val + 1, by omega⟩
    have hj : IntervalCut a b := ⟨j, Nat.lt_succ_self _, show a.val + 1 < b.val by omega⟩
    have hmin : ∃ m : IntervalCut a b, I w a b = intervalCharge w a b +
        (I w a m.val + I w m.val b) := by
      rw [I]
      exact best_eq _ _ hj
    obtain ⟨⟨m, ha, hb⟩, hm⟩ := hmin
    exact witness_join (split_segment w i ha hb) (realize_segment w i a m ha)
      (realize_segment w i m b hb) (by rw [card_segment]; exact hm)
termination_by b.val - a.val
decreasing_by
  all_goals
    have h₁ : a.val < m.val := ha
    have h₂ : m.val < b.val := hb
    omega

private theorem realize_central (w : Spider k ℓ) (f : Lengths k ℓ) :
    Witness w (central f) (H w (histogram f)) := by
  by_cases hz : f = fun _ => 0
  · rw [hz, central_zero, H_singleton]
    exact witness_leaf w _
  · obtain ⟨r, hr⟩ := Function.ne_iff.mp hz
    have hpos : 0 < histogram f (f r) := histogram_pos.mpr ⟨r, rfl⟩
    have hc : PrefixCut (histogram f) := ⟨(0, f r), Fin.pos_iff_ne_zero.mpr hr, hpos⟩
    have hmin : ∃ c : PrefixCut (histogram f), H w (histogram f) = centerCharge w (histogram f) +
        (H w (move (histogram f) c.val.1 c.val.2) + I w c.val.1 c.val.2) := by
      rw [H]
      exact best_eq _ _ hc
    obtain ⟨⟨⟨j, t⟩, hj, ht⟩, he⟩ := hmin
    obtain ⟨i, hi⟩ := histogram_pos.mp ht
    change f i = t at hi
    have hs : Split w (central f) (central (Function.update f i j)) (segment i j t) := by
      have hu : Function.update f i t = f := by rw [← hi, Function.update_eq_self]
      simpa only [Function.update_idem, hu] using
        split_central w (Function.update f i j) i (Function.update_self ..) hj
    refine witness_join hs (realize_central w (Function.update f i j)) (realize_segment w i j t hj) ?_
    rw [card_central, histogram_update, hi]
    exact he
termination_by mass (histogram f)
decreasing_by
  rw [histogram_update, hi]
  exact mass_move_lt hj ht

/-- Exact on every labeled representative, not just some choice of legs. -/
theorem attained (w : Spider k ℓ) (x : Shape k ℓ) :
    Attained (spiderProblem w) x.support (x.value w) := by
  refine ⟨?_, lower w x⟩
  cases x with
  | center f => exact realize_central w f
  | leg i a b hab => exact realize_segment w i a b hab

/-- Graph connectedness suffices even without a supplied plan. A maximal
realizable subset must be closed under all edges in the induced graph. -/
theorem attained_connected {w : Spider k ℓ} {S : Finset (Vertex k ℓ)}
    (hc : ((queryGraph (spiderProblem w)).induce (↑S : Set (Vertex k ℓ))).Connected) :
    ∃ x : Shape k ℓ, x.support = S ∧ Attained (spiderProblem w) S (x.value w) := by
  classical
  let candidates := S.powerset.filter fun T => ∃ t, On (spiderProblem w) T t
  obtain ⟨u⟩ := hc.nonempty
  have hne : candidates.Nonempty := by
    obtain ⟨l, hl, _⟩ := witness_leaf w u.val
    exact ⟨_, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr u.property), l, hl⟩⟩
  obtain ⟨T, hT, hmax⟩ := exists_max_image candidates Finset.card hne
  obtain ⟨hsub, l, hl⟩ := mem_filter.mp hT
  have hTS := mem_powerset.mp hsub
  have closed (a b : ↥(↑S : Set (Vertex k ℓ))) (ha : a.val ∈ T)
      (hab : CrossAdj (spiderProblem w) a.val b.val) : b.val ∈ T := by
    by_contra hb
    have hs : Split w (T ∪ {b.val}) T {b.val} :=
      ⟨rfl, disjoint_singleton_right.mpr hb, a.val, ha, b.val, mem_singleton_self _, hab⟩
    obtain ⟨m, hm, _⟩ := witness_join hs ⟨l, hl, rfl⟩ (witness_leaf w b.val) rfl
    have hmem : T ∪ {b.val} ∈ candidates := mem_filter.mpr
      ⟨mem_powerset.mpr (union_subset hTS (singleton_subset_iff.mpr b.property)), m, hm⟩
    have := hmax _ hmem
    rw [union_singleton, card_insert_of_notMem hb] at this
    omega
  have he : T = S := by
    apply Subset.antisymm hTS
    intro v hv
    obtain ⟨a, ha⟩ := leafSet_nonempty l
    rw [hl.1] at ha
    let x : ↥(↑S : Set (Vertex k ℓ)) := ⟨a, hTS ha⟩
    let y : ↥(↑S : Set (Vertex k ℓ)) := ⟨v, hv⟩
    have hp := (SimpleGraph.reachable_iff_reflTransGen x y).mp (hc.preconnected x y)
    exact Relation.ReflTransGen.rec (motive := fun z _ => z.val ∈ T) ha
      (fun _ hadj ih => closed _ _ ih hadj.2) hp
  subst T
  obtain ⟨x, hx, _⟩ := project hl
  exact ⟨x, hx, hx ▸ attained w x⟩

theorem exists_optimal_symmetric_spider (w : Spider k ℓ) :
    ∃ t : JoinTree (Vertex k ℓ), IsOptimalPlan (spiderProblem w) t ∧
      COut (spiderProblem w) t = H w (fullHist k ℓ) := by
  have h := attained w (.center fun _ => Fin.last ℓ)
  simp only [Shape.support, Shape.value, central_full, histogram_full] at h
  obtain ⟨⟨t, ht, he⟩, hlo⟩ := h
  refine ⟨t, ⟨on_univ_iff_valid.mp ht, fun u hu => ?_⟩, he⟩
  rw [he]
  exact hlo u (on_univ_iff_valid.mpr hu)

end JoinOrder.SymmetricSpider
