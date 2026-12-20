module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Range

@[expose] public section

/-!
# Recursive minimax on a globally reduced seven-table path

Vertices are numbered 1 through 7; edge `e` is between `e` and `e + 1`.
The two components of a private row ID are a group and an index. Equal keys
can therefore have many matches without identifying rows. We count *all*
matching assignments, using one free index in the selected regular group,
or two independent indices when its marked edge lies inside the interval.
The fifth group instead has a choice only at vertex 5.
-/

namespace JoinOrder.Wave13.P7

abbrev Row := Fin 5 × ℕ

/-- Only groups 0 through 3 use a marked edge. -/
def marker (g : Fin 5) : ℕ :=
  if g = 0 then 1 else if g = 1 then 3 else if g = 2 then 5 else 6

def rows (g : Fin 5) (v : ℕ) : ℕ :=
  if g = 4 then (if v = 5 then 2 else 1) else 26

def table (v : ℕ) : Finset Row :=
  Finset.univ.biUnion fun g => (Finset.range (rows g v)).image fun a => (g, a)

theorem mem_table {v : ℕ} {r : Row} : r ∈ table v ↔ r.2 < rows r.1 v := by
  rcases r with ⟨g, a⟩
  simp [table]

def key (e : ℕ) (r : Row) : Row :=
  (r.1, if r.1 = 4 ∨ marker r.1 = e then 0 else r.2)

abbrev Vertex (l h : ℕ) := {v : ℕ // l ≤ v ∧ v ≤ h}

/-- The actual equijoin on the closed interval `[l,h]`. -/
def Answer (l h : ℕ) :=
  {x : Vertex l h → Row // (∀ v, x v ∈ table v.val) ∧
    ∀ u v, u.val + 1 = v.val → key u.val (x u) = key u.val (x v)}

/-- Every input row is in the projection of the full answer. -/
def GloballyReduced : Prop :=
  ∀ v : Vertex 1 7, ∀ r ∈ table v.val, ∃ x : Answer 1 7, x.val v = r

theorem globally_reduced : GloballyReduced := by
  rintro v ⟨g, a⟩ ha
  have h := mem_table.mp ha
  change a < rows g v.val at h
  by_cases hg : g = 4
  · refine ⟨⟨fun u => (g, if u = v then a else 0), ?_, ?_⟩, by simp⟩
    · intro u
      apply mem_table.mpr
      by_cases huv : u = v
      · subst u; simpa using h
      · simp [huv, rows, hg]; split <;> decide
    · intro u w _
      simp [key, hg]
  · refine ⟨⟨fun _ => (g, a), ?_, fun _ _ _ => rfl⟩, rfl⟩
    intro u
    apply mem_table.mpr
    simpa [rows, hg] using h

/-! ## Counting by free row indices -/

variable {l h : ℕ}

private theorem propagate {α : Type} (f : Vertex l h → α) (a b : Vertex l h)
    (hab : a.val ≤ b.val)
    (step : ∀ u v : Vertex l h, a.val ≤ u.val → u.val + 1 = v.val → v.val ≤ b.val →
      f u = f v) : f a = f b := by
  obtain ⟨b, hb⟩ := b
  change a.val ≤ b at hab
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    have hmid : l ≤ b ∧ b ≤ h := ⟨a.property.1.trans hab, (Nat.le_succ b).trans hb.2⟩
    refine (ih hmid (fun u v hu huv hv => step u v hu huv (Nat.le_succ_of_le hv))).trans ?_
    exact step ⟨b, hmid⟩ ⟨b + 1, hb⟩ hab rfl le_rfl

private theorem same_group (x : Answer l h) (a b : Vertex l h) (hab : a.val ≤ b.val) :
    (x.val a).1 = (x.val b).1 :=
  propagate (fun u => (x.val u).1) a b hab fun u v _ huv _ =>
    by simpa [key] using congrArg Prod.fst (x.property.2 u v huv)

private theorem same_index (x : Answer l h) (a b : Vertex l h) (hab : a.val ≤ b.val)
    (hg : (x.val a).1 ≠ 4)
    (hm : ¬ (a.val ≤ marker (x.val a).1 ∧ marker (x.val a).1 < b.val)) :
    (x.val a).2 = (x.val b).2 := by
  apply propagate (fun u => (x.val u).2) a b hab
  intro u v hu huv hv
  have he : marker (x.val a).1 ≠ u.val := by omega
  have hs := congrArg Prod.snd (x.property.2 u v huv)
  simpa [key, ← same_group x a u hu, ← same_group x a v (by omega), hg, he] using hs

def firstWidth (g : Fin 5) (l h : ℕ) : ℕ :=
  if g = 4 then (if l ≤ 5 ∧ 5 ≤ h then 2 else 1) else 26

def secondWidth (g : Fin 5) (l h : ℕ) : ℕ :=
  if g ≠ 4 ∧ l ≤ marker g ∧ marker g < h then 26 else 1

abbrev Indices (l h : ℕ) :=
  Σ g : Fin 5, Fin (firstWidth g l h) × Fin (secondWidth g l h)

def unpack (p : Indices l h) (v : Vertex l h) : Row :=
  (p.1, if p.1 = 4 then (if v.val = 5 then p.2.1.val else 0)
    else if l ≤ marker p.1 ∧ marker p.1 < v.val then p.2.2.val else p.2.1.val)

def realize (p : Indices l h) : Answer l h := by
  refine ⟨unpack p, ?_, ?_⟩
  · intro v
    have ha := p.2.1.isLt
    have hb := p.2.2.isLt
    have hv := v.property
    apply mem_table.mpr
    by_cases hg : p.1 = 4
    · by_cases hv5 : v.val = 5
      · have h5 : l ≤ 5 ∧ 5 ≤ h := by omega
        simpa [unpack, rows, firstWidth, hg, hv5, h5] using ha
      · simp [unpack, rows, hg, hv5]
    · by_cases hc : l ≤ marker p.1 ∧ marker p.1 < v.val
      · have hr : marker p.1 < h := lt_of_lt_of_le hc.2 hv.2
        simpa [unpack, rows, secondWidth, hg, hc.1, hc.2, hr] using hb
      · simpa [unpack, rows, firstWidth, hg, hc] using ha
  · intro u v huv
    by_cases hg : p.1 = 4 ∨ marker p.1 = u.val
    · simp [unpack, key, hg]
    have he : marker p.1 ≠ u.val := (not_or.mp hg).2
    have iff_cut : (l ≤ marker p.1 ∧ marker p.1 < u.val) ↔
        (l ≤ marker p.1 ∧ marker p.1 < v.val) := by omega
    simp [key, unpack, iff_cut, (not_or.mp hg).1]

theorem realize_injective (lh : l ≤ h) : Function.Injective (@realize l h) := by
  rintro ⟨g, a, b⟩ ⟨g', a', b'⟩ hp
  have eqAt (v : Vertex l h) := congrFun (congrArg Subtype.val hp) v
  have hgg : g = g' := congrArg Prod.fst (eqAt ⟨l, le_rfl, lh⟩)
  subst g'
  have ha : a = a' := by
    apply Fin.ext
    by_cases hg : g = 4
    · by_cases h5 : l ≤ 5 ∧ 5 ≤ h
      · simpa [realize, unpack, hg] using congrArg Prod.snd (eqAt ⟨5, h5⟩)
      · have ha := a.isLt
        have ha' := a'.isLt
        simp [firstWidth, hg, h5] at ha ha'
        omega
    · have hleft : ¬ (l ≤ marker g ∧ marker g < l) := by omega
      simpa [realize, unpack, hg, hleft] using
        congrArg Prod.snd (eqAt ⟨l, le_rfl, lh⟩)
  have hb : b = b' := by
    apply Fin.ext
    by_cases hc : g ≠ 4 ∧ l ≤ marker g ∧ marker g < h
    · simpa [realize, unpack, hc.1, hc.2] using congrArg Prod.snd (eqAt ⟨h, lh, le_rfl⟩)
    · have hb := b.isLt
      have hb' := b'.isLt
      simp [secondWidth, hc] at hb hb'
      omega
  rw [ha, hb]

theorem realize_surjective (lh : l ≤ h) : Function.Surjective (@realize l h) := by
  intro x
  let left : Vertex l h := ⟨l, le_rfl, lh⟩
  let right : Vertex l h := ⟨h, lh, le_rfl⟩
  let g := (x.val left).1
  have groupAt (v : Vertex l h) : (x.val v).1 = g :=
    (same_group x left v v.property.1).symm
  have bound (v : Vertex l h) : (x.val v).2 < rows g v.val := by
    rw [← groupAt v]
    exact mem_table.mp (x.property.1 v)
  let start : Vertex l h := if h5 : g = 4 ∧ l ≤ 5 ∧ 5 ≤ h then ⟨5, h5.2⟩ else left
  have ha : (x.val start).2 < firstWidth g l h := by
    have hs := bound start
    have hv := start.property
    by_cases h5 : g = 4 ∧ l ≤ 5 ∧ 5 ≤ h
    · simpa [rows, firstWidth, start, h5, h5.1, h5.2] using hs
    · simp only [rows, firstWidth] at hs ⊢
      split_ifs at * <;> omega
  let b := if g ≠ 4 ∧ l ≤ marker g ∧ marker g < h then (x.val right).2 else 0
  have hb : b < secondWidth g l h := by
    unfold b secondWidth
    split
    · next hc => simpa [rows, hc.1] using bound right
    · decide
  refine ⟨⟨g, ⟨_, ha⟩, ⟨_, hb⟩⟩, ?_⟩
  apply Subtype.ext
  funext v
  refine Prod.ext (groupAt v).symm ?_
  change (if g = 4 then (if v.val = 5 then (x.val start).2 else 0)
    else if l ≤ marker g ∧ marker g < v.val then b else (x.val start).2) = (x.val v).2
  have hv := v.property
  by_cases hg : g = 4
  · rw [ite_eq_left hg]
    split
    · next h5 =>
      have hs : start = v := by
        have hr : g = 4 ∧ l ≤ 5 ∧ 5 ≤ h := ⟨hg, by omega⟩
        apply Subtype.ext
        rw [show start = ⟨5, hr.2⟩ from dite_eq_left hr]
        exact h5.symm
      rw [hs]
    · next h5 =>
      have hx := bound v
      simp [rows, hg, h5] at hx
      omega
  · rw [ite_eq_right hg]
    split
    · next hc =>
      have hc' : g ≠ 4 ∧ l ≤ marker g ∧ marker g < h := ⟨hg, by omega⟩
      rw [show b = (x.val right).2 from ite_eq_left hc']
      symm
      apply same_index x v right hv.2
      · rwa [groupAt]
      · rw [groupAt]; omega
    · next hc =>
      have hs : start = left := dite_eq_right (fun h => hg h.1)
      rw [hs]
      exact same_index x left v hv.1 hg hc

/-- One index per regular group, plus another if its marked edge is internal;
the exceptional group has one or two choices according to the presence of 5. -/
noncomputable def indexEquiv (lh : l ≤ h) : Indices l h ≃ Answer l h :=
  Equiv.ofBijective realize ⟨realize_injective lh, realize_surjective lh⟩

def inside (l h e : ℕ) : ℕ := if l ≤ e ∧ e < h then 1 else 0

def count (l h : ℕ) : ℕ :=
  105 + (if l ≤ 5 ∧ 5 ≤ h then 1 else 0) +
    650 * (inside l h 1 + inside l h 3 + inside l h 5 + inside l h 6)

private theorem group_size (g : Fin 5) :
    firstWidth g l h * secondWidth g l h =
      if g = 4 then (if l ≤ 5 ∧ 5 ≤ h then 2 else 1) else 26 + 650 * inside l h (marker g) := by
  by_cases hg : g = 4
  · simp [firstWidth, secondWidth, hg]
  · by_cases hc : l ≤ marker g ∧ marker g < h <;>
      simp [firstWidth, secondWidth, hg, inside, hc]

theorem interval_count (lh : l ≤ h) : Nat.card (Answer l h) = count l h := by
  rw [Nat.card_congr (indexEquiv lh).symm]
  simp only [Indices, Nat.card_sigma, Nat.card_prod, Nat.card_fin, group_size,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  change 26 + 650 * inside l h 1 + (26 + 650 * inside l h 3 + (26 + 650 * inside l h 5 +
    (26 + 650 * inside l h 6 + ((if l ≤ 5 ∧ 5 ≤ h then 2 else 1) + 0)))) = count l h
  unfold count
  split <;> omega

/-! ## All legal interval parses, with or without the minimax rule -/

/-- The interval starting at `i` with `n` edges has `n+1` vertices. -/
noncomputable def price (i n : ℕ) : ℕ := Nat.card (Answer i (i + n))

/-- Larger of the two lexicographic `(output, number of vertices)` keys at
the cut after `i+k` in an interval with `n+1` edges. -/
def score (C : ℕ → ℕ → ℕ) (i n k : ℕ) : ℕ ×ₗ ℕ :=
  max (toLex (C i k, k + 1)) (toLex (C (i + k + 1) (n - k), n - k + 1))

abbrev Allowed (C : ℕ → ℕ → ℕ) (greedy : Bool) (i n k : ℕ) : Prop :=
  greedy = true → ∀ t : Fin (n + 1), score C i n k ≤ score C i n t.val

/-- All connected binary plans on `[i,i+n]`, modulo swapping children.
A singleton costs zero. In greedy mode every minimizing cut is allowed,
independently at each recursive call. -/
inductive Work (C : ℕ → ℕ → ℕ) (greedy : Bool) : ℕ → ℕ → ℕ → Prop
  | leaf (i : ℕ) : Work C greedy i 0 0
  | join {i n k x y : ℕ} (hk : k < n + 1) (ok : Allowed C greedy i n k) :
      Work C greedy i k x → Work C greedy (i + k + 1) (n - k) y →
      Work C greedy i (n + 1) (C i (n + 1) + x + y)

private def bills (C : ℕ → ℕ → ℕ) (greedy : Bool) : ℕ → ℕ → ℕ → List ℕ
  | _, _, 0 => [0]
  | 0, _, _ + 1 => []
  | fuel + 1, i, n + 1 =>
    ((List.range (n + 1)).filter fun k => decide (Allowed C greedy i n k)).flatMap fun k =>
      (bills C greedy fuel i k).flatMap fun x =>
        (bills C greedy fuel (i + k + 1) (n - k)).map fun y => C i (n + 1) + x + y

private theorem mem_bills {C : ℕ → ℕ → ℕ} {greedy : Bool} {i n z fuel : ℕ} (hf : n ≤ fuel) :
    z ∈ bills C greedy fuel i n ↔ Work C greedy i n z := by
  induction n using Nat.strong_induction_on generalizing fuel i z with
  | h n ih =>
    cases n with
    | zero =>
      simp only [bills, List.mem_singleton]
      constructor
      · rintro rfl; exact .leaf i
      · intro hz; cases hz; rfl
    | succ n =>
      cases fuel with
      | zero => omega
      | succ fuel =>
        simp only [bills, List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq,
          List.mem_map]
        constructor
        · rintro ⟨k, ⟨hk, ok⟩, x, hx, y, hy, rfl⟩
          exact .join hk ok ((ih k hk (by omega)).mp hx)
            ((ih (n - k) (by omega) (by omega)).mp hy)
        · intro hz
          cases hz with
          | join hk ok hx hy =>
            exact ⟨_, ⟨hk, ok⟩, _, (ih _ hk (by omega)).mpr hx, _,
              (ih _ (by omega) (by omega)).mpr hy, rfl⟩

private theorem p7_iff {greedy : Bool} {z : ℕ} :
    Work price greedy 1 6 z ↔ z ∈ bills (fun i n => count i (i + n)) greedy 6 1 6 := by
  have eq : price = fun i n => count i (i + n) :=
    funext fun _ => funext fun _ => interval_count (Nat.le_add_right _ _)
  rw [eq, mem_bills le_rfl]

theorem minimax (z : ℕ) : Work price true 1 6 z ↔ z = 7782 := by
  have eq : bills (fun i n => count i (i + n)) true 6 1 6 = [7782] := by decide +kernel
  rw [p7_iff, eq, List.mem_singleton]

theorem optimal : IsLeast {z | Work price false 1 6 z} 5833 := by
  let xs := bills (fun i n => count i (i + n)) false 6 1 6
  have cert : 5833 ∈ xs ∧ ∀ z ∈ xs, 5833 ≤ z := by unfold xs; decide +kernel
  exact ⟨p7_iff.mpr cert.1, fun _ hz => cert.2 _ (p7_iff.mp hz)⟩

/-- A strict failure of 4/3 for every tie policy on these actual reduced tables. -/
theorem z73 : GloballyReduced ∧ (∀ z, Work price true 1 6 z ↔ z = 7782) ∧
    IsLeast {z | Work price false 1 6 z} 5833 ∧ 3 * 7782 > 4 * 5833 :=
  ⟨globally_reduced, minimax, optimal, by decide⟩

end JoinOrder.Wave13.P7
