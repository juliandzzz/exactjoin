import JoinOrder.Model
import JoinOrderNext.Wave14.Prerequisites

/-!
# Eager aggregation of finite equijoins

Each list position is a separate occurrence, even for equal rows. A partial record
stores only the group labels and outgoing keys, together with a count and sum.
The reference execution instead enumerates matching tuples of base rows and adds
their measures, with no intermediate grouping. The two executions agree at each
final label vector, for arbitrary marks (including nested and singleton marks).

Only disjoint child supports are needed for projection through a cut. In particular
the result applies to connected binary plans on trees without an acyclicity or
reduced-database assumption. Measures may be signed; empty groups are absent.
-/

namespace JoinOrderNext.Wave14.GroupBy

open JoinOrder

variable {S T U X Y Z M : Type*}

/-- For general measures the scalar multiplication is repeated addition. -/
abbrev Weight (M : Type*) := ℕ × M
abbrev Stream (S M : Type*) := List (S × Weight M)

/-- All compatible pairs, preserving occurrences. -/
def pairs (combine : X → Y → Option Z) (xs : List X) (ys : List Y) : List Z :=
  xs.flatMap fun x => ys.filterMap (combine x)

private theorem map_pairs (f : X → S) (g : Y → T) (h : Z → U)
    (a : X → Y → Option Z) (b : S → T → Option U)
    (law : ∀ x y, (a x y).map h = b (f x) (g y)) (xs : List X) (ys : List Y) :
    (pairs a xs ys).map h = pairs b (xs.map f) (ys.map g) := by
  simp only [pairs, List.map_flatMap, List.flatMap_map, List.map_filterMap,
    List.filterMap_map, Function.comp_def, law]

variable [AddCommMonoid M]

def times (a b : Weight M) : Weight M :=
  (a.1 * b.1, b.1 • a.2 + a.1 • b.2)

private theorem times_add_left (a b c : Weight M) :
    times (a + b) c = times a c + times b c := by
  ext <;> simp [times, Nat.add_mul, nsmul_add, add_nsmul, add_add_add_comm]

private theorem times_add_right (a b c : Weight M) :
    times a (b + c) = times a b + times a c := by
  ext <;> simp [times, Nat.mul_add, nsmul_add, add_nsmul, add_add_add_comm]

def joinPair (cut : S → T → Option U) (x : S × Weight M) (y : T × Weight M) :
    Option (U × Weight M) :=
  (cut x.1 y.1).map fun k => (k, times x.2 y.2)

/-- An additive observation may test keys arbitrarily. This strengthening of equality
of totals lets the induction cross joins without a finite universe of keys. -/
def observe (xs : Stream S M) (f : S → Weight M → Weight M) : Weight M :=
  (xs.map fun x => f x.1 x.2).sum

def Equivalent (xs ys : Stream S M) : Prop :=
  ∀ (f : S → Weight M → Weight M), (∀ k a b, f k (a + b) = f k a + f k b) →
    observe xs f = observe ys f

section Group
variable [DecidableEq S]

private def accumulate (x : S × Weight M) : Stream S M → Stream S M
  | [] => [x]
  | y :: ys => if x.1 = y.1 then (x.1, x.2 + y.2) :: ys else y :: accumulate x ys

def group : Stream S M → Stream S M
  | [] => []
  | x :: xs => accumulate x (group xs)

private theorem keys_accumulate (x : S × Weight M) (ys : Stream S M) (k : S) :
    k ∈ (accumulate x ys).map Prod.fst ↔ k = x.1 ∨ k ∈ ys.map Prod.fst := by
  induction ys with
  | nil => simp [accumulate]
  | cons y ys ih =>
    rw [accumulate]; split
    · simp [*]
    · simp only [List.map_cons, List.mem_cons, ih, or_left_comm]

theorem group_keys (xs : Stream S M) (k : S) :
    k ∈ (group xs).map Prod.fst ↔ k ∈ xs.map Prod.fst := by
  induction xs with
  | nil => simp [group]
  | cons x xs ih => simp only [group, keys_accumulate, List.map_cons, List.mem_cons, ih]

private theorem nodup_accumulate (x : S × Weight M) (ys : Stream S M)
    (h : (ys.map Prod.fst).Nodup) : ((accumulate x ys).map Prod.fst).Nodup := by
  induction ys with
  | nil => simp [accumulate]
  | cons y ys ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    rw [accumulate]; split
    · simpa only [List.map_cons, List.nodup_cons, *] using h
    · rename_i hne
      exact List.nodup_cons.mpr ⟨fun hm => (keys_accumulate x ys y.1).mp hm |>.elim
        (fun e => hne e.symm) h.1, ih h.2⟩

theorem group_nodup (xs : Stream S M) : ((group xs).map Prod.fst).Nodup := by
  induction xs with
  | nil => simp [group]
  | cons x xs ih => exact nodup_accumulate x _ ih

private theorem observe_accumulate (x : S × Weight M) (ys : Stream S M)
    (f : S → Weight M → Weight M) (hf : ∀ k a b, f k (a + b) = f k a + f k b) :
    observe (accumulate x ys) f = f x.1 x.2 + observe ys f := by
  induction ys with
  | nil => simp [accumulate, observe]
  | cons y ys ih =>
    rw [accumulate]; split
    · simp [observe, *, add_assoc]
    · simp only [observe, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, add_left_comm]

theorem group_equivalent (xs : Stream S M) : Equivalent (group xs) xs := by
  intro f hf
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [group, observe_accumulate _ _ f hf, ih]
    simp [observe]

/-- Erasing the payload after grouping gives exactly the distinct physical
keys, up to order. This is the mark operation used by the finite witnesses. -/
theorem group_physical (xs : Stream S M) :
    ((group xs).map Prod.fst).Perm (xs.map Prod.fst).dedup := by
  apply (List.perm_ext_iff_of_nodup (group_nodup xs) (List.nodup_dedup _)).mpr
  intro k; rw [group_keys, List.mem_dedup]

end Group

/-- For physical join sizes, erase the weights but retain duplicate signatures. -/
theorem join_physical (cut : S → T → Option U) (xs : Stream S M) (ys : Stream T M) :
    (pairs (joinPair cut) xs ys).map Prod.fst = pairs cut (xs.map Prod.fst) (ys.map Prod.fst) := by
  apply map_pairs
  intro x y; unfold joinPair; cases cut x.1 y.1 <;> rfl

private theorem mem_pairs (cut : S → T → Option U) (xs : List S) (ys : List T) (k : U) :
    k ∈ pairs cut xs ys ↔ ∃ x ∈ xs, ∃ y ∈ ys, cut x y = some k := by
  simp only [pairs, List.mem_flatMap, List.mem_filterMap]

private def probe (cut : S → T → Option U) (f : U → Weight M → Weight M)
    (k : S) (a : Weight M) (l : T) (b : Weight M) : Weight M :=
  match cut k l with
  | none => 0
  | some u => f u (times a b)

private theorem observe_pairs (cut : S → T → Option U) (xs : Stream S M) (ys : Stream T M)
    (f : U → Weight M → Weight M) :
    observe (pairs (joinPair cut) xs ys) f =
      observe xs (fun k a => observe ys (probe cut f k a)) := by
  induction xs with
  | nil => simp [pairs, observe]
  | cons x xs ih =>
    simp only [pairs, observe, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; congr 1
    clear ih
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      cases h : cut x.1 y.1 <;>
        simp only [List.filterMap_cons, joinPair, h, Option.map, List.map_cons, List.sum_cons,
          probe, zero_add] at ih ⊢ <;> rw [ih]

theorem join_equivalent (cut : S → T → Option U) {xs xs' : Stream S M} {ys ys' : Stream T M}
    (hx : Equivalent xs xs') (hy : Equivalent ys ys') :
    Equivalent (pairs (joinPair cut) xs ys) (pairs (joinPair cut) xs' ys') := by
  intro f hf
  rw [observe_pairs, observe_pairs]
  have right (k : S) (a : Weight M) :
      observe ys (probe cut f k a) = observe ys' (probe cut f k a) := by
    apply hy
    intro l b c
    unfold probe; split <;> simp [times_add_right, hf]
  simp_rw [right]
  apply hx
  intro k a b
  simp only [observe, ← List.sum_map_add]
  congr 2
  funext y
  unfold probe; split <;> simp [times_add_left, hf]

/-! ## An actual database, before and after projection -/

/-- Only the coordinates for adjacent vertices are read. Constant labels permit
vertices with no GROUP BY fields, and zero measures omit local contributions. -/
structure Row (V K L M : Type*) where
  key : V → K
  label : L
  amount : M

abbrev Database (V K L M : Type*) := V → List (Row V K L M)
abbrev Assignment (V K L M : Type*) := V → Row V K L M
abbrev Signature (V K L : Type*) := (V → Option L) × (V → V → Option K)

variable {V K L : Type*} [Fintype V] [DecidableEq V] (p : Problem V)
  (D : Database V K L M)

private def paste (A : Finset V) (x y : V → X) (v : V) : X :=
  if v ∈ A then x v else y v

noncomputable section
open Classical

/-- Full rows are retained; values outside the current support are irrelevant. -/
def rawPair (A B : Finset V) (x y : Assignment V K L M × M) :
    Option (Assignment V K L M × M) :=
  if ∀ u ∈ A, ∀ v ∈ B, CrossAdj p u v → (x.1 u).key v = (y.1 v).key u then
    some (paste A x.1 y.1, x.2 + y.2)
  else none

/-- Direct bag semantics: one tuple and its additive measure per matching choice
of leaf occurrences. There is no weighting, deduplication or projection here. -/
def raw : JoinTree V → List (Assignment V K L M × M)
  | .leaf v => (D v).map fun r => (fun _ => r, r.amount)
  | .join l r => pairs (rawPair p l.leafSet r.leafSet) (raw l) (raw r)

/-- Keep exactly the local labels and the key at the inside endpoint of each
outgoing edge. In particular no internal key or measure is a grouping field. -/
def signature (A : Finset V) (x : Assignment V K L M) : Signature V K L :=
  (fun u => if u ∈ A then some (x u).label else none,
   fun u v => if u ∈ A ∧ v ∉ A ∧ CrossAdj p u v then some ((x u).key v) else none)

def stamp (A : Finset V) (x : Assignment V K L M × M) : Signature V K L × Weight M :=
  (signature p A x.1, 1, x.2)

/-- Test the crossing equalities on *projected* records, then drop keys whose
other endpoint has just been joined. -/
def cut (A B : Finset V) (x y : Signature V K L) : Option (Signature V K L) :=
  if ∀ u ∈ A, ∀ v ∈ B, CrossAdj p u v → x.2 u v = y.2 v u then
    some (paste A x.1 y.1, fun u v =>
      if v ∈ A ∪ B then none else paste A x.2 y.2 u v)
  else none

omit [AddCommMonoid M] in
private theorem paste_signature (A B : Finset V) (x y : Assignment V K L M) :
    signature p (A ∪ B) (paste A x y) =
      (paste A (signature p A x).1 (signature p B y).1, fun u v =>
        if v ∈ A ∪ B then none else paste A (signature p A x).2 (signature p B y).2 u v) := by
  apply Prod.ext
  · funext u
    by_cases h : u ∈ A <;> simp [signature, paste, h]
  · funext u v
    by_cases h : u ∈ A <;> by_cases i : v ∈ A <;> by_cases j : v ∈ B <;>
      simp [signature, paste, h, i, j]

/-- The load-bearing property: disjoint supports make both half-keys visible
at every crossing, so no compatibility information was lost. -/
private theorem stamp_pair {A B : Finset V} (hd : Disjoint A B)
    (x y : Assignment V K L M × M) :
    (rawPair p A B x y).map (stamp p (A ∪ B)) =
      joinPair (cut p A B) (stamp p A x) (stamp p B y) := by
  have test : (∀ u ∈ A, ∀ v ∈ B, CrossAdj p u v →
      (signature p A x.1).2 u v = (signature p B y.1).2 v u) ↔
      (∀ u ∈ A, ∀ v ∈ B, CrossAdj p u v → (x.1 u).key v = (y.1 v).key u) := by
    have both (u) (hu : u ∈ A) (v) (hv : v ∈ B) (e : CrossAdj p u v) :
        ((signature p A x.1).2 u v = (signature p B y.1).2 v u) ↔
          (x.1 u).key v = (y.1 v).key u := by
      have e' : CrossAdj p v u := e.symm
      simp [signature, hu, hv, Finset.disjoint_left.mp hd hu, Finset.disjoint_right.mp hd hv, e, e']
    exact ⟨fun h u hu v hv e => (both u hu v hv e).mp (h u hu v hv e),
      fun h u hu v hv e => (both u hu v hv e).mpr (h u hu v hv e)⟩
  simp only [rawPair, joinPair, stamp, cut, test]
  split <;> simp [stamp, times, paste_signature, one_nsmul]

def emit (marked : Bool) (xs : Stream (Signature V K L) M) : Stream (Signature V K L) M :=
  if marked then group xs else xs

/-- Each support may be marked independently, even below another mark. -/
def execute (mark : Finset V → Bool) : JoinTree V → Stream (Signature V K L) M
  | .leaf v => emit (mark {v}) ((D v).map fun r => (signature p {v} (fun _ => r), 1, r.amount))
  | .join l r => emit (mark (l.leafSet ∪ r.leafSet))
      (pairs (joinPair (cut p l.leafSet r.leafSet)) (execute mark l) (execute mark r))

omit [DecidableEq V] in
private theorem emit_equivalent (m : Bool) (xs ys : Stream (Signature V K L) M)
    (h : Equivalent xs ys) : Equivalent (emit m xs) ys := by
  cases m
  · exact h
  · exact fun f hf => (group_equivalent xs f hf).trans (h f hf)

/-- Equality under every additive observation holds at *every* subtree. -/
theorem execute_equivalent (mark : Finset V → Bool) (t : JoinTree V) (hn : t.leaves.Nodup) :
    Equivalent (execute p D mark t) ((raw p D t).map (stamp p t.leafSet)) := by
  induction t with
  | leaf v =>
    rw [execute, raw, JoinTree.leafSet_leaf, List.map_map]
    apply emit_equivalent
    exact fun _ _ => rfl
  | join l r ihl ihr =>
    have hd := children_leafSets_disjoint l r hn
    have hh := List.nodup_append.mp hn
    rw [execute, raw, JoinTree.leafSet_join, map_pairs _ _ _ _ _ (stamp_pair p hd)]
    apply emit_equivalent
    exact join_equivalent _ (ihl hh.1) (ihr hh.2.1)

omit [DecidableEq V] in
private theorem emit_keys (m : Bool) (xs : Stream (Signature V K L) M) (k : Signature V K L) :
    k ∈ (emit m xs).map Prod.fst ↔ k ∈ xs.map Prod.fst := by
  cases m
  · rfl
  · exact group_keys xs k

/-- Marks neither invent nor delete occupied signatures, including on empty inputs. -/
theorem execute_keys (mark : Finset V → Bool) (t : JoinTree V) (hn : t.leaves.Nodup) :
    ∀ k, k ∈ (execute p D mark t).map Prod.fst ↔
      k ∈ ((raw p D t).map (stamp p t.leafSet)).map Prod.fst := by
  induction t with
  | leaf v =>
    intro k
    simp only [execute, emit_keys, raw, JoinTree.leafSet_leaf, List.map_map,
      Function.comp_def, stamp]
  | join l r ihl ihr =>
    intro k
    have hd := children_leafSets_disjoint l r hn
    have hh := List.nodup_append.mp hn
    rw [execute, emit_keys, raw, JoinTree.leafSet_join, map_pairs _ _ _ _ _ (stamp_pair p hd),
      join_physical, join_physical, mem_pairs, mem_pairs]
    simp_rw [ihl hh.1, ihr hh.2.1]

/-- The root is always marked, including in the one-table case. -/
def output (mark : Finset V → Bool) (t : JoinTree V) : Stream (Signature V K L) M :=
  execute p D (fun A => decide (A = Finset.univ) || mark A) t

/-- The output contains precisely the occupied label vectors and no leftover keys. -/
theorem output_keys (mark : Finset V → Bool) {t : JoinTree V} (ht : IsFullPlan t)
    (k : Signature V K L) : k ∈ (output p D mark t).map Prod.fst ↔
      ∃ x ∈ raw p D t, k = (fun v => some (x.1 v).label, fun _ _ => none) := by
  rw [output, execute_keys p D _ t ht.1, ht.2]
  simp [stamp, signature, eq_comm]

theorem output_nodup (mark : Finset V → Bool) {t : JoinTree V} (ht : IsFullPlan t) :
    ((output p D mark t).map Prod.fst).Nodup := by
  have h := ht.2
  cases t with
  | leaf v =>
    rw [JoinTree.leafSet_leaf] at h
    simp only [output, execute, h, decide_true, Bool.true_or, emit, ite_true]
    exact group_nodup _
  | join l r =>
    rw [JoinTree.leafSet_join] at h
    simp only [output, execute, h, decide_true, Bool.true_or, emit, ite_true]
    exact group_nodup _

/-- A missing key has count and sum zero; the count distinguishes absence from
a present group with a vanishing sum. -/
def lookup (xs : Stream (Signature V K L) M) (g : V → L) : Weight M :=
  observe xs fun k a => if k = (fun v => some (g v), fun _ _ => none) then a else 0

/-- Direct SQL-style grouping of the raw joined bag, without synthetic empty rows. -/
def reference (t : JoinTree V) (g : V → L) : Weight M :=
  let rows := (raw p D t).filter fun x => decide ((fun v => (x.1 v).label) = g)
  (rows.length, (rows.map Prod.snd).sum)

theorem count_sum_preserved (mark : Finset V → Bool) {t : JoinTree V} (ht : IsFullPlan t)
    (g : V → L) : lookup (output p D mark t) g = reference p D t g := by
  unfold lookup output
  rw [execute_equivalent p D _ t ht.1 _ (by intros; split <;> simp), ht.2]
  have test (x : Assignment V K L M) :
      signature p Finset.univ x = (fun v => some (g v), fun _ _ => none) ↔
        (fun v => (x v).label) = g := by
    simp [signature, funext_iff]
  unfold reference observe
  induction raw p D t with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : (fun v => (x.1 v).label) = g
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, decide_eq_true h, ite_true, ih]
      simp [stamp, test, h, Nat.add_comm]
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, decide_eq_false h,
        Bool.false_eq_true, ite_false, ih]
      simp [stamp, test, h]

end

namespace Z76

/-! ## Exact plan spaces for the finite separations

A signature on these small cuts is just a tuple (constant labels suppressed).
Only the physical streams matter for the prices: keep occurrences until a mark,
then keep one copy of each occupied key. `leaf` and `branch` enumerate both mark
choices, independently even for identical streams. `finish` forces a root mark
but does not count it against placement limits. Each split is unordered. -/

/-- Both prices on the same plan. `depth` counts marks on a longest marked chain,
not the height of the binary hierarchy. -/
structure Bill where
  free : ℕ
  paid : ℕ
  marks : ℕ
  depth : ℕ
  ld : Bool
  singleton : Bool

abbrev Runs (S : Type) := List (List S × Bill)

variable {I J O : Type}

def leaf [DecidableEq I] (xs : List I) : Runs I :=
  [(xs, ⟨0, 0, 0, 0, true, true⟩), (xs.dedup, ⟨0, xs.length, 1, 1, true, true⟩)]

private def bill (a b : Bill) (x y : ℕ) (marked proper : Bool) : Bill :=
  let m := if marked && proper then 1 else 0
  ⟨a.free + b.free + y, a.paid + b.paid + x + (if marked then x else 0),
   a.marks + b.marks + m, max a.depth b.depth + m,
   a.ld && b.ld && (a.singleton || b.singleton), false⟩

def branch [DecidableEq O] (cut : I → J → Option O) (l : Runs I) (r : Runs J) : Runs O :=
  l.flatMap fun (xs, a) => r.flatMap fun (ys, b) =>
    let out := pairs cut xs ys
    let grouped := out.dedup
    [(out, bill a b out.length out.length false true),
     (grouped, bill a b out.length grouped.length true true)]

def finish [DecidableEq O] (cut : I → J → Option O) (l : Runs I) (r : Runs J) : List Bill :=
  l.flatMap fun (xs, a) => r.map fun (ys, b) =>
    let out := pairs cut xs ys
    bill a b out.length out.dedup.length true false

def costs (plans : List Bill) (price : Bill → ℕ) (ok : Bill → Bool) : Set ℕ :=
  {n | ∃ b ∈ plans, ok b = true ∧ price b = n}

private theorem minimum {plans : List Bill} {price : Bill → ℕ} {ok : Bill → Bool} {n : ℕ}
    (h : (plans.any fun b => ok b && price b == n) = true ∧
         (plans.all fun b => !ok b || decide (n ≤ price b)) = true) :
    IsLeast (costs plans price ok) n := by
  obtain ⟨hit, bound⟩ := h
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hit
  refine ⟨hit, ?_⟩
  rintro _ ⟨b, hb, hok, rfl⟩
  simpa [hok] using List.all_eq_true.mp bound b hb

def unrestricted (_ : Bill) := true
def direct (b : Bill) := b.marks == 0
def single (b : Bill) := decide (b.marks ≤ 1)
def flat (b : Bill) := decide (b.depth ≤ 1)

open Bill

/-- An end key and a two-field record. On the right end in P3, the surviving
second field is a group label, not a join key. -/
def extend (a : ℕ) (b : ℕ × ℕ) : Option ℕ := if a = b.1 then some b.2 else none

def bridge (b c : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if b.2 = c.1 then some (b.1, c.2) else none

def dropRight (c : ℕ × ℕ) (d : ℕ) : Option ℕ := if c.2 = d then some c.1 else none

def close (k l : ℕ) : Option Unit := if k = l then some () else none

namespace P4

def a : Runs ℕ := leaf [0, 1]
def b : Runs (ℕ × ℕ) := leaf [(0, 0), (1, 0), (2, 0), (3, 0)]
def c : Runs (ℕ × ℕ) := leaf [(0, 0), (0, 1), (0, 2), (0, 3)]
def d : Runs ℕ := leaf [0, 1]

/-- Cutting the middle edge gives the fork. Each end cut has two bracketings
of the remaining triple. Each of the five shapes has six proper mark bits. -/
def plans : List Bill :=
  let ab := branch extend a b
  let bc := branch bridge b c
  let cd := branch dropRight c d
  finish close ab cd ++
  finish close (branch extend ab c) d ++ finish close (branch extend a bc) d ++
  finish close a (branch dropRight b cd) ++ finish close a (branch dropRight bc d)

set_option maxHeartbeats 1500000 in
theorem free_gap :
    IsLeast (costs plans free unrestricted) 3 ∧ IsLeast (costs plans free direct) 5 ∧
    IsLeast (costs plans free ld) 6 ∧ IsLeast (costs plans free single) 4 ∧
    IsLeast (costs plans free flat) 3 ∧ (3 : ℕ) < 5 ∧ (5 : ℕ) < 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide, by decide⟩ <;> apply minimum <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem paid_gap :
    IsLeast (costs plans paid unrestricted) 10 ∧ IsLeast (costs plans paid direct) 12 ∧
    IsLeast (costs plans paid ld) 12 ∧ IsLeast (costs plans paid single) 10 ∧
    IsLeast (costs plans paid flat) 10 ∧ (10 : ℕ) < 12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide⟩ <;> apply minimum <;> decide +kernel

end P4

/-- Dimension table (lookup key, group label), also the P3 middle (two keys). -/
def square : Runs (ℕ × ℕ) := leaf [(0, 0), (0, 1), (1, 0), (1, 1)]

namespace Star

abbrev Triple := ℕ × ℕ × ℕ

def hub : Runs Triple := leaf
  [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1),
   (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1)]

inductive Slot
  | first | second | third

open Slot

/-- The selected coordinate switches roles: it held an outgoing key, and now
holds the grouping value of the joined dimension. Other slots are untouched. -/
def lookupDim (slot : Slot) (x : Triple) (d : ℕ × ℕ) : Option Triple :=
  match slot with
  | first => if x.1 = d.1 then some (d.2, x.2) else none
  | second => if x.2.1 = d.1 then some (x.1, d.2, x.2.2) else none
  | third => if x.2.2 = d.1 then some (x.1, x.2.1, d.2) else none

def order (i j k : Slot) : List Bill :=
  finish (lookupDim k) (branch (lookupDim j) (branch (lookupDim i) hub square) square) square

/-- A connected nonsingleton must contain the hub. Hence each split removes
one spoke; we enumerate all six orders without quotienting by data symmetry. -/
def plans : List Bill :=
  order first second third ++ order first third second ++ order second first third ++
  order second third first ++ order third first second ++ order third second first

set_option maxHeartbeats 3000000 in
theorem free_gap :
    IsLeast (costs plans free unrestricted) 24 ∧ IsLeast (costs plans free flat) 32 ∧
    IsLeast (costs plans free single) 32 ∧ IsLeast (costs plans free direct) 56 ∧
    (24 : ℕ) < 32 := by
  refine ⟨?_, ?_, ?_, ?_, by decide⟩ <;> apply minimum <;> decide +kernel

end Star

namespace P3

/-- A has two occurrences of each key. The two edge cuts give `(AB)C` and
`A(BC)`. In both cases the last remaining field is C's grouping value. -/
def plans : List Bill :=
  let a := leaf [0, 0, 1, 1]
  finish extend (branch extend a square) square ++
  finish extend a (branch bridge square square)

theorem paid_gap :
    IsLeast (costs plans paid unrestricted) 20 ∧ IsLeast (costs plans paid flat) 24 ∧
    IsLeast (costs plans paid direct) 40 ∧ (20 : ℕ) < 24 := by
  refine ⟨?_, ?_, ?_, by decide⟩ <;> apply minimum <;> decide +kernel

end P3

end Z76

end JoinOrderNext.Wave14.GroupBy
