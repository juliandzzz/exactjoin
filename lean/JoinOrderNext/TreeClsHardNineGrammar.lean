import JoinOrderNext.TreeClsHardNineChart

/-! Maximum-touch grammar on actual support masks. The grammar generates logs of
internal node supports in execution order; scores are additive over concatenation.
No optimization, rank pruning or cherry constraint is built into the productions. -/

namespace JoinOrder.TreeClsHard.Nine

open QueryGraph FinMask

/-- One internal node, recorded independently of child orientation. -/
structure Event where
  support : ℕ
  cherry : Bool
  deriving DecidableEq

def event (a b : ℕ) : Event := ⟨a ||| b, single a && single b⟩

def logOf : JoinTree V → List Event
  | .leaf _ => []
  | .join l r => logOf l ++ logOf r ++ [event (mask l.leafSet) (mask r.leafSet)]

def score : List Event → Score
  | [] => ⟨0, 0⟩
  | e :: es => (Score.mk (if e.cherry then 1 else 0) (charge e.support)).plus (score es)

theorem score_append (x y : List Event) : score (x ++ y) = (score x).plus (score y) := by
  induction x with
  | nil => simp [score, Score.plus]
  | cons _ _ ih => simp [score, ih, Score.plus, Nat.add_assoc]

/-- The mask log counts precisely the source cherries and all source charges,
including the root. This applies to every valid tree, independently of MT. -/
theorem log_score (t : JoinTree V) (hn : t.leaves.Nodup) (hc : NoCrossProducts problem t) :
    (score (logOf t)).h = (cherries t).length ∧
    ((score (logOf t)).c : ℚ) = 64 * COut problem t := by
  rw [← profile_cherries]
  induction t with
  | leaf => simp [score, logOf, profile, Profile.leaf]
  | join l r ihl ihr =>
    rw [JoinTree.leaves_join, List.nodup_append] at hn
    obtain ⟨_,hl,hr⟩ := hc
    obtain ⟨lh,lc⟩ := ihl hn.1 hl
    obtain ⟨rh,rc⟩ := ihr hn.2.1 hr
    simp only [logOf, score_append, score, event, Score.plus, Nat.add_zero, lh, rh,
      single_profile l hn.1 hl, single_profile r hn.2.1 hr, profile, Profile.join,
      Nat.cast_add, lc, rc, ← mask_union, charge_eq, COut_join, true_and]
    ring

/-- Prepared terminal component, uncollapsed real sites, compressed supports at
boundary edges, and active pendants. The latter encode both cutoff and terminal bit. -/
structure State where
  p : ℕ
  a : ℕ
  d : List ℕ
  y : ℕ
  deriving DecidableEq

def realSites : List V := [1, 2, 3]
def pendants : List V := [8, 6, 7, 4, 5]

/-- Nondecreasing singleton multipliers `bᵢ fᵢ`, vertex order for ties. -/
theorem pendant_order : pendants.Pairwise (fun i j =>
    base i * denom j < base j * denom i ∨
    base i * denom j = base j * denom i ∧ i < j) := by decide +kernel

theorem site_partition :
    TreeClsGraph.coreVerts graph = insert 0 realSites.toFinset ∧
    pendants.toFinset = Finset.univ \ TreeClsGraph.coreVerts graph ∧
    realSites.Nodup ∧ pendants.Nodup := by
  rw [core_vertices]; decide +kernel

def start : State := ⟨bit (0 : V), encode realSites, [], encode pendants⟩

def cone (i : V) : ℕ := [511, 238, 68, 136, 16, 32, 64, 128, 256][i.val]'i.isLt

theorem cone_spec : ∀ i j : V, (cone i).testBit j.val = true ↔
    ∃ k : Fin 9, parent^[k.val] j = i := by decide +kernel

def State.total (s : State) : ℕ := s.p ||| s.a ||| s.d.sum ||| s.y

/-- Charge successive prefixes, not just the final support. -/
def appendPendants (p y : ℕ) : List V → List Event
  | [] => []
  | i :: is =>
    if y.testBit i.val then
      event p (bit i) :: appendPendants (p ||| bit i) y is
    else appendPendants p y is

inductive Rule where
  | stop (tail : List Event)
  | one (z : State) (tail : List Event)
  | two (postponed : Option V) (first second : State) (tail : List Event)
  deriving DecidableEq

/-- C prepares X on the singleton i, then executes Z with a fresh dummy.
P executes Z before X, using the prepared prefix at the new terminal. Exclude
P only when the original state has nothing besides the terminal and this group. -/
def realRules (s : State) (low high : ℕ) (tail : List Event) (i : V) : List Rule :=
  let ad := s.a &&& cone i
  let yd := low &&& cone i
  let dd := s.d.filter fun m => m &&& cone i != 0
  let dz := s.d.filter fun m => m &&& cone i == 0
  let group := ad ||| yd ||| dd.sum
  let outside := s.a ^^^ ad
  let leaves := low ^^^ yd
  let collapse := Rule.two none ⟨bit i, ad ^^^ bit i, dd, yd⟩
    ⟨s.p, outside, List.orderedInsert (· ≤ ·) group dz, leaves⟩ tail
  let postpone := Rule.two (some i) ⟨s.p, outside, dz, leaves⟩
    ⟨s.total ^^^ high ^^^ group, ad, dd, yd⟩ tail
  if s.total ^^^ s.p ^^^ group = 0 then [collapse] else [collapse, postpone]

/-- P at a dummy is a single attachment after executing Z. -/
def splitRules (s : State) (low : ℕ) : List Rule :=
  let high := s.y ^^^ low
  let pre := s.total ^^^ high
  let tail := appendPendants pre high pendants
  let active := realSites.filter fun v => s.a.testBit v.val
  active.flatMap (realRules s low high tail) ++
    s.d.map fun g => Rule.one ⟨s.p, s.a, s.d.erase g, low⟩ (event (pre ^^^ g) g :: tail)

def rules (s : State) : List Rule :=
  if s.a = 0 ∧ s.d = [] then [.stop (appendPendants s.p s.y pendants)]
  else if s.a = 0 ∧ s.d.length = 1 ∧ s.y = 0 then [.stop [event s.p s.d.sum]]
  else
    let cuts := pendants.scanl (fun m i => m ||| bit i) 0
    ((cuts.map fun m => s.y &&& m).eraseDups).flatMap (splitRules s)

/-- Optional extra guard on postponing a real site. A binary rule tagged `none` is C,
`some i` is P at i. One-child rules are the P-at-dummy attachment. -/
inductive Derivation (permit : State → V → Prop) : State → List Event → Prop where
  | stop {s e} : .stop e ∈ rules s → Derivation permit s e
  | one {s z e x} : .one z e ∈ rules s → Derivation permit z x → Derivation permit s (x ++ e)
  | two {s i u v e x y} : .two i u v e ∈ rules s →
      (∀ j, i = some j → permit s j) →
      Derivation permit u x → Derivation permit v y → Derivation permit s (x ++ y ++ e)

/-- The mask oracle: no additional rank or direct-chain guard. -/
abbrev MT := Derivation (fun _ _ => True)

/-- Stricter variant: some item in the original state lies outside the cone. -/
def outsideCone (s : State) (i : V) : Prop :=
  (s.total ^^^ s.p) &&& cone i ≠ (s.total ^^^ s.p)

abbrev StrictMT := Derivation outsideCone

theorem optimum_guarded (permit : State → V → Prop)
    (p₂ : permit start 2) (p₁ : permit ⟨1, 10, [], 432⟩ 1) :
    Derivation permit start (logOf optimum) := by
  refine Derivation.two (i := some 2) (u := ⟨1, 10, [], 432⟩) (v := ⟨443, 4, [], 64⟩)
    (e := [])
    (x := [⟨257, true⟩, ⟨259, false⟩, ⟨267, false⟩, ⟨395, false⟩, ⟨411, false⟩, ⟨443, false⟩])
    (y := [⟨447, false⟩, ⟨511, false⟩]) (by decide +kernel) (by simpa using p₂) ?_ ?_
  · refine Derivation.two (i := some 1) (u := ⟨1, 0, [], 256⟩) (v := ⟨257, 10, [], 0⟩)
      (e := [⟨395, false⟩, ⟨411, false⟩, ⟨443, false⟩]) (x := [⟨257, true⟩])
      (y := [⟨259, false⟩, ⟨267, false⟩]) (by decide +kernel) (by simpa using p₁) ?_ ?_
    · exact Derivation.stop (by decide +kernel)
    · refine Derivation.two (i := none) (u := ⟨8, 0, [], 0⟩) (v := ⟨257, 2, [8], 0⟩)
        (e := []) (x := [])
        (y := [⟨259, false⟩, ⟨267, false⟩]) (by decide +kernel) (by simp) ?_ ?_
      · exact Derivation.stop (by decide +kernel)
      · refine Derivation.one (z := ⟨257, 2, [], 0⟩) (e := [⟨267, false⟩])
          (x := [⟨259, false⟩]) (by decide +kernel) ?_
        refine Derivation.two (i := none) (u := ⟨2, 0, [], 0⟩) (v := ⟨257, 0, [2], 0⟩)
          (e := []) (x := [])
          (y := [⟨259, false⟩]) (by decide +kernel) (by simp) ?_ ?_
        · exact Derivation.stop (by decide +kernel)
        · exact Derivation.stop (by decide +kernel)
  · refine Derivation.two (i := none) (u := ⟨4, 0, [], 0⟩) (v := ⟨443, 0, [4], 0⟩)
      (e := [⟨511, false⟩]) (x := [])
      (y := [⟨447, false⟩]) (by decide +kernel) (by simp) ?_ ?_
    · exact Derivation.stop (by decide +kernel)
    · exact Derivation.stop (by decide +kernel)

theorem optimum_derivation : MT start (logOf optimum) :=
  optimum_guarded _ trivial trivial

theorem optimum_strict : StrictMT start (logOf optimum) :=
  optimum_guarded _ (by unfold outsideCone; decide +kernel) (by unfold outsideCone; decide +kernel)

/-- Only C and P at dummies are needed, so every real-site guard is admissible. -/
theorem mtWitness_guarded (permit : State → V → Prop) :
    Derivation permit start (logOf mtWitness) := by
  refine Derivation.two (i := none) (u := ⟨4, 0, [], 64⟩) (v := ⟨1, 10, [68], 432⟩)
    (e := []) (x := [⟨68, true⟩])
    (y := [⟨136, true⟩, ⟨34, true⟩, ⟨257, true⟩, ⟨291, false⟩, ⟨307, false⟩,
        ⟨443, false⟩, ⟨511, false⟩])
    (by decide +kernel) (by simp) ?_ ?_
  · exact Derivation.stop (by decide +kernel)
  · refine Derivation.two (i := none) (u := ⟨8, 0, [], 128⟩) (v := ⟨1, 2, [68, 136], 304⟩)
      (e := []) (x := [⟨136, true⟩])
      (y := [⟨34, true⟩, ⟨257, true⟩, ⟨291, false⟩, ⟨307, false⟩,
        ⟨443, false⟩, ⟨511, false⟩])
      (by decide +kernel) (by simp) ?_ ?_
    · exact Derivation.stop (by decide +kernel)
    · refine Derivation.one (z := ⟨1, 2, [136], 304⟩) (e := [⟨511, false⟩])
        (x := [⟨34, true⟩, ⟨257, true⟩, ⟨291, false⟩, ⟨307, false⟩,
        ⟨443, false⟩])
        (by decide +kernel) ?_
      refine Derivation.one (z := ⟨1, 2, [], 304⟩) (e := [⟨443, false⟩])
        (x := [⟨34, true⟩, ⟨257, true⟩, ⟨291, false⟩, ⟨307, false⟩]) (by decide +kernel) ?_
      refine Derivation.two (i := none) (u := ⟨2, 0, [], 32⟩) (v := ⟨1, 0, [34], 272⟩)
        (e := []) (x := [⟨34, true⟩])
        (y := [⟨257, true⟩, ⟨291, false⟩, ⟨307, false⟩]) (by decide +kernel) (by simp) ?_ ?_
      · exact Derivation.stop (by decide +kernel)
      · refine Derivation.one (z := ⟨1, 0, [], 256⟩) (e := [⟨291, false⟩, ⟨307, false⟩])
          (x := [⟨257, true⟩]) (by decide +kernel) ?_
        exact Derivation.stop (by decide +kernel)

theorem mtWitness_derivation : MT start (logOf mtWitness) := mtWitness_guarded _

theorem mtWitness_strict : StrictMT start (logOf mtWitness) := mtWitness_guarded _

end JoinOrder.TreeClsHard.Nine
