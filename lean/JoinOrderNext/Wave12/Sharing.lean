import JoinOrder.Model
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Two-target path sharing and directional broadcast costs

The fold is a local accounting inequality on the two affected ancestor chains.
The finite witnesses optimize over interval parses and over keyed star schedules,
respectively, with free leaves and root-inclusive work.
-/

namespace JoinOrder.Wave12.Sharing

/-! ## Folding a paid pair into the opposite tree -/

/-- Old charges on one ancestry chain, after adjoining a contiguous segment. -/
def extended (chain gain : List ℚ) : ℚ :=
  (chain.map (· * gain.prod)).sum

private theorem extended_le {chain gain : List ℚ} (hc : ∀ c ∈ chain, 0 ≤ c)
    (hg : ∀ m ∈ gain, 0 ≤ m ∧ m ≤ 1) : extended chain gain ≤ chain.sum := by
  have hp : gain.prod ≤ 1 := by
    simpa using List.prod_map_le_prod_map₀ (s := gain) id (fun _ => 1)
      (fun m h => (hg m h).1) (fun m h => (hg m h).2)
  simpa [extended] using List.sum_le_sum (l := chain) (f := (· * gain.prod)) (g := id)
    (fun c h => mul_le_of_le_one_right (hc c h) hp)

/-- `paid` includes the shared cherry `X ∪ Y` exactly once. In the opposite tree,
the chain from `X` gains `Y`, the chain from `Y` gains `L`, and their unshared
LCA disappears. The saving is strict even with empty chains or unit multipliers. -/
theorem fold_strict (paid : ℚ) {left right addY addL : List ℚ} {lca : ℚ}
    (hl : ∀ c ∈ left, 0 ≤ c) (hr : ∀ c ∈ right, 0 ≤ c)
    (hy : ∀ m ∈ addY, 0 ≤ m ∧ m ≤ 1) (hL : ∀ m ∈ addL, 0 ≤ m ∧ m ≤ 1)
    (hp : 0 < lca) :
    paid + extended left addY + extended right addL < paid + left.sum + right.sum + lca :=
  lt_of_le_of_lt (add_le_add (add_le_add le_rfl (extended_le hl hy)) (extended_le hr hL))
    (lt_add_of_pos_right _ hp)

/-! ## Nested targets `[0,6)` and `[2,4)` -/

namespace Nested

/-- A binary parse of `n + 1` consecutive atoms starting at `i`, with `n` joins.
At a split `k`, the left child has `k + 1` atoms. Every interior cut is allowed. -/
inductive Work (price : ℕ → ℕ → ℚ) : ℕ → ℕ → ℚ → Prop
  | atom (i : ℕ) : Work price i 0 0
  | join {i n : ℕ} (k : Fin (n + 1)) {u v : ℚ} :
      Work price i k.val u → Work price (i + k.val + 1) (n - k.val) v →
      Work price i (n + 1) (u + v + price i (i + n + 2))

private def best (price : ℕ → ℕ → ℚ) (i n : ℕ) : ℚ :=
  match n with
  | 0 => 0
  | n + 1 =>
    Finset.univ.inf' Finset.univ_nonempty fun k : Fin (n + 1) =>
      best price i k.val + best price (i + k.val + 1) (n - k.val) + price i (i + n + 2)
termination_by n
decreasing_by all_goals omega

private theorem best_least (price : ℕ → ℕ → ℚ) (i n : ℕ) :
    IsLeast {x | Work price i n x} (best price i n) := by
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    cases n with
    | zero =>
      rw [best]
      refine ⟨.atom i, ?_⟩
      rintro x (h : Work price i 0 x)
      cases h; exact le_rfl
    | succ n =>
      rw [best]
      let fee (k : Fin (n + 1)) :=
        best price i k.val + best price (i + k.val + 1) (n - k.val) + price i (i + n + 2)
      have left (k : Fin (n + 1)) := ih k.val k.isLt i
      have right (k : Fin (n + 1)) := ih (n - k.val) (by omega) (i + k.val + 1)
      constructor
      · obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fee
        rw [hk]
        exact .join k (left k).1 (right k).1
      · rintro x (h : Work price i (n + 1) x)
        cases h with
        | join k hu hv =>
          exact le_trans (Finset.inf'_le fee (Finset.mem_univ k))
            (add_le_add (add_le_add ((left k).2 hu) ((right k).2 hv)) le_rfl)

/-- Product of original bases and induced edge factors on `[i,j)`. -/
def card (i j : ℕ) : ℚ :=
  let bases : List ℚ := [2, 24, 1, 1, 24, 2]
  let factors : List ℚ := [1, 1/4, 1/2, 1/4, 1]
  ((bases.drop i).take (j - i)).prod * ((factors.drop i).take (j - i - 1)).prod

/-- Contracting `[2,4)` removes precisely the knot `3` from the outer path. -/
def outerPrice (full : Bool) (i j : ℕ) : ℚ :=
  let knot (k : ℕ) := if full && decide (2 < k) then k + 1 else k
  card (knot i) (knot j)

/-- Add one inner join to the outer work: either a shared atom (`full`, five
outer atoms) or a separate inner target (six outer atoms). In the latter bill
the outer parse receives no credit for coincident supports. -/
def bills (full : Bool) : Set ℚ :=
  {z | ∃ x, Work (outerPrice full) 0 (if full then 4 else 5) x ∧ card 2 4 + x = z}

private theorem bill_least (full : Bool) (z : ℚ)
    (hz : card 2 4 + best (outerPrice full) 0 (if full then 4 else 5) = z) :
    IsLeast (bills full) z := by
  subst z
  have h := best_least (outerPrice full) 0 (if full then 4 else 5)
  refine ⟨⟨_, h.1, rfl⟩, ?_⟩
  rintro _ ⟨_, hx, rfl⟩
  exact add_le_add le_rfl (h.2 hx)

/-- The overlap strictly contracts in both directions. Its only two segmentations
nevertheless favor keeping the two atoms separate. -/
theorem p6_gap :
    card 2 4 < card 2 3 ∧ card 2 4 < card 3 4 ∧
    IsLeast (bills false) (217/2) ∧ IsLeast (bills true) (235/2) ∧ (217/2 : ℚ) < 235/2 := by
  refine ⟨?_, ?_, bill_least false _ ?_, bill_least true _ ?_, ?_⟩ <;> decide +kernel

end Nested

/-! ## Directional broadcast on a two-spoke star -/

namespace Broadcast

/-- The two spokes are also the distinct crossing keys. Each leaf holds its own key. -/
inductive Spoke
  | two | four
  deriving DecidableEq

def Spoke.size : Spoke → ℚ
  | .two => 2
  | .four => 4

def Spoke.other : Spoke → Spoke
  | .two => .four
  | .four => .two

inductive Op
  | shuffle | sendHub | sendLeaf

/-- Both broadcast directions are legal in a tie, even under the smaller-side rule. -/
def allowed (small : Bool) (x : ℚ) (i : Spoke) : Op → Bool
  | .shuffle => true
  | .sendHub => !small || decide (x ≤ i.size)
  | .sendLeaf => !small || decide (i.size ≤ x)

/-- Return the surviving key and the full join charge. All rates and edge factors
are one. A shuffle moves only the hub side, and only on a key mismatch. -/
def step (x : ℚ) (key i : Spoke) (op : Op) : Spoke × ℚ :=
  let (next, moved) : Spoke × ℚ := match op with
    | .shuffle => (i, if key = i then 0 else x)
    | .sendHub => (i, x)
    | .sendLeaf => (key, i.size)
  (next, moved + x * i.size)

/-- The hub starts at size one, keyed to the four. The order is determined by
the first spoke: the two leaves cannot join each other. -/
def cost (i : Spoke) (a b : Op) : ℚ :=
  let (key, fee) := step 1 .four i a
  fee + (step i.size key i.other b).2

def bills (small : Bool) : Set ℚ :=
  {z | ∃ i a b, allowed small 1 i a = true ∧ allowed small i.size i.other b = true ∧
    cost i a b = z}

/-- Sending the size-two leaf to the size-one hub preserves key four for a final
shuffle with no movement. Both lower bounds cover all nine operator pairs per order. -/
theorem directional_gap :
    IsLeast (bills false) 12 ∧ IsLeast (bills true) 13 ∧ (12 : ℚ) < 13 := by
  refine ⟨⟨⟨.two, .sendLeaf, .shuffle, by decide +kernel⟩, ?_⟩,
    ⟨⟨.two, .shuffle, .shuffle, by decide +kernel⟩, ?_⟩, by decide +kernel⟩
  all_goals
    rintro _ ⟨i, a, b, ha, hb, rfl⟩
    revert ha hb
    cases i <;> cases a <;> cases b <;> decide +kernel

end Broadcast

end JoinOrder.Wave12.Sharing
