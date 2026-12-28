module

public import Mathlib.Data.Nat.Basic

@[expose] public section

/-!
Closed uniform subcubic tensor trees in edge-cut coordinates. A limb has
one distinguished parent bond and zero or more holes (other cut bonds).
At each vertex keep the cyclic order starting just after its parent. There
are no vertex labels or weights to track: all local sizes are powers of d.

Deleting a joining bond splits a directed fragment into a context and the
limb filling its distinguished hole. Conversely such a substitution joins
two disjoint pieces along exactly that bond. Thus the split in `Plan.join`
may be at *any* depth, not just at the top vertex. It permits temporary
fragments with arbitrarily many cut bonds.
-/

namespace JoinOrder.SubcubicTTN

inductive Limb where
  | hole
  | tip
  | path (t : Limb)
  | fork (s t : Limb)
  deriving DecidableEq, Repr

def Limb.holes : Limb → ℕ
  | .hole => 1
  | .tip => 0
  | .path t => t.holes
  | .fork s t => s.holes + t.holes

def Limb.nodes : Limb → ℕ
  | .hole => 0
  | .tip => 1
  | .path t => t.nodes + 1
  | .fork s t => s.nodes + t.nodes + 1

/-- Strahler merge: equal ranks promote, unequal ones take the maximum. -/
def reg (x y : ℕ) : ℕ := if x = y then x + 1 else max x y

theorem reg_comm (x y : ℕ) : reg x y = reg y x := by
  unfold reg; split_ifs <;> omega

def Limb.rank : Limb → ℕ
  | .hole | .tip => 0
  | .path t => t.rank
  | .fork s t => reg s.rank t.rank

/-- A path to a distinguished socket with an arbitrary off-path fragment at each fork. -/
inductive Ctx where
  | here
  | path (c : Ctx)
  | left (c : Ctx) (t : Limb)
  | right (s : Limb) (c : Ctx)

def Ctx.fill : Ctx → Limb → Limb
  | .here, t => t
  | .path c, t => .path (c.fill t)
  | .left c s, t => .fork (c.fill t) s
  | .right s c, t => .fork s (c.fill t)

theorem Ctx.holes_fill (c : Ctx) (t : Limb) :
    (c.fill t).holes = (c.fill .tip).holes + t.holes := by
  induction c <;> simp only [fill, Limb.holes, *] <;> omega

/-- Materialize inputs and output, choosing the cheaper order of evaluation. -/
def peak (x y z p q : ℕ) : ℕ :=
  max (x + y + z) (min (max p (x + q)) (max q (y + p)))

/-- a,b count non-parent ports before the contraction. Two bonds disappear. -/
def merge (d a b p q : ℕ) : ℕ :=
  peak (d^(a+1)) (d^(b+1)) (d^(a+b)) p q

/-- The parent is an extra boundary edge, not a child socket. -/
def Limb.size (d : ℕ) (s : Limb) : ℕ := d^(s.holes+1)

theorem merge_fill (d p q : ℕ) (c : Ctx) (t : Limb) :
    merge d (c.fill .hole).holes t.holes p q =
      peak ((c.fill .hole).size d) (t.size d) ((c.fill t).size d) p q := by
  have he : (c.fill .hole).holes + t.holes = (c.fill t).holes + 1 := by
    rw [c.holes_fill, c.holes_fill t, Limb.holes]; omega
  rw [merge, he]; rfl

/-- Connected contraction plans for a proper directed fragment, indexed by peak. -/
inductive Plan (d : ℕ) : Limb → ℕ → Prop
  | tip : Plan d .tip d
  | path : Plan d (.path .hole) (d^2)
  | fork : Plan d (.fork .hole .hole) (d^3)
  | join {c : Ctx} {t : Limb} {p q : ℕ} :
      Plan d (c.fill .hole) p → Plan d t q →
      Plan d (c.fill t) (merge d (c.fill .hole).holes t.holes p q)

end JoinOrder.SubcubicTTN
