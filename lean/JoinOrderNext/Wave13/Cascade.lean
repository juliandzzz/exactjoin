import JoinOrder.Model

/-!
# Selective semijoins and cascading versus snapshot senders on short paths

The Z74 instances have unit build and probe prices. Row identity is by occurrence:
equal keys contribute separately to joins, while a pass keeps a receiver occurrence
once if any sender matches. Each connected binary split cuts one path edge, so
we can use the two and five interval bracketings, respectively. Swapping children
does not change any charged support. Leaves are free and the root is charged.
-/

namespace JoinOrder.Wave13.Cascade

/-- Keys toward the left and right; the exterior key at each endpoint is unused. -/
abbrev Row := ℕ × ℕ
abbrev Table := List Row

variable {D A P : Type}

/-- Charge both scans before replacing the receiver. The sender may be a snapshot. -/
def semijoin (sender receiver : Table) (sendKey recvKey : Row → ℕ)
    (replace : Table → D) : ℕ × D :=
  (sender.length + receiver.length,
    replace (receiver.filter fun r => sender.any fun s => sendKey s == recvKey r))

def degree (t : Table) (key : Row → ℕ) (k : ℕ) : ℕ :=
  (t.filter fun r => key r == k).length

def join2 (a b : Table) : ℕ :=
  (b.map fun x => degree a Prod.snd x.1).sum

/-- Conditional on the middle row, endpoint choices are independent. -/
def join3 (a b c : Table) : ℕ :=
  (b.map fun x => degree a Prod.snd x.1 * degree c Prod.fst x.2).sum

/-- Sum over matching middle rows, with all their endpoint extensions. -/
def join4 (a b c d : Table) : ℕ :=
  (c.map fun y => degree d Prod.fst y.2 *
    (b.map fun x => if x.2 == y.1 then degree a Prod.snd x.1 else 0).sum).sum

/-- A database, directed passes, and a final binary phase. -/
structure Game (D A P : Type) where
  start : D
  fire : D → A → ℕ × D
  binary : D → P → ℕ

def Game.cost (g : Game D A P) : D → List A → P → ℕ
  | db, [], p => g.binary db p
  | db, a :: tail, p =>
    let step := g.fire db a
    step.1 + g.cost step.2 tail p

def Game.bills (g : Game D A P) (allowed : List A → Prop) : Set ℕ :=
  {z | ∃ l p, allowed l ∧ g.cost g.start l p = z}

/-- A certificate lists databases and lower bounds on the remaining cost.
Every binary plan must pay the bound. Every pass either pays it outright or
leads to a listed database with enough residual bound. This even covers
arbitrarily many repeated passes; inert passes can use the very same entry. -/
private theorem Game.lower [DecidableEq D] (g : Game D A P) (cert : List (D × ℕ))
    (stop : ∀ p, cert.all (fun s => decide (s.2 ≤ g.binary s.1 p)) = true)
    (move : ∀ a, cert.all (fun s =>
      let step := g.fire s.1 a
      decide (s.2 ≤ step.1) || cert.any (fun t =>
        decide (step.2 = t.1 ∧ s.2 ≤ step.1 + t.2))) = true)
    {db : D} {n : ℕ} (hm : (db, n) ∈ cert) (l : List A) (p : P) :
    n ≤ g.cost db l p := by
  induction l generalizing db n with
  | nil => exact of_decide_eq_true (List.all_eq_true.mp (stop p) (db, n) hm)
  | cons a l ih =>
    have h := List.all_eq_true.mp (move a) (db, n) hm
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    rw [cost]
    rcases h with hf | ⟨⟨next, k⟩, hmem, heq, hk⟩
    · exact hf.trans (Nat.le_add_right _ _)
    · change (g.fire db a).2 = next at heq
      rw [heq]
      exact hk.trans (Nat.add_le_add_left (ih hmem) _)

namespace P3

structure DB where
  l : Table
  b : Table
  r : Table
  deriving DecidableEq

def input : DB where
  l := List.replicate 10 (0, 0) ++ [(1, 1)]
  b := List.replicate 10 (0, 2) ++ [(1, 1), (2, 0)]
  r := List.replicate 100 (0, 0) ++ [(1, 1)]

inductive Arc
  | lToB | bToL | rToB | bToR
  deriving DecidableEq

def fire (x : DB) : Arc → ℕ × DB
  | .lToB => semijoin x.l x.b Prod.snd Prod.fst (fun b => {x with b})
  | .bToL => semijoin x.b x.l Prod.fst Prod.snd (fun l => {x with l})
  | .rToB => semijoin x.r x.b Prod.fst Prod.snd (fun b => {x with b})
  | .bToR => semijoin x.b x.r Prod.snd Prod.fst (fun r => {x with r})

inductive Plan
  | lbFirst | brFirst

def binary (x : DB) (p : Plan) : ℕ :=
  join3 x.l x.b x.r + match p with
  | .lbFirst => join2 x.l x.b
  | .brFirst => join2 x.b x.r

def game : Game DB Arc Plan := ⟨input, fire, binary⟩

/-- Endpoint roots force both orders. At B, either leaf may go first in
each of the two phases, independently. -/
inductive TwoPass
  | atL | atB (leftUp leftDown : Bool) | atR
  deriving DecidableEq

def TwoPass.order : TwoPass → List Arc
  | .atL => [.rToB, .bToL, .lToB, .bToR]
  | .atB up down =>
    (if up then [.lToB, .rToB] else [.rToB, .lToB]) ++ (if down then [.bToL, .bToR] else [.bToR, .bToL])
  | .atR => [.lToB, .bToR, .rToB, .bToL]

def full (l : List Arc) : Prop := ∃ r : TwoPass, l = r.order

/-- Both first joins are optimal without passes. -/
theorem direct_tie (p : Plan) : game.cost input [] p = 102 := by
  cases p <;> decide +kernel

/-- Both binary plans remain tied after full reduction, but only R is an optimal root. -/
theorem full_optima (r : TwoPass) (p : Plan) :
    161 ≤ game.cost input r.order p ∧ (game.cost input r.order p = 161 ↔ r = .atR) := by
  cases r with
  | atL | atR => cases p <;> decide +kernel
  | atB u d => cases u <;> cases d <;> cases p <;> decide +kernel

private theorem lower : ∀ l p, 25 ≤ game.cost input l p := by
  refine game.lower [(input, 25), ((fire input .lToB).2, 2)] ?_ ?_ List.mem_cons_self
  · intro p; cases p <;> decide +kernel
  · intro a; cases a <;> decide +kernel

end P3

open P3 in
/-- One pass is jointly optimal; even the cheapest mandatory reduction is
more expensive than the best direct plan. -/
theorem p3_gap :
    IsLeast (game.bills (fun l => l.length = 1)) 25 ∧
    IsLeast (game.bills List.Nodup) 25 ∧
    IsLeast (game.bills (· = [])) 102 ∧
    IsLeast (game.bills full) 161 ∧ (25 : ℕ) < 102 ∧ (102 : ℕ) < 161 := by
  refine ⟨?_, ?_, ?_, ?_, by decide, by decide⟩
  · refine ⟨⟨[.lToB], .brFirst, rfl, by decide +kernel⟩, ?_⟩
    rintro _ ⟨l, p, _, rfl⟩; exact lower l p
  · refine ⟨⟨[.lToB], .brFirst, by decide, by decide +kernel⟩, ?_⟩
    rintro _ ⟨l, p, _, rfl⟩; exact lower l p
  · refine ⟨⟨[], .lbFirst, rfl, direct_tie _⟩, ?_⟩
    rintro _ ⟨_, p, rfl, rfl⟩; exact (direct_tie p).ge
  · refine ⟨⟨_, .brFirst, ⟨.atR, rfl⟩, (full_optima .atR _).2.mpr rfl⟩, ?_⟩
    rintro _ ⟨_, p, ⟨r, rfl⟩, rfl⟩; exact (full_optima r p).1

namespace P4

structure DB where
  a : Table
  b : Table
  c : Table
  d : Table
  deriving DecidableEq

def input : DB :=
  let middle := List.replicate 10 (0, 0) ++ [(2, 2), (1, 1)]
  ⟨List.replicate 10 (0, 0) ++ [(1, 1)], middle, middle,
    List.replicate 100 (2, 2) ++ [(1, 1)]⟩

inductive Arc
  | aToB | bToA | bToC | cToB | cToD | dToC
  deriving DecidableEq

inductive Mode
  | cascade | snapshot

/-- Only the sender changes interpretation, for both membership and scan cost. -/
def fire (mode : Mode) (x : DB) (a : Arc) : ℕ × DB :=
  let s := match mode with
    | .cascade => x
    | .snapshot => input
  match a with
  | .aToB => semijoin s.a x.b Prod.snd Prod.fst (fun b => {x with b})
  | .bToA => semijoin s.b x.a Prod.fst Prod.snd (fun a => {x with a})
  | .bToC => semijoin s.b x.c Prod.snd Prod.fst (fun c => {x with c})
  | .cToB => semijoin s.c x.b Prod.fst Prod.snd (fun b => {x with b})
  | .cToD => semijoin s.c x.d Prod.snd Prod.fst (fun d => {x with d})
  | .dToC => semijoin s.d x.c Prod.fst Prod.snd (fun c => {x with c})

/-- Root split at CD, BC or AB; each three-relation side has two splits. -/
inductive Plan
  | abcAB | abcBC | pairs | bcdBC | bcdCD
  deriving DecidableEq

def binary (x : DB) (p : Plan) : ℕ :=
  join4 x.a x.b x.c x.d + match p with
  | .abcAB => join3 x.a x.b x.c + join2 x.a x.b
  | .abcBC => join3 x.a x.b x.c + join2 x.b x.c
  | .pairs => join2 x.a x.b + join2 x.c x.d
  | .bcdBC => join3 x.b x.c x.d + join2 x.b x.c
  | .bcdCD => join3 x.b x.c x.d + join2 x.c x.d

def game (mode : Mode) : Game DB Arc Plan := ⟨input, fire mode, binary⟩

/-- The middle split and A|(B|(CD)) tie; the other three bracketings cost more. -/
theorem direct_optima (p : Plan) :
    203 ≤ binary input p ∧ (binary input p = 203 ↔ p = .pairs ∨ p = .bcdCD) := by
  cases p <;> decide +kernel

private theorem cascade_lower : ∀ l p, 49 ≤ (game .cascade).cost input l p := by
  let left := (fire .cascade input .aToB).2
  refine (game .cascade).lower
    [(input, 49), (left, 26), ((fire .cascade left .bToC).2, 3)] ?_ ?_ List.mem_cons_self
  · intro p; cases p <;> decide +kernel
  · intro a; cases a <;> decide +kernel

private theorem snapshot_lower : ∀ l p, 117 ≤ (game .snapshot).cost input l p := by
  refine (game .snapshot).lower
    [(input, 117), ((fire .snapshot input .aToB).2, 94), ((fire .snapshot input .dToC).2, 4)]
    ?_ ?_ List.mem_cons_self
  · intro p; cases p <;> decide +kernel
  · intro a; cases a <;> decide +kernel

end P4

open P4 in
/-- Only the cascade can pass the deletion of key 2 along from B to C. -/
theorem p4_gap :
    IsLeast ((game .cascade).bills List.Nodup) 49 ∧
    IsLeast ((game .snapshot).bills List.Nodup) 117 ∧
    IsLeast ((game .cascade).bills (· = [])) 203 ∧
    (49 : ℕ) < 117 ∧ (117 : ℕ) < 203 := by
  refine ⟨?_, ?_, ?_, by decide, by decide⟩
  · refine ⟨⟨[.aToB, .bToC], .bcdCD, by decide, by decide +kernel⟩, ?_⟩
    rintro _ ⟨l, p, _, rfl⟩; exact cascade_lower l p
  · refine ⟨⟨[.dToC], .abcBC, by decide, by decide +kernel⟩, ?_⟩
    rintro _ ⟨l, p, _, rfl⟩; exact snapshot_lower l p
  · refine ⟨⟨[], .pairs, rfl, (direct_optima .pairs).2.mpr (.inl rfl)⟩, ?_⟩
    rintro _ ⟨_, p, rfl, rfl⟩; exact (direct_optima p).1

end JoinOrder.Wave13.Cascade
