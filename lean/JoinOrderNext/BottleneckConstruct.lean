import JoinOrderNext.BottleneckGadget
import JoinOrderNext.BottleneckSchedule

/-! Realize the five schedule moves by joins on the two gadget trees. -/

namespace JoinOrder.Bottleneck.X3C

open Finset TreeData

variable {m r : ℕ} {I : X3C m r} {path : Bool} {S : Finset (Fin m)}
  {T : Finset (Slot m)} {g : Bool}

/-- The gate and payment bits each select both vertices of a pair. Setting
`withHub` to false gives the same representation for a private operand. -/
private def nodes (withHub : Bool) (S : Finset (Fin m)) (T : Finset (Slot m)) (g : Bool) :
    Finset (Vertex m) :=
  univ.filter fun x => (match x with
    | .inl _ => withHub
    | .inr (.inl a) => decide (a ∈ S)
    | .inr (.inr (.inl (e, _))) => decide (e ∈ T)
    | .inr (.inr (.inr _)) => g) = true

private theorem add_leaf {A : Finset (Vertex m)} {x : Vertex m} {n : ℤ}
    (h : (I.gadget path).Block x A n) (root : parent path x = hub)
    (y : Vertex m) (fresh : y ∉ A) (adj : parent path y ∈ A)
    (cap : n + I.inc y + (I.base x - I.inc x) ≤ 0) :
    (I.gadget path).Block x (insert y A) (n + I.inc y) := by
  rw [← union_singleton]
  refine h.merge (.leaf _ _) (disjoint_singleton_right.mpr fresh) adj ?_ cap
  have hy : y ≠ hub := by rintro rfl; exact fresh adj
  refine h.top.imp_right fun hp hmem => ?_
  rcases mem_union.mp hmem with ha | hs
  · exact hp ha
  · exact hy ((mem_singleton.mp hs).symm.trans root)

/-- Public and private payments use the same two joins. Only the top charge
correction changes: zero at the hub, the bank credit on a private arm. -/
private theorem add_pair {b : Bool} {x : Vertex m} {n : ℤ}
    (h : (I.gadget path).Block x (nodes b S T g) n) (root : parent path x = hub)
    (e : Slot m) (fresh : e ∉ T) (active : e.1 ∈ S) (prior : ∀ j < e.2, (e.1,j) ∈ T)
    (cap : n + I.extra e + 1 + (I.base x - I.inc x) ≤ 0) :
    (I.gadget path).Block x (nodes b S (insert e T) g) (n + 1) := by
  have adj : parent path (v e) ∈ nodes b S T g := by
    change before path e ∈ _
    unfold before
    split
    · rename_i hpos
      simp only [nodes, z, mem_filter, mem_univ, true_and, decide_eq_true_eq]
      apply prior
      exact Nat.sub_lt hpos.2 (by decide)
    · simp [nodes, u, active]
  have peak := add_leaf h root (v e) (by simp [nodes, v, fresh]) adj (by
    change n + (I.extra e + 1) + _ ≤ 0
    omega)
  have pair := add_leaf peak root (z e) (by simp [nodes, z, v, fresh])
    (mem_insert_self _ _) (by
      change n + (I.extra e + 1) + -I.extra e + _ ≤ 0
      have hnonneg : 0 ≤ I.extra e := Int.natCast_nonneg _
      omega)
  have hnodes : nodes b S (insert e T) g = insert (z e) (insert (v e) (nodes b S T g)) := by
    ext y
    rcases y with _|a|⟨f,_|_⟩|(_|_) <;> simp [nodes, z, v]
  have hnet : n + I.inc (v e) + I.inc (z e) = n + 1 := by
    change n + (I.extra e + 1) + -I.extra e = _
    omega
  rw [hnodes, ← hnet]
  exact pair

/-- A bank assembled away from the hub can finance any prefix of its six
payments. Only the complete arm, with net five, is attached to the hub. -/
private theorem private_arm (I : X3C m r) (path : Bool) (a : Fin m) :
    (I.gadget path).Block (u a) (nodes false {a} ({a} ×ˢ univ) false) 5 := by
  let first (k : ℕ) : Finset (Slot m) := univ.filter fun e => e.1 = a ∧ e.2.val < k
  have build (k : ℕ) (hk : k ≤ 6) :
      (I.gadget path).Block (u a) (nodes false {a} (first k) false) (k - 1 : ℤ) := by
    induction k with
    | zero =>
      have hnodes : nodes false {a} (first 0) false = {u a} := by
        ext y
        rcases y with _|b|⟨f,_|_⟩|(_|_) <;> simp [nodes, first, u]
      rw [hnodes]
      exact Block.leaf _ _
    | succ k ih =>
      let e : Slot m := (a, ⟨k, hk⟩)
      have hnext : first (k+1) = insert e (first k) := by
        ext ⟨b,j⟩
        simp [first, e, Fin.ext_iff]
        omega
      rw [hnext, show ((k+1 : ℕ) : ℤ) - 1 = ((k : ℤ) - 1) + 1 by omega]
      refine add_pair (ih (by omega)) rfl e (by simp [first, e]) (mem_singleton_self _) ?_ ?_
      · intro j hj
        exact mem_filter.mpr ⟨mem_univ _, rfl, hj⟩
      · have := I.label_lt e
        change (k : ℤ) - 1 + I.extra e + 1 + (-(5*(m:ℤ)+6*r+7) - -1) ≤ 0
        unfold extra
        omega
  have hall : first 6 = {a} ×ˢ univ := by
    ext ⟨b,j⟩
    simp [first, eq_comm]
  rw [← hall]
  exact build 6 le_rfl

private theorem attach_private
    (h : (I.gadget path).Block hub (nodes true S T g) (balance S T g))
    (a : Fin m) (fresh : a ∉ S) (prior : ∀ f ∈ T, f.1 ∈ S) (cap : balance S T g + 5 ≤ 0) :
    (I.gadget path).Block hub (nodes true (insert a S) (T ∪ ({a} ×ˢ univ)) g)
      (balance (insert a S) (T ∪ ({a} ×ˢ univ)) g) := by
  let U : Finset (Slot m) := {a} ×ˢ univ
  have hslots : Disjoint T U := by
    refine disjoint_left.mpr fun f hf hU => ?_
    have eq : f.1 = a := mem_singleton.mp (mem_product.mp hU).1
    exact fresh (eq ▸ prior f hf)
  have hd : Disjoint (nodes true S T g) (nodes false {a} U false) := by
    apply disjoint_left.mpr
    rintro (_|b|⟨f,_⟩|_) hL hR <;> simp [nodes] at hL hR
    · subst b; exact fresh hL
    · exact disjoint_left.mp hslots hL hR
  have hnodes : nodes true (insert a S) (T ∪ U) g =
      nodes true S T g ∪ nodes false {a} U false := by
    ext y
    rcases y with _|b|⟨f,_|_⟩|(_|_) <;> simp [nodes, or_comm]
  have hnet : balance (insert a S) (T ∪ U) g = balance S T g + 5 := by
    have hcard : U.card = 6 := by simp [U]
    simp only [balance, card_union_of_disjoint hslots, card_insert_of_notMem fresh, hcard]
    omega
  rw [hnodes, hnet]
  exact h.merge (private_arm I path a) hd h.mem (.inl rfl) (by
    change balance S T g + 5 + (0 - 0) ≤ 0
    omega)

/-- The selected support records exactly which actions have happened. Its
outward sum is the schedule balance, also when the gate is still pending. -/
private theorem run_block (h : I.Run S T g) (path : Bool) :
    (I.gadget path).Block hub (nodes true S T g) (balance S T g) := by
  induction h with
  | start =>
    have hnodes : nodes true (∅ : Finset (Fin m)) ∅ false = {hub} := by
      ext y
      rcases y with _|b|⟨f,_|_⟩|(_|_) <;> simp [nodes, hub]
    rw [hnodes]
    exact Block.leaf _ _
  | @launch S T g _ a fresh _ cap ih =>
    have hnodes : nodes true (insert a S) T g = insert (u a) (nodes true S T g) := by
      ext y
      rcases y with _|b|⟨f,_|_⟩|(_|_) <;> simp [nodes, u]
    have hnet : balance (insert a S) T g = balance S T g + -1 := by
      simp only [balance, card_insert_of_notMem fresh]
      omega
    rw [hnodes, hnet]
    exact add_leaf ih rfl (u a) (by simp [nodes, u, fresh]) ih.mem (by
      change balance S T g + -1 + (0 - 0) ≤ 0
      omega)
  | @gate S T _ cap ih =>
    have peak := add_leaf ih rfl gate (by simp [nodes, gate]) ih.mem (by
      change balance S T false + r + (0 - 0) ≤ 0
      omega)
    have done := add_leaf peak rfl refund (by simp [nodes, refund, gate]) (mem_insert_self _ _) (by
      change balance S T false + r + -(r + 5*(m:ℤ)) + (0 - 0) ≤ 0
      omega)
    have hnodes : nodes true S T true = insert refund (insert gate (nodes true S T false)) := by
      ext y
      rcases y with _|b|⟨f,_|_⟩|(_|_) <;> simp [nodes, gate, refund]
    have hnet : balance S T true = balance S T false + r + -(r + 5*(m:ℤ)) := by
      simp [balance]
      omega
    rw [hnodes, hnet]
    exact done
  | @pay S T g _ e fresh active prior cap ih =>
    have hnet : balance S (insert e T) g = balance S T g + 1 := by
      simp only [balance, card_insert_of_notMem fresh]
      omega
    rw [hnet]
    exact add_pair ih rfl e fresh active prior (by
      change balance S T g + I.extra e + 1 + (0 - 0) ≤ 0
      unfold extra
      omega)
  | privateArm _ a fresh prior cap ih => exact attach_private ih a fresh prior cap

/-- A completed run realizes a feasible bushy plan on either gadget tree. -/
theorem Run.fits (h : I.Run univ univ true) (path : Bool) : (I.gadget path).Fits univ := by
  have hall : nodes true (univ : Finset (Fin m)) univ true = univ := by
    ext y
    rcases y with _|b|⟨f,_|_⟩|(_|_) <;> simp [nodes]
  rw [← hall]
  exact (run_block h path).fits

end JoinOrder.Bottleneck.X3C
