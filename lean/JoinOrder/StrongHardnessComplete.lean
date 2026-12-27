import JoinOrder.StrongHardness
import JoinOrder.LeafQuotient
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Logic.Equiv.Fin.Basic

/-! # The unary reduction to spiders and port paths (Theorem 3.2) -/

namespace JoinOrder.StrongHardnessComplete

open Finset StrongHardness QueryGraph
noncomputable section

structure ThreePartitionInstance where
  k : ℕ
  B : ℕ
  hk : 1 ≤ k
  hB : 3 ≤ B
  p : Fin (3 * k) → ℕ
  lo : ∀ i, B < 4 * p i
  hi : ∀ i, 2 * p i < B
  total : ∑ i, p i = k * B

abbrev ThreePartitionInstance.n (u : ThreePartitionInstance) := u.k * u.B

/-- The lower bound `3 ≤ B` used to index the zero padding is forced by the
original open interval and the existence of an item. -/
def ThreePartitionInstance.ofData (k B : ℕ) (hk : 1 ≤ k) (p : Fin (3 * k) → ℕ)
    (lo : ∀ i, B < 4 * p i) (hi : ∀ i, 2 * p i < B) (total : ∑ i, p i = k * B) :
    ThreePartitionInstance := by
  let i : Fin (3 * k) := ⟨0, by omega⟩
  exact ⟨k, B, hk, by have := lo i; have := hi i; omega, p, lo, hi, total⟩

theorem ThreePartitionInstance.positive (u : ThreePartitionInstance) (i : Fin (3 * u.k)) :
    0 < u.p i := by have := u.lo i; omega

structure NMTSInstance (n : ℕ) where
  B : ℕ
  x : Fin n → ℕ
  y : Fin n → ℕ
  b : Fin n → ℕ
  hn : 3 ≤ n
  hx : ∀ i, x i ≤ B
  hy : ∀ j, y j < B
  hb : ∀ l, 0 < b l ∧ b l ≤ B
  total : (∑ i, x i) + (∑ j, y j) = ∑ l, b l

def NMTSInstance.HasMatching {n} (m : NMTSInstance n) : Prop :=
  ∃ σ τ : Equiv.Perm (Fin n), ∀ i, m.x i + m.y (σ i) = m.b (τ i)

abbrev Leg (n : ℕ) := Fin n × Fin n

def chi (z t : ℕ) : ℕ := if t < z then 1 else 0

section Counts
variable {L : Type} [Fintype L] [DecidableEq L]

def jobCount (X Y : L → ℕ) (I : Finset L) (t : ℕ) : ℕ :=
  ∑ e, if e ∈ I then chi (X e + Y e) t else chi (X e) t + chi (Y e) t

def price (X Y D : L → ℕ) (W : ℕ) (I : Finset L) : ℕ :=
  twiceF W (jobCount X Y I) + 2 * ∑ e ∈ I, D e

end Counts

namespace NMTSInstance
variable {n : ℕ} (m : NMTSInstance n)

def K := m.B + 1
def W := 6 * m.K
def X (e : Leg n) := m.K + m.x e.1
def Y (e : Leg n) := 3 * m.K + m.y e.2
def T (i : Fin n) := 4 * m.K + m.b i
def target (t : ℕ) :=
  ∑ i : Fin n, ((n - 1) * (chi (m.K + m.x i) t + chi (3 * m.K + m.y i) t) + chi (m.T i) t)
def baseline := jobCount m.X m.Y ∅
def saving (e : Leg n) : ℤ :=
  ∑ t ∈ range m.W, (m.target t : ℤ) *
    ((chi (m.X e) t : ℤ) + chi (m.Y e) t - chi (m.X e + m.Y e) t)
def D (e : Leg n) := (m.saving e).toNat
def tangent : ℤ :=
  ∑ t ∈ range m.W, (m.target t : ℤ) * ((m.baseline t : ℤ) - m.target t)
def Astar : ℕ := twiceF m.W m.target / 2 + m.tangent.toNat

end NMTSInstance

abbrev V (s : ℕ) (L : Type) := Fin s ⊕ (L × Bool)
abbrev SpiderV (n : ℕ) := V 1 (Leg n)
abbrev SubcubicV (n : ℕ) := V (n ^ 2) (Leg n)

section Graph
variable {s : ℕ} {L : Type} [Fintype L] [DecidableEq L]

def port (i : Fin s) : V s L := .inl i
def mid (e : L) : V s L := .inr (e, false)
def tip (e : L) : V s L := .inr (e, true)

def edge (f : L → Fin s) : V s L → V s L → Prop
  | .inl i, .inl j => i.val + 1 = j.val
  | .inl i, .inr (e, b) => i = f e ∧ b = false
  | .inr (e, b), .inr (d, c) => e = d ∧ b = false ∧ c = true
  | _, _ => False

def ports (S : Finset (V s L)) : Finset (Fin s) := univ.filter fun i => port i ∈ S

def weight (X Y : L → ℕ) : V s L → ℕ
  | .inl _ => 0
  | .inr (e, false) => X e
  | .inr (e, true) => Y e

def charge (X Y D : L → ℕ) (P : ℕ) (S : Finset (V s L)) : ℕ :=
  if (ports S).Nonempty then (s - (ports S).card) * P + ∑ v ∈ S, weight X Y v
  else ∑ e : L, if mid e ∈ S ∧ tip e ∈ S then D e else 0

def portBase (s P : ℕ) := (s - 1) * (s - 2) / 2 * P

def penalty (Y D : L → ℕ) (P : ℕ) : V s L → ℕ
  | .inl _ => (s - 1) * P
  | .inr (e, false) => D e - Y e
  | .inr (_, true) => 0

def step (X Y : L → ℕ) (P : ℕ) : V s L → ℤ
  | .inl i => if i.val = 0 then 0 else -(P : ℤ)
  | .inr (e, false) => X e
  | .inr (e, true) => Y e

end Graph

section Encoding
variable {R : Type} [Fintype R] [DecidableEq R]

def addCost (A : Finset R → ℕ) : JoinTree R → ℕ
  | .leaf _ => 0
  | .join l r => A (l.leafSet ∪ r.leafSet) + addCost A l + addCost A r

def mass (a : R → ℕ) (w : R → ℤ) := ∑ v, (a v + (w v).natAbs)
def scale (a : R → ℕ) (w : R → ℤ) := 16 * Fintype.card R * (mass a w + 1) ^ 2
def baseNat (a : R → ℕ) (w : R → ℤ) (v : R) := scale a w + a v
def sel (a : R → ℕ) (w : R → ℤ) (v : R) : ℚ :=
  ((scale a w : ℚ) + w v) / ((scale a w : ℚ) * baseNat a w v)

open scoped Classical in
def encoded (E : R → R → Prop) (a : R → ℕ) (w : R → ℤ) : Problem R where
  Adj := E
  card S := (∏ v ∈ S, (baseNat a w v : ℚ)) *
    ∏ v ∈ S.filter (fun v => ∃ u ∈ S, E u v), sel a w v

end Encoding

/-! ## Step 0: a balanced flow of indexed items -/

section Flow

/-- Each row contains three item indices. The bijection uses every index once,
even when some of the values coincide. -/
def ThreePartitionInstance.Has3Partition (u : ThreePartitionInstance) : Prop :=
  ∃ e : (Fin u.k × Fin 3) ≃ Fin (3 * u.k), ∀ r,
    u.p (e (r, 0)) + u.p (e (r, 1)) + u.p (e (r, 2)) = u.B

private abbrev FlowArc (u : ThreePartitionInstance) := Fin (3 * u.k) ⊕ Fin (u.n - 3 * u.k)
private abbrev FlowSlot (u : ThreePartitionInstance) := Fin u.k × Fin u.B

private def flowIndex (u : ThreePartitionInstance) : FlowArc u ≃ Fin u.n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (by
    rw [Nat.mul_comm 3]
    exact Nat.mul_le_mul_left u.k u.hB)))

private def flowLength (u : ThreePartitionInstance) : FlowArc u → ℕ :=
  Sum.elim u.p (fun _ => 0)

-- At the target end of a slot, label 0 represents B instead of 0.
private def flowEnd (B v : ℕ) := if v = 0 then B else v

private theorem flowEnd_total (u : ThreePartitionInstance) :
    (∑ z : FlowSlot u, flowEnd u.B z.2.val) = u.n + ∑ z : FlowSlot u, z.2.val := by
  let zero : Fin u.B := ⟨0, by have := u.hB; omega⟩
  have h (z : FlowSlot u) : flowEnd u.B z.2.val =
      (if z.2 = zero then u.B else 0) + z.2.val := by
    simp only [flowEnd, ← Fin.val_inj, zero]
    split <;> omega
  rw [Fintype.sum_congr _ _ h, sum_add_distrib]
  congr 1
  simp [Fintype.sum_prod_type, ThreePartitionInstance.n]

/-- The positive item lengths followed by zeros; each row of slots supplies
one copy of every source in `[0,B)` and every target in `(0,B]`. -/
def toNMTS (u : ThreePartitionInstance) : NMTSInstance u.n where
  B := u.B
  x i := flowLength u ((flowIndex u).symm i)
  y i := (finProdFinEquiv.symm i).2.val
  b i := flowEnd u.B (finProdFinEquiv.symm i).2.val
  hn := u.hB.trans (Nat.le_mul_of_pos_left u.B u.hk)
  hx i := by
    cases (flowIndex u).symm i with
    | inl a => change u.p a ≤ u.B; have := u.hi a; omega
    | inr _ => exact Nat.zero_le _
  hy i := (finProdFinEquiv.symm i).2.isLt
  hb i := by
    have := u.hB
    have := (finProdFinEquiv.symm i).2.isLt
    unfold flowEnd
    split <;> omega
  total := by
    rw [(flowIndex u).symm.sum_comp (flowLength u), Fintype.sum_sum_type,
      (finProdFinEquiv.symm : Fin u.n ≃ FlowSlot u).sum_comp (fun z => z.2.val),
      (finProdFinEquiv.symm : Fin u.n ≃ FlowSlot u).sum_comp (fun z => flowEnd u.B z.2.val),
      flowEnd_total]
    simp [flowLength, u.total, ThreePartitionInstance.n]

private theorem flowSlots_iff (u : ThreePartitionInstance) :
    (toNMTS u).HasMatching ↔ ∃ s t : FlowArc u ≃ FlowSlot u, ∀ i,
      flowLength u i + (s i).2.val = flowEnd u.B (t i).2.val := by
  constructor
  · rintro ⟨σ, τ, h⟩
    refine ⟨((flowIndex u).trans σ).trans finProdFinEquiv.symm,
      ((flowIndex u).trans τ).trans finProdFinEquiv.symm, fun i => ?_⟩
    simpa only [toNMTS, Equiv.trans_apply, Equiv.symm_apply_apply] using h (flowIndex u i)
  · rintro ⟨s, t, h⟩
    refine ⟨((flowIndex u).symm.trans s).trans finProdFinEquiv,
      ((flowIndex u).symm.trans t).trans finProdFinEquiv, fun i => ?_⟩
    simpa only [toNMTS, Equiv.trans_apply, Equiv.symm_apply_apply] using h ((flowIndex u).symm i)

-- The padding arcs are loops. Cancel them from the two equal slot histograms
-- and pair the remaining incoming and outgoing arcs at each vertex.
private theorem flowBalance (u : ThreePartitionInstance) (s t : FlowArc u ≃ FlowSlot u)
    (loops : ∀ j, (s (.inr j)).2 = (t (.inr j)).2) :
    ∃ next : Equiv.Perm (Fin (3 * u.k)), ∀ i, (s (.inl (next i))).2 = (t (.inl i)).2 := by
  let a (i : Fin (3 * u.k)) := (s (.inl i)).2
  let b (i : Fin (3 * u.k)) := (t (.inl i)).2
  have count (v : Fin u.B) : Fintype.card {i // b i = v} = Fintype.card {i // a i = v} := by
    let visit (z : FlowSlot u) : ℕ := if z.2 = v then 1 else 0
    have h := (t.sum_comp visit).trans (s.sum_comp visit).symm
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h
    simp only [visit, loops] at h
    rw [Fintype.card_subtype, Fintype.card_subtype, card_filter, card_filter]
    exact Nat.add_right_cancel h
  let pair (v : Fin u.B) : {i // b i = v} ≃ {i // a i = v} := Fintype.equivOfCardEq (count v)
  exact ⟨Equiv.ofFiberEquiv pair, Equiv.ofFiberEquiv_map pair⟩

private theorem flowSuccessor_iff (u : ThreePartitionInstance) :
    (toNMTS u).HasMatching ↔ ∃ (s : FlowArc u ≃ FlowSlot u) (next : Equiv.Perm (Fin (3 * u.k))),
      (∀ j, (s (.inr j)).2.val ≠ 0) ∧ ∀ i,
      u.p i + (s (.inl i)).2.val = flowEnd u.B (s (.inl (next i))).2.val := by
  rw [flowSlots_iff]
  constructor
  · rintro ⟨s, t, h⟩
    have loops (j) : (s (.inr j)).2 = (t (.inr j)).2 ∧ (s (.inr j)).2.val ≠ 0 := by
      have hj : 0 + (s (.inr j)).2.val = flowEnd u.B (t (.inr j)).2.val := h (.inr j)
      unfold flowEnd at hj
      split at hj
      · have := (s (.inr j)).2.isLt; omega
      · exact ⟨Fin.ext (by omega), by omega⟩
    obtain ⟨next, he⟩ := flowBalance u s t fun j => (loops j).1
    refine ⟨s, next, fun j => (loops j).2, fun i => ?_⟩
    rw [he]
    exact h (.inl i)
  · rintro ⟨s, next, loops, h⟩
    refine ⟨s, (Equiv.sumCongr next (Equiv.refl _)).trans s, ?_⟩
    rintro (i | j)
    · exact h i
    · change 0 + (s (.inr j)).2.val = flowEnd u.B (s (.inr j)).2.val
      simp [flowEnd, loops]

-- Starting at 0, the first two landings are interior and on opposite
-- sides of B/2. An interior third landing would force a fourth step.
private theorem flowPath (u : ThreePartitionInstance) (y : Fin (3 * u.k) → ℕ)
    (hy : ∀ i, y i < u.B) (next : Equiv.Perm (Fin (3 * u.k)))
    (h : ∀ i, u.p i + y i = flowEnd u.B (y (next i))) (i) (hi : y i = 0) :
    0 < y (next i) ∧ 2 * y (next i) < u.B ∧ u.B < 2 * y (next (next i)) ∧
      u.p i + u.p (next i) + u.p (next (next i)) = u.B := by
  have h₁ := h i
  have h₂ := h (next i)
  have h₃ := h (next (next i))
  have h₄ := h (next (next (next i)))
  have first := u.hi i
  have second := u.hi (next i)
  unfold flowEnd at h₁ h₂ h₃ h₄
  split at h₁
  · omega
  split at h₂
  · omega
  have lo₁ := u.lo i
  have lo₂ := u.lo (next i)
  refine ⟨by omega, by omega, by omega, ?_⟩
  split at h₃
  · omega
  have lo₃ := u.lo (next (next i))
  have lo₄ := u.lo (next (next (next i)))
  have := hy (next (next (next (next i))))
  split at h₄ <;> omega

private theorem flowToTriples (u : ThreePartitionInstance) (hm : (toNMTS u).HasMatching) :
    u.Has3Partition := by
  obtain ⟨s, next, loops, h⟩ := (flowSuccessor_iff u).mp hm
  let zero : Fin u.B := ⟨0, by have := u.hB; omega⟩
  have start (r : Fin u.k) : ∃ i, s (.inl i) = (r, zero) := by
    obtain ⟨i | j, hi⟩ := s.surjective (r, zero)
    · exact ⟨i, hi⟩
    · exact (loops j (by rw [hi])).elim
  choose a ha using start
  have inj : Function.Injective a := by
    intro r r' he
    have e := ha r
    rw [he, ha] at e
    exact (congrArg Prod.fst e).symm
  let y (i : Fin (3 * u.k)) := (s (.inl i)).2.val
  have hz (r) : y (a r) = 0 := by simp [y, ha, zero]
  have paths (r) := flowPath u y (fun i => (s (.inl i)).2.isLt) next h (a r) (hz r)
  let path (z : Fin u.k × Fin 3) :=
    if z.2 = 0 then a z.1 else if z.2 = 1 then next (a z.1) else next (next (a z.1))
  have distinct : Function.Injective path := by
    rintro ⟨r, i⟩ ⟨r', j⟩ e
    have ey := congrArg y e
    have hr := paths r
    have hr' := paths r'
    fin_cases i <;> fin_cases j <;>
      simp [path, inj.eq_iff, hz] at e ey ⊢ <;> first | exact e | omega
  have bij := (Fintype.bijective_iff_injective_and_card path).mpr
    ⟨distinct, by simp [Nat.mul_comm]⟩
  exact ⟨Equiv.ofBijective path bij, fun r => (paths r).2.2.2⟩

-- Extend the assignment on positive items to all arcs using exactly the
-- unused slots for padding.
private theorem flowExtend (u : ThreePartitionInstance) (f : Fin (3 * u.k) → FlowSlot u)
    (hf : Function.Injective f) :
    ∃ s : FlowArc u ≃ FlowSlot u, ∀ i, s (.inl i) = f i := by
  classical
  let e := Equiv.ofInjective f hf
  let pad : Fin (u.n - 3 * u.k) ≃ {z // z ∉ Set.range f} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, ← Fintype.card_congr e]
    simp [FlowSlot, ThreePartitionInstance.n])
  exact ⟨(e.sumCongr pad).trans (Equiv.sumCompl (· ∈ Set.range f)), fun _ => rfl⟩

private theorem flowFromTriples (u : ThreePartitionInstance) (hp : u.Has3Partition) :
    (toNMTS u).HasMatching := by
  obtain ⟨e, he⟩ := hp
  let v (z : Fin u.k × Fin 3) := if z.2 = 0 then 0 else if z.2 = 1 then u.p (e (z.1, 0))
    else u.p (e (z.1, 0)) + u.p (e (z.1, 1))
  have bound (z) : v z < u.B := by
    have := he z.1
    have := u.lo (e (z.1, 2))
    unfold v
    split_ifs <;> omega
  let slot (z : Fin u.k × Fin 3) : FlowSlot u := (z.1, ⟨v z, bound z⟩)
  have distinct : Function.Injective slot := by
    rintro ⟨r, i⟩ ⟨r', j⟩ h
    have hr : r = r' := congrArg Prod.fst h
    subst r'
    have hv : v (r, i) = v (r, j) := congrArg (fun z : FlowSlot u => z.2.val) h
    have := u.lo (e (r, 0))
    have := u.lo (e (r, 1))
    fin_cases i <;> fin_cases j <;> simp [v] at hv ⊢ <;> omega
  obtain ⟨s, hs⟩ := flowExtend u (fun i => slot (e.symm i)) (distinct.comp e.symm.injective)
  let rot := Equiv.prodCongr (Equiv.refl (Fin u.k)) (Equiv.addRight (1 : Fin 3))
  apply (flowSuccessor_iff u).mpr
  refine ⟨s, (e.symm.trans rot).trans e, ?_, ?_⟩
  · intro j hz
    let r := (s (.inr j)).1
    have same : s (.inl (e (r, 0))) = s (.inr j) := by
      rw [hs, Equiv.symm_apply_apply]
      exact Prod.ext rfl (Fin.ext hz.symm)
    cases s.injective same
  · intro i
    obtain ⟨⟨r, j⟩, rfl⟩ := e.surjective i
    simp only [hs, Equiv.trans_apply, Equiv.symm_apply_apply]
    have := he r
    have := u.lo (e (r, 0))
    have := u.lo (e (r, 1))
    fin_cases j
    · change u.p (e (r, 0)) + 0 = flowEnd u.B (u.p (e (r, 0)))
      unfold flowEnd; split <;> omega
    · change u.p (e (r, 1)) + u.p (e (r, 0)) = flowEnd u.B (u.p (e (r, 0)) + u.p (e (r, 1)))
      unfold flowEnd; split <;> omega
    · change u.p (e (r, 2)) + (u.p (e (r, 0)) + u.p (e (r, 1))) = u.B
      omega

theorem flow_iff (u : ThreePartitionInstance) : u.Has3Partition ↔ (toNMTS u).HasMatching :=
  ⟨flowFromTriples u, flowToTriples u⟩

end Flow

/-! ## Matching the target vector, with repeated labels -/

section Matching

namespace NMTSInstance

variable {n : ℕ}

/-- Cancel the singleton jobs common to the full grid and the target. -/
private def bundleBalance (m : NMTSInstance n) (I : Finset (Leg n)) (f : ℕ → ℕ) : Prop :=
  (∑ e ∈ I, f (m.X e)) + (∑ e ∈ I, f (m.Y e)) + (∑ i, f (m.T i)) =
    (∑ i, f (m.K + m.x i)) + (∑ i, f (3 * m.K + m.y i)) + ∑ e ∈ I, f (m.X e + m.Y e)

private theorem jobCount_eq_iff_balance (m : NMTSInstance n) (I : Finset (Leg n)) (t : ℕ) :
    jobCount m.X m.Y I t = m.target t ↔ m.bundleBalance I (fun z => chi z t) := by
  let a i := chi (m.K + m.x i) t
  let b i := chi (3 * m.K + m.y i) t
  have hall : (∑ e : Leg n, (a e.1 + b e.2)) = n * (∑ i, (a i + b i)) := by
    rw [Fintype.sum_prod_type]
    simp [sum_add_distrib, mul_add, mul_sum]
  have hsplit : jobCount m.X m.Y I t + (∑ e ∈ I, chi (m.X e) t) + (∑ e ∈ I, chi (m.Y e) t) =
      n * (∑ i, (a i + b i)) + ∑ e ∈ I, chi (m.X e + m.Y e) t := by
    rw [← hall, ← sum_ite_mem_eq I, ← sum_ite_mem_eq I, ← sum_ite_mem_eq I, jobCount,
      ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    by_cases he : e ∈ I <;> simp [he, a, b, X, Y, add_comm, add_left_comm, add_assoc]
  have htarget : m.target t + (∑ i, (a i + b i)) =
      n * (∑ i, (a i + b i)) + ∑ i, chi (m.T i) t := by
    rw [target, sum_add_distrib, ← mul_sum, add_right_comm]
    rw [← Nat.succ_mul, show (n - 1).succ = n by have := m.hn; omega]
  simp only [bundleBalance]
  rw [← sum_add_distrib (f := a) (g := b)]
  omega

/-- Adjacent suffix levels isolate the multiplicity at a positive weight. -/
private theorem bundleBalance_at_weight (m : NMTSInstance n) (I : Finset (Leg n))
    (h : ∀ t < m.W, jobCount m.X m.Y I t = m.target t) (z : ℕ) (hz : 0 < z) (hw : z < m.W) :
    m.bundleBalance I (fun w => if w = z then 1 else 0) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz.ne'
  have h₀ := (m.jobCount_eq_iff_balance I t).mp (h t (by omega))
  have h₁ := (m.jobCount_eq_iff_balance I (t + 1)).mp (h _ hw)
  have step (w : ℕ) : chi w t = chi w (t + 1) + if w = t + 1 then 1 else 0 := by
    unfold chi
    split_ifs <;> omega
  unfold bundleBalance at h₀ h₁ ⊢
  simp only [step, sum_add_distrib, Nat.succ_eq_add_one] at h₀ h₁ ⊢
  omega

/-- Match indices within each weight fiber, without assuming distinct values. -/
private theorem relabel_in_band {α : Type} (I : Finset α) (f : α → ℕ) (g : Fin n → ℕ)
    (lo hi : ℕ) (hf : ∀ e, lo ≤ f e ∧ f e < hi) (hg : ∀ i, lo ≤ g i ∧ g i < hi)
    (h : ∀ z, lo ≤ z → z < hi → (∑ e ∈ I, if f e = z then 1 else 0) =
      ∑ i, if g i = z then 1 else 0) : ∃ σ : I ≃ Fin n, ∀ e : I, g (σ e) = f e := by
  let u : I → ℕ := fun e => f e
  let fiber (z : ℕ) : {e // u e = z} ≃ {i // g i = z} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    by_cases hz : lo ≤ z ∧ z < hi
    · have hsum := h z hz.1 hz.2
      rw [← sum_coe_sort I] at hsum
      simpa only [sum_boole, Nat.cast_id] using hsum
    · have h₁ : ∀ e, u e ≠ z := fun e he => hz (he ▸ hf e)
      have h₂ : ∀ i, g i ≠ z := fun i he => hz (he ▸ hg i)
      simp [h₁, h₂])
  refine ⟨(Equiv.sigmaFiberEquiv u).symm.trans
    ((Equiv.sigmaCongrRight fiber).trans (Equiv.sigmaFiberEquiv g)), fun e => ?_⟩
  exact (fiber (u e) ⟨e, rfl⟩).property

/-- A set of bundled legs realizes the target exactly when there is a matching,
    allowing independent relabeling of equal values in each list. -/
theorem matching_iff (m : NMTSInstance n) :
    m.HasMatching ↔ ∃ I : Finset (Leg n), ∀ t < m.W, jobCount m.X m.Y I t = m.target t := by
  constructor
  · rintro ⟨σ, τ, h⟩
    let pair : Fin n ↪ Leg n := ⟨fun i => (i, σ i), fun _ _ he => congrArg Prod.fst he⟩
    refine ⟨univ.map pair, fun t _ => (m.jobCount_eq_iff_balance _ t).mpr ?_⟩
    have hsum (i : Fin n) : m.X (pair i) + m.Y (pair i) = m.T (τ i) := by
      change m.K + m.x i + (3 * m.K + m.y (σ i)) = 4 * m.K + m.b (τ i)
      have := h i
      omega
    simp only [bundleBalance, sum_map, hsum]
    rw [Equiv.sum_comp τ (fun i => chi (m.T i) t)]
    have hy (i : Fin n) : m.Y (pair i) = 3 * m.K + m.y (σ i) := rfl
    simp only [hy]
    rw [Equiv.sum_comp σ (fun i => chi (3 * m.K + m.y i) t)]
    rfl
  · rintro ⟨I, h⟩
    have hK : 0 < m.K := Nat.succ_pos _
    have hx (i : Fin n) : m.K ≤ m.K + m.x i ∧ m.K + m.x i < 2 * m.K := by
      have := m.hx i
      unfold K
      omega
    have hy (i : Fin n) : 3 * m.K ≤ 3 * m.K + m.y i ∧ 3 * m.K + m.y i < 4 * m.K := by
      have := m.hy i
      unfold K
      omega
    have hxy (e : Leg n) : 4 * m.K ≤ m.X e + m.Y e ∧ m.X e + m.Y e < m.W := by
      have := hx e.1
      have := hy e.2
      unfold X Y W
      omega
    have ht (i : Fin n) : 4 * m.K ≤ m.T i ∧ m.T i < m.W := by
      have := m.hb i
      unfold T W K
      omega
    obtain ⟨p, hp⟩ := relabel_in_band I m.X (fun i => m.K + m.x i) m.K (2 * m.K)
      (fun e => hx e.1) hx (by
        intro z hz htop
        have yne (i) : 3 * m.K + m.y i ≠ z := by omega
        have tne (i) : m.T i ≠ z := by have := ht i; omega
        have xyne (e) : m.X e + m.Y e ≠ z := by have := hxy e; omega
        have Yne (e : Leg n) : m.Y e ≠ z := yne e.2
        simpa [bundleBalance, yne, tne, xyne, Yne] using
          m.bundleBalance_at_weight I h z (by omega) (by unfold W; omega))
    obtain ⟨q, hq⟩ := relabel_in_band I m.Y (fun i => 3 * m.K + m.y i) (3 * m.K) (4 * m.K)
      (fun e => hy e.2) hy (by
        intro z hz htop
        have xne (i) : m.K + m.x i ≠ z := by have := hx i; omega
        have tne (i) : m.T i ≠ z := by have := ht i; omega
        have xyne (e) : m.X e + m.Y e ≠ z := by have := hxy e; omega
        have Xne (e : Leg n) : m.X e ≠ z := xne e.1
        simpa [bundleBalance, xne, tne, xyne, Xne] using
          m.bundleBalance_at_weight I h z (by omega) (by unfold W; omega))
    obtain ⟨r, hr⟩ := relabel_in_band I (fun e => m.X e + m.Y e) m.T (4 * m.K) m.W
      hxy ht (by
        intro z hz htop
        have xne (i) : m.K + m.x i ≠ z := by have := hx i; omega
        have yne (i) : 3 * m.K + m.y i ≠ z := by have := hy i; omega
        simpa [bundleBalance, X, Y, xne, yne] using
          (show _ = _ from m.bundleBalance_at_weight I h z (by omega) htop).symm)
    refine ⟨p.symm.trans q, p.symm.trans r, fun i => ?_⟩
    have h₁ := hp (p.symm i)
    rw [p.apply_symm_apply] at h₁
    have h₂ := hq (p.symm i)
    have h₃ := hr (p.symm i)
    simp only [Equiv.trans_apply, T] at h₁ h₂ h₃ ⊢
    omega

end NMTSInstance

end Matching

/-! ## Tangent prices and positivity by summation by parts -/

section Tangent
namespace NMTSInstance
variable {n : ℕ} (m : NMTSInstance n)

private lemma tangent_target_antitone : Antitone m.target := by
  intro t u h
  have hc (z : ℕ) : chi z u ≤ chi z t := by
    unfold chi
    split_ifs <;> omega
  unfold target
  exact sum_le_sum fun _ _ => Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.add_le_add (hc _) (hc _))) (hc _)

private lemma tangent_target_drop {t : ℕ} (ht : t < m.K) :
    m.target (2 * m.K) + 6 ≤ m.target t := by
  have hn := m.hn
  have h : 6 ≤ ∑ _ : Fin n, 2 := by simp; omega
  refine (Nat.add_le_add_left h _).trans ?_
  unfold target
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hx : m.K + m.x i < 2 * m.K := by
    unfold K
    have := m.hx i
    omega
  simp only [chi, ite_eq_right hx.not_gt,
    ite_eq_left (show t < m.K + m.x i by omega),
    ite_eq_left (show 2 * m.K < 3 * m.K + m.y i by omega),
    ite_eq_left (show t < 3 * m.K + m.y i by omega),
    ite_eq_left (show 2 * m.K < m.T i by unfold T; omega),
    ite_eq_left (show t < m.T i by unfold T; omega)]
  omega

private lemma tangent_bands (e : Leg n) :
    m.K ≤ m.X e ∧ m.X e ≤ 2 * m.K ∧ 3 * m.K ≤ m.Y e ∧ m.Y e ≤ 4 * m.K := by
  unfold X Y K
  have := m.hx e.1
  have := m.hy e.2
  omega

/-- Centering the target at the common sign cut `2K` gives a nonnegative
product at every level, with a surplus of at least six at each level below `K`. -/
private lemma tangent_crossing (e : Leg n) {z : ℕ} (hz : 4 * m.K ≤ z) (t : ℕ) :
    6 * (chi m.K t : ℤ) ≤ ((m.target t : ℤ) - m.target (2 * m.K)) *
      ((chi (m.X e) t : ℤ) + chi (m.Y e) t - chi z t) := by
  have hb := m.tangent_bands e
  by_cases ht : t < m.K
  · have := m.tangent_target_drop ht
    simp [chi, ht, ht.trans_le hb.1, show t < m.Y e by omega, show t < z by omega]
    omega
  rw [show chi m.K t = 0 by simp [chi, ht], Nat.cast_zero, mul_zero]
  rcases le_total t (2 * m.K) with h | h
  · apply mul_nonneg (sub_nonneg.mpr (Int.ofNat_le.mpr (m.tangent_target_antitone h)))
    have hK : 0 < m.K := Nat.succ_pos _
    simp only [chi, ite_eq_left (show t < m.Y e by omega)]
    split_ifs <;> omega
  · apply mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (Int.ofNat_le.mpr (m.tangent_target_antitone h)))
    unfold chi
    split_ifs <;> omega

private lemma tangent_chi_sum {z w : ℕ} (h : z ≤ w) :
    ∑ t ∈ range w, (chi z t : ℤ) = z := by
  have hf : (range w).filter (· < z) = range z := by
    ext t
    simp only [mem_filter, mem_range]
    exact and_iff_right_of_imp fun ht => ht.trans_le h
  rw [← Nat.cast_sum]
  unfold chi
  rw [← sum_filter, hf, sum_const, card_range, smul_eq_mul, mul_one]

/-- The centering correction vanishes for a bundled leg, and in aggregate for the
diagonal pairing by the NMTS total. Neither application requires a matching. -/
private lemma tangent_compare (e : Leg n) {z : ℕ} (hz : 4 * m.K ≤ z) (hw : z ≤ m.W) :
    (m.W : ℤ) + m.target (2 * m.K) * ((m.X e : ℤ) + m.Y e - z) ≤
      ∑ t ∈ range m.W, (m.target t : ℤ) *
        ((chi (m.X e) t : ℤ) + chi (m.Y e) t - chi z t) := by
  have hb := m.tangent_bands e
  have hx : m.X e ≤ m.W := by omega
  have hy : m.Y e ≤ m.W := by omega
  have h := sum_le_sum (s := range m.W) fun t _ => m.tangent_crossing e hz t
  simp only [sub_mul] at h
  rw [← mul_sum, tangent_chi_sum (show m.K ≤ m.W by unfold W; omega),
    sum_sub_distrib, ← mul_sum, sum_sub_distrib, sum_add_distrib, tangent_chi_sum hx,
    tangent_chi_sum hy, tangent_chi_sum hw] at h
  rw [show (m.W : ℤ) = 6 * (m.K : ℤ) by simp [W]]
  exact le_sub_iff_add_le.mp h

theorem saving_gt (e : Leg n) : (m.Y e : ℤ) < m.saving e := by
  have hb := m.tangent_bands e
  have hlo : 4 * m.K ≤ m.X e + m.Y e := by omega
  have hhi : m.X e + m.Y e ≤ m.W := by unfold W; omega
  have h := m.tangent_compare e hlo hhi
  rw [Nat.cast_add, sub_self, mul_zero, add_zero] at h
  have hk : 0 < m.K := Nat.succ_pos _
  exact lt_of_lt_of_le (Int.ofNat_lt.mpr (by unfold W; omega)) h

theorem saving_ge (e : Leg n) : (m.Y e : ℤ) ≤ m.saving e := (m.saving_gt e).le

private lemma tangent_baseline (t : ℕ) :
    m.baseline t = ∑ i : Fin n, n * (chi (m.K + m.x i) t + chi (3 * m.K + m.y i) t) := by
  simp [baseline, jobCount, X, Y, Fintype.sum_prod_type, sum_add_distrib, mul_add,
    ← mul_sum]

private lemma tangent_gap (t : ℕ) :
    (m.baseline t : ℤ) - m.target t = ∑ i : Fin n,
      ((chi (m.X (i, i)) t : ℤ) + chi (m.Y (i, i)) t - chi (m.T i) t) := by
  rw [m.tangent_baseline, target, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have hn : 1 ≤ n := le_trans (by decide) m.hn
  simp only [X, Y, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
  ring

theorem tangent_nonneg : 0 ≤ m.tangent := by
  have hsum : ∑ i : Fin n, ((m.X (i, i) : ℤ) + m.Y (i, i) - m.T i) = 0 := by
    have h : (∑ i, (m.x i : ℤ)) + (∑ i, (m.y i : ℤ)) = ∑ i, (m.b i : ℤ) := by
      exact_mod_cast m.total
    simp only [X, Y, T, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, sum_sub_distrib,
      sum_add_distrib, sum_const, nsmul_eq_mul]
    linarith
  have h := sum_le_sum (s := univ) fun i _ =>
    m.tangent_compare (i, i) (z := m.T i) (by unfold T; omega) (by
      unfold T W K
      have := (m.hb i).2
      omega)
  rw [sum_add_distrib, ← mul_sum, hsum, mul_zero, add_zero] at h
  unfold tangent
  simp_rw [m.tangent_gap, mul_sum]
  rw [sum_comm]
  exact (sum_nonneg fun _ _ => Int.natCast_nonneg _).trans h

theorem target_pos : 0 < twiceF m.W m.target / 2 := by
  have h := m.tangent_target_drop (show 0 < m.K from Nat.succ_pos _)
  have hw : 0 ∈ range m.W := mem_range.mpr (by unfold W K; omega)
  apply (Nat.le_div_iff_mul_le (show 0 < 2 by decide)).mpr
  refine le_trans ?_ (single_le_sum (f := fun t => m.target t * (m.target t + 1))
    (fun _ _ => Nat.zero_le _) hw)
  exact Nat.mul_le_mul (by omega) (by omega)

private lemma tangent_chi_le (z t : ℕ) : chi z t ≤ 1 := by
  unfold chi
  split <;> omega

private lemma tangent_target_le (t : ℕ) : m.target t ≤ 2 * n ^ 2 + n := by
  calc
    m.target t ≤ ∑ _ : Fin n, (n * 2 + 1) := by
      apply sum_le_sum
      intro i _
      exact Nat.add_le_add (Nat.mul_le_mul (Nat.sub_le _ _)
        (Nat.add_le_add (tangent_chi_le _ _) (tangent_chi_le _ _))) (tangent_chi_le _ _)
    _ = _ := by simp; ring

private lemma tangent_baseline_le (t : ℕ) : m.baseline t ≤ 2 * n ^ 2 := by
  rw [m.tangent_baseline]
  calc
    _ ≤ ∑ _ : Fin n, n * 2 := by
      apply sum_le_sum
      intro i _
      exact Nat.mul_le_mul_left _ (Nat.add_le_add (tangent_chi_le _ _) (tangent_chi_le _ _))
    _ = _ := by simp; ring

private lemma tangent_weighted_le (f : ℕ → ℤ) (b : ℕ) (hf : ∀ t, f t ≤ b) :
    (∑ t ∈ range m.W, (m.target t : ℤ) * f t).toNat ≤ m.W * (2 * n ^ 2 + n) * b := by
  apply Int.toNat_le.mpr
  calc
    _ ≤ #(range m.W) • ((↑(2 * n ^ 2 + n : ℕ) : ℤ) * b) := by
      apply sum_le_card_nsmul
      intro t _
      exact (mul_le_mul_of_nonneg_left (hf t) (Int.natCast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (m.tangent_target_le t))
          (Int.natCast_nonneg _))
    _ = _ := by simp [mul_assoc]

theorem D_le (e : Leg n) : m.D e ≤ m.W * (2 * n ^ 2 + n) * 2 := by
  unfold D saving
  apply m.tangent_weighted_le
  intro t
  have := tangent_chi_le (m.X e) t
  have := tangent_chi_le (m.Y e) t
  omega

theorem Astar_le : m.Astar ≤ m.W * (2 * n ^ 2 + n) * (2 * n ^ 2 + n + 1) +
    m.W * (2 * n ^ 2 + n) * (2 * n ^ 2) := by
  unfold Astar
  refine Nat.add_le_add ((Nat.div_le_self _ _).trans ?_) ?_
  · calc
      _ ≤ #(range m.W) • ((2 * n ^ 2 + n) * (2 * n ^ 2 + n + 1)) := by
        apply sum_le_card_nsmul
        intro t _
        have h := m.tangent_target_le t
        exact Nat.mul_le_mul h (Nat.add_le_add_right h _)
      _ = _ := by simp [smul_eq_mul, mul_assoc]
  · unfold tangent
    apply m.tangent_weighted_le
    intro t
    exact (sub_le_self _ (Int.natCast_nonneg _)).trans (Int.ofNat_le.mpr (m.tangent_baseline_le t))

end NMTSInstance
end Tangent

/-! ## The exact square remainder -/

section Convex
namespace NMTSInstance

variable {n : ℕ} (m : NMTSInstance n)

private theorem convex_chi_sum {z W : ℕ} (hz : z ≤ W) :
    ∑ t ∈ range W, chi z t = z := by
  have hf : (range W).filter (· < z) = range z := by
    ext t
    simp only [mem_filter, mem_range]
    exact and_iff_right_of_imp fun h => h.trans_le hz
  simp [chi, hf]

-- Bundling preserves total weight, and the NMTS balance gives the same target mass.
private theorem convex_mass_match (I : Finset (Leg n)) :
    ∑ t ∈ range m.W, jobCount m.X m.Y I t = ∑ t ∈ range m.W, m.target t := by
  have hxy (e : Leg n) : m.X e + m.Y e ≤ m.W := by
    unfold X Y W K
    have := m.hx e.1
    have := m.hy e.2
    omega
  have hT (i : Fin n) : m.T i ≤ m.W := by
    unfold T W K
    have := (m.hb i).2
    omega
  have htotal : ∑ i, m.T i = ∑ i, ((m.K + m.x i) + (3 * m.K + m.y i)) := by
    simp only [T, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← m.total]
    ring
  calc
    _ = ∑ e, (m.X e + m.Y e) := by
      unfold jobCount
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      have h := hxy e
      by_cases he : e ∈ I
      · simp only [he, ite_true, convex_chi_sum h]
      · simp only [he, ite_false, sum_add_distrib, convex_chi_sum (show m.X e ≤ m.W by omega),
          convex_chi_sum (show m.Y e ≤ m.W by omega)]
    _ = n * ∑ i, ((m.K + m.x i) + (3 * m.K + m.y i)) := by
      rw [Fintype.sum_prod_type]
      simp only [X, Y, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_id, ← mul_sum]
      ring
    _ = _ := by
      unfold target
      rw [sum_comm]
      have hn : n - 1 + 1 = n := Nat.sub_add_cancel (by have := m.hn; omega)
      conv_lhs => lhs; rw [← hn]
      rw [add_mul, one_mul, mul_sum]
      conv_lhs => rhs; rw [← htotal]
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      have hx : m.K + m.x i ≤ m.W := (Nat.le_add_right _ _).trans (hxy (i, i))
      have hy : 3 * m.K + m.y i ≤ m.W := (Nat.le_add_left _ _).trans (hxy (i, i))
      rw [sum_add_distrib, ← mul_sum, sum_add_distrib, convex_chi_sum hx, convex_chi_sum hy,
        convex_chi_sum (hT i)]

private theorem convex_savings_sum (hs : ∀ e, (m.Y e : ℤ) ≤ m.saving e) (I : Finset (Leg n)) :
    (∑ e ∈ I, (m.D e : ℤ)) = ∑ t ∈ range m.W, (m.target t : ℤ) *
      ((m.baseline t : ℤ) - jobCount m.X m.Y I t) := by
  have hD (e : Leg n) : (m.D e : ℤ) = m.saving e :=
    Int.toNat_of_nonneg ((Int.natCast_nonneg _).trans (hs e))
  simp_rw [hD, saving]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [← mul_sum]
  congr 1
  unfold baseline jobCount
  rw [Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib,
    ← sum_subset (subset_univ I) (fun e _ h => by simp [h])]
  apply sum_congr rfl
  intro e he
  simp [he]

/-- The price minus twice the threshold equals the squared suffix-count error. -/
theorem price_gap (hs : ∀ e, (m.Y e : ℤ) ≤ m.saving e) (ht : 0 ≤ m.tangent)
    (I : Finset (Leg n)) :
    (price m.X m.Y m.D m.W I = 2 * m.Astar ↔ ∀ t < m.W, jobCount m.X m.Y I t = m.target t) ∧
      2 * m.Astar ≤ price m.X m.Y m.D m.W I := by
  let c := jobCount m.X m.Y I
  have hmass : ∑ t ∈ range m.W, ((c t : ℤ) - m.target t) = 0 := by
    rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, m.convex_mass_match I, sub_self]
  have hlin : (∑ t ∈ range m.W, (2 * (m.target t : ℤ) + 1) * ((c t : ℤ) - m.target t)) +
      2 * (∑ e ∈ I, (m.D e : ℤ)) = 2 * m.tangent := by
    rw [m.convex_savings_sum hs I]
    conv_rhs => rw [← add_zero (2 * m.tangent), ← hmass]
    unfold tangent
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    dsimp [c]
    ring
  have hgap : (price m.X m.Y m.D m.W I : ℤ) - 2 * m.Astar =
      ∑ t ∈ range m.W, ((c t : ℤ) - m.target t) ^ 2 := by
    have hdiv : 2 ∣ twiceF m.W m.target := dvd_sum fun _ _ => Nat.two_dvd_mul_add_one _
    have hhalf := Nat.mul_div_cancel' hdiv
    have hF := twiceF_sub m.W c m.target
    rw [← Nat.cast_sum] at hlin
    unfold price Astar
    unfold c at *
    omega
  have hnonneg (t : ℕ) (_ : t ∈ range m.W) : 0 ≤ ((c t : ℤ) - m.target t) ^ 2 := sq_nonneg _
  have hzero := sum_eq_zero_iff_of_nonneg hnonneg
  simp only [mem_range, sq_eq_zero_iff, sub_eq_zero, Nat.cast_inj] at hzero
  rw [← hzero]
  have := sum_nonneg hnonneg
  omega

end NMTSInstance
end Convex

/-! ## The two graph families -/

section Shape

open SimpleGraph
open scoped Sym2

variable {s : ℕ} {L : Type} [Fintype L] [DecidableEq L] (f : L → Fin s)
  (p : Problem (V s L)) (hp : p.Adj = edge f)

private def shapeParent : V s L → V s L
  | .inl i => port ⟨i.val - 1, by omega⟩
  | .inr (e, false) => port (f e)
  | .inr (e, true) => mid e

omit [Fintype L] [DecidableEq L] in
private lemma shapeParent_of_edge (hs : 0 < s) {x y : V s L} (h : edge f x y) :
    y ≠ port ⟨0, hs⟩ ∧ shapeParent f y = x := by
  rcases x with (i | ⟨e, b⟩) <;> rcases y with (j | ⟨d, c⟩) <;> simp [edge] at h
  · simp [shapeParent, port, Fin.ext_iff]; omega
  · obtain ⟨rfl, rfl⟩ := h
    simp [shapeParent, port]
  · obtain ⟨rfl, rfl, rfl⟩ := h
    simp [shapeParent, port, mid]

include hp

private lemma shapePortMid (e : L) : (queryGraph p).Adj (port (f e)) (mid e) := by
  simp [queryGraph, CrossAdj, hp, port, mid, edge]

private lemma shapeMidTip (e : L) : (queryGraph p).Adj (mid e) (tip e) := by
  simp [queryGraph, CrossAdj, hp, mid, tip, edge]

private lemma shapeConnected (hs : 0 < s) : (queryGraph p).Connected := by
  let root : V s L := port ⟨0, hs⟩
  have hport : ∀ i : Fin s, (queryGraph p).Reachable root (port i) := by
    rintro ⟨i, hi⟩
    induction i with
    | zero => exact .rfl
    | succ i ih =>
      have h : (queryGraph p).Adj (port ⟨i, by omega⟩) (port ⟨i + 1, hi⟩) := by
        simp [queryGraph, CrossAdj, hp, edge, port]
      exact (ih (by omega)).trans h.reachable
  have hroot : ∀ x, (queryGraph p).Reachable root x := by
    rintro (i | ⟨e, _ | _⟩)
    · exact hport i
    · exact (hport (f e)).trans (shapePortMid f p hp e).reachable
    · exact ((hport (f e)).trans (shapePortMid f p hp e).reachable).trans
        (shapeMidTip f p hp e).reachable
  exact @SimpleGraph.Connected.mk _ _ (fun x y => (hroot x).symm.trans (hroot y)) ⟨root⟩

theorem graph_tree (hs : 0 < s) : (queryGraph p).IsTree := by
  classical
  have hc := shapeConnected f p hp hs
  refine isTree_iff_connected_and_card.mpr ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  let children : Finset (V s L) := univ.erase (port ⟨0, hs⟩)
  have he : (queryGraph p).edgeFinset ⊆ children.image (fun v => s(shapeParent f v, v)) := by
    intro a ha
    induction a using Sym2.ind with
    | _ x y =>
      have h : CrossAdj p x y := (show (queryGraph p).Adj x y from mem_edgeFinset.mp ha).2
      rw [CrossAdj, hp] at h
      rcases h with h | h
      · obtain ⟨hne, rfl⟩ := shapeParent_of_edge f hs h
        exact mem_image.mpr ⟨y, by simp [children, hne], rfl⟩
      · obtain ⟨hne, rfl⟩ := shapeParent_of_edge f hs h
        exact mem_image.mpr ⟨x, by simp [children, hne], Sym2.eq_swap⟩
  have hle := (card_le_card he).trans card_image_le
  simp only [children, edgeFinset_card, card_erase_of_mem (mem_univ _), card_univ] at hle
  have hpos := Fintype.card_pos_iff.mpr (show Nonempty (V s L) from ⟨port ⟨0, hs⟩⟩)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

theorem graph_degree (hf : Function.Injective f) (v : V s L) :
    ((queryGraph p).neighborSet v).ncard ≤ 3 := by
  classical
  -- At a port, distinguish the two path directions and the attached leg.
  let slot : V s L → Option Bool
    | .inl i => some (decide (edge f v (.inl i)))
    | .inr _ => none
  have hinj : Set.InjOn slot ((queryGraph p).neighborSet v) := by
    rintro (i | ⟨e, b⟩) hx (j | ⟨d, c⟩) hy he <;> simp [slot] at he
    · rcases v with (k | ⟨a, t⟩) <;>
        simp [mem_neighborSet, queryGraph, CrossAdj, hp, edge] at hx hy he ⊢
      · omega
      · exact hx.1.trans hy.1.symm
    · rcases v with (k | ⟨a, t⟩) <;>
        simp [mem_neighborSet, queryGraph, CrossAdj, hp, edge] at hx hy ⊢
      · exact ⟨hf (hx.1.symm.trans hy.1), hx.2.trans hy.2.symm⟩
      · grind
  rw [← hinj.ncard_image]
  simpa [Nat.card_eq_fintype_card] using Set.ncard_le_card (slot '' (queryGraph p).neighborSet v)

theorem spider_diam (hs : s = 1) (hl : 2 ≤ Fintype.card L) : (queryGraph p).diam = 4 := by
  subst s
  have ht := graph_tree f p hp (by decide)
  have hc := ht.connected
  have hub (e : L) : (queryGraph p).Adj (port 0) (mid e) := by
    simpa [Subsingleton.elim (f e) 0] using shapePortMid f p hp e
  apply le_antisymm
  · have radius : ∀ v, (queryGraph p).dist (port 0) v ≤ 2 := by
      rintro (i | ⟨e, _ | _⟩)
      · simp [port, Subsingleton.elim i 0]
      · exact (dist_eq_one_iff_adj.mpr (hub e)).trans_le (by decide)
      · exact hc.dist_triangle.trans (add_le_add (dist_eq_one_iff_adj.mpr (hub e)).le
          (dist_eq_one_iff_adj.mpr (shapeMidTip f p hp e)).le)
    obtain ⟨x, y, hxy⟩ := exists_dist_eq_diam (G := queryGraph p)
    rw [← hxy]
    exact hc.dist_triangle.trans (add_le_add (dist_comm.trans_le (radius x)) (radius y))
  · obtain ⟨e, d, hne⟩ := Fintype.exists_pair_of_one_lt_card hl
    let route : (queryGraph p).Walk (tip e) (tip d) :=
      .cons (shapeMidTip f p hp e).symm (.cons (hub e).symm
        (.cons (hub d) (.cons (shapeMidTip f p hp d) .nil)))
    have hr : route.IsPath := by
      simp [Walk.isPath_def, route, Walk.support, tip, mid, port, hne]
    obtain ⟨w, hw, hdist⟩ := hc.exists_path_of_dist (tip e) (tip d)
    have heq : route = w := congrArg Subtype.val
      ((isAcyclic_iff_subsingleton_path.mp ht.isAcyclic _ _).elim ⟨route, hr⟩ ⟨w, hw⟩)
    have h := dist_le_diam (connected_iff_ediam_ne_top.mp hc) (u := tip e) (v := tip d)
    rw [← hdist, ← heq] at h
    exact h

end Shape

/-! ## The diameter-three contrast -/

section Diameter

open SimpleGraph LeafQuotient

variable {R : Type*} [Fintype R] {G : SimpleGraph R}

/-- The vertices of degree at least two, without any decidability requirement on edges. -/
def nonLeaves (G : SimpleGraph R) : Finset R :=
  univ.filter fun v => 1 < (G.neighborSet v).ncard

/-- Extend the unique path at both ends. Each new edge costs one unit of diameter. -/
private theorem nonLeaves_dist_eq_one (ht : G.IsTree) (hd : G.diam ≤ 3) {x y : R}
    (hx : x ∈ nonLeaves G) (hy : y ∈ nonLeaves G) (hne : x ≠ y) : G.dist x y = 1 := by
  obtain ⟨p, hp, hlen⟩ := ht.connected.exists_path_of_dist x y
  obtain ⟨a, ha, ha_ne⟩ := (Set.one_lt_ncard_iff_nontrivial.mp
    (mem_filter.mp hx).2).exists_ne p.snd
  have hadj : G.Adj a x := (G.mem_neighborSet x a |>.mp ha).symm
  have hp' : (Walk.cons hadj p).IsPath :=
    (Walk.cons_isPath_iff _ _).mpr ⟨hp, fun h => ha_ne (ht.isAcyclic.eq_snd_of_adj_start hp ha h)⟩
  obtain ⟨b, hb, hb_ne⟩ := (Set.one_lt_ncard_iff_nontrivial.mp
    (mem_filter.mp hy).2).exists_ne (Walk.cons hadj p).penultimate
  change G.Adj y b at hb
  have hpath := hp'.concat (fun h => hb_ne (ht.isAcyclic.eq_penultimate_of_adj_end hp' hb h)) hb
  obtain ⟨q, hq, hdist⟩ := ht.connected.exists_path_of_dist a b
  have heq := Subtype.mk.inj ((ht.isAcyclic.subsingleton_path a b).elim ⟨_, hpath⟩ ⟨q, hq⟩)
  have := ht.connected.nonempty
  have hbound : q.length ≤ 3 := hdist.trans_le ((dist_le_diam
    (connected_iff_ediam_ne_top.mp ht.connected)).trans hd)
  rw [← heq, Walk.length_concat, Walk.length_cons, hlen] at hbound
  have := ht.connected.pos_dist_of_ne hne
  omega

/-- In a tree of diameter at most three, three non-leaves would form a triangle. -/
theorem nonLeaves_card_le_two (ht : G.IsTree) (hd : G.diam ≤ 3) : (nonLeaves G).card ≤ 2 := by
  by_contra! h
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.mp h
  have hadj := dist_eq_one_iff_adj.mp (nonLeaves_dist_eq_one ht hd hy hz hyz)
  exact ht.dist_ne_of_adj x hadj ((nonLeaves_dist_eq_one ht hd hx hy hxy).trans
    (nonLeaves_dist_eq_one ht hd hx hz hxz).symm)

private theorem exists_small_core (ht : G.IsTree) (hd : G.diam ≤ 3) :
    ∃ K : Finset R, K.Nonempty ∧ K.card ≤ 2 ∧ nonLeaves G ⊆ K := by
  by_cases h : (nonLeaves G).Nonempty
  · exact ⟨_, h, nonLeaves_card_le_two ht hd, Subset.rfl⟩
  · obtain ⟨v⟩ := ht.connected.nonempty
    exact ⟨{v}, singleton_nonempty v, by simp, by simp [not_nonempty_iff_eq_empty.mp h]⟩

/-- On a path from a vertex outside the core to the core, the first neighbor
is either the destination or itself has two neighbors. -/
private theorem unique_neighbor_in_core (hc : G.Connected) {K : Finset R} (hne : K.Nonempty)
    (hsub : nonLeaves G ⊆ K) {v : R} (hv : v ∉ K) :
    ∃ w ∈ K, ∀ z, G.Adj v z ↔ z = w := by
  have hdeg : (G.neighborSet v).ncard ≤ 1 :=
    le_of_not_gt fun h => hv (hsub (mem_filter.mpr ⟨mem_univ _, h⟩))
  obtain ⟨a, ha⟩ := hne
  obtain ⟨walk, hpath, _⟩ := hc.exists_path_of_dist v a
  cases walk with
  | nil => exact False.elim (hv ha)
  | @cons _ w _ hvw tail =>
    refine ⟨w, ?_, fun z => ⟨fun hz => Set.ncard_le_one_iff_subsingleton.mp hdeg hz hvw,
      fun heq => heq.symm ▸ hvw⟩⟩
    cases tail with
    | nil => exact ha
    | @cons _ z _ hwz t =>
      apply hsub
      refine mem_filter.mpr ⟨mem_univ _, Set.one_lt_ncard_iff_nontrivial.mpr
        ⟨v, hvw.symm, z, hwz, ?_⟩⟩
      intro heq
      exact ((Walk.cons_isPath_iff _ _).mp hpath).2 (by simp [heq])

variable [DecidableEq R] {p : Problem R}

/-- Use the non-leaves as colors and anchors; if there are none, retain one
arbitrary vertex as the core. This also covers the one- and two-vertex trees. -/
theorem diameter_three_layout (ht : (queryGraph p).IsTree) (hd : (queryGraph p).diam ≤ 3)
    (hloop : ∀ v, ¬ p.Adj v v) :
    ∃ K : Finset R, ∃ d : Layout p K, core d univ = K ∧ K.card ≤ 2 ∧
      (∀ v, d.anchor v = (d.color v : R)) := by
  obtain ⟨K, hne, hsize, hsub⟩ := exists_small_core ht hd
  have hcolor (v : R) : ∃ k : K, v ∉ K → ∀ w, CrossAdj p v w ↔ w = k.val := by
    by_cases hv : v ∈ K
    · exact ⟨⟨v, hv⟩, fun h => False.elim (h hv)⟩
    obtain ⟨a, ha, hadj⟩ := unique_neighbor_in_core ht.connected hne hsub hv
    refine ⟨⟨a, ha⟩, fun _ w => ?_⟩
    change CrossAdj p v w ↔ w = a
    rw [← hadj w]
    exact ⟨fun h => ⟨by rintro rfl; exact hloop v (h.elim id id), h⟩, fun h => h.2⟩
  choose color hc using hcolor
  let d : Layout p K := {
    H := univ \ K
    anchor := fun v => (color v).val
    color := color
    anchor_core := fun v _ h => (mem_sdiff.mp h).2 (color v).property
    pendant := fun v hv => hc v (mem_sdiff.mp hv).2 }
  exact ⟨K, d, by ext; simp [core, d], hsize, fun _ => rfl⟩

/-- A table indexed only by the core subset and counts. Profiles are not keys
when minimizing without shape restrictions. -/
def diameterStates {C : Type*} [Fintype C] [DecidableEq C] (d : Layout p C) :
    Finset (Finset R × (C → ℕ)) :=
  (core d univ).powerset ×ˢ
    (univ : Finset (C → Fin (Fintype.card R + 1))).image (fun f c => (f c).val)

theorem mem_diameterStates {C : Type*} [Fintype C] [DecidableEq C] {d : Layout p C}
    {charge : RootCharge R C} {A h s z} (hr : Derives d charge A h s z) :
    (A, h) ∈ diameterStates d := by
  obtain ⟨_, hdis, hcap⟩ := hr.feasible
  refine mem_product.mpr ⟨mem_powerset.mpr ?_, mem_image.mpr ?_⟩
  · exact fun v hv => mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp hdis hv⟩
  · exact ⟨fun c => ⟨h c, Nat.lt_succ_of_le ((hcap c).trans (card_le_univ _))⟩, mem_univ _, rfl⟩

private theorem diameterStates_bound {K : Finset R} {d : Layout p K}
    (hcore : core d univ = K) (hk : K.card ≤ 2) :
    (diameterStates d).card ≤ 4 * (Fintype.card R + 1) ^ 2 := by
  rw [diameterStates, card_product, card_powerset, hcore]
  apply Nat.mul_le_mul (show 2 ^ K.card ≤ 2 ^ 2 from Nat.pow_le_pow_right (by decide) hk)
  refine card_image_le.trans ?_
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  exact Nat.pow_le_pow_right (Nat.succ_pos _) hk

/-- The same quadratic table suffices for every choice of nonnegative vertex
and edge factors. The floor may be arbitrary; no uniformity of leaf weights is needed. -/
theorem diameter_three_exact (ht : (queryGraph p).IsTree) (hd : (queryGraph p).diam ≤ 3)
    (hloop : ∀ v, ¬ p.Adj v v) :
    ∃ K : Finset R, ∃ d : Layout p K, core d univ = K ∧ K.card ≤ 2 ∧
      (∀ v, d.anchor v = (d.color v : R)) ∧
      (diameterStates d).card ≤ 4 * (Fintype.card R + 1) ^ 2 ∧
      ∀ (base : R → ℚ) (factor : Finset R → ℚ) (floor : ℚ),
        (∀ v, 0 ≤ base v) → (∀ e ∈ queryEdges p, 0 ≤ factor e) →
        (∀ S, p.card S = max floor
          ((∏ v ∈ S, base v) * ∏ e ∈ edgesIn (queryEdges p) S, factor e)) →
        let charge := relaxedCharge d
          (fun A => (∏ v ∈ A, base v) * ∏ e ∈ edgesIn (queryEdges p) A, factor e)
          (fun v => base v * factor (anchorEdge d v)) floor
        ∀ z, ((∃ s, Derives d charge (core d univ) (inventory d univ) s z) ∧
          (∀ s w, Derives d charge (core d univ) (inventory d univ) s w → z ≤ w)) ↔
          IsOptimumValue p z := by
  obtain ⟨K, d, hcore, hk, ha⟩ := diameter_three_layout ht hd hloop
  refine ⟨K, d, hcore, hk, ha, diameterStates_bound hcore hk, ?_⟩
  intro base factor floor hb hf hcard
  have he : ∀ e, e ∈ queryEdges p ↔ EdgeWithin p univ e := by
    intro e
    simp [mem_queryEdges, EdgeWithin]
  refine per_anchor_optimum_iff ?_ (hasProductCard_of_induced d he base factor floor hcard) ?_ ?_
  · intro u _ v _ h
    rw [ha u, ha v, h]
  · intro A
    exact mul_nonneg (prod_nonneg fun v _ => hb v)
      (prod_nonneg fun e h => hf e (mem_filter.mp h).1)
  · intro v hv
    apply mul_nonneg (hb v)
    apply hf
    exact mem_queryEdges.mpr ⟨v, d.anchor v, fun h => d.anchor_core v hv (h ▸ hv),
      (d.pendant v hv _).mpr rfl, rfl⟩

end Diameter

/-! ## Projecting arbitrary bushy plans onto the ports and jobs -/

section PlanLower

variable {s : ℕ} {L : Type} [Fintype L] [DecidableEq L]

-- At a partial support, only already attached jobs enter the suffix potential.
private def attachedCount (X Y : L → ℕ) (S : Finset (V s L)) (I : Finset L) (t : ℕ) :=
  ∑ e, if e ∈ I then chi (X e + Y e) t else
    (if mid e ∈ S then chi (X e) t else 0) + (if tip e ∈ S then chi (Y e) t else 0)

private def BundlesOn (S : Finset (V s L)) (I : Finset L) : Prop :=
  ∀ e ∈ I, mid e ∈ S ∧ tip e ∈ S

private def PricedOn (X Y D : L → ℕ) (W : ℕ) (S : Finset (V s L)) (a : ℕ) : Prop :=
  ∃ I, BundlesOn S I ∧
    (∑ t ∈ range W, attachedCount X Y S I t) ≤ ∑ v ∈ S, weight X Y v ∧
    twiceF W (attachedCount X Y S I) + 2 * ∑ e ∈ I, D e ≤ 2 * a

private theorem attachedCount_union (X Y : L → ℕ) {S T : Finset (V s L)} {I J : Finset L}
    (hd : Disjoint S T) (hi : BundlesOn S I) (hj : BundlesOn T J) (t : ℕ) :
    attachedCount X Y (S ∪ T) (I ∪ J) t =
      attachedCount X Y S I t + attachedCount X Y T J t := by
  unfold attachedCount
  rw [← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : e ∈ I
  · have hm := disjoint_left.mp hd (hi e h).1
    have ht := disjoint_left.mp hd (hi e h).2
    have hne : e ∉ J := fun he => hm (hj e he).1
    simp [h, hne, hm, ht]
  by_cases k : e ∈ J
  · simp [k, h, disjoint_left.mp hd.symm (hj e k).1, disjoint_left.mp hd.symm (hj e k).2]
  have splitMem (v : V s L) (z : ℕ) : (if v ∈ S ∪ T then z else 0) =
      (if v ∈ S then z else 0) + (if v ∈ T then z else 0) := by
    by_cases hv : v ∈ S
    · simp [hv, disjoint_left.mp hd hv]
    · simp [hv]
  have hne : e ∉ I ∪ J := by simp [h, k]
  simp only [hne, h, k, ite_false, splitMem]
  ac_rfl

private theorem attached_chi_sum_le (W z : ℕ) : (∑ t ∈ range W, chi z t) ≤ z := by
  unfold chi
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  exact (card_le_card (show (range W).filter (· < z) ⊆ range z from
    fun _ h => mem_range.mpr (mem_filter.mp h).2)).trans_eq (card_range z)

private theorem attached_twiceF_step (W z : ℕ) (c d : ℕ → ℕ) (h : ∀ t, d t = c t + chi z t) :
    twiceF W d ≤ twiceF W c + 2 * ∑ t ∈ range W, d t := by
  unfold twiceF
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  rw [h, chi]
  split
  · exact le_of_eq (by ring)
  · simp

private def LegPacket (X Y D : L → ℕ) (S : Finset (V s L)) (a : ℕ) : Prop :=
  ∃ I, BundlesOn S I ∧ (∑ e ∈ I, D e) ≤ a ∧
    attachedCount X Y S I = chi (∑ v ∈ S, weight X Y v)

private theorem pricedOn_attach {X Y D : L → ℕ} {W a b : ℕ} {S T : Finset (V s L)}
    (hd : Disjoint S T) (hs : PricedOn X Y D W S a) (ht : LegPacket X Y D T b) :
    PricedOn X Y D W (S ∪ T) (a + b + ∑ v ∈ S ∪ T, weight X Y v) := by
  obtain ⟨I, hi, hsum, hprice⟩ := hs
  obtain ⟨J, hj, hcost, hcount⟩ := ht
  have hij : Disjoint I J := disjoint_left.mpr fun e he he' =>
    disjoint_left.mp hd (hi e he).1 (hj e he').1
  have stepCount (t : ℕ) : attachedCount X Y (S ∪ T) (I ∪ J) t =
      attachedCount X Y S I t + chi (∑ v ∈ T, weight X Y v) t := by
    rw [attachedCount_union X Y hd hi hj, hcount]
  have hmass : (∑ t ∈ range W, attachedCount X Y (S ∪ T) (I ∪ J) t) ≤
      ∑ v ∈ S ∪ T, weight X Y v := by
    simp only [stepCount, sum_add_distrib, sum_union hd]
    exact Nat.add_le_add hsum (attached_chi_sum_le _ _)
  refine ⟨I ∪ J, ?_, hmass, ?_⟩
  · intro e he
    rcases mem_union.mp he with h | h
    · exact ⟨mem_union_left _ (hi e h).1, mem_union_left _ (hi e h).2⟩
    · exact ⟨mem_union_right _ (hj e h).1, mem_union_right _ (hj e h).2⟩
  · rw [sum_union hij]
    have := attached_twiceF_step W _ _ _ stepCount
    omega

omit [Fintype L] in
private theorem projected_ports_union (S T : Finset (V s L)) :
    ports (S ∪ T) = ports S ∪ ports T := by
  ext i
  simp [ports]

private theorem detached_subset_leg {f : L → Fin s} {p : Problem (V s L)} (hp : p.Adj = edge f)
    (t : JoinTree (V s L)) (ht : NoCrossProducts p t) (hn : ports t.leafSet = ∅) :
    ∃ e, t.leafSet ⊆ {mid e, tip e} := by
  induction t with
  | leaf v =>
    rcases v with i | ⟨e, b⟩
    · have h : i ∈ ports (JoinTree.leaf (Sum.inl i : V s L)).leafSet := by simp [ports, port]
      rw [hn] at h
      exact absurd h (notMem_empty _)
    · exact ⟨e, by cases b <;> simp [mid, tip]⟩
  | join l r ihl ihr =>
    rw [JoinTree.leafSet_join, projected_ports_union, union_eq_empty] at hn
    obtain ⟨⟨x, hx, y, hy, hxy⟩, hl, hr⟩ := ht
    obtain ⟨e, he⟩ := ihl hl hn.1
    obtain ⟨d, hd⟩ := ihr hr hn.2
    have h : e = d := by
      have hx' := he hx
      have hy' := hd hy
      simp only [mem_insert, mem_singleton] at hx' hy'
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
        simp [CrossAdj, hp, mid, tip, edge, eq_comm] at hxy <;> exact hxy
    subst d
    exact ⟨e, by rw [JoinTree.leafSet_join]; exact union_subset he hd⟩

private theorem detached_packet (X Y D : L → ℕ) (P : ℕ) {f : L → Fin s} {p : Problem (V s L)}
    (hp : p.Adj = edge f) (t : JoinTree (V s L)) (ht : NoCrossProducts p t)
    (hn : ports t.leafSet = ∅) : LegPacket X Y D t.leafSet (addCost (charge X Y D P) t) := by
  obtain ⟨e, he⟩ := detached_subset_leg hp t ht hn
  by_cases hm : mid e ∈ t.leafSet
  · rw [subset_insert_iff, subset_singleton_iff] at he
    have hs := insert_erase hm
    rcases he with h | h <;> rw [h] at hs <;> rw [← hs]
    · refine ⟨∅, by simp [BundlesOn], by simp, ?_⟩
      funext u
      simp [attachedCount, mid, tip, weight]
    · refine ⟨{e}, by simp [BundlesOn], ?_, ?_⟩
      · rw [sum_singleton]
        cases t with
        | leaf v =>
          have := congrArg Finset.card hs
          simp [mid, tip] at this
        | join l r =>
          rw [JoinTree.leafSet_join] at hs
          rw [addCost, ← hs, charge]
          simp [ports, port, mid, tip]
          omega
      · funext u
        unfold attachedCount
        rw [sum_eq_single e]
        · simp [mid, tip, weight]
        · intro d _ hd
          simp [mid, tip, hd]
        · simp
  · rw [subset_insert_iff_of_notMem hm, subset_singleton_iff] at he
    rw [he.resolve_left (leafSet_nonempty t).ne_empty]
    refine ⟨∅, by simp [BundlesOn], by simp, ?_⟩
    funext u
    simp [attachedCount, mid, tip, weight]

private def BarePorts (S : Finset (V s L)) : Prop :=
  ∀ e : L, mid e ∉ S ∧ tip e ∉ S

-- The projected tree accounts for b units of P. The remaining budget a either
-- pays for an early attachment, or certifies the price of jobs above the complete hub.
private def PortProjection (X Y D : L → ℕ) (W P : ℕ) (S : Finset (V s L)) (C : ℕ) : Prop :=
  ∃ (q : JoinTree (Fin s)) (b a : ℕ), q.leaves.length = (ports S).card ∧
    portCost s q = b ∧ b * P + a ≤ C ∧
    (P ≤ a ∨ (ports S ≠ univ → BarePorts S) ∧ PricedOn X Y D W S a)

private theorem bare_priced (X Y D : L → ℕ) (W a : ℕ) {S : Finset (V s L)} (h : BarePorts S) :
    PricedOn X Y D W S a := by
  have hz (t : ℕ) : attachedCount X Y S ∅ t = 0 := by
    simp [attachedCount, fun e => (h e).1, fun e => (h e).2]
  exact ⟨∅, by simp [BundlesOn], by simp [hz], by simp [twiceF, hz]⟩

private theorem projection_merge {X Y D : L → ℕ} {W P c d : ℕ} {S T : Finset (V s L)}
    (hd : Disjoint S T) (hs : (ports S).Nonempty) (ht : (ports T).Nonempty)
    (hl : PortProjection X Y D W P S c) (hr : PortProjection X Y D W P T d) :
    PortProjection X Y D W P (S ∪ T) (charge X Y D P (S ∪ T) + c + d) := by
  obtain ⟨l, b, a, hlen, hcost, hlc, hl⟩ := hl
  obtain ⟨r, b', a', hlen', hcost', hrc, hr⟩ := hr
  have hd' : Disjoint (ports S) (ports T) := disjoint_left.mpr fun i hi hj =>
    disjoint_left.mp hd (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hlenU : (l.join r).leaves.length = (ports (S ∪ T)).card := by
    rw [JoinTree.leaves_join, List.length_append, hlen, hlen', projected_ports_union,
      card_union_of_disjoint hd']
  refine ⟨l.join r, s - (ports (S ∪ T)).card + b + b', a + a', hlenU, ?_, ?_, ?_⟩
  · have hcard : (ports (S ∪ T)).card ≤ s := by simpa using card_le_univ (ports (S ∪ T))
    rw [portCost, hlenU, hcost, hcost', Nat.cast_add, Nat.cast_add, Nat.cast_sub hcard]
  · have hu : (ports (S ∪ T)).Nonempty := by
      rw [projected_ports_union]
      exact hs.mono subset_union_left
    rw [charge, ite_eq_left hu, Nat.add_mul, Nat.add_mul]
    omega
  · rcases hl with h | ⟨hl, _⟩
    · exact Or.inl (by omega)
    rcases hr with h | ⟨hr, _⟩
    · exact Or.inl (by omega)
    obtain ⟨i, hi⟩ := hs
    obtain ⟨j, hj⟩ := ht
    have hS := hl (fun he => disjoint_left.mp hd' (by rw [he]; exact mem_univ j) hj)
    have hT := hr (fun he => disjoint_left.mp hd' hi (by rw [he]; exact mem_univ i))
    have hU : BarePorts (S ∪ T) := by
      intro e
      simp [(hS e).1, (hS e).2, (hT e).1, (hT e).2]
    exact Or.inr ⟨fun _ => hU, bare_priced X Y D W _ hU⟩

private theorem projection_attach {X Y D : L → ℕ} {W P c d : ℕ} {S T : Finset (V s L)}
    (hd : Disjoint S T) (hs : (ports S).Nonempty) (ht : ports T = ∅)
    (hl : PortProjection X Y D W P S c) (hr : LegPacket X Y D T d) :
    PortProjection X Y D W P (S ∪ T) (charge X Y D P (S ∪ T) + c + d) := by
  obtain ⟨q, b, a, hlen, hcost, hlc, h⟩ := hl
  have hu : ports (S ∪ T) = ports S := by rw [projected_ports_union, ht, union_empty]
  refine ⟨q, b, a + d + charge X Y D P (S ∪ T), by rw [hu, hlen], hcost, by omega, ?_⟩
  rw [charge, hu, ite_eq_left hs]
  rcases h with ha | ⟨_, ha⟩
  · exact Or.inl (by omega)
  by_cases hall : ports S = univ
  · right
    refine ⟨fun hne => (hne hall).elim, ?_⟩
    rw [hall, card_univ, Fintype.card_fin, Nat.sub_self, zero_mul, zero_add]
    exact pricedOn_attach hd ha hr
  · have hlt : (ports S).card < s := by simpa using (card_lt_iff_ne_univ _).mpr hall
    have hp : P ≤ (s - (ports S).card) * P := Nat.le_mul_of_pos_left P (by omega)
    exact Or.inl (by omega)

private theorem plan_projection (X Y D : L → ℕ) (W P : ℕ) {f : L → Fin s}
    {p : Problem (V s L)} (hp : p.Adj = edge f) (t : JoinTree (V s L))
    (ht : On p t.leafSet t) (hn : (ports t.leafSet).Nonempty) :
    PortProjection X Y D W P t.leafSet (addCost (charge X Y D P) t) := by
  induction t with
  | leaf v =>
    cases v with
    | inr e => simp [ports, port] at hn
    | inl i =>
      rw [JoinTree.leafSet_leaf]
      have hb : BarePorts ({Sum.inl i} : Finset (V s L)) := by simp [BarePorts, mid, tip]
      have he : ports ({Sum.inl i} : Finset (V s L)) = {i} := by ext; simp [ports, port]
      exact ⟨.leaf i, 0, 0, by simp [he], by simp [portCost], by simp,
        Or.inr ⟨fun _ => hb, bare_priced X Y D W _ hb⟩⟩
  | join l r ihl ihr =>
    obtain ⟨hl, hr, _, hd, _⟩ := joinChildren ht
    rw [JoinTree.leafSet_join, projected_ports_union] at hn
    rw [JoinTree.leafSet_join, addCost]
    rcases eq_empty_or_nonempty (ports l.leafSet) with he | hne
    · rw [he, empty_union] at hn
      rw [union_comm, add_right_comm]
      exact projection_attach hd.symm hn he (ihr hr hn) (detached_packet X Y D P hp l hl.2.2 he)
    rcases eq_empty_or_nonempty (ports r.leafSet) with he | hne'
    · exact projection_attach hd hne he (ihl hl hne) (detached_packet X Y D P hp r hr.2.2 he)
    exact projection_merge hd hne hne' (ihl hl hne) (ihr hr hne')

theorem plan_lower (X Y D : L → ℕ) (W P : ℕ) (f : L → Fin s) (p : Problem (V s L))
    (hp : p.Adj = edge f) (hs : 0 < s) (t : JoinTree (V s L)) (ht : IsValidPlan p t) :
    portBase s P + P ≤ addCost (charge X Y D P) t ∨
    ∃ I : Finset L, 2 * portBase s P + price X Y D W I ≤ 2 * addCost (charge X Y D P) t := by
  have hall : ports t.leafSet = univ := by simp [ht.1.2, ports]
  have hn : (ports t.leafSet).Nonempty := ⟨⟨0, hs⟩, by rw [hall]; exact mem_univ _⟩
  obtain ⟨q, b, a, hlen, hcost, hbudget, hextra⟩ :=
    plan_projection X Y D W P hp t ⟨rfl, ht.1.1, ht.2⟩ hn
  rw [hall, card_univ, Fintype.card_fin] at hlen
  have hbase : portBase s P ≤ b * P := by
    apply Nat.mul_le_mul_right P
    have h := portCost_lower q
    dsimp only at h
    rw [hlen, hcost] at h
    by_cases h2 : 2 ≤ s
    · have hcast : (((s - 1) * (s - 2) : ℕ) : ℤ) ≤ 2 * (b : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ s from hs), Nat.cast_sub h2]
        simpa using h
      omega
    · simp [show s = 1 by omega]
  rcases hextra with h | ⟨_, I, _, _, hprice⟩
  · exact Or.inl (by omega)
  · have hc : attachedCount X Y t.leafSet I = jobCount X Y I := by
      funext u
      simp [attachedCount, ht.1.2, jobCount]
    rw [hc] at hprice
    refine Or.inr ⟨I, ?_⟩
    unfold price
    omega

end PlanLower

/-! ## Attaining the sorted spine price for any bundle set -/

section Upper

variable {s : ℕ} {L : Type} [Fintype L] [DecidableEq L]

omit [Fintype L] in
private theorem upper_join_nodup {a b : JoinTree (V s L)} (ha : a.leaves.Nodup)
    (hb : b.leaves.Nodup) (hd : Disjoint a.leafSet b.leafSet) :
    (a.join b).leaves.Nodup := by
  refine List.nodup_append.mpr ⟨ha, hb, ?_⟩
  rintro v hv _ hw rfl
  exact disjoint_left.mp hd (List.mem_toFinset.mpr hv) (List.mem_toFinset.mpr hw)

private theorem upper_portBase_step (n P : ℕ) :
    portBase (n + 2) P = portBase (n + 1) P + n * P := by
  have h : (n + 1) * n = n * (n - 1) + 2 * n := by
    cases n <;> simp; ring
  simp only [portBase, Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega,
    show n + 1 - 2 = n - 1 by omega, h, Nat.add_mul_div_left _ _ (by decide : 0 < 2), add_mul]

/-- After the first `m + 1` ports, the remaining joins cost `portBase (s - m) P`. -/
private theorem upper_port_chain (X Y D : L → ℕ) (P : ℕ) (f : L → Fin s)
    (p : Problem (V s L)) (hp : p.Adj = edge f) (m : ℕ) (hm : m < s) :
    ∃ t : JoinTree (V s L), t.leaves.Nodup ∧ NoCrossProducts p t ∧
      (∀ i : Fin s, port i ∈ t.leafSet ↔ i.val ≤ m) ∧
      (∀ v : L × Bool, Sum.inr v ∉ t.leafSet) ∧ (ports t.leafSet).card = m + 1 ∧
      (∑ v ∈ t.leafSet, weight X Y v) = 0 ∧
      addCost (charge X Y D P) t + portBase (s - m) P = portBase s P := by
  induction m with
  | zero =>
    let i : Fin s := ⟨0, hm⟩
    have hi : ports ({port i} : Finset (V s L)) = {i} := by ext; simp [ports, port]
    refine ⟨.leaf (port i), by simp, trivial, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; simp [port, Fin.ext_iff, i]
    · simp [port]
    · simp [hi]
    · simp [weight, port]
    · simp [addCost]
  | succ m ih =>
    obtain ⟨t, hn, ht, hs, hv, hc, hw, ha⟩ := ih (by omega)
    let i : Fin s := ⟨m, by omega⟩
    let j : Fin s := ⟨m + 1, hm⟩
    have hj : port j ∉ t.leafSet := by simp [hs, j]
    have hd : Disjoint t.leafSet ({port j} : Finset (V s L)) := by simpa using hj
    have hports : ports (t.leafSet ∪ {port j}) = insert j (ports t.leafSet) := by
      ext k
      rw [mem_insert, ports, ports, mem_filter, mem_filter, mem_union, mem_singleton]
      simp [port, or_comm]
    have hj' : j ∉ ports t.leafSet := by simp [ports, hj]
    have hw' : (∑ v ∈ t.leafSet ∪ {port j}, weight X Y v) = 0 := by
      rw [sum_union hd, hw]; simp [port, weight]
    refine ⟨t.join (.leaf (port j)), upper_join_nodup hn (by simp) (by simpa using hd),
      ⟨⟨port i, (hs i).mpr le_rfl, port j, by simp, Or.inl ?_⟩, ht, trivial⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hp]; rfl
    · intro k
      simp only [JoinTree.leafSet_join, JoinTree.leafSet_leaf, mem_union, hs, mem_singleton]
      simp only [port, Sum.inl.injEq, Fin.ext_iff, j]; omega
    · simp [hv, port]
    · rw [JoinTree.leafSet_join, JoinTree.leafSet_leaf, hports, card_insert_of_notMem hj', hc]
    · simpa only [JoinTree.leafSet_join, JoinTree.leafSet_leaf] using hw'
    · have hstep : portBase (s - m) P = portBase (s - (m + 1)) P + (s - (m + 1 + 1)) * P := by
        simpa only [show s - (m + 1 + 1) + 2 = s - m by omega,
          show s - (m + 1 + 1) + 1 = s - (m + 1) by omega] using
          upper_portBase_step (s - (m + 1 + 1)) P
      rw [addCost, JoinTree.leafSet_leaf, charge, hports, ite_eq_left (insert_nonempty _ _),
        card_insert_of_notMem hj', hc, hw', addCost]
      omega

/-- A false tag starts a leg; a true tag is a separate tip job only on unbundled legs. -/
private def upperJobs (I : Finset L) : Finset (L × Bool) :=
  univ.filter fun j => j.2 = false ∨ j.1 ∉ I

private def upperOwner (I : Finset L) (v : L × Bool) : L × Bool :=
  if v.1 ∈ I then (v.1, false) else v

private def upperSize (X Y : L → ℕ) (I : Finset L) (j : L × Bool) : ℕ :=
  if j.1 ∈ I then X j.1 + Y j.1 else if j.2 then Y j.1 else X j.1

private def upperFee (D : L → ℕ) (I : Finset L) (j : L × Bool) : ℕ :=
  if j.1 ∈ I then D j.1 else 0

omit [Fintype L] in
private theorem upper_owner_eq (I : Finset L) (v : L × Bool) (e : L) (tag : Bool) :
    upperOwner I v = (e, tag) ↔ v.1 = e ∧ (if e ∈ I then false else v.2) = tag := by
  rcases v with ⟨d, b⟩
  by_cases h : d = e
  · subst d; by_cases he : e ∈ I <;> simp [upperOwner, he]
  · by_cases hd : d ∈ I <;> simp [upperOwner, h, hd]

private theorem upper_job_tree (X Y D : L → ℕ) (P : ℕ) (f : L → Fin s)
    (p : Problem (V s L)) (hp : p.Adj = edge f) (I : Finset L) (j : L × Bool)
    (hj : j ∈ upperJobs I) (S : Finset (V s L)) (hport : port (f j.1) ∈ S)
    (hprev : j.2 = true → mid j.1 ∈ S) :
    ∃ b : JoinTree (V s L), b.leaves.Nodup ∧ NoCrossProducts p b ∧
      HasCrossingEdge p S b.leafSet ∧ (∀ i : Fin s, port i ∉ b.leafSet) ∧
      (∀ v, Sum.inr v ∈ b.leafSet ↔ upperOwner I v = j) ∧
      (∑ v ∈ b.leafSet, weight X Y v) = upperSize X Y I j ∧
      addCost (charge X Y D P) b = upperFee D I j := by
  rcases j with ⟨e, tag⟩
  have hm : p.Adj (port (f e)) (mid e) := by rw [hp]; exact ⟨rfl, rfl⟩
  have ht : p.Adj (mid e) (tip e) := by rw [hp]; exact ⟨rfl, rfl, rfl⟩
  by_cases he : e ∈ I
  · have : tag = false := by simpa [upperJobs, he] using hj
    subst tag
    refine ⟨.join (.leaf (mid e)) (.leaf (tip e)), by simp [mid, tip],
      ⟨⟨mid e, by simp, tip e, by simp, Or.inl ht⟩, trivial, trivial⟩,
      ⟨port (f e), hport, mid e, by simp, Or.inl hm⟩, by simp [port, mid, tip], ?_, ?_, ?_⟩
    · rintro ⟨d, b⟩; cases b <;> simp [upper_owner_eq, he, mid, tip]
    · simp [mid, tip, weight, upperSize, he]
    · have hnil : ports ({mid e, tip e} : Finset (V s L)) = ∅ := by
        ext; simp [ports, port, mid, tip]
      simp [addCost, charge, hnil, upperFee, he]
      simp [mid, tip]
  · cases tag with
    | false =>
      refine ⟨.leaf (mid e), by simp, trivial, ⟨port (f e), hport, mid e, by simp, Or.inl hm⟩,
        by simp [port, mid], ?_, by simp [mid, weight, upperSize, he],
        by simp [addCost, upperFee, he]⟩
      rintro ⟨d, b⟩; simp [upper_owner_eq, he, mid]
    | true =>
      refine ⟨.leaf (tip e), by simp, trivial, ⟨mid e, hprev rfl, tip e, by simp, Or.inl ht⟩,
        by simp [port, tip], ?_, by simp [tip, weight, upperSize, he],
        by simp [addCost, upperFee, he]⟩
      rintro ⟨d, b⟩; simp [upper_owner_eq, he, tip]

private theorem upper_sorted_jobs (X Y D : L → ℕ) (I : Finset L) :
    ∃ js : List (L × Bool), js.Nodup ∧ js.toFinset = upperJobs I ∧
      (js.map (upperSize X Y I)).Pairwise (· ≤ ·) ∧
      suffixCount (js.map (upperSize X Y I)) = jobCount X Y I ∧
      (js.map (upperFee D I)).sum = ∑ e ∈ I, D e := by
  let key := upperSize X Y I
  let cmp := fun a b => decide (key a ≤ key b)
  let js := (upperJobs I).toList.mergeSort cmp
  have hn : js.Nodup := List.nodup_mergeSort.mpr (nodup_toList _)
  have hset : js.toFinset = upperJobs I := by ext; simp [js]
  refine ⟨js, hn, hset, List.pairwise_map.mpr ?_, ?_, ?_⟩
  · have hs : js.Pairwise (fun a b => cmp a b = true) := by
      apply List.pairwise_mergeSort
      · exact fun _ _ _ a b => decide_eq_true ((of_decide_eq_true a).trans (of_decide_eq_true b))
      · intro a b; simp [cmp, le_total]
    simpa [cmp, key] using hs
  · funext t
    have count (xs : List (L × Bool)) : suffixCount (xs.map key) t =
        (xs.map fun j => chi (key j) t).sum := by
      induction xs with
      | nil => simp [suffixCount]
      | cons j xs ih =>
        unfold suffixCount at *
        by_cases h : t < key j <;> simp [h, chi, ih, add_comm]
    rw [count, ← List.sum_toFinset _ hn, hset, upperJobs, sum_filter, Fintype.sum_prod_type,
      jobCount]
    apply sum_congr rfl
    intro e _
    by_cases he : e ∈ I <;> simp [key, upperSize, he, add_comm]
  · have hI : I = univ.filter (fun e => e ∈ I) := by ext; simp
    rw [← List.sum_toFinset _ hn, hset, upperJobs, sum_filter, Fintype.sum_prod_type]
    conv_rhs => rw [hI, sum_filter]
    apply sum_congr rfl
    intro e _
    by_cases he : e ∈ I <;> simp [upperFee, he]

private theorem upper_spine_cons (x : ℕ) (xs : List ℕ) :
    spineCost (x :: xs) = (xs.length + 1) * x + spineCost xs := by
  unfold spineCost
  rw [List.length_cons, sum_range_succ']
  simp [add_comm]

/-- The seed contains all ports and precisely those leg vertices whose jobs are no longer
pending. Its weight is charged once per remaining join. -/
private theorem upper_attach_jobs (X Y D : L → ℕ) (P : ℕ) (f : L → Fin s)
    (p : Problem (V s L)) (hp : p.Adj = edge f) (hs : 0 < s) (hxy : ∀ e, X e < Y e)
    (I : Finset L) (js : List (L × Bool)) (hn : js.Nodup)
    (hj : ∀ j ∈ js, j ∈ upperJobs I) (ho : (js.map (upperSize X Y I)).Pairwise (· ≤ ·))
    (a : JoinTree (V s L)) (ha : a.leaves.Nodup) (ht : NoCrossProducts p a)
    (hport : ∀ i : Fin s, port i ∈ a.leafSet)
    (hleg : ∀ v, Sum.inr v ∈ a.leafSet ↔ upperOwner I v ∉ js) :
    ∃ t, IsValidPlan p t ∧ addCost (charge X Y D P) t = addCost (charge X Y D P) a +
      js.length * (∑ v ∈ a.leafSet, weight X Y v) + spineCost (js.map (upperSize X Y I)) +
      (js.map (upperFee D I)).sum := by
  induction js generalizing a with
  | nil =>
    refine ⟨a, ⟨⟨ha, ?_⟩, ht⟩, by simp [spineCost]⟩
    apply eq_univ_of_forall
    rintro (i | v)
    · exact hport i
    · simp [hleg]
  | cons j js ih =>
    obtain ⟨hnj, hn'⟩ := List.nodup_cons.mp hn
    obtain ⟨hmin, ho'⟩ := List.pairwise_cons.mp (List.map_cons ▸ ho)
    have hj₀ := hj j (by simp)
    have hprev : j.2 = true → mid j.1 ∈ a.leafSet := by
      rcases j with ⟨e, b⟩
      intro hb
      change b = true at hb
      subst b
      have he : e ∉ I := by simpa [upperJobs] using hj₀
      rw [mid, hleg]
      simp [upperOwner, he]
      intro h
      have hle := hmin _ (List.mem_map_of_mem h)
      simp [upperSize, he, (hxy e).not_ge] at hle
    obtain ⟨b, hb, hu, hc, hbp, hbl, hbw, hbc⟩ :=
      upper_job_tree X Y D P f p hp I j hj₀ _ (hport _) hprev
    have hd : Disjoint a.leafSet b.leafSet := by
      apply disjoint_left.mpr
      rintro (i | v) hv
      · exact hbp i
      · rw [hbl]; exact fun h => (hleg v).mp hv (List.mem_cons.mpr (.inl h))
    have hport' (i : Fin s) : port i ∈ (a.join b).leafSet := by simp [hport]
    have hleg' (v : L × Bool) : Sum.inr v ∈ (a.join b).leafSet ↔ upperOwner I v ∉ js := by
      rw [JoinTree.leafSet_join, mem_union, hleg, hbl, List.mem_cons]
      by_cases h : upperOwner I v = j <;> simp [h, hnj]
    obtain ⟨t, hv, heq⟩ := ih hn' (fun k hk => hj k (List.mem_cons_of_mem _ hk)) ho'
      (a.join b) (upper_join_nodup ha hb hd) ⟨hc, ht, hu⟩ hport' hleg'
    have hall : ports (a.leafSet ∪ b.leafSet) = univ := by
      ext i; simp [ports, hport]
    have hne : (univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, mem_univ _⟩
    refine ⟨t, hv, heq.trans ?_⟩
    rw [addCost, hbc, charge, hall, ite_eq_left hne, card_fin, Nat.sub_self, zero_mul, zero_add,
      JoinTree.leafSet_join, sum_union hd, hbw, List.length_cons, List.map_cons, upper_spine_cons,
      List.length_map, List.map_cons, List.sum_cons]
    ring

/-- Every choice of bundled legs attains its exact price after preassembling the port path. -/
theorem plan_upper (X Y D : L → ℕ) (W P : ℕ) (f : L → Fin s) (p : Problem (V s L))
    (hp : p.Adj = edge f) (hs : 0 < s) (hxy : ∀ e, X e < Y e) (hw : ∀ e, X e + Y e ≤ W)
    (I : Finset L) : ∃ t, IsValidPlan p t ∧
      2 * addCost (charge X Y D P) t = 2 * portBase s P + price X Y D W I := by
  obtain ⟨a, ha, ht, hport, hleg, _, hz, hbase⟩ :=
    upper_port_chain X Y D P f p hp (s - 1) (by omega)
  obtain ⟨js, hn, hset, ho, hc, hfee⟩ := upper_sorted_jobs X Y D I
  have hj (j) (h : j ∈ js) : j ∈ upperJobs I := by rw [← hset]; exact List.mem_toFinset.mpr h
  have hready (v : L × Bool) : Sum.inr v ∈ a.leafSet ↔ upperOwner I v ∉ js := by
    rw [← List.mem_toFinset, hset]
    by_cases h : v.1 ∈ I <;> simp [hleg, upperOwner, upperJobs, h]
  obtain ⟨t, hv, heq⟩ := upper_attach_jobs X Y D P f p hp hs hxy I js hn hj ho a ha ht
    (fun i => (hport i).mpr (by omega)) hready
  have hb : ∀ z ∈ js.map (upperSize X Y I), z ≤ W := by
    intro z h
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
    have := hw j.1
    unfold upperSize; split_ifs <;> omega
  have hf := orderedSpine_twiceF W _ ho hb
  rw [hc] at hf
  rw [show s - (s - 1) = 1 by omega] at hbase
  have hcost : addCost (charge X Y D P) a = portBase s P := by simpa [portBase] using hbase
  refine ⟨t, hv, ?_⟩
  rw [heq, hz, hcost, hfee, price, ← hf]
  ring

end Upper

/-! ## Rooted additive supports -/

section Linear
open scoped Classical

variable {s : ℕ} {L : Type}

private theorem unique_incoming_edge {f : L → Fin s} {x y v : V s L}
    (hx : edge f x v) (hy : edge f y v) : x = y := by
  rcases x with i | ⟨d, b⟩ <;> rcases y with j | ⟨e, c⟩ <;> rcases v with k | ⟨g, t⟩ <;>
    simp [edge] at * <;> grind

-- The crossing edge supplies the missing parent on its target side. The source
-- side keeps its exception; we identify it only after the join induction.
private def RootedSupport [DecidableEq L] (f : L → Fin s) (S : Finset (V s L)) : Prop :=
  ∃ z ∈ S, ∀ v ∈ S, v ≠ z → ∃ u ∈ S, edge f u v

private theorem rooted_union [DecidableEq L] {f : L → Fin s} {A B : Finset (V s L)}
    (hA : RootedSupport f A) (hB : RootedSupport f B) (hd : Disjoint A B)
    {x y : V s L} (hx : x ∈ A) (hy : y ∈ B) (hxy : edge f x y) :
    RootedSupport f (A ∪ B) := by
  obtain ⟨a, ha, hleft⟩ := hA
  obtain ⟨b, hb, hright⟩ := hB
  have hyb : y = b := by
    by_contra h
    obtain ⟨u, hu, huy⟩ := hright y hy h
    exact disjoint_left.mp hd hx (unique_incoming_edge huy hxy ▸ hu)
  subst b
  refine ⟨a, mem_union_left _ ha, ?_⟩
  intro v hv hne
  rcases mem_union.mp hv with h | h
  · obtain ⟨u, hu, huv⟩ := hleft v h hne
    exact ⟨u, mem_union_left _ hu, huv⟩
  · by_cases hvy : v = y
    · exact ⟨x, mem_union_left _ hx, hvy.symm ▸ hxy⟩
    obtain ⟨u, hu, huv⟩ := hright v h hvy
    exact ⟨u, mem_union_right _ hu, huv⟩

private theorem parent_filter_eq_erase [DecidableEq L] {f : L → Fin s} {S : Finset (V s L)}
    (hr : RootedSupport f S) {z : V s L} (hz : z ∈ S) (hn : ∀ u ∈ S, ¬edge f u z) :
    S.filter (fun v => ∃ u ∈ S, edge f u v) = S.erase z := by
  obtain ⟨a, _, hp⟩ := hr
  have hza : z = a := by
    by_contra hne
    obtain ⟨u, hu, huz⟩ := hp z hz hne
    exact hn u hu huz
  subst a
  ext v
  rw [mem_filter, mem_erase]
  constructor
  · rintro ⟨hv, u, hu, huv⟩
    exact ⟨fun h => hn u hu (h ▸ huv), hv⟩
  · exact fun ⟨hne, hv⟩ => ⟨hv, hp v hv hne⟩

private theorem support_without_ports [DecidableEq L] {f : L → Fin s} {S : Finset (V s L)}
    (hr : RootedSupport f S) (hn : ¬(ports S).Nonempty)
    (hcross : ∃ x ∈ S, ∃ y ∈ S, edge f x y) : ∃ e, S = {mid e, tip e} := by
  have hleg : ∀ u ∈ S, ∀ v, edge f u v → ∃ e, u = mid e ∧ v = tip e := by
    rintro (i | ⟨e, b⟩) hu v huv
    · exact (hn ⟨i, mem_filter.mpr ⟨mem_univ _, hu⟩⟩).elim
    · rcases v with j | ⟨d, c⟩ <;> simp [edge] at huv
      obtain ⟨rfl, rfl, rfl⟩ := huv
      exact ⟨_, rfl, rfl⟩
  obtain ⟨z, _, hp⟩ := hr
  have hm : ∀ d, mid d ∈ S → mid d = z := by
    intro d hd
    by_contra hne
    obtain ⟨u, hu, hud⟩ := hp _ hd hne
    obtain ⟨_, _, heq⟩ := hleg _ hu _ hud
    simp [mid, tip] at heq
  obtain ⟨x, hx, y, hy, hxy⟩ := hcross
  obtain ⟨e, rfl, rfl⟩ := hleg _ hx _ hxy
  have hz := hm e hx
  subst z
  refine ⟨e, Subset.antisymm ?_ ?_⟩
  · intro v hv
    by_cases h : v = mid e
    · simp [h]
    obtain ⟨u, hu, huv⟩ := hp v hv h
    obtain ⟨d, rfl, rfl⟩ := hleg _ hu _ huv
    have hde : d = e := by simpa [mid] using hm d hu
    simp [hde]
  · intro v hv
    rcases mem_insert.mp hv with rfl | h
    · exact hx
    · exact mem_singleton.mp h ▸ hy

variable [Fintype L] [DecidableEq L]

private theorem rooted_join_support {f : L → Fin s} {a : V s L → ℕ} {w : V s L → ℤ}
    {t : JoinTree (V s L)} {S : Finset (V s L)} (ht : On (encoded (edge f) a w) S t) :
    RootedSupport f S := by
  have hS := ht.1
  subst S
  induction t with
  | leaf v => simp [RootedSupport]
  | join l r ihl ihr =>
    obtain ⟨hl, hr, _, hdis, ⟨x, hx, y, hy, hxy⟩, _⟩ := joinChildren ht
    rw [JoinTree.leafSet_join]
    rcases hxy with h | h
    · exact rooted_union (ihl hl) (ihr hr) hdis hx hy h
    · rw [union_comm]
      exact rooted_union (ihr hr) (ihl hl) hdis.symm hy hx h

private theorem port_charge_sum (X Y D : L → ℕ) (P : ℕ) {f : L → Fin s}
    {S : Finset (V s L)} {i : Fin s} (hi : port i ∈ S)
    (hU : S.filter (fun v => ∃ u ∈ S, edge f u v) = S.erase (port i)) :
    (charge X Y D P S : ℤ) = penalty Y D P (port i : V s L) +
      ∑ v ∈ S.erase (port i), step X Y P v := by
  have hports : (ports S).Nonempty := ⟨i, by simp [ports, hi]⟩
  have hbound : (ports S).card ≤ s := by simpa using card_le_univ (ports S)
  have hcount : S.filter (fun v => v.isLeft) = (ports S).image Sum.inl := by
    ext v
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨hv, hleft⟩
      cases v with
      | inl j => exact ⟨j, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩
      | inr _ => cases hleft
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(mem_filter.mp hj).2, rfl⟩
  have hsum : (∑ v ∈ S.erase (port i), step X Y P v) =
      ∑ v ∈ S.erase (port i), ((weight X Y v : ℤ) - if v.isLeft then (P : ℤ) else 0) := by
    refine sum_congr rfl ?_
    intro v hv
    rw [← hU] at hv
    obtain ⟨u, _, huv⟩ := (mem_filter.mp hv).2
    rcases v with j | ⟨e, b⟩
    · have hj : j.val ≠ 0 := by
        rcases u with k | ⟨d, b⟩ <;> simp [edge] at huv
        omega
      simp [weight, step, hj]
    · cases b <;> simp [weight, step]
  rw [hsum, sum_erase_eq_sub hi, sum_sub_distrib, ← sum_filter, hcount, sum_const,
    card_image_of_injective _ Sum.inl_injective, nsmul_eq_mul, charge, ite_eq_left hports]
  have hs : 1 ≤ s := Fin.pos i
  simp only [penalty, port, weight, Sum.isLeft, ite_true, Nat.cast_add, Nat.cast_mul,
    Nat.cast_sub hbound, Nat.cast_sub hs, Nat.cast_one, Nat.cast_zero, Nat.cast_sum]
  ring

/-- The selected incoming edges omit exactly the top vertex of a join support.
Its penalty and the steps at all selected vertices give the additive charge. -/
theorem support_charge (X Y D : L → ℕ) (P : ℕ) (f : L → Fin s) (hd : ∀ e, Y e ≤ D e)
    (l r : JoinTree (V s L))
    (ht : On (encoded (edge f) (penalty Y D P) (step X Y P))
      (l.leafSet ∪ r.leafSet) (.join l r)) :
    let S := l.leafSet ∪ r.leafSet
    let U := S.filter (fun v => ∃ u ∈ S, edge f u v)
    ∃ z ∈ S, U = S.erase z ∧
      (charge X Y D P S : ℤ) = penalty Y D P z + ∑ v ∈ U, step X Y P v := by
  intro S U
  have hr : RootedSupport f S := rooted_join_support ht
  by_cases hh : (ports S).Nonempty
  · obtain ⟨i, hi, hmin⟩ := (ports S).exists_min_image Fin.val hh
    have hiz : port i ∈ S := (mem_filter.mp hi).2
    have hU : U = S.erase (port i) := by
      apply parent_filter_eq_erase hr hiz
      rintro (j | ⟨e, b⟩) hu he
      · have := hmin j (mem_filter.mpr ⟨mem_univ _, hu⟩)
        simp [edge, port] at he
        omega
      · exact he
    exact ⟨_, hiz, hU, hU.symm ▸ port_charge_sum X Y D P hiz hU⟩
  · have hcross : ∃ x ∈ S, ∃ y ∈ S, edge f x y := by
      obtain ⟨x, hx, y, hy, h | h⟩ := ht.2.2.1
      · exact ⟨x, mem_union_left _ hx, y, mem_union_right _ hy, h⟩
      · exact ⟨y, mem_union_right _ hy, x, mem_union_left _ hx, h⟩
    obtain ⟨e, hS⟩ := support_without_ports hr hh hcross
    have hU : U = S.erase (mid e) := by simp [U, hS, filter_insert, edge, mid, tip]
    refine ⟨mid e, by simp [hS], hU, ?_⟩
    rw [charge, ite_eq_right hh, hU]
    simp [hS, mid, tip, penalty, step, Nat.cast_sub (hd e)]

end Linear

/-! ## Uniform near-one encoding -/

section EncodingBounds

open scoped Classical
variable {R : Type} [Fintype R] [DecidableEq R] (E : R → R → Prop) (a : R → ℕ) (w : R → ℤ)
variable (A : Finset R → ℕ)

section
omit [DecidableEq R]

private theorem vertex_le_mass (v : R) : a v + (w v).natAbs ≤ mass a w :=
  single_le_sum (f := fun u => a u + (w u).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ v)

private theorem encoding_scale_bound (hr : 0 < Fintype.card R) :
    mass a w + 2 ≤ scale a w := by
  unfold scale
  have h : 2 * (mass a w + 1) ≤ 16 * Fintype.card R * (mass a w + 1) ^ 2 :=
    Nat.mul_le_mul (by omega) (Nat.le_self_pow (by decide) _)
  omega

theorem encoding_valid (hr : 0 < Fintype.card R) (v : R) :
    1 ≤ baseNat a w v ∧ 0 < sel a w v ∧ sel a w v ≤ 1 := by
  have hm := vertex_le_mass a w v
  have hs := encoding_scale_bound a w hr
  have hb : 2 ≤ baseNat a w v := by unfold baseNat; omega
  have hw : |(w v : ℚ)| < scale a w := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast (show (w v).natAbs < scale a w by omega)
  have hM : 0 < (scale a w : ℚ) := by exact_mod_cast (show 0 < scale a w by omega)
  have hbq : (2 : ℚ) ≤ baseNat a w v := by exact_mod_cast hb
  have hd : 0 < (scale a w : ℚ) * baseNat a w v := mul_pos hM (by linarith)
  obtain ⟨hl, hu⟩ := abs_lt.mp hw
  refine ⟨by omega, div_pos (by linarith) hd, (div_le_one hd).mpr ?_⟩
  linarith [mul_le_mul_of_nonneg_left hbq hM.le]

end

theorem encoded_nonneg (hr : 0 < Fintype.card R) (S : Finset R) :
    0 ≤ (encoded E a w).card S := by
  exact mul_nonneg (prod_nonneg fun _ _ => Nat.cast_nonneg _)
    (prod_nonneg fun v _ => (encoding_valid a w hr v).2.1.le)

private theorem encoded_support_error (hr : 0 < Fintype.card R) (S : Finset R) (z : R)
    (hz : z ∈ S) (hU : S.filter (fun v => ∃ u ∈ S, E u v) = S.erase z)
    (hA : (A S : ℤ) = a z + ∑ v ∈ S.erase z, w v) :
    |(encoded E a w).card S - ((scale a w : ℚ) + A S)| < 1 / (4 * (Fintype.card R : ℚ)) := by
  have hs := encoding_scale_bound a w hr
  have hM : 0 < (scale a w : ℚ) := by exact_mod_cast (show 0 < scale a w by omega)
  have hfactor (v : R) : (baseNat a w v : ℚ) * sel a w v = 1 + (w v : ℚ) / scale a w := by
    have hb : 0 < (baseNat a w v : ℚ) := by exact_mod_cast (encoding_valid a w hr v).1
    unfold sel
    field_simp
  have hprod : (encoded E a w).card S = ((scale a w : ℚ) + a z) *
      ∏ v ∈ S.erase z, (1 + (w v : ℚ) / scale a w) := by
    simp only [encoded, hU, ← mul_prod_erase S (fun v => (baseNat a w v : ℚ)) hz,
      mul_assoc, ← prod_mul_distrib, hfactor]
    simp [baseNat]
  have ha : a z ≤ mass a w := (Nat.le_add_right _ _).trans (vertex_le_mass a w z)
  have hw : ∑ v ∈ S.erase z, (w v).natAbs ≤ mass a w := calc
    _ ≤ ∑ v ∈ S.erase z, (a v + (w v).natAbs) := sum_le_sum fun _ _ => Nat.le_add_left _ _
    _ ≤ mass a w := sum_le_sum_of_subset (subset_univ _)
  have hwq : ∑ v ∈ S.erase z, |(w v : ℚ)| ≤ mass a w := by
    simpa only [Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs] using (Nat.cast_le (α := ℚ)).mpr hw
  have hAq : (A S : ℚ) = (a z : ℚ) + ∑ v ∈ S.erase z, (w v : ℚ) := by exact_mod_cast hA
  rw [hprod, hAq, ← add_assoc]
  simpa only [scale, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    using nearOne_scaled (S.erase z) (fun v => (w v : ℚ)) (Fintype.card R) (a z) (mass a w)
      (by exact_mod_cast (show 1 ≤ Fintype.card R from hr)) (Nat.cast_nonneg _)
      (by exact_mod_cast ha) hwq

/-- The rooted additive charge at each legal join determines the full plan cost
up to the fixed offset and a strict quarter-unit error. -/
theorem encode_error (hr : 0 < Fintype.card R)
    (hA : ∀ l r : JoinTree R, On (encoded E a w) (l.leafSet ∪ r.leafSet) (.join l r) →
      let S := l.leafSet ∪ r.leafSet
      let U := S.filter (fun v => ∃ u ∈ S, E u v)
      ∃ z ∈ S, U = S.erase z ∧ ((A S : ℤ) = a z + ∑ v ∈ U, w v))
    (t : JoinTree R) (ht : IsValidPlan (encoded E a w) t) :
    |COut (encoded E a w) t - (((Fintype.card R - 1) * scale a w + addCost A t : ℕ) : ℚ)| <
      1 / 4 := by
  let ε := 1 / (4 * (Fintype.card R : ℚ))
  have bound (u : JoinTree R) (hu : On (encoded E a w) u.leafSet u) :
      |COut (encoded E a w) u - (((u.leafSet.card - 1) * scale a w + addCost A u : ℕ) : ℚ)| ≤
        ((u.leafSet.card - 1 : ℕ) : ℚ) * ε := by
    induction u with
    | leaf _ => simp [addCost]
    | join l r ihl ihr =>
      rw [JoinTree.leafSet_join] at hu ⊢
      obtain ⟨hl, hr', hs⟩ := joinChildren hu
      obtain ⟨hn, hnl, hnr⟩ := legalCard hs
      have hjoins : (l.leafSet ∪ r.leafSet).card - 1 =
          1 + (l.leafSet.card - 1) + (r.leafSet.card - 1) := by omega
      obtain ⟨z, hz, hU, hAz⟩ := hA l r hu
      rw [hU] at hAz
      have hroot := encoded_support_error E a w A hr _ z hz hU hAz
      specialize ihl hl
      specialize ihr hr'
      rw [COut_join, addCost, hjoins]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at ihl ihr ⊢
      apply abs_le.mpr
      constructor <;> linarith only [abs_lt.mp hroot, abs_le.mp ihl, abs_le.mp ihr]
  have h := bound t ⟨rfl, ht.1.1, ht.2⟩
  rw [ht.1.2, card_univ] at h
  have hlt : ((Fintype.card R - 1 : ℕ) : ℚ) < Fintype.card R := by
    exact_mod_cast Nat.sub_lt hr (by decide : 0 < 1)
  calc
    _ ≤ _ := h
    _ < (Fintype.card R : ℚ) * ε := mul_lt_mul_of_pos_right hlt (by unfold ε; positivity)
    _ = 1 / 4 := by unfold ε; field_simp

end EncodingBounds

/-! ## Quantitative size and approximation guarantees -/

def cap (D : ℕ) : ℚ := D + 1 / 2

def epsilon (D : ℕ) : ℚ := 1 / (8 * ((D : ℚ) + 1))

theorem reciprocal_epsilon (D : ℕ) : 1 / epsilon D = ((8 * (D + 1) : ℕ) : ℚ) := by
  simp [epsilon]

namespace NMTSInstance
variable {n s : ℕ} (m : NMTSInstance n)

def portPenalty := m.Astar + 1

def bases (s : ℕ) := @penalty s (Leg n) m.Y m.D m.portPenalty
def steps (s : ℕ) := @step s (Leg n) m.X m.Y m.portPenalty

def query (f : Leg n → Fin s) : Problem (V s (Leg n)) :=
  encoded (edge f) (m.bases s) (m.steps s)

def additiveTarget (s : ℕ) := portBase s m.portPenalty + m.Astar

def offset (s : ℕ) :=
  (Fintype.card (V s (Leg n)) - 1) * scale (m.bases s) (m.steps s) + m.additiveTarget s

theorem card_V (s n : ℕ) : Fintype.card (V s (Leg n)) = s + 2 * n ^ 2 := by
  simp [V, Leg, Fintype.card_sum, Fintype.card_prod]
  ring

theorem X_lt_Y (e : Leg n) : m.X e < m.Y e := by
  have h := m.hx e.1
  unfold X Y K
  omega

theorem pair_le (e : Leg n) : m.X e + m.Y e ≤ m.W := by
  have h := m.hx e.1
  have g := m.hy e.2
  unfold X Y W K
  omega

end NMTSInstance

/-- The subcubic layout numbers all indexed pairs, not just distinct values. -/
def portIndex (n : ℕ) : Leg n ≃ Fin (n ^ 2) :=
  finProdFinEquiv.trans (finCongr (pow_two n).symm)

/-! Straight-line expressions using only natural constants, addition, multiplication
and fixed powers. Substitution `n = k * B` gives the unary polynomial. -/
namespace Unary

def width (B : ℕ) := 6 * (B + 1)
def jobs (n : ℕ) := 2 * n ^ 2 + n
def vertices (n : ℕ) := 3 * n ^ 2
def cherry (n B : ℕ) := width B * jobs n * 2
def target (n B : ℕ) :=
  width B * jobs n * (jobs n + 1) + width B * jobs n * (2 * n ^ 2)
def portP (n B : ℕ) := target n B + 1
def localMass (n B : ℕ) :=
  n ^ 2 * portP n B + cherry n B + (portP n B + width B)
def Z (n B : ℕ) := vertices n * localMass n B
def M (n B : ℕ) := 16 * vertices n * (Z n B + 1) ^ 2
def base (n B : ℕ) := M n B + localMass n B
def offset (n B : ℕ) :=
  vertices n * M n B + (n ^ 2 * n ^ 2 * portP n B + target n B)
def bound (n B : ℕ) :=
  vertices n + base n B + M n B * base n B + 8 * (offset n B + 1)

end Unary

def unaryBound (k B : ℕ) := Unary.bound (k * B) B

/-- The bounds include the *reduced* numerator and denominator. -/
def Small (N : ℕ) (q : ℚ) : Prop := q.num.natAbs ≤ N ∧ q.den ≤ N

private theorem small_ratio (a : ℤ) (b : ℕ) (hb : 0 < b) (N : ℕ)
    (haN : a.natAbs ≤ N) (hbN : b ≤ N) : Small N ((a : ℚ) / b) := by
  have h : (b : ℤ) ≠ 0 := by positivity
  rw [← Int.cast_natCast, ← Rat.divInt_eq_div]
  unfold Small
  rw [Rat.num_divInt, Rat.den_divInt, ite_eq_right h, Int.natAbs_natCast,
    Int.sign_eq_one_of_pos (by positivity), one_mul]
  exact ⟨(Int.natAbs_ediv_le_natAbs _ _).trans haN, (Nat.div_le_self _ _).trans hbN⟩

structure UnaryBounds {R : Type} [Fintype R] [DecidableEq R]
    (a : R → ℕ) (w : R → ℤ) (D N : ℕ) : Prop where
  vertices : Fintype.card R ≤ N
  base : ∀ v, 1 ≤ baseNat a w v ∧ baseNat a w v ≤ N
  factor : ∀ v, 0 < sel a w v ∧ sel a w v ≤ 1 ∧ Small N (sel a w v)
  threshold : Small N (cap D)
  accuracy : 8 * (D + 1) ≤ N

namespace NMTSInstance
variable {n s : ℕ} (m : NMTSInstance n)

private theorem local_mass_le (hs : s ≤ n ^ 2)
    (hd : ∀ e, m.D e ≤ Unary.cherry n m.B)
    (ha : m.Astar ≤ Unary.target n m.B) (v : V s (Leg n)) :
    m.bases s v + (m.steps s v).natAbs ≤ Unary.localMass n m.B := by
  have hp : m.portPenalty ≤ Unary.portP n m.B := Nat.succ_le_succ ha
  unfold Unary.localMass
  apply Nat.add_le_add
  · cases v with
    | inl i =>
      exact (Nat.mul_le_mul ((Nat.sub_le s 1).trans hs) hp).trans (Nat.le_add_right _ _)
    | inr e =>
      rcases e with ⟨e, _ | _⟩
      · exact ((Nat.sub_le _ _).trans (hd e)).trans (Nat.le_add_left _ _)
      · exact Nat.zero_le _
  · cases v with
    | inl i =>
      simp only [steps, step]
      split
      · simp
      · simpa using hp.trans (Nat.le_add_right _ (Unary.width m.B))
    | inr e =>
      rcases e with ⟨e, _ | _⟩
      · simpa [steps, step, W, K, Unary.width] using ((Nat.le_add_right _ (m.Y e)).trans
          (m.pair_le e)).trans (Nat.le_add_left m.W (Unary.portP n m.B))
      · simpa [steps, step, W, K, Unary.width] using ((Nat.le_add_left _ (m.X e)).trans
          (m.pair_le e)).trans (Nat.le_add_left m.W (Unary.portP n m.B))

theorem unary_bounds_aux (hs : s ≤ n ^ 2)
    (hd : ∀ e, m.D e ≤ Unary.cherry n m.B)
    (ha : m.Astar ≤ Unary.target n m.B)
    (hv : ∀ v, 1 ≤ baseNat (m.bases s) (m.steps s) v ∧
      0 < sel (m.bases s) (m.steps s) v ∧ sel (m.bases s) (m.steps s) v ≤ 1) :
    UnaryBounds (m.bases s) (m.steps s) (m.offset s) (Unary.bound n m.B) := by
  let a := m.bases s
  let w := m.steps s
  let r := Fintype.card (V s (Leg n))
  have hr : r ≤ Unary.vertices n := by
    unfold r Unary.vertices
    rw [card_V]
    omega
  have hr0 : 0 < r := by
    unfold r
    rw [card_V]
    have hn := m.hn
    positivity
  have hl : ∀ v, a v + (w v).natAbs ≤ Unary.localMass n m.B := m.local_mass_le hs hd ha
  have hz : mass a w ≤ Unary.Z n m.B := by
    unfold mass Unary.Z
    refine (sum_le_card_nsmul _ _ (Unary.localMass n m.B) (fun v _ => hl v)).trans ?_
    rw [card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hr
  have hm : scale a w ≤ Unary.M n m.B :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) (Nat.pow_le_pow_left (Nat.succ_le_succ hz) _)
  have hm0 : 0 < scale a w := by
    change 0 < 16 * r * (mass a w + 1) ^ 2
    positivity
  have hb (v) : baseNat a w v ≤ Unary.base n m.B :=
    Nat.add_le_add hm ((Nat.le_add_right _ _).trans (hl v))
  have hu : m.offset s ≤ Unary.offset n m.B := by
    apply Nat.add_le_add (Nat.mul_le_mul ((Nat.sub_le _ 1).trans hr) hm)
    refine Nat.add_le_add (Nat.mul_le_mul ?_ (Nat.succ_le_succ ha)) ha
    exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul ((Nat.sub_le _ 1).trans hs)
      ((Nat.sub_le _ 2).trans hs))
  have hf : 8 * (m.offset s + 1) ≤ Unary.bound n m.B :=
    (Nat.mul_le_mul_left 8 (Nat.succ_le_succ hu)).trans (Nat.le_add_left _ _)
  refine ⟨hr.trans ?_, fun v => ⟨(hv v).1, (hb v).trans ?_⟩,
    fun v => ⟨(hv v).2.1, (hv v).2.2, ?_⟩, ?_, hf⟩
  · unfold Unary.bound
    omega
  · unfold Unary.bound
    omega
  · have hpos : 0 < scale a w * baseNat a w v := Nat.mul_pos hm0 (hv v).1
    have hn : ((scale a w : ℤ) + w v).natAbs ≤ Unary.base n m.B := by
      refine (Int.natAbs_add_le _ _).trans ?_
      rw [Int.natAbs_natCast]
      exact Nat.add_le_add hm ((Nat.le_add_left _ _).trans (hl v))
    have hdv := Nat.mul_le_mul hm (hb v)
    have h := small_ratio ((scale a w : ℤ) + w v) _ hpos (Unary.bound n m.B)
      (hn.trans (by unfold Unary.bound; omega)) (hdv.trans (by unfold Unary.bound; omega))
    push_cast at h
    exact h
  · have hc : cap (m.offset s) = (((2 * m.offset s + 1 : ℕ) : ℤ) : ℚ) / 2 := by
      unfold cap
      push_cast
      ring
    rw [hc]
    simpa using small_ratio ((2 * m.offset s + 1 : ℕ) : ℤ) 2 (by decide)
      (Unary.bound n m.B) (by rw [Int.natAbs_natCast]; omega) (by omega)

end NMTSInstance

section Separation
variable {R : Type*} [Fintype R] [DecidableEq R]

/-- Quantifiers refer to the original bushy model, not to sorted spines. -/
structure Gap (Y : Prop) (p : Problem R) (D : ℕ) : Prop where
  feasible : ∃ t, IsValidPlan p t
  yes : Y → ∃ t, IsValidPlan p t ∧ COut p t < (D : ℚ) + 1 / 4
  no : ¬Y → ∀ t, IsValidPlan p t → (D : ℚ) + 3 / 4 < COut p t
  nonneg : ∀ S, 0 ≤ p.card S

variable {Y : Prop} {p : Problem R} {D : ℕ}

theorem Gap.decision (h : Gap Y p D) :
    Y ↔ ∃ t, IsValidPlan p t ∧ COut p t < cap D := by
  unfold cap
  constructor
  · intro hy
    obtain ⟨t, ht, hc⟩ := h.yes hy
    exact ⟨t, ht, by linarith⟩
  · rintro ⟨t, ht, hc⟩
    by_contra hn
    linarith [h.no hn t ht]

/-- A plan-independent shift relates the two optimal values. -/
def IsProperOptimumValue (p : Problem R) (z : ℚ) : Prop :=
  (∃ t, IsValidPlan p t ∧ properCost p t = z) ∧
  ∀ t, IsValidPlan p t → z ≤ properCost p t

private theorem proper_eq {t : JoinTree R} (ht : IsValidPlan p t) :
    properCost p t = COut p t - rootCharge p univ := by
  rw [properCost, ht.1.2]

theorem proper_optimum_iff (z : ℚ) :
    IsProperOptimumValue p z ↔ IsOptimumValue p (z + rootCharge p univ) := by
  constructor
  · rintro ⟨⟨t, ht, hc⟩, h⟩
    rw [proper_eq ht] at hc
    refine ⟨⟨t, ht, by linarith⟩, fun s hs => ?_⟩
    have := h s hs
    rw [proper_eq hs] at this
    linarith
  · rintro ⟨⟨t, ht, hc⟩, h⟩
    refine ⟨⟨t, ht, ?_⟩, fun s hs => ?_⟩
    · rw [proper_eq ht]; linarith
    · rw [proper_eq hs]; linarith [h s hs]

open scoped Classical in
private def candidates (R : Type*) [Fintype R] : ℕ → Finset (JoinTree R)
  | 0 => ∅
  | d + 1 => univ.image JoinTree.leaf ∪
    ((candidates R d) ×ˢ (candidates R d)).image (fun x => x.1.join x.2)

private theorem mem_candidates (t : JoinTree R) (d : ℕ) (h : t.leaves.length ≤ d) :
    t ∈ candidates R d := by
  classical
  have pos (u : JoinTree R) : 0 < u.leaves.length := by
    apply List.length_pos_iff.mpr
    intro he
    simpa [JoinTree.leafSet, he] using leafSet_nonempty u
  induction d generalizing t with
  | zero => exact False.elim (by have := pos t; omega)
  | succ d ih =>
    rw [candidates]
    cases t with
    | leaf v => exact mem_union_left _ (mem_image_of_mem _ (mem_univ v))
    | join l r =>
      simp only [JoinTree.leaves_join, List.length_append] at h
      refine mem_union_right _ (mem_image.mpr ⟨(l, r), mem_product.mpr ⟨ih l ?_, ih r ?_⟩, rfl⟩)
      · have := pos r; omega
      · have := pos l; omega

private theorem optima_of_feasible (feasible : ∃ t, IsValidPlan p t) :
    ∃ z, IsOptimumValue p z ∧ IsProperOptimumValue p (z - rootCharge p univ) := by
  classical
  let ts := (candidates R (Fintype.card R)).filter (IsValidPlan p)
  have mem (t) (ht : IsValidPlan p t) : t ∈ ts := by
    apply mem_filter.mpr
    refine ⟨mem_candidates t _ ?_, ht⟩
    rw [← List.toFinset_card_of_nodup ht.1.1]
    exact card_le_univ _
  obtain ⟨t, ht⟩ := feasible
  obtain ⟨s, hs, hmin⟩ := exists_min_image ts (COut p) ⟨t, mem t ht⟩
  have hv : IsOptimumValue p (COut p s) :=
    ⟨⟨s, (mem_filter.mp hs).2, rfl⟩, fun u hu => hmin u (mem u hu)⟩
  exact ⟨_, hv, (proper_optimum_iff _).mpr (by rwa [sub_add_cancel])⟩

private theorem valid_of_connected (hc : (queryGraph p).Connected) :
    ∃ t, IsValidPlan p t := by
  classical
  let sets := (univ : Finset (Finset R)).filter (fun S => ∃ t, On p S t)
  obtain ⟨v⟩ := hc.nonempty
  have h : {v} ∈ sets := mem_filter.mpr ⟨mem_univ _, .leaf v, rfl, by simp, trivial⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image sets Finset.card ⟨_, h⟩
  obtain ⟨t, ht⟩ := (mem_filter.mp hS).2
  have closed (x) (hx : x ∈ S) (y) (hxy : (queryGraph p).Adj x y) : y ∈ S := by
    by_contra hy
    have hleaf : On p {y} (.leaf y) := ⟨rfl, by simp, trivial⟩
    have hjoin := glue (p := p) (S := S ∪ {y}) ⟨rfl, disjoint_singleton_right.mpr hy,
      ⟨x, hx, y, mem_singleton_self _, hxy.2⟩, ⟨_, ht⟩, ⟨_, hleaf⟩⟩ ht hleaf
    have hle := hmax (S ∪ {y}) (mem_filter.mpr ⟨mem_univ _, _, hjoin⟩)
    simp [hy] at hle
  have hfull : S = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨x, hx⟩ : S.Nonempty := ht.1 ▸ leafSet_nonempty t
    have hr := (SimpleGraph.reachable_iff_reflTransGen x y).mp (hc.preconnected x y)
    induction hr with
    | refl => exact hx
    | tail _ hxy ih => exact closed _ ih _ hxy
  exact ⟨t, on_univ_iff_valid.mp (hfull ▸ ht)⟩

theorem Gap.optima (h : Gap Y p D) :
    ∃ z, IsOptimumValue p z ∧ IsProperOptimumValue p (z - rootCharge p univ) :=
  optima_of_feasible h.feasible

open LeafQuotient in
/-- In a split the two sides have disjoint anchors, so every count on each side
is forced by the parent state. The reversed split gives the other counts. -/
theorem diameter_split_counts {K : Finset R} {d : Layout p K}
    (ha : ∀ v, d.anchor v = (d.color v : R)) {charge : RootCharge R K}
    {A B h k s t z w} (hl : Derives d charge A h s z) (hr : Derives d charge B k t w)
    (hd : Disjoint A B) (c : K) : h c = if c.val ∈ A then h c + k c else 0 := by
  have zero {U g u x} (hu : Derives d charge U g u x) (hU : c.val ∉ U) : g c = 0 := by
    have he : eligible d U c = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v hv
      obtain ⟨hv, hvU⟩ := mem_filter.mp hv
      rw [ha v, (mem_filter.mp hv).2] at hvU
      exact hU hvU
    exact Nat.eq_zero_of_le_zero (by simpa [capacity, he] using hu.feasible.2.2 c)
  split
  next h => rw [zero hr (disjoint_left.mp hd h), add_zero]
  next h => exact zero hl h

open LeafQuotient in
/-- The minimum over the quadratic table is attained and is the cost of a
valid optimal physical plan, including on singleton and two-vertex hosts. -/
theorem diameter_three_optimal (ht : (queryGraph p).IsTree) (hd : (queryGraph p).diam ≤ 3)
    (hloop : ∀ v, ¬ p.Adj v v) (base : R → ℚ) (factor : Finset R → ℚ) (floor : ℚ)
    (hb : ∀ v, 0 ≤ base v) (hf : ∀ e ∈ queryEdges p, 0 ≤ factor e)
    (hcard : ∀ S, p.card S = max floor
      ((∏ v ∈ S, base v) * ∏ e ∈ edgesIn (queryEdges p) S, factor e)) :
    ∃ K : Finset R, ∃ d : Layout p K, core d univ = K ∧ K.card ≤ 2 ∧
      (∀ v, d.anchor v = (d.color v : R)) ∧
      (diameterStates d).card ≤ 4 * (Fintype.card R + 1) ^ 2 ∧
      let ch := relaxedCharge d
        (fun A => (∏ v ∈ A, base v) * ∏ e ∈ edgesIn (queryEdges p) A, factor e)
        (fun v => base v * factor (anchorEdge d v)) floor
      ∃ t, IsOptimalPlan p t ∧ (∃ s, Derives d ch K (inventory d univ) s (COut p t)) ∧
        ∀ s w, Derives d ch K (inventory d univ) s w → COut p t ≤ w := by
  obtain ⟨K, d, he, hk, ha, hn, hopt⟩ := diameter_three_exact ht hd hloop
  obtain ⟨z, hz, _⟩ := optima_of_feasible (valid_of_connected ht.connected)
  obtain ⟨t, hv, rfl⟩ := hz.1
  have h := (hopt base factor floor hb hf hcard _).mpr hz
  rw [he] at h
  exact ⟨K, d, he, hk, ha, hn, t, ⟨hv, hz.2⟩, h⟩

theorem Gap.approx_out (h : Gap Y p D) {t : JoinTree R} (ht : IsValidPlan p t)
    {z : ℚ} (hz : IsOptimumValue p z) (ha : COut p t ≤ (1 + epsilon D) * z) :
    Y ↔ COut p t < cap D := by
  refine ⟨fun hy => ?_, fun hc => h.decision.mpr ⟨t, ht, hc⟩⟩
  obtain ⟨s, hs, hc⟩ := h.yes hy
  have hzlt := (hz.2 s hs).trans_lt hc
  have he : 0 < epsilon D := by unfold epsilon; positivity
  have hx : epsilon D * ((D : ℚ) + 1) = 1 / 8 := by
    unfold epsilon
    field_simp
  have hez := mul_lt_mul_of_pos_left (show z < (D : ℚ) + 1 by linarith) he
  unfold cap
  linarith

theorem Gap.approx_prop (h : Gap Y p D) {t : JoinTree R} (ht : IsValidPlan p t)
    {z : ℚ} (hz : IsProperOptimumValue p z) (ha : properCost p t ≤ (1 + epsilon D) * z) :
    Y ↔ properCost p t < cap D - rootCharge p univ := by
  rw [proper_eq ht] at ha ⊢
  rw [sub_lt_sub_iff_right]
  apply h.approx_out ht ((proper_optimum_iff z).mp hz)
  have hr : 0 ≤ rootCharge p univ := by
    unfold rootCharge
    split
    · exact le_rfl
    · exact h.nonneg _
  have he : 0 < epsilon D := by unfold epsilon; positivity
  linarith [mul_nonneg he.le hr]

end Separation

/-! ## Undirected factorization -/

/-- The selected factors on actual **unordered** query edges. This formulation
also records that a zero floor does not change any support cost. -/
structure Factorization {R : Type} [Fintype R] [DecidableEq R] (p : Problem R) (N : ℕ) where
  base : R → ℕ
  selectivity : Finset R → ℚ
  base_bounds : ∀ v, 1 ≤ base v ∧ base v ≤ N
  factor_bounds : ∀ e ∈ queryEdges p,
    0 < selectivity e ∧ selectivity e ≤ 1 ∧ Small N (selectivity e)
  exact_card : ∀ S, p.card S = max 0
    ((∏ v ∈ S, (base v : ℚ)) * ∏ e ∈ edgesIn (queryEdges p) S, selectivity e)

section Induced
open scoped Classical
variable {s : ℕ} {L : Type} [Fintype L] [DecidableEq L] (f : L → Fin s)

omit [Fintype L] [DecidableEq L] in
private theorem oriented {x y : V s L} (h : edge f x y) : ¬edge f y x := by
  rcases x with (i | ⟨e, b⟩) <;> rcases y with (j | ⟨d, c⟩) <;>
    simp [edge] at h ⊢ <;> grind

private def childrenOf (S : Finset (V s L)) := S.filter fun v => ∃ u ∈ S, edge f u v

omit [Fintype L] in
private theorem children_pair {x y : V s L} (h : edge f x y) : childrenOf f {x, y} = {y} := by
  have irr (v : V s L) : ¬edge f v v := fun hv => oriented f hv hv
  ext v
  simp only [childrenOf, mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨rfl | rfl, u, rfl | rfl, hu⟩ <;> first | rfl | exact False.elim (irr _ hu) | exact False.elim (oriented f h hu)
  · rintro rfl
    exact ⟨Or.inr rfl, x, Or.inl rfl, h⟩

variable (a : V s L → ℕ) (w : V s L → ℤ)

/-- Every induced edge contributes its child factor once, even on disconnected supports. -/
def realize (hs : 0 < s) {D N : ℕ} (h : UnaryBounds a w D N) :
    Factorization (encoded (edge f) a w) N := by
  let p := encoded (edge f) a w
  let q := fun S => ∏ v ∈ childrenOf f S, sel a w v
  have pair {x y} (he : edge f x y) : q {x, y} = sel a w y := by
    simp [q, children_pair f he]
  have orient {e} (he : e ∈ queryEdges p) : ∃ x y, edge f x y ∧ e = {x, y} := by
    obtain ⟨x, y, _, hx | hy, rfl⟩ := mem_queryEdges.mp he
    · exact ⟨x, y, hx, rfl⟩
    · exact ⟨y, x, hy, pair_comm _ _⟩
  refine ⟨baseNat a w, q, h.base, ?_, ?_⟩
  · intro e he
    obtain ⟨x, y, hxy, rfl⟩ := orient he
    rw [pair hxy]
    exact h.factor y
  intro S
  let parentEdge := fun v => ({shapeParent f v, v} : Finset (V s L))
  have rep (v) (hv : v ∈ childrenOf f S) :
      shapeParent f v ∈ S ∧ edge f (shapeParent f v) v := by
    obtain ⟨u, hu, he⟩ := (mem_filter.mp hv).2
    rw [(shapeParent_of_edge f hs he).2]
    exact ⟨hu, he⟩
  have product : (∏ v ∈ childrenOf f S, sel a w v) = ∏ e ∈ edgesIn (queryEdges p) S, q e := by
    apply prod_bij (fun v _ => parentEdge v)
    · intro v hv
      obtain ⟨hu, he⟩ := rep v hv
      have hne : shapeParent f v ≠ v := by
        intro hh
        rw [hh] at he
        exact oriented f he he
      refine mem_filter.mpr ⟨mem_queryEdges.mpr ⟨_, _, hne, Or.inl he, rfl⟩, ?_⟩
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hu
      · rw [mem_singleton.mp hz]
        exact (mem_filter.mp hv).1
    · intro x hx y hy he
      have hh := congrArg (childrenOf f) he
      simp only [parentEdge, children_pair f (rep x hx).2, children_pair f (rep y hy).2,
        singleton_inj] at hh
      exact hh
    · intro e he
      obtain ⟨hq, hsS⟩ := mem_filter.mp he
      obtain ⟨x, y, hxy, rfl⟩ := orient hq
      refine ⟨y, mem_filter.mpr ⟨hsS (by simp), x, hsS (by simp), hxy⟩, ?_⟩
      simp [parentEdge, (shapeParent_of_edge f hs hxy).2]
    · exact fun v hv => (pair (rep v hv).2).symm
  change p.card S = max 0 ((∏ v ∈ S, (baseNat a w v : ℚ)) * ∏ e ∈ edgesIn (queryEdges p) S, q e)
  rw [← product]
  exact (max_eq_right (encoded_nonneg (edge f) a w
    (Fintype.card_pos_iff.mpr ⟨port ⟨0, hs⟩⟩) S)).symm

end Induced

namespace NMTSInstance
variable {n s : ℕ} (m : NMTSInstance n)

theorem Astar_lower : 0 < twiceF m.W m.target / 2 ∧ twiceF m.W m.target / 2 ≤ m.Astar :=
  ⟨m.target_pos, Nat.le_add_right _ _⟩

theorem penalty_pos (e : Leg n) : 0 < m.D e - m.Y e := by
  exact Nat.sub_pos_of_lt (by
    apply Int.ofNat_lt.mp
    rw [D, Int.toNat_of_nonneg ((Int.natCast_nonneg _).trans (m.saving_ge e))]
    exact m.saving_gt e)

theorem unary_bounds (hs : 0 < s) (hsn : s ≤ n ^ 2) :
    UnaryBounds (m.bases s) (m.steps s) (m.offset s) (Unary.bound n m.B) :=
  m.unary_bounds_aux hsn m.D_le m.Astar_le (encoding_valid _ _ (by rw [card_V]; omega))

def factorization (f : Leg n → Fin s) (hs : 0 < s) (hsn : s ≤ n ^ 2) :
    Factorization (m.query f) (Unary.bound n m.B) :=
  realize f _ _ hs (m.unary_bounds hs hsn)

def additive (s : ℕ) := @charge s (Leg n) _ _ m.X m.Y m.D m.portPenalty

variable (f : Leg n → Fin s) (hs : 0 < s)
include hs

theorem uniform_error (t : JoinTree (V s (Leg n))) (ht : IsValidPlan (m.query f) t) :
    |COut (m.query f) t - (((Fintype.card (V s (Leg n)) - 1) * scale (m.bases s) (m.steps s) +
      addCost (m.additive s) t : ℕ) : ℚ)| < 1 / 4 := by
  refine encode_error (edge f) (m.bases s) (m.steps s) (m.additive s)
    (by rw [card_V]; omega) (support_charge m.X m.Y m.D m.portPenalty f ?_) t ht
  exact fun e => by have := m.penalty_pos e; omega

theorem additive_yes (hm : m.HasMatching) :
    ∃ t, IsValidPlan (m.query f) t ∧ addCost (m.additive s) t = m.additiveTarget s := by
  obtain ⟨I, hi⟩ := m.matching_iff.mp hm
  obtain ⟨t, ht, hc⟩ := plan_upper m.X m.Y m.D m.W m.portPenalty f (m.query f) rfl hs
    m.X_lt_Y m.pair_le I
  rw [(m.price_gap m.saving_ge m.tangent_nonneg I).1.mpr hi, ← mul_add] at hc
  exact ⟨t, ht, Nat.mul_left_cancel (by decide : 0 < 2) hc⟩

/-- Every legal bushy plan pays the additive target. Attainment forces a matching,
including when the same `x` or `y` value labels many different indices. -/
theorem additive_lower (t : JoinTree (V s (Leg n))) (ht : IsValidPlan (m.query f) t) :
    m.additiveTarget s ≤ addCost (m.additive s) t ∧
    (addCost (m.additive s) t = m.additiveTarget s → m.HasMatching) := by
  unfold additiveTarget additive
  rcases plan_lower m.X m.Y m.D m.W m.portPenalty f (m.query f) rfl hs t ht with h | ⟨I, h⟩
  · have hp : m.portPenalty = m.Astar + 1 := rfl
    exact ⟨by omega, fun _ => False.elim (by omega)⟩
  · obtain ⟨he, hle⟩ := m.price_gap m.saving_ge m.tangent_nonneg I
    refine ⟨by omega, fun htgt => m.matching_iff.mpr ⟨I, he.mp ?_⟩⟩
    omega

theorem additive_no (hm : ¬m.HasMatching) (t : JoinTree (V s (Leg n)))
    (ht : IsValidPlan (m.query f) t) :
    m.additiveTarget s + 1 ≤ addCost (m.additive s) t := by
  obtain ⟨hle, he⟩ := m.additive_lower f hs t ht
  exact Nat.succ_le_of_lt (lt_of_le_of_ne hle fun h => hm (he h.symm))

theorem query_gap : Gap m.HasMatching (m.query f) (m.offset s) := by
  have hr : 0 < Fintype.card (V s (Leg n)) := by rw [card_V]; omega
  refine ⟨?_, ?_, ?_, encoded_nonneg _ _ _ hr⟩
  · obtain ⟨t, ht, _⟩ := plan_upper m.X m.Y m.D m.W m.portPenalty f (m.query f) rfl hs
      m.X_lt_Y m.pair_le ∅
    exact ⟨t, ht⟩
  · intro hm
    obtain ⟨t, ht, hc⟩ := m.additive_yes f hs hm
    refine ⟨t, ht, ?_⟩
    have h := (abs_lt.mp (m.uniform_error f hs t ht)).2
    rw [hc] at h
    unfold offset
    linarith
  · intro hm t ht
    have h := (abs_lt.mp (m.uniform_error f hs t ht)).1
    have hc : (m.additiveTarget s : ℚ) + 1 ≤ addCost (m.additive s) t := by
      exact_mod_cast m.additive_no f hs hm t ht
    unfold offset
    simp only [Nat.cast_add] at h ⊢
    linarith

end NMTSInstance

variable (u : ThreePartitionInstance)

def spiderProblem : Problem (SpiderV u.n) := (toNMTS u).query (fun _ => 0)
def subcubicSpiderProblem : Problem (SubcubicV u.n) := (toNMTS u).query (portIndex u.n)

def spiderD := (toNMTS u).offset 1
def subcubicD := (toNMTS u).offset (u.n ^ 2)
def spiderCap := cap (spiderD u)
def subcubicCap := cap (subcubicD u)

theorem spider_vertices : Fintype.card (SpiderV u.n) = 1 + 2 * u.n ^ 2 :=
  NMTSInstance.card_V _ _

theorem subcubic_vertices : Fintype.card (SubcubicV u.n) = 3 * u.n ^ 2 := by
  unfold SubcubicV
  rw [NMTSInstance.card_V]
  ring

private theorem legs_many (u : ThreePartitionInstance) : 2 ≤ u.n ^ 2 := by
  have h := (toNMTS u).hn
  nlinarith

theorem spider_tree : (queryGraph (spiderProblem u)).IsTree :=
  graph_tree (fun _ => 0) _ rfl (by decide)

theorem spider_diameter : (queryGraph (spiderProblem u)).diam = 4 := by
  apply spider_diam (fun _ => 0) _ rfl rfl
  simpa [Leg, pow_two] using legs_many u

/-- There are no additional edges or marker leaves. -/
theorem spider_legs (x y : SpiderV u.n) :
    (queryGraph (spiderProblem u)).Adj x y ↔
    ∃ e : Leg u.n, (x = port 0 ∧ y = mid e) ∨ (x = mid e ∧ y = port 0) ∨
      (x = mid e ∧ y = tip e) ∨ (x = tip e ∧ y = mid e) := by
  change (x ≠ y ∧ (edge (fun _ => 0) x y ∨ edge (fun _ => 0) y x)) ↔ _
  rcases x with i | ⟨e, b⟩ <;> rcases y with j | ⟨d, c⟩
  · simp [port, mid, tip, Subsingleton.elim i j]
  · cases c <;> simp [port, mid, tip, edge, Subsingleton.elim i 0]
  · cases b <;> simp [port, mid, tip, edge, Subsingleton.elim j 0]
  · cases b <;> cases c <;> simp [port, mid, tip, edge, eq_comm]

theorem subcubic_tree : (queryGraph (subcubicSpiderProblem u)).IsTree :=
  graph_tree (portIndex u.n) _ rfl (by have := legs_many u; omega)

open scoped Classical in
theorem subcubic_degree (v : SubcubicV u.n) :
    (queryGraph (subcubicSpiderProblem u)).degree v ≤ 3 := by
  have h := graph_degree (portIndex u.n) (subcubicSpiderProblem u) rfl
    (portIndex u.n).injective v
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  exact h

theorem spider_unary :
    UnaryBounds ((toNMTS u).bases 1) ((toNMTS u).steps 1) (spiderD u) (unaryBound u.k u.B) :=
  (toNMTS u).unary_bounds (by decide) (by have := legs_many u; omega)

theorem subcubic_unary :
    UnaryBounds ((toNMTS u).bases (u.n ^ 2)) ((toNMTS u).steps (u.n ^ 2))
      (subcubicD u) (unaryBound u.k u.B) :=
  (toNMTS u).unary_bounds (by have := legs_many u; omega) le_rfl

def spider_factors : Factorization (spiderProblem u) (unaryBound u.k u.B) :=
  realize (fun _ => 0) _ _ (by decide) (spider_unary u)

def subcubic_factors : Factorization (subcubicSpiderProblem u) (unaryBound u.k u.B) :=
  realize (portIndex u.n) _ _ (by have := legs_many u; omega) (subcubic_unary u)

theorem spider_gap : Gap u.Has3Partition (spiderProblem u) (spiderD u) := by
  rw [flow_iff]
  exact (toNMTS u).query_gap (fun _ => 0) (by decide)

theorem subcubic_gap : Gap u.Has3Partition (subcubicSpiderProblem u) (subcubicD u) := by
  rw [flow_iff]
  exact (toNMTS u).query_gap (portIndex u.n) (by have := legs_many u; omega)

theorem spider_reduction : u.Has3Partition ↔
    ∃ t, IsValidPlan (spiderProblem u) t ∧ COut (spiderProblem u) t < spiderCap u :=
  (spider_gap u).decision

theorem subcubic_reduction : u.Has3Partition ↔
    ∃ t, IsValidPlan (subcubicSpiderProblem u) t ∧
      COut (subcubicSpiderProblem u) t < subcubicCap u :=
  (subcubic_gap u).decision

/-- Any returned plan of the prescribed relative quality decides the source
instance. For proper cost the decision threshold is shifted by the common root. -/
def ApproximationDecides {R : Type} [Fintype R] [DecidableEq R]
    (Y : Prop) (p : Problem R) (D N : ℕ) : Prop :=
  1 / epsilon D ≤ (N : ℚ) ∧
  (∃ z, IsOptimumValue p z ∧ IsProperOptimumValue p (z - rootCharge p univ)) ∧
  ∀ t, IsValidPlan p t →
    (∀ z, IsOptimumValue p z → COut p t ≤ (1 + epsilon D) * z →
        (Y ↔ COut p t < cap D)) ∧
    (∀ z, IsProperOptimumValue p z → properCost p t ≤ (1 + epsilon D) * z →
        (Y ↔ properCost p t < cap D - rootCharge p univ))

theorem Gap.approximation_decides {R : Type} [Fintype R] [DecidableEq R]
    {Y : Prop} {p : Problem R} {D N : ℕ} (h : Gap Y p D) (hN : 8 * (D + 1) ≤ N) :
    ApproximationDecides Y p D N := by
  refine ⟨?_, h.optima, fun _ ht => ⟨fun _ => h.approx_out ht, fun _ => h.approx_prop ht⟩⟩
  rw [reciprocal_epsilon]
  exact Nat.cast_le.mpr hN

theorem spider_approximation_decides :
    ApproximationDecides u.Has3Partition (spiderProblem u) (spiderD u) (unaryBound u.k u.B) :=
  (spider_gap u).approximation_decides (spider_unary u).accuracy

theorem subcubic_approximation_decides :
    ApproximationDecides u.Has3Partition (subcubicSpiderProblem u) (subcubicD u)
      (unaryBound u.k u.B) :=
  (subcubic_gap u).approximation_decides (subcubic_unary u).accuracy

/-- Quantitative decision reduction, including unary input and accuracy bounds. -/
structure StrongReduction {R : Type} [Fintype R] [DecidableEq R]
    (Y : Prop) (p : Problem R) (D N : ℕ) : Prop where
  tree : (queryGraph p).IsTree
  size : Fintype.card R ≤ N
  floorFree : Nonempty (Factorization p N)
  cap_encoding : Small N (cap D)
  cap_value : cap D ≤ (N : ℚ)
  separation : Gap Y p D
  decision : Y ↔ ∃ t, IsValidPlan p t ∧ COut p t < cap D
  approximation : ApproximationDecides Y p D N

private theorem cap_value_le {D N : ℕ} (h : 8 * (D + 1) ≤ N) : cap D ≤ (N : ℚ) := by
  have hq : (D : ℚ) + 1 ≤ N := by exact_mod_cast (show D + 1 ≤ N by omega)
  unfold cap
  linarith

open scoped Classical in
theorem theorem_3_2 :
    (StrongReduction u.Has3Partition (spiderProblem u) (spiderD u) (unaryBound u.k u.B) ∧
      Fintype.card (SpiderV u.n) = 1 + 2 * u.n ^ 2 ∧
      (queryGraph (spiderProblem u)).diam = 4) ∧
    (StrongReduction u.Has3Partition (subcubicSpiderProblem u) (subcubicD u)
        (unaryBound u.k u.B) ∧
      Fintype.card (SubcubicV u.n) = 3 * u.n ^ 2 ∧
      ∀ v, (queryGraph (subcubicSpiderProblem u)).degree v ≤ 3) := by
  have h := spider_unary u
  have g := subcubic_unary u
  exact ⟨⟨⟨spider_tree u, h.vertices, ⟨spider_factors u⟩, h.threshold, cap_value_le h.accuracy,
    spider_gap u, spider_reduction u, spider_approximation_decides u⟩,
    spider_vertices u, spider_diameter u⟩,
    ⟨⟨subcubic_tree u, g.vertices, ⟨subcubic_factors u⟩, g.threshold, cap_value_le g.accuracy,
    subcubic_gap u, subcubic_reduction u, subcubic_approximation_decides u⟩,
    subcubic_vertices u, subcubic_degree u⟩⟩

end
end JoinOrder.StrongHardnessComplete
