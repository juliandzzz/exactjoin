import JoinOrderNext.H3Lift
import JoinOrderNext.H3Topology
import Mathlib.Data.Nat.Size

/-! # Binary encoding of the three-arm reduction

Count the reduced numerator (unsigned magnitude) and denominator separately. Reserving
one bit in `Fits` lets us add the budgets of the operands even for rational addition.
The two nested sums over switches cost two factors of `3 * n + 1`; the geometric
scales only cost linearly many bits because their exponents are bounded by `n`.
-/

namespace JoinOrder.H3.Input
open Finset
open scoped Classical
noncomputable section

/-- A common polynomial bit bound per rational, for `n` items of at most `b` bits. -/
def encodingBudget (n b : ℕ) : ℕ := 4608 * ((3 * n + 1) * ((3 * n + 1) * (n + b + 32)))

/-- A plan has `9n + 7` leaves. At a join at most `18n + 13` primitive values
contribute to the cardinality; reserve two bits per empty product and zero leaf. -/
def planBudget (n b : ℕ) : ℕ :=
  2 * ((9 * n + 7) * ((18 * n + 13) * (encodingBudget n b + 1) + 6))

theorem planBudget_mono {n a b : ℕ} (h : a ≤ b) : planBudget n a ≤ planBudget n b := by
  unfold planBudget encodingBudget
  gcongr

/-- Number of bits in the two unsigned components of a reduced rational. -/
def encodingBits (q : ℚ) : ℕ := q.num.natAbs.size + q.den.size

private def Fits (q : ℚ) (b : ℕ) : Prop := q.num.natAbs.size < b ∧ q.den.size < b

namespace Fits

variable {q r : ℚ} {a b : ℕ}

private theorem mono (hq : Fits q a) (h : a ≤ b) : Fits q b :=
  ⟨hq.1.trans_le h, hq.2.trans_le h⟩

private theorem total (hq : Fits q a) : encodingBits q ≤ 2 * a := by
  rw [encodingBits, two_mul]
  exact (Nat.add_lt_add hq.1 hq.2).le

private theorem pos (hq : Fits q a) : 2 ≤ a := by
  have := Nat.size_pos.mpr q.den_pos
  exact lt_of_le_of_lt this hq.2

private theorem natCast {z : ℕ} (h : z.size < a) (ha : 2 ≤ a) : Fits z a := by
  rw [Fits, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast, Nat.size_one]
  exact ⟨h, ha⟩

private theorem num (k : ℕ) (h : k < 2 ^ 15 := by decide) : Fits k 16 :=
  natCast (Nat.lt_succ_of_le (show k.size ≤ 15 from Nat.size_le.mpr h)) (by decide)

private theorem floor (hq : Fits q a) : Fits ⌊q⌋₊ a := by
  apply natCast _ hq.pos
  refine lt_of_le_of_lt (Nat.size_le_size ?_) hq.1
  rw [← Int.floor_toNat, Rat.floor_def']
  exact le_trans (by omega) (Int.natAbs_ediv_le_natAbs q.num q.den)

private theorem mk {z : ℤ} {d : ℕ} (hd : d ≠ 0) (hz : z.natAbs.size < a) (hh : d.size < a) :
    Fits (mkRat z d) a := by
  rw [Fits, Rat.num_mkRat, Rat.den_mkRat, ite_eq_right hd, ite_eq_right hd]
  exact ⟨lt_of_le_of_lt (Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)) hz,
    lt_of_le_of_lt (Nat.size_le_size (Nat.div_le_self _ _)) hh⟩

private theorem mulSize (x y : ℕ) : (x * y).size ≤ x.size + y.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)

private theorem mul (hq : Fits q a) (hr : Fits r b) : Fits (q * r) (a + b) := by
  rw [Rat.mul_eq_mkRat]
  apply mk (Nat.mul_ne_zero q.den_ne_zero r.den_ne_zero) _
    ((mulSize _ _).trans_lt (Nat.add_lt_add hq.2 hr.2))
  rw [Int.natAbs_mul]
  exact (mulSize _ _).trans_lt (Nat.add_lt_add hq.1 hr.1)

private theorem add (hq : Fits q a) (hr : Fits r b) : Fits (q + r) (a + b) := by
  rw [Rat.add_def']
  apply mk (Nat.mul_ne_zero q.den_ne_zero r.den_ne_zero) _
    ((mulSize _ _).trans_lt (Nat.add_lt_add hq.2 hr.2))
  refine lt_of_le_of_lt (Nat.size_le_size (Int.natAbs_add_le _ _)) ?_
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  have aux {x y : ℕ} (hx : x.size ≤ a + b - 2) (hy : y.size ≤ a + b - 2) :
      (x + y).size ≤ a + b - 2 + 1 := by
    rw [Nat.size_le, pow_succ, Nat.mul_two]
    exact Nat.add_lt_add (Nat.size_le.mp hx) (Nat.size_le.mp hy)
  obtain ⟨hn, hd⟩ := hq
  obtain ⟨hm, he⟩ := hr
  exact (aux ((mulSize _ _).trans (by omega)) ((mulSize _ _).trans (by omega))).trans_lt (by omega)

private theorem neg (hq : Fits q a) : Fits (-q) a := by
  rwa [Fits, Rat.neg_num, Rat.neg_den, Int.natAbs_neg]

private theorem sub (hq : Fits q a) (hr : Fits r b) : Fits (q - r) (a + b) := by
  rw [sub_eq_add_neg]
  exact hq.add hr.neg

private theorem inv (hq : Fits q a) : Fits q⁻¹ a := by
  rw [Fits, Rat.num_inv, Rat.den_inv, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_sign]
  split
  · simpa using And.intro (show 0 < a by have := hq.pos; omega) (show 1 < a from hq.pos)
  · simpa using And.intro hq.2 hq.1

private theorem div (hq : Fits q a) (hr : Fits r b) : Fits (q / r) (a + b) := by
  rw [div_eq_mul_inv]
  exact hq.mul hr.inv

private theorem pow (hq : Fits q a) (k : ℕ) : Fits (q ^ k) (k * a + 2) := by
  induction k with
  | zero => rw [pow_zero, zero_mul, zero_add]; unfold Fits; decide
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul, add_right_comm]
    exact ih.mul hq

private theorem masked (hq : Fits q a) (P : Prop) [Decidable P] :
    Fits (if P then q else 0) a := by
  split
  · exact hq
  · exact (show Fits 0 2 by unfold Fits; decide).mono hq.pos

private theorem sum {ι : Type} [Fintype ι] [Nonempty ι] {f : ι → ℚ} {k u n : ℕ}
    (hc : Fintype.card ι ≤ 3 * n) (h : ∀ i, Fits (f i) (k * u)) :
    Fits (∑ i, f i) (k * ((3 * n + 1) * u)) := by
  have aux (s : Finset ι) : Fits (∑ i ∈ s, f i) ((s.card + 1) * (k * u)) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [sum_empty, card_empty, zero_add, one_mul]
      exact (show Fits 0 2 by unfold Fits; decide).mono (h (Classical.arbitrary ι)).pos
    | @insert i s hi ih =>
      rw [sum_insert hi, card_insert_of_notMem hi, Nat.succ_mul, add_comm (_ * _)]
      exact (h i).add ih
  apply (aux univ).mono
  rw [card_univ, mul_left_comm k]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hc)

private theorem ofBits (h : encodingBits q ≤ a) : Fits q (a + 1) := by
  unfold encodingBits at h
  unfold Fits; omega

private theorem prod {ι : Type} (s : Finset ι) {f : ι → ℚ} (h : ∀ i, Fits (f i) a) :
    Fits (∏ i ∈ s, f i) (s.card * a + 2) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, card_empty, zero_mul, zero_add]; unfold Fits; decide
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, Nat.succ_mul, add_right_comm, add_comm _ a]
    exact (h i).mul ih

end Fits

variable {n : ℕ} (p : Input n)

private theorem sum_size {b : ℕ} (hw : ∀ i, (p.w i).size ≤ b) : (∑ i, p.w i).size ≤ n + b := by
  have hsum : ∑ i, p.w i ≤ n * 2 ^ b := by
    simpa using sum_le_card_nsmul univ p.w (2 ^ b) (fun i _ => (Nat.size_le.mp (hw i)).le)
  rw [Nat.size_le, pow_add]
  exact hsum.trans_lt (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity))

/-- Maximum binary length of an item in the source instance. -/
def maxItemBits : ℕ := univ.sup fun i => (p.w i).size

private theorem item_le (i : Fin n) : (p.w i).size ≤ p.maxItemBits :=
  le_sup (f := fun i => (p.w i).size) (mem_univ i)

/-- Both the scaled items and the two copies of `8W + 1` have polynomial bit length. -/
theorem lift_bits : p.lift.maxItemBits ≤ n + p.maxItemBits + 10 := by
  have hnew : (8 * (∑ i, p.w i) + 1).size ≤ n + p.maxItemBits + 10 := by
    have := Nat.size_le.mp (p.sum_size p.item_le)
    rw [Nat.size_le, pow_add _ _ 10]
    omega
  have hold (i : Fin n) : (16 * p.w i).size ≤ n + p.maxItemBits + 10 := by
    have hi := p.item_le i
    have h16 : (16 : ℕ).size = 5 := by decide
    exact (Fits.mulSize _ _).trans (by omega)
  apply Finset.sup_le
  intro i _
  cases i using Fin.lastCases with
  | last => simpa [lift] using hnew
  | cast j =>
    cases j using Fin.lastCases with
    | last => simpa [lift] using hnew
    | cast i => simpa [lift] using hold i

private theorem item_fits {b : ℕ} (hw : ∀ i, (p.w i).size ≤ b) :
    (∀ j, Fits (p.x j) (16 * (n + b + 32))) ∧ (∀ j, Fits (p.c j) (16 * (n + b + 32))) := by
  let u := n + b + 32
  have hu : 32 ≤ u := by unfold u; omega
  have hw' (i) : Fits (p.w i) u := Fits.natCast ((hw i).trans_lt (by unfold u; omega)) (by omega)
  have hW : Fits p.W u := by
    have hsize := p.sum_size hw
    rw [W, ← Nat.cast_sum]
    exact Fits.natCast (hsize.trans_lt (by unfold u; omega)) (by omega)
  have hscale (k : ℕ) (hk : k ≤ n) : Fits (100 * p.W * 1024 ^ k) (13 * u) := by
    apply (((Fits.num 100).mul hW).mul ((show Fits 1024 12 by unfold Fits; decide).pow k)).mono
    unfold u; omega
  have hL (i : Fin n) : Fits (p.L i) (13 * u) := hscale i.val i.isLt.le
  have hK (i : Fin n) : Fits (p.K i) (13 * u) := hscale _ (by omega)
  change (∀ j, Fits (p.x j) (16 * u)) ∧ (∀ j, Fits (p.c j) (16 * u))
  constructor
  · intro j
    unfold x
    split_ifs
    · exact ((hL _).add (hw' _)).mono (by omega)
    · exact ((Fits.num 2).mul (hL _)).mono (by omega)
    · exact (((Fits.num 3).mul (hL _)).add ((hw' _).div (Fits.num 7))).mono (by omega)
  · intro j
    unfold c
    split_ifs
    · exact ((((Fits.num 9).mul (hK _)).div (Fits.num 2)).sub
        ((Fits.num 4).mul (hw' _))).mono (by omega)
    · exact ((hK _).sub (hw' _)).mono (by omega)
    · exact ((hK _).div (Fits.num 2)).mono (by omega)

private theorem job_card : Fintype.card (J n) ≤ 3 * n := by
  simp [J, Arm, mul_comm]

variable [NeZero n]

private theorem prices_fit {u : ℕ} (hu : n + 32 ≤ u)
    (hx : ∀ j, Fits (p.x j) (16 * u)) (hc : ∀ j, Fits (p.c j) (16 * u)) :
    let v := (3 * n + 1) * u
    Fits p.M (132 * v) ∧ ∀ j, Fits (p.d j) (232 * v) := by
  let v := (3 * n + 1) * u
  have huv : u ≤ v := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hX : Fits p.X (16 * v) := Fits.sum job_card hx
  have hC : Fits p.C (16 * v) := Fits.sum job_card hc
  have hM : Fits p.M (132 * v) := by
    exact ((Fits.num 100).mul (((Fits.num 2).add (hX.add hC).floor).pow 4)).mono (by omega)
  refine ⟨hM, ?_⟩
  intro j
  have hTail : Fits (hubTail j.2) 16 := by
    unfold hubTail; split_ifs <;> unfold Fits <;> decide
  have hIdx : Fits ((n - 1 - j.1.val : ℕ) : ℚ) u := by
    apply Fits.natCast _ (by omega)
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans_lt (by omega)
  have hD : Fits (p.D j) (134 * v) := ((hM.add hIdx).add hTail).mono (by omega)
  have hCa : Fits (p.cAfter j) (16 * v) :=
    Fits.sum job_card fun k => (hc k).masked (key j < key k)
  have hXa : Fits (p.xAfter j) (16 * v) :=
    Fits.sum job_card fun k => (hx k).masked (key j < key k)
  have hCo : Fits (p.offC j) (16 * v) :=
    Fits.sum job_card fun k => (hc k).masked (key j < key k ∧ j.2 ≠ k.2)
  have hXo : Fits (p.offX j) (16 * v) :=
    Fits.sum job_card fun k => (hx k).masked (key k < key j ∧ j.2 ≠ k.2)
  have hg := (hx j).div (hc j)
  have hterm := hg.mul ((hD.add hCa).sub (hCo.div (Fits.num 2)))
  exact ((hterm.sub hXa).sub (hXo.div (Fits.num 2))).mono (by omega)

private theorem weights_fit {v : ℕ} (hv : 32 ≤ v) (hc : ∀ j, Fits (p.c j) (16 * v))
    (hM : Fits p.M (132 * v)) (hB : Fits p.B (530 * v))
    (hP : ∀ j, Fits (p.price j) (768 * v)) (ht : ∀ j, Fits (p.t j) (560 * v)) :
    (∀ e, Fits (p.factor e) (2304 * v)) ∧ ∀ x, Fits (p.vertexBase x) (2304 * v) := by
  constructor
  · intro e
    cases e with
    | anchor j =>
      rw [factor]
      split
      · exact ((hP j).div (hB.pow 2)).mono (by omega)
      · exact (((hP j).div (hP _)).div hB).mono (by omega)
    | term a => exact ((hM.div (hP (last a))).div hB).mono (by omega)
    | del a =>
      have hmu : Fits (mu a) 32 := by
        unfold mu
        split_ifs
        · exact (Fits.num 1).div (Fits.num 8)
        · exact (Fits.num 1).div (Fits.num 4)
        · exact (Fits.num 1).div (Fits.num 2)
      exact (hmu.div hM).mono (by omega)
    | u j => exact (((hc j).sub (ht j)).div hB).mono (by omega)
    | v j => exact (((ht j).div ((hc j).sub (ht j))).div hB).mono (by omega)
  · intro x
    unfold vertexBase
    split
    · exact (Fits.num 64).mono (by omega)
    · exact hB.mono (by omega)

private theorem cap_fits {u : ℕ} (hu : n + 32 ≤ u) (hw : ∀ i, (p.w i).size < u)
    (hx : ∀ j, Fits (p.x j) (16 * u)) (hc : ∀ j, Fits (p.c j) (16 * u))
    (hM : Fits p.M (132 * ((3 * n + 1) * u))) (he : Fits p.eps (530 * ((3 * n + 1) * u)))
    (hd : ∀ j, Fits (p.d j) (232 * ((3 * n + 1) * u))) :
    Fits p.cap (2304 * ((3 * n + 1) * ((3 * n + 1) * u))) := by
  let v := (3 * n + 1) * u
  let r := (3 * n + 1) * ((3 * n + 1) * u)
  have huv : u ≤ v := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hvr : v ≤ r := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hN : Fits (n : ℚ) u := Fits.natCast
    ((Nat.size_le.mpr Nat.lt_two_pow_self).trans_lt (by omega)) (by omega)
  have hC : Fits p.C (16 * v) := Fits.sum job_card hc
  have hbase : Fits p.base (151 * v) := by
    have h := ((Fits.num 3).mul hN).add ((Fits.num 3).mul hM)
    exact ((h.add (Fits.num 11)).add hC).mono (by omega)
  have hQ : Fits p.Q (32 * r) := by
    refine Fits.sum job_card fun j => Fits.sum job_card fun k => ?_
    exact (((hx j).mul (hc k)).mono (by omega)).masked _
  have hcX : Fits (∑ j, p.c j * p.xAfter j) (32 * r) := by
    refine Fits.sum job_card fun j => ?_
    have hXa : Fits (p.xAfter j) (16 * v) :=
      Fits.sum job_card fun k => (hx k).masked (key j < key k)
    exact ((hc j).mul hXa).mono (by omega)
  have hfirst : Fits p.first (297 * r) := by
    exact (((Fits.sum job_card hd).sub hcX).sub (hQ.div (Fits.num 4))).mono (by omega)
  have htarget : Fits p.target (100 * v) := by
    have hcard : Fintype.card (Fin n) ≤ 3 * n := by rw [Fintype.card_fin]; omega
    refine Fits.sum hcard fun i => ?_
    have h := (((hx (i, 0)).neg.mul (hc (i, 1))).sub ((hx (i, 1)).mul (hc (i, 2)))).add
      ((hx (i, 0)).mul (hc (i, 2)))
    have hw2 := (Fits.natCast (hw i) (by omega)).pow 2
    exact (h.sub (((Fits.num 2).mul hw2).div (Fits.num 7))).mono (by omega)
  have hcenter := hbase.add (he.mul (hfirst.add (htarget.div (Fits.num 4))))
  exact (hcenter.add (he.div (Fits.num 28))).mono (by omega)

/-- Componentwise binary encoding of the construction, including the strict cap. The
bound depends on the maximum source bit length, not on the values of the items. -/
theorem encoding_bits :
    (∀ e, encodingBits (p.factor e) ≤ encodingBudget n p.maxItemBits) ∧
    (∀ x, encodingBits (p.vertexBase x) ≤ encodingBudget n p.maxItemBits) ∧
    encodingBits p.cap ≤ encodingBudget n p.maxItemBits := by
  let u := n + p.maxItemBits + 32
  let v := (3 * n + 1) * u
  let r := (3 * n + 1) * v
  have hu : n + 32 ≤ u := by unfold u; omega
  have huv : u ≤ v := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hvr : v ≤ r := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  obtain ⟨hx, hc⟩ := p.item_fits p.item_le
  obtain ⟨hM, hd⟩ := p.prices_fit hu hx hc
  have he : Fits p.eps (530 * v) := by
    exact ((Fits.num 1).div ((Fits.num 10000).mul (hM.pow 4))).mono (by omega)
  have hB : Fits p.B (530 * v) := ((Fits.num 1000).mul (hM.pow 4)).mono (by omega)
  have hP (j) : Fits (p.price j) (768 * v) :=
    ((Fits.num 1).add (he.mul (hd j))).mono (by omega)
  have ht (j) : Fits (p.t j) (560 * v) :=
    ((Fits.num 1).sub (he.mul (hx j))).mono (show 16 + (530 * v + 16 * u) ≤ _ by omega)
  have hcv (j) : Fits (p.c j) (16 * v) := (hc j).mono (Nat.mul_le_mul_left 16 huv)
  obtain ⟨hf, hb⟩ := p.weights_fit (by omega) hcv hM hB hP ht
  have hcap : Fits p.cap (2304 * r) :=
    p.cap_fits hu (fun i => (p.item_le i).trans_lt (by unfold u; omega)) hx hc hM he hd
  have bound {q : ℚ} (h : Fits q (2304 * r)) : encodingBits q ≤ encodingBudget n p.maxItemBits :=
    h.total.trans (le_of_eq (Nat.mul_assoc 2 2304 r).symm)
  exact ⟨fun e => bound ((hf e).mono (Nat.mul_le_mul_left _ hvr)),
    fun x => bound ((hb x).mono (Nat.mul_le_mul_left _ hvr)), bound hcap⟩

private theorem card_fits (S : Support n) :
    Fits (p.problem.card S) ((18 * n + 13) * (encodingBudget n p.maxItemBits + 1) + 4) := by
  obtain ⟨hf, hb, _⟩ := p.encoding_bits
  let a := encodingBudget n p.maxItemBits + 1
  have he (e) : Fits (if Active e S then p.factor e else 1) a := by
    have h := Fits.ofBits (hf e)
    split
    · exact h
    · exact (show Fits 1 2 by unfold Fits; decide).mono h.pos
  apply ((Fits.prod S (fun x => Fits.ofBits (hb x))).mul (Fits.prod univ he)).mono
  have hcount : S.card + (univ : Finset (E n)).card ≤ 18 * n + 13 := by
    have hS := card_le_univ S
    rw [card_univ]
    have he := edge_count n
    have hv := vertices n
    omega
  have h := Nat.mul_le_mul_right a hcount
  rw [Nat.add_mul] at h
  change S.card * a + 2 + ((univ : Finset (E n)).card * a + 2) ≤ (18 * n + 13) * a + 4
  omega

/-- Charge one extra cardinality to each subtree. At a join those two extra charges
cover both the new root and the extra charge for the parent. -/
private theorem cout_fits {a : ℕ} (h : ∀ S, Fits (p.problem.card S) a) (T : JoinTree (V n)) :
    ∃ b, Fits (COut p.problem T) b ∧ b + a ≤ T.leaves.length * (a + 2) := by
  induction T with
  | leaf x =>
    rw [COut_leaf]
    exact ⟨2, by unfold Fits; decide, by simp [Nat.add_comm]⟩
  | join l r ihl ihr =>
    obtain ⟨bl, hl, hbl⟩ := ihl
    obtain ⟨br, hr, hbr⟩ := ihr
    rw [COut_join, JoinTree.leaves_join, List.length_append, Nat.add_mul]
    exact ⟨_, ((h _).add hl).add hr, by omega⟩

/-- In particular, a supplied incumbent has a polynomial-size exact cost. -/
theorem plan_bits (T : JoinTree (V n)) (ht : IsValidPlan p.problem T) :
    encodingBits (COut p.problem T) ≤ planBudget n p.maxItemBits := by
  obtain ⟨b, hb, h⟩ := p.cout_fits p.card_fits T
  have hlen : T.leaves.length = 9 * n + 7 := by
    rw [← List.toFinset_card_of_nodup ht.1.1]
    change T.leafSet.card = _
    rw [ht.1.2, card_univ, vertices]
  rw [hlen] at h
  exact hb.total.trans (Nat.mul_le_mul_left 2 ((Nat.le_add_right _ _).trans h))

end
end JoinOrder.H3.Input
