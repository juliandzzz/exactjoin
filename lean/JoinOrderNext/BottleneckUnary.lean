import JoinOrderNext.BottleneckLabels
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Bounded signed unary arms. Positions are zero-based, from the hub outwards.
A cut `k` contains the first `k` increments. Vertices store a base `α`;
the incoming edge has weight `q - α`, so an interval starting at `i`
omits precisely the incoming edge at `i`.
-/

namespace JoinOrder.Bottleneck.Unary

open Finset

variable {m r R : ℕ}

def charge (q : List ℤ) (k : ℕ) : ℤ := (q.take k).sum

def interval (q : List ℤ) (α : ℕ → ℤ) (i k : ℕ) : ℤ :=
  α i + charge q k - charge q (i+1)

@[simp] theorem charge_zero (q : List ℤ) : charge q 0 = 0 := by simp [charge]

theorem charge_full (q : List ℤ) {k : ℕ} (h : q.length ≤ k) : charge q k = q.sum := by
  rw [charge, List.take_of_length_le h]

theorem charge_append (q p : List ℤ) (k : ℕ) :
    charge (q ++ p) k = charge q k + charge p (k - q.length) := by
  simp only [charge, List.take_append, List.sum_append]

theorem interval_pair (q : List ℤ) (α : ℕ → ℤ) (i : ℕ) (h : i+1 < q.length) :
    interval q α i (i+2) = α i + q[i+1] := by
  unfold interval charge
  rw [List.sum_take_succ q (i+1) h]
  omega

/-- A cost run followed by a refund, with zero lengths allowed. -/
def run (p n : ℕ) : List ℤ := List.replicate p 1 ++ List.replicate n (-1)

@[simp] theorem length_run (p n : ℕ) : (run p n).length = p+n := by simp [run]

@[simp] theorem sum_run (p n : ℕ) : (run p n).sum = (p : ℤ) - n := by
  simp [run, sub_eq_add_neg]

theorem charge_run (p n k : ℕ) :
    charge (run p n) k = (min k p : ℕ) - (min (k-p) n : ℕ) := by
  simp [run, charge, List.take_append, List.take_replicate, sub_eq_add_neg]

theorem run_rise {p k : ℕ} (n : ℕ) (h : k ≤ p) : charge (run p n) k = k := by
  rw [charge_run]; omega

theorem run_max (p n k : ℕ) : charge (run p n) k ≤ p := by
  rw [charge_run]; omega

theorem run_unit {p n : ℕ} {v : ℤ} (h : v ∈ run p n) : v = 1 ∨ v = -1 := by
  simp only [run, List.mem_append, List.mem_replicate] at h
  exact h.imp And.right And.right

def D (m r : ℕ) := 5 * (m-r)
def H (m r R : ℕ) := (5*m + 6*r + 7)*R

/-- `bank` includes the barrier, so its unique peak is at cut `H`. -/
def bank (m r R : ℕ) := run (H m r R) (H m r R + R)
def gate (m r R : ℕ) := run (r*R) ((r+5*m)*R)
def buffer (R : ℕ) := run 0 (R/4)
def payment (d R i : ℕ) := run ((d+i+1)*R) ((d+i)*R)

def blocks {n : ℕ} (w : Fin n → List ℤ) := (List.ofFn w).flatten

/-- Number of steps in all earlier blocks. -/
def offset {n : ℕ} (w : Fin n → List ℤ) (j : Fin n) : ℕ :=
  ∑ i, if i < j then (w i).length else 0

theorem length_blocks {n : ℕ} (w : Fin n → List ℤ) :
    (blocks w).length = ∑ j, (w j).length := by
  simp [blocks, List.length_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_def]

theorem sum_blocks {n : ℕ} (w : Fin n → List ℤ) :
    (blocks w).sum = ∑ j, (w j).sum := by
  simp [blocks, List.sum_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_def]

theorem blocks_succ {n : ℕ} (w : Fin (n+1) → List ℤ) :
    blocks w = w 0 ++ blocks (fun i : Fin n => w i.succ) := by
  simp only [blocks, List.ofFn_succ, List.flatten_cons]

theorem offset_succ {n : ℕ} (w : Fin (n+1) → List ℤ) (j : Fin n) :
    offset w j.succ = (w 0).length + offset (fun i : Fin n => w i.succ) j := by
  unfold offset
  rw [Fin.sum_univ_succ]
  simp

theorem charge_blocks {n : ℕ} (w : Fin n → List ℤ) (k : ℕ) :
    charge (blocks w) k = ∑ j, charge (w j) (k - offset w j) := by
  induction n generalizing k with
  | zero => simp [blocks, charge]
  | succ n ih =>
    rw [blocks_succ, charge_append, ih, Fin.sum_univ_succ]
    have h : offset w 0 = 0 := by simp [offset]
    simp only [h, Nat.sub_zero, offset_succ, Nat.sub_sub]

theorem offset_next {n : ℕ} (w : Fin n → List ℤ) {i j : Fin n} (h : i < j) :
    offset w i + (w i).length ≤ offset w j := by
  have he : (w i).length = ∑ a, if a = i then (w a).length else 0 := by simp
  unfold offset
  rw [he, ← sum_add_distrib]
  apply sum_le_sum
  intro a _
  by_cases ha : a = i
  · subst a; simp [h]
  · by_cases hi : a < i
    · simp [ha, hi, hi.trans h]
    · simp [ha, hi]

theorem offset_end {n : ℕ} (w : Fin n → List ℤ) (i : Fin n) :
    offset w i + (w i).length ≤ (blocks w).length := by
  have he : (w i).length = ∑ a, if a = i then (w a).length else 0 := by simp
  rw [length_blocks, offset, he, ← sum_add_distrib]
  apply sum_le_sum
  intro a _
  by_cases ha : a = i
  · subst a; simp
  · simp [ha]; split <;> simp

variable (I : X3C m r)

def bill (R : ℕ) (a : Fin m) (j : Fin 6) := payment (D m r) R (I.label (a,j))

def triple (R : ℕ) (a : Fin m) := bank m r R ++ blocks (bill I R a)

/-- Cut just after the final positive step of a payment. -/
def peak (R : ℕ) (e : Fin m × Fin 6) :=
  (bank m r R).length + offset (bill I R e.1) e.2 + (D m r + I.label e + 1)*R

theorem peak_after_bank (hR : 0 < R) (e : Fin m × Fin 6) :
    (bank m r R).length < peak I R e := by
  unfold peak
  rw [Nat.add_mul _ 1, one_mul]
  omega

theorem peak_end (R : ℕ) (e : Fin m × Fin 6) : peak I R e ≤ (triple I R e.1).length := by
  have h := offset_end (bill I R e.1) e.2
  simp only [bill, payment, length_run, Prod.mk.eta] at h
  rw [peak, triple, List.length_append]
  omega

theorem peak_strictMono (hR : 0 < R) (a : Fin m) :
    StrictMono fun j : Fin 6 => peak I R (a,j) := by
  intro i j hij
  have h := offset_next (bill I R a) hij
  simp only [bill, payment, length_run] at h
  simp only [peak]
  have hp : 0 < (D m r + I.label (a,j) + 1)*R := Nat.mul_pos (Nat.succ_pos _) hR
  omega

@[simp] theorem sum_bank (m r R : ℕ) : (bank m r R).sum = -(R : ℤ) := by
  rw [bank, sum_run]; omega

@[simp] theorem sum_gate (m r R : ℕ) : (gate m r R).sum = -↑(5*m*R) := by
  rw [gate, sum_run, Nat.add_mul]; omega

@[simp] theorem sum_buffer (R : ℕ) : (buffer R).sum = -↑(R/4) := by
  rw [buffer, sum_run]; omega

@[simp] theorem sum_payment (d R i : ℕ) : (payment d R i).sum = R := by
  rw [payment, sum_run, Nat.add_mul _ 1, one_mul]; omega

@[simp] theorem sum_triple (R : ℕ) (a : Fin m) : (triple I R a).sum = 5*(R : ℤ) := by
  simp only [triple, List.sum_append, sum_bank, sum_blocks, bill, sum_payment,
    Fin.sum_const, nsmul_eq_mul]
  omega

theorem length_triple (R : ℕ) (a : Fin m) :
    (triple I R a).length = (70*m - 12*r + 15)*R := by
  rw [triple, List.length_append, length_blocks]
  have h : (bank m r R).length = (2*(5*m + 6*r + 7) + 1)*R := by
    rw [bank, length_run, H, Nat.add_mul (2*_) 1, one_mul, Nat.mul_assoc 2]; omega
  simp only [h, length_run, bill, payment, ← Nat.add_mul, ← Finset.sum_mul]
  congr 1
  simp only [sum_add_distrib, I.sum_label, Fin.sum_const, smul_eq_mul, D]
  have := I.hr
  have := I.hm
  omega

theorem vertex_count (R : ℕ) :
    1 + (∑ a, (triple I R a).length) + (gate m r R).length + (buffer R).length =
      1 + (m*(70*m - 12*r + 15) + 2*r + 5*m)*R + R/4 := by
  simp only [length_triple, Fin.sum_const, smul_eq_mul, gate, buffer, length_run,
    Nat.add_mul, Nat.mul_assoc]
  omega

theorem full_charge (R : ℕ) :
    (∑ a, (triple I R a).sum) + (gate m r R).sum + (buffer R).sum = -↑(R/4) := by
  simp only [sum_triple, Fin.sum_const, nsmul_eq_mul, sum_gate, sum_buffer, Nat.cast_mul,
    Nat.cast_ofNat]
  rw [← mul_assoc, mul_comm (m : ℤ), add_neg_cancel, zero_add]

theorem bank_min (m r R k : ℕ) :
    -(if H m r R < k then (R : ℤ) else 0) ≤ charge (bank m r R) k := by
  rw [bank, charge_run]
  split <;> omega

theorem gate_min (m r R k : ℕ) : -↑(5*m*R) ≤ charge (gate m r R) k := by
  rw [gate, charge_run, Nat.add_mul]; omega

theorem gate_peak (m r R : ℕ) : charge (gate m r R) (r*R) = r*(R : ℤ) := by
  rw [gate, run_rise _ le_rfl, Nat.cast_mul]

theorem buffer_charge (R k : ℕ) : charge (buffer R) k = -↑(min k (R/4)) := by
  rw [buffer, charge_run]; omega

theorem payment_min (d R i k : ℕ) :
    (if (d+i+1)*R ≤ k then (R : ℤ) else 0) ≤ charge (payment d R i) k := by
  rw [payment, charge_run, Nat.add_mul _ 1, one_mul]
  split <;> omega

theorem payment_peak (d R i : ℕ) :
    charge (payment d R i) ((d+i+1)*R) = R + ↑((d+i)*R) := by
  rw [payment, run_rise _ le_rfl, Nat.add_mul _ 1, one_mul]; omega

def earned (R : ℕ) (a : Fin m) (k : ℕ) : ℤ :=
  ∑ j : Fin 6, if peak I R (a,j) ≤ k then (R : ℤ) else 0

/-- The extra term is charged at the last positive step even when the refund
is empty. It is not claimed at a private peak skipped by a hub join. -/
theorem bill_cut (hR : 0 < R) (a : Fin m) (k : ℕ) (j : Fin 6) :
    (if peak I R (a,j) ≤ k then (R : ℤ) else 0) +
    (if peak I R (a,j) = k then ↑((D m r + I.label (a,j))*R) else 0) ≤
      charge (bill I R a j) (k - (bank m r R).length - offset (bill I R a) j) := by
  have pos : 0 < (D m r + I.label (a,j) + 1)*R := Nat.mul_pos (Nat.succ_pos _) hR
  rw [Nat.sub_sub]
  by_cases hk : peak I R (a,j) = k
  · rw [ite_eq_left hk.le, ite_eq_left hk, ← hk, peak, Nat.add_sub_cancel_left]
    exact (payment_peak _ _ _).symm.le
  · rw [ite_eq_right hk, add_zero]
    apply le_trans _ (payment_min (D m r) R (I.label (a,j)) _)
    have he : peak I R (a,j) ≤ k ↔ (D m r + I.label (a,j) + 1)*R ≤
        k - ((bank m r R).length + offset (bill I R a) j) := by
      simp only [peak]
      omega
    simp only [he, le_refl]

theorem triple_cut (hR : 0 < R) (a : Fin m) (k : ℕ) :
    earned I R a k - (if H m r R < k then (R : ℤ) else 0) +
      (∑ j : Fin 6, if peak I R (a,j) = k then (↑((D m r + I.label (a,j))*R) : ℤ) else 0) ≤
      charge (triple I R a) k := by
  rw [triple, charge_append, charge_blocks, earned]
  have h := sum_le_sum (s := univ) (fun j _ => bill_cut I hR a k j)
  rw [sum_add_distrib] at h
  have := bank_min m r R k
  omega

theorem triple_min (hR : 0 < R) (a : Fin m) (k : ℕ) :
    earned I R a k - (if H m r R < k then (R : ℤ) else 0) ≤ charge (triple I R a) k := by
  refine le_trans (le_add_of_nonneg_right ?_) (triple_cut I hR a k)
  apply sum_nonneg
  intro j _
  split <;> omega

theorem triple_peak (hR : 0 < R) (e : Fin m × Fin 6) :
    earned I R e.1 (peak I R e) - (R : ℤ) + ↑((D m r + I.label e)*R) ≤
      charge (triple I R e.1) (peak I R e) := by
  have hb := peak_after_bank I hR e
  rw [bank, length_run] at hb
  have h := triple_cut I hR e.1 (peak I R e)
  rw [ite_eq_left (show H m r R < peak I R e by omega)] at h
  refine le_trans (add_le_add_right ?_ _) h
  let f (j : Fin 6) : ℤ :=
    if peak I R (e.1,j) = peak I R e then ↑((D m r + I.label (e.1,j))*R) else 0
  have hf : ∀ j ∈ univ, 0 ≤ f j := by
    intro j _; unfold f; split <;> omega
  have hle := single_le_sum hf (mem_univ e.2)
  simpa [f] using hle

/-- On a triple, the barrier has bases `1,…,1,2`; the bank starts at base `0`. -/
def base (h i : ℕ) : ℤ := if i+1 < h then 1 else if i = h then 0 else 2

/-- The vertex and incoming edge satisfy the stronger one-sided bounds used
by the shifted rational centers, not just the absolute bound of three. -/
def Bounded (q : List ℤ) (α : ℕ → ℤ) : Prop :=
  ∀ i (hi : i < q.length), 0 ≤ α i ∧ α i ≤ 2 ∧ -3 ≤ q[i]-α i ∧ q[i]-α i ≤ 0

theorem run_bounded (p n : ℕ) : Bounded (run p n) (fun _ => 2) := by
  intro i hi
  have := run_unit (List.getElem_mem hi)
  dsimp; omega

theorem triple_unit (R : ℕ) (a : Fin m) {v : ℤ} (h : v ∈ triple I R a) :
    v = 1 ∨ v = -1 := by
  rcases List.mem_append.mp h with hv | hv
  · exact run_unit hv
  · obtain ⟨l, hl, hv⟩ := List.mem_flatten.mp hv
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
    exact run_unit hv

theorem barrier_unit (R : ℕ) (a : Fin m) {i : ℕ} (hi : i < (triple I R a).length)
    (h : i < H m r R) : (triple I R a)[i] = 1 := by
  have hb : i < (bank m r R).length := by rw [bank, length_run]; omega
  simp only [triple, List.getElem_append_left hb]
  simp only [bank, run, List.getElem_append_left
    (show i < (List.replicate (H m r R) (1 : ℤ)).length by
    simpa using h), List.getElem_replicate]

theorem first_bank_unit (R : ℕ) (a : Fin m) {i : ℕ} (hi : i < (triple I R a).length)
    (h : i = H m r R) (hR : 0 < R) : (triple I R a)[i] = -1 := by
  have hb : i < (bank m r R).length := by rw [bank, length_run]; omega
  simp only [triple, List.getElem_append_left hb]
  simp only [bank, run, List.getElem_append_right
    (show (List.replicate (H m r R) (1 : ℤ)).length ≤ i by
    simp [h]), List.getElem_replicate]

theorem triple_bounded (hR : 0 < R) (a : Fin m) :
    Bounded (triple I R a) (base (H m r R)) := by
  intro i hi
  have := triple_unit I R a (List.getElem_mem hi)
  have h := first_bank_unit I R a hi
  unfold base
  split
  · omega
  split
  · next he => have := h he hR; omega
  · omega

theorem run_forbidden (p n i : ℕ) (hi : i+1 < (run p n).length) :
    1 ≤ interval (run p n) (fun _ => 2) i (i+2) := by
  rw [interval_pair _ _ _ hi]
  have := run_unit (List.getElem_mem hi)
  omega

/-- Only the pair starting at the first bank vertex can cost less than one. -/
theorem triple_forbidden (R : ℕ) (a : Fin m) (i : ℕ) (hi : i+1 < (triple I R a).length)
    (hne : i ≠ H m r R) :
    1 ≤ interval (triple I R a) (base (H m r R)) i (i+2) := by
  rw [interval_pair _ _ _ hi, base, ite_eq_right hne]
  split
  · next h => rw [barrier_unit I R a hi h]; decide
  · have := triple_unit I R a (List.getElem_mem hi)
    omega

/-- Private assembly first grows outwards from the first bank vertex. -/
theorem bank_charge (R : ℕ) (a : Fin m) {k : ℕ} (hk : k ≤ (bank m r R).length) :
    charge (triple I R a) k = ↑(min k (H m r R)) - ↑(k - H m r R) := by
  rw [triple, charge_append, Nat.sub_eq_zero_of_le hk, charge_zero, add_zero, bank, charge_run]
  rw [bank, length_run] at hk
  omega

theorem private_start (hR : 0 < R) (a : Fin m) (k : ℕ) :
    interval (triple I R a) (base (H m r R)) (H m r R) k =
      charge (triple I R a) k - H m r R + 1 := by
  have h : H m r R + 1 ≤ (bank m r R).length := by rw [bank, length_run]; omega
  rw [interval, bank_charge I R a h]
  simp only [base, ↓reduceIte]
  split <;> omega

/-- At the `t`th bank join the private cost is exactly `-t`. -/
theorem private_bank (hR : 0 < R) (a : Fin m) (t : ℕ)
    (ht : H m r R + 1 + t ≤ (bank m r R).length) :
    interval (triple I R a) (base (H m r R)) (H m r R) (H m r R + 1 + t) = -(t : ℤ) := by
  rw [private_start I hR, bank_charge I R a ht]; omega

/-- Each preceding complete block nets only `R`, so it suffices to bound
one rising run plus the number of earlier blocks. -/
theorem blocks_max {n d J : ℕ} (R : ℕ) (w : Fin n → List ℤ)
    (hw : ∀ j, ∃ i < J, w j = payment d R i) (k : ℕ) :
    charge (blocks w) k ≤ ↑((d+J+n)*R) := by
  induction n generalizing k with
  | zero =>
    simp only [blocks, List.ofFn_zero, List.flatten_nil, charge, List.take_nil, List.sum_nil]
    omega
  | succ n ih =>
    obtain ⟨i, hi, he⟩ := hw 0
    rw [blocks_succ, charge_append, he]
    by_cases h : k ≤ (payment d R i).length
    · rw [Nat.sub_eq_zero_of_le h, charge_zero, add_zero]
      exact le_trans (run_max _ _ _) (Int.ofNat_le.mpr (Nat.mul_le_mul_right _ (by omega)))
    · rw [charge_full _ (le_of_not_ge h), sum_payment, ← Nat.add_assoc,
        Nat.add_mul (d+J+n) 1, one_mul]
      have := ih (fun j => w j.succ) (fun j => hw j.succ) (k - (payment d R i).length)
      omega

theorem private_payments (hR : 0 < R) (a : Fin m) {k : ℕ}
    (hk : (bank m r R).length ≤ k) :
    interval (triple I R a) (base (H m r R)) (H m r R) k ≤ -(R : ℤ) := by
  rw [private_start I hR, triple, charge_append, charge_full _ hk, sum_bank]
  have hw : ∀ j, ∃ i < 6*r, bill I R a j = payment (D m r) R i :=
    fun j => ⟨_, I.label_lt (a,j), rfl⟩
  have h := blocks_max R _ hw (k - (bank m r R).length)
  have hh : (D m r + 6*r + 6)*R + R ≤ H m r R := by
    rw [← Nat.succ_mul, H]
    exact Nat.mul_le_mul_right _ (by unfold D; omega)
  omega

theorem barrier_charge (R : ℕ) (a : Fin m) {k : ℕ} (hk : k ≤ H m r R) :
    charge (triple I R a) k = k := by
  rw [bank_charge I R a (by rw [bank, length_run]; omega)]; omega

/-- Moving backwards through the barrier, the terminal interval dominates
even the first step, whose left base is two instead of one. -/
theorem private_backward (R : ℕ) (a : Fin m) (l k : ℕ) (hl : l+2 ≤ H m r R)
    {i : ℕ} (hlo : l ≤ i) (hi : i < H m r R) :
    interval (triple I R a) (base (H m r R)) i k ≤ charge (triple I R a) k - l ∧
    interval (triple I R a) (base (H m r R)) l k = charge (triple I R a) k - l := by
  simp only [interval, barrier_charge I R a (show i+1 ≤ H m r R by omega),
    barrier_charge I R a (show l+1 ≤ H m r R by omega), base]
  split_ifs <;> omega

theorem room (m r : ℕ) (hR : 0 < R) : 5*R + R/8 + 2 ≤ H m r R := by
  have : 7*R ≤ H m r R := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Cover arms launch at the end of the bank with no barrier prefix left. -/
theorem private_cover (hR : 0 < R) (a : Fin m) {i : ℕ} (hi : i < H m r R) :
    interval (triple I R a) (base (H m r R)) i (bank m r R).length ≤ -(R : ℤ) ∧
    interval (triple I R a) (base (H m r R)) 0 (bank m r R).length = -(R : ℤ) := by
  have h := room m r hR
  have he : charge (triple I R a) (bank m r R).length = -(R : ℤ) := by
    rw [triple, charge_append, charge_full _ le_rfl, Nat.sub_self, charge_zero, sum_bank, add_zero]
  simpa only [he, Nat.cast_zero, sub_zero] using
    private_backward I R a 0 (bank m r R).length (by omega) (Nat.zero_le i) hi

/-- Noncover arms include every payment; the `5R + ⌊R/8⌋` barrier
cut leaves exactly the desired private margin (zero when `R = 1`). -/
theorem private_noncover (hR : 0 < R) (a : Fin m) {i : ℕ} (hl : 5*R + R/8 ≤ i)
    (hi : i < H m r R) :
    interval (triple I R a) (base (H m r R)) i (triple I R a).length ≤ -↑(R/8) ∧
    interval (triple I R a) (base (H m r R)) (5*R + R/8) (triple I R a).length = -↑(R/8) := by
  have h := private_backward I R a _ (triple I R a).length (room m r hR) hl hi
  rw [charge_full _ le_rfl, sum_triple] at h
  omega

/-- A public run really contributes its own prefix to the hub: no other
payment on this arm changes during that run. -/
theorem charge_block {n : ℕ} (w : Fin n → List ℤ) (i : Fin n) (k : ℕ)
    (hk : k ≤ (w i).length) :
    charge (blocks w) (offset w i + k) - charge (blocks w) (offset w i) =
      charge (w i) k := by
  rw [charge_blocks, charge_blocks, ← sum_sub_distrib, sum_eq_single i]
  · simp
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · have hji := offset_next w h
      rw [charge_full _ (show (w j).length ≤ offset w i + k - offset w j by omega),
        charge_full _ (show (w j).length ≤ offset w i - offset w j by omega), sub_self]
    · have hij := offset_next w h
      rw [Nat.sub_eq_zero_of_le (show offset w i + k ≤ offset w j by omega),
        Nat.sub_eq_zero_of_le (show offset w i ≤ offset w j by omega), sub_self]
  · simp

def start (R : ℕ) (e : Fin m × Fin 6) :=
  (bank m r R).length + offset (bill I R e.1) e.2

theorem charge_payment (R : ℕ) (e : Fin m × Fin 6) (k : ℕ)
    (hk : k ≤ (bill I R e.1 e.2).length) :
    charge (triple I R e.1) (start I R e + k) - charge (triple I R e.1) (start I R e) =
      charge (bill I R e.1 e.2) k := by
  rw [triple, start, charge_append, charge_append,
    charge_full (bank m r R) (by omega), charge_full (bank m r R) (by omega),
    Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, add_sub_add_left_eq_sub]
  exact charge_block _ _ _ hk

/-- At the public gate, `r` completed cover launches provide exactly the
credit of the positive run, with the whole buffer still available. -/
theorem public_gate (m r R k : ℕ) :
    (buffer R).sum + r * (bank m r R).sum + charge (gate m r R) k ≤ -↑(R/4) ∧
    (buffer R).sum + r * (bank m r R).sum + charge (gate m r R) (r*R) = -↑(R/4) := by
  have h := run_max (r*R) ((r+5*m)*R) k
  rw [Nat.cast_mul] at h
  rw [gate_peak, sum_bank, sum_buffer, mul_neg, gate]
  omega

/-- Hub balance before label `i`, with `6r-1-i` larger labels completed. -/
def balance (m r R i : ℕ) : ℤ :=
  (buffer R).sum + r * (bank m r R).sum + (gate m r R).sum + ↑((6*r-1-i)*R)

theorem balance_eq (R : ℕ) (e : Fin m × Fin 6) :
    balance m r R (I.label e) = -↑(R/4) - ↑((D m r + I.label e + 1)*R) := by
  have hm := I.hm
  have hi := I.label_lt e
  have he : (6*r-1-I.label e)*R + (D m r + I.label e + 1)*R = r*R + 5*m*R := by
    rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; unfold D; omega
  rw [balance, sum_buffer, sum_bank, sum_gate, mul_neg, ← Nat.cast_mul]
  omega

theorem public_payment (R : ℕ) (e : Fin m × Fin 6) (k : ℕ)
    (hk : k ≤ (bill I R e.1 e.2).length) :
    balance m r R (I.label e) + (charge (triple I R e.1) (start I R e + k) -
      charge (triple I R e.1) (start I R e)) ≤ -↑(R/4) := by
  rw [charge_payment I R e k hk, balance_eq, bill, Prod.mk.eta]
  have h := run_max ((D m r + I.label e + 1)*R) ((D m r + I.label e)*R) k
  unfold payment
  omega

theorem public_peak (R : ℕ) (e : Fin m × Fin 6) :
    balance m r R (I.label e) + (charge (triple I R e.1) (peak I R e) -
      charge (triple I R e.1) (start I R e)) = -↑(R/4) := by
  have h : (D m r + I.label e + 1)*R ≤ (bill I R e.1 e.2).length := by
    rw [bill, Prod.mk.eta, payment, length_run]; omega
  change balance m r R (I.label e) +
    (charge _ (start I R e + (D m r + I.label e + 1)*R) - _) = _
  rw [charge_payment I R e _ h, balance_eq, bill, Prod.mk.eta, payment, run_rise _ le_rfl]
  omega

/-- `n` noncover arms remain untouched. After the last partial prefix the
terminal launch restores the full buffer; earlier prefixes have more room. -/
theorem public_barrier (hR : 0 < R) (a : Fin m) {n k : ℕ} (hn : 0 < n)
    (hk : k ≤ 5*R + R/8) :
    (buffer R).sum - ↑n * (triple I R a).sum + charge (triple I R a) k ≤ -↑(R/8) := by
  have h := room m r hR
  rw [sum_buffer, sum_triple, barrier_charge I R a (by omega)]
  have hm := Nat.mul_le_mul_right (5*R) (show 1 ≤ n from hn)
  rw [one_mul] at hm
  have hi : (5 : ℤ)*R ≤ ↑n*(5*(R : ℤ)) := by exact_mod_cast hm
  omega

end JoinOrder.Bottleneck.Unary
