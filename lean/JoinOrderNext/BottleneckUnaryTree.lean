import JoinOrderNext.BottleneckUnary
import JoinOrderNext.BottleneckTree
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Option

/-! The signed unary construction as a rooted spider. -/

namespace JoinOrder.Bottleneck.Unary

open Finset

variable {m r R : ℕ} (I : X3C m r)

abbrev Arm (m : ℕ) := Fin m ⊕ Bool

def word (R : ℕ) : Arm m → List ℤ
  | .inl a => triple I R a
  | .inr false => gate m r R
  | .inr true => buffer R

def alpha (m r R : ℕ) : Arm m → ℕ → ℤ
  | .inl _ => base (H m r R)
  | .inr _ => fun _ => 2

abbrev Vertex (R : ℕ) := Option (Σ a : Arm m, Fin (word I R a).length)

def parent (R : ℕ) : Vertex I R → Vertex I R
  | none => none
  | some ⟨a,i⟩ => if h : i.val = 0 then none else some ⟨a, ⟨i.val-1, by omega⟩⟩

def tree (R : ℕ) : TreeData (Vertex I R) where
  hub := none
  parent := parent I R
  depth v := match v with | none => 0 | some ⟨_,i⟩ => i.val+1
  base v := match v with | none => 0 | some ⟨a,i⟩ => alpha m r R a i.val
  q v := match v with | none => 0 | some ⟨a,i⟩ => (word I R a)[i.val]
  root := rfl
  desc := by
    rintro (_|⟨a,i⟩) hv
    · exact (hv rfl).elim
    · by_cases h : i.val = 0 <;> simp [parent,h]; omega
  atHub := rfl

theorem word_bounded (hR : 0 < R) (a : Arm m) : Bounded (word I R a) (alpha m r R a) := by
  rcases a with a | (_|_)
  · exact triple_bounded I hR a
  · exact run_bounded _ _
  · exact run_bounded _ _

theorem tree_bounded (hR : 0 < R) (v : Vertex I R) :
    0 ≤ (tree I R).base v ∧ (tree I R).base v ≤ 2 ∧
    -3 ≤ (tree I R).q v - (tree I R).base v ∧ (tree I R).q v - (tree I R).base v ≤ 0 := by
  rcases v with _|⟨a,i⟩
  · change 0 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ 2 ∧ -3 ≤ (0 : ℤ) - 0 ∧ (0 : ℤ) - 0 ≤ 0
    decide
  · exact word_bounded I hR a i.val i.isLt

theorem card_vertex (R : ℕ) : Fintype.card (Vertex I R) =
    1 + (m*(70*m - 12*r + 15) + 2*r + 5*m)*R + R/4 := by
  rw [← vertex_count I R, Fintype.card_option, Fintype.card_sigma, Fintype.sum_sum_type,
    Fintype.sum_bool]
  change (∑ a, Fintype.card (Fin (triple I R a).length)) +
    (Fintype.card (Fin (buffer R).length) + Fintype.card (Fin (gate m r R).length)) + 1 = _
  simp only [Fintype.card_fin]
  omega

variable {I}

def cut (S : Finset (Vertex I R)) (a : Arm m) :=
  (univ.filter fun i : Fin (word I R a).length => some ⟨a,i⟩ ∈ S).card

/-- Any hub support closed under parents really is a vector of word prefixes. -/
theorem mem_cut {S : Finset (Vertex I R)} (hc : ∀ v ∈ S, parent I R v ∈ S)
    (a : Arm m) (i : Fin (word I R a).length) : some ⟨a,i⟩ ∈ S ↔ i.val < cut S a := by
  have down (j : Fin (word I R a).length) (hj : some ⟨a,j⟩ ∈ S)
      (k : Fin (word I R a).length) (hk : k ≤ j) : some ⟨a,k⟩ ∈ S := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      by_cases he : k = j
      · rwa [he]
      · have hj0 : j.val ≠ 0 := by omega
        have h := hc _ hj
        simp only [parent, dite_eq_right hj0] at h
        exact ih ⟨j.val-1, by omega⟩ (by change j.val - 1 < j.val; omega) h
          (by change k.val ≤ j.val - 1; omega)
  constructor
  · intro hi
    have h : Iic i ⊆ univ.filter (fun j => some ⟨a,j⟩ ∈ S) := by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _, down i hi j (mem_Iic.mp hj)⟩
    simpa [cut, Fin.card_Iic] using card_le_card h
  · intro hi
    by_contra hn
    have h : univ.filter (fun j => some ⟨a,j⟩ ∈ S) ⊆ Iio i := by
      intro j hj
      exact mem_Iio.mpr (lt_of_not_ge fun h => hn (down j (mem_filter.mp hj).2 i h))
    have hle : cut S a ≤ i.val := by simpa [cut, Fin.card_Iio] using card_le_card h
    omega

theorem sum_take (q : List ℤ) (k : ℕ) (hk : k ≤ q.length) :
    (∑ i : Fin q.length, if i.val < k then q[i.val] else 0) = charge q k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : k < q.length := hk
    have eq (i : Fin q.length) :
        (if i.val < k+1 then q[i.val] else 0) =
        (if i.val < k then q[i.val] else 0) + (if i = ⟨k,h⟩ then q[i.val] else 0) := by
      simp only [Fin.ext_iff]
      split_ifs <;> omega
    simp_rw [eq]
    rw [sum_add_distrib, ih h.le, sum_ite_eq', ite_eq_left (mem_univ _), charge, charge,
      List.sum_take_succ _ _ h]

theorem net_eq {S : Finset (Vertex I R)} (hc : ∀ v ∈ S, parent I R v ∈ S) :
    (tree I R).net S = ∑ a, charge (word I R a) (cut S a) := by
  unfold TreeData.net
  have he : S = univ.filter (fun v => v ∈ S) := by ext; simp
  conv => lhs; rw [he, sum_filter, Fintype.sum_option, Fintype.sum_sigma]
  have h0 : (tree I R).q none = 0 := rfl
  simp only [h0, ite_self, zero_add]
  refine sum_congr rfl fun a _ => ?_
  have h : cut S a ≤ (word I R a).length := by
    unfold cut
    exact (card_filter_le _ _).trans (card_fin _).le
  rw [← sum_take _ _ h]
  apply sum_congr rfl
  intro i _
  simp only [mem_cut hc a i]
  rfl

theorem weight_eq {S : Finset (Vertex I R)} (hc : ∀ v ∈ S, parent I R v ∈ S) :
    (tree I R).weight S = (∑ a, charge (triple I R a) (cut S (.inl a))) +
      charge (buffer R) (cut S (.inr true)) + charge (gate m r R) (cut S (.inr false)) := by
  have h : (tree I R).weight S = (tree I R).net S :=
    sum_congr rfl fun v hv => ite_eq_left (hc v hv)
  rw [h, net_eq hc, Fintype.sum_sum_type, Fintype.sum_bool, ← add_assoc]
  rfl

theorem full_weight (I : X3C m r) (R : ℕ) : (tree I R).weight univ = -↑(R/4) := by
  have h : ∀ v ∈ (univ : Finset (Vertex I R)), parent I R v ∈ univ := fun _ _ => mem_univ _
  rw [weight_eq h, add_right_comm]
  have hfull (a : Arm m) : cut (univ : Finset (Vertex I R)) a = (word I R a).length := by
    unfold cut
    rw [filter_true_of_mem (fun _ _ => mem_univ _)]
    exact card_fin _
  simpa only [hfull, word, charge, List.take_length] using full_charge I R

variable (I)

/-- First bank vertex on a triple. -/
def launchV (hR : 0 < R) (a : Fin m) : Vertex I R :=
  some ⟨.inl a, ⟨H m r R, by
    rw [word, triple, List.length_append, bank, length_run]; omega⟩⟩

/-- Last positive step of a payment, even if the refund is empty. -/
def paymentV (hR : 0 < R) (e : Fin m × Fin 6) : Vertex I R :=
  some ⟨.inl e.1, ⟨peak I R e - 1, by
    have := peak_after_bank I hR e
    rw [word]; have := peak_end I R e; omega⟩⟩

def gateV (hR : 0 < R) : Vertex I R :=
  some ⟨.inr false, ⟨r*R-1, by
    rw [word, gate, length_run]; have := Nat.mul_pos I.hr hR; omega⟩⟩

end JoinOrder.Bottleneck.Unary
