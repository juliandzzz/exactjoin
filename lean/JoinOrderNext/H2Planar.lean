import JoinOrderNext.H2Poly

/-! # Closed linear tests for constructing the negative envelope

The high-first deferral rule may require strict comparisons in projective
coordinates. Homogenize and scale all strict slacks to at least one. This
gives one ordinary closed rational feasibility LP per candidate, with
three variables, three lower bounds and one inequality per rival. The
sweep never enumerates the unpruned Boolean words. -/

namespace JoinOrder.H2
open Finset
open scoped Classical
noncomputable section
namespace Envelope

def linear (p : Plan) (x y t : ℚ) : ℚ := x * p.lin false + y * p.lin true + t * p.mix

def slack (p q : Plan) : ℚ := if q.word ≤ p.word then 0 else 1

def survives (C : Finset Plan) (p : Plan) : Prop :=
  ∃ x y t : ℚ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ t ∧
    ∀ q ∈ C, linear p x y t + slack p q ≤ linear q x y t

private theorem homogenize (p : Plan) (u v t : ℚ) :
    linear p (t * u) (t * v) t = t * p.affine u v := by
  unfold linear Plan.affine; ring

private theorem common_scale (C : Finset Plan) (p : Plan) {u v : ℚ} (hu : 0 < u) (hv : 0 < v)
    (h : ∀ q ∈ C, p.affine u v ≤ q.affine u v ∧ (q.affine u v ≤ p.affine u v → q.word ≤ p.word)) :
    ∃ t : ℚ, 1 ≤ t * u ∧ 1 ≤ t * v ∧ 1 ≤ t ∧
      ∀ q ∈ C, slack p q ≤ t * (q.affine u v - p.affine u v) := by
  induction C using Finset.induction_on with
  | empty =>
    refine ⟨max 1 (max (1 / u) (1 / v)), (div_le_iff₀ hu).mp ?_, (div_le_iff₀ hv).mp ?_,
      le_max_left .., by simp⟩
    · exact (le_max_left ..).trans (le_max_right ..)
    · exact (le_max_right ..).trans (le_max_right ..)
  | @insert q C _ ih =>
    obtain ⟨t,a,b,c,k⟩ := ih (fun r hr => h r (mem_insert_of_mem hr))
    obtain ⟨le,tie⟩ := h q (mem_insert_self ..)
    by_cases hw : q.word ≤ p.word
    · refine ⟨t,a,b,c,?_⟩
      intro r hr
      rcases mem_insert.mp hr with rfl | m
      · rw [slack, ite_eq_left hw]
        exact mul_nonneg (zero_le_one.trans c) (sub_nonneg.mpr le)
      · exact k r m
    have pos := sub_pos.mpr (lt_of_not_ge (mt tie hw))
    let t' := max t (1 / (q.affine u v - p.affine u v))
    have ge : t ≤ t' := le_max_left ..
    refine ⟨t',a.trans (mul_le_mul_of_nonneg_right ge hu.le),
      b.trans (mul_le_mul_of_nonneg_right ge hv.le),c.trans ge,?_⟩
    intro r hr
    rcases mem_insert.mp hr with rfl | m
    · rw [slack, ite_eq_right hw]; exact (div_le_iff₀ pos).mp (le_max_right ..)
    · exact (k r m).trans (mul_le_mul_of_nonneg_right ge
        (sub_nonneg.mpr (h r (mem_insert_of_mem m)).1))

theorem filter_survives (C : Finset Plan) : C.filter (survives C) = compress C := by
  ext p
  rw [mem_filter, mem_compress_projective]
  apply and_congr_right; intro _
  constructor
  · rintro ⟨x,y,t,hx,hy,ht,h⟩
    have hp := zero_lt_one.trans_le ht
    refine ⟨x/t,y/t,div_pos (zero_lt_one.trans_le hx) hp,div_pos (zero_lt_one.trans_le hy) hp,?_⟩
    intro q hq
    have e := h q hq
    have lift (r : Plan) : linear r x y t = t * r.affine (x/t) (y/t) := by
      rw [← homogenize, mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp.ne']
    rw [lift, lift, slack] at e
    split at e
    · exact ⟨le_of_mul_le_mul_left (by simpa using e) hp, fun _ => by assumption⟩
    · have l := lt_of_mul_lt_mul_left ((lt_add_one _).trans_le e) hp.le
      exact ⟨l.le, fun g => (l.not_ge g).elim⟩
  · rintro ⟨u,v,hu,hv,h⟩
    obtain ⟨t,a,b,c,k⟩ := common_scale C p hu hv h
    refine ⟨t*u,t*v,t,a,b,c,fun q hq => ?_⟩
    rw [homogenize, homogenize, add_comm, ← le_sub_iff_add_le, ← mul_sub]
    exact k q hq

structure Sweep where
  kept : Finset Plan
  layers : List (Finset Plan)

def sweep (d : Seed) : List Block → Sweep
  | [] => ⟨{seedPlan d}, []⟩
  | j :: js =>
    let s := sweep d js
    let C := extend j (mass d js) s.kept
    ⟨C.filter (survives C), C :: s.layers⟩

theorem sweep_eq (d : Seed) (js : List Block) : (sweep d js).kept = envelope d js := by
  induction js with
  | nil => exact (envelope_nil d).symm
  | cons j js ih => rw [sweep, envelope_cons]; simp only [filter_survives, ih]

theorem sweep_layers (d : Seed) (js : List Block) (h : Ranked js) :
    (sweep d js).layers.length = js.length ∧
    ∀ C ∈ (sweep d js).layers, C.card ≤ 2 * (js.length + 1)^4 := by
  induction js with
  | nil => simp [sweep]
  | cons j js ih =>
    obtain ⟨len, bound⟩ := ih (ranked_cons.mp h).2
    simp only [sweep, List.length_cons, len, true_and, List.mem_cons, sweep_eq]
    rintro C (rfl | m)
    · exact (candidates_card d j js (ranked_cons.mp h).2).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    · exact (bound _ m).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

end Envelope

variable {V : Type*}

namespace Stage

def planar (b : Stage V) := Envelope.sweep b.seed b.neg

theorem planar_eq (b : Stage V) : b.planar.kept = b.kept := Envelope.sweep_eq ..

def tests (b : Stage V) := (b.planar.layers.map Finset.card).sum

theorem tests_bound {b : Stage V} {n : ℕ} (size : b.Sized n) :
    b.tests ≤ n * (2 * (n + 1)^4) := by
  obtain ⟨len, bound⟩ := Envelope.sweep_layers b.seed b.neg b.ranked
  have width : ∀ C ∈ b.planar.layers, C.card ≤ 2 * (n+1)^4 := fun C h =>
    (bound C h).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ size.negative) _))
  have aux (l : List (Finset Envelope.Plan)) (h : ∀ C ∈ l, C.card ≤ 2 * (n+1)^4) :
      (l.map Finset.card).sum ≤ l.length * (2 * (n+1)^4) := by
    induction l with
    | nil => simp
    | cons C l ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, add_comm]
      exact Nat.add_le_add (ih (fun a ha => h a (List.mem_cons_of_mem _ ha))) (h C List.mem_cons_self)
  exact (aux _ width).trans (Nat.mul_le_mul_right _ (len.le.trans size.negative))

end Stage

namespace Program
variable [Fintype V] [DecidableEq V]

/-- Count closed envelope LPs and implicit-epigraph LPs together. -/
def totalLP (P : Program V) := P.numLP + ∑ k : Cut V, ∑ b ∈ P.sites k, (P.stage k b).tests

theorem totalLP_bound (P : Program V) :
    P.totalLP ≤ Fintype.card V ^ 6 * (Fintype.card V + 1)^6 * (2 * Fintype.card V + 1) := by
  let n := Fintype.card V
  have per (k : Cut V) : (∑ b ∈ P.sites k, (P.stage k b).tests) ≤ (n + 1)^2 * (n * (2 * (n+1)^4)) := by
    refine (sum_le_sum (s := P.sites k) (fun b hb => Stage.tests_bound (P.size k b hb))).trans ?_
    rw [sum_const, smul_eq_mul]
    apply Nat.mul_le_mul_right
    simpa [Stops, Fintype.card_prod, n, pow_two] using (card_le_univ (P.sites k))
  have both := Nat.add_le_add P.numLP_bound (sum_le_sum (s := (univ : Finset (Cut V))) (fun k _ => per k))
  rw [sum_const, smul_eq_mul, card_univ] at both
  apply both.trans
  apply (Nat.add_le_add_left (Nat.mul_le_mul_right _ Cut.card_le) _).trans
  change n ^ 6 * (n + 1)^6 + n^6 * ((n + 1)^2 * (n * (2 * (n+1)^4))) ≤ _
  dsimp only [n]; exact le_of_eq (by ring)

end Program
end
end JoinOrder.H2
