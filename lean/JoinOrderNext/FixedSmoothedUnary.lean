import JoinOrderNext.BottleneckFactors
import JoinOrderNext.BottleneckUnaryConstruct
import JoinOrderNext.BottleneckProtected
import JoinOrderNext.BottleneckUnarySound
import JoinOrderNext.FixedSmoothedMarks

/-! Discharge the local and global shape tests of the bounded-range transfer
on the expanded spider, including the width bound on initial bank charges. -/

namespace JoinOrder.Bottleneck.Unary

open FixedSmoothedRange Finset ExcessPrefix QueryGraph

variable {m r R : ℕ} {I : X3C m r}

theorem Protected.witness (h : Protected I R) (hR : 0 < R) (hd : 8 ∣ R) :
    ∃ t, IsValidPlan (tree I R).problem t ∧
      YesShape (tree I R).problem (tree I R).coeff R m t := by
  obtain ⟨t,ht,hc⟩ := h
  have hv := on_univ_iff_valid.mp ht
  let M := insert none (univ.image (launchV I hR))
  refine ⟨t,hv,yes_of_marks hv M ?_ ?_⟩
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right
      (card_image_le.trans (card_fin _).le) _)
  · intro S hs he
    rw [TreeData.total_eq] at he ⊢
    have hx := check_le.mp ((within_iff_supports _ _ _).mp hc S hs)
    obtain ⟨hw,x,hm,hmark⟩ := hx.2 hd he
    refine ⟨hw,x,hm,?_⟩
    rcases hmark with rfl|⟨c,⟨j,hj⟩,hj₁,rfl⟩
    · exact mem_insert_self _ _
    · dsimp at hj₁
      subst j
      exact mem_insert_of_mem (mem_image.mpr ⟨c,mem_univ _,rfl⟩)

theorem violation (hR : 0 < R) (hno : ¬∃ A, I.Cover A)
    {t : JoinTree (Vertex I R)} (ht : IsValidPlan (tree I R).problem t) :
    Violation (tree I R).problem (tree I R).coeff R t := by
  by_contra hn
  have pass : Within (test I hR) 0 t := by
    rw [within_iff_supports]
    intro S hs
    have h : ¬((S.card = 2 ∧ 1 ≤ (tree I R).weight S) ∨
        (R : ℤ) ≤ 2 * (tree I R).weight S) := by
      rw [← TreeData.total_eq]; exact fun hv => hn ⟨_,hs,hv⟩
    unfold test; split_ifs <;> omega
  obtain ⟨tr⟩ := sound_test I hR ⟨t,on_univ_iff_valid.mpr ht,pass⟩
  exact hno tr.decode

variable (I)

theorem size_bounds (hR : 0 < R) :
    R ≤ Fintype.card (Vertex I R) ∧ Fintype.card (Vertex I R) ≤ 94 * m^2 * R := by
  rw [card_vertex]
  exact bufferedSize_bounds (I.hr.trans_le I.hm) I.hm hR

/-- Strict polynomial range for every realized center, not just for a typical edge. -/
theorem polynomial_range {c : ℝ} {a : ℕ} (hc : 0 < c) (ha : 4/c < a) (hR : 0 < R)
    (hN : 1 < Fintype.card (Vertex I R)) :
    let N := Fintype.card (Vertex I R)
    let w := shift (tree I R).coeff
    let ok := fun k => (center (scale a N) k : ℝ) ∈ Set.Ioo ((N:ℝ)^(-c)) ((N:ℝ)^c)
    (∀ v, ok (w.vertex v)) ∧ (∀ e ∈ queryEdges (tree I R).problem, ok (w.edge e)) := by
  constructor
  · intro v
    have hb := tree_bounded I hR v
    exact center_strict hc ha hN (show -4 ≤ (tree I R).base v + 1 ∧
      (tree I R).base v + 1 ≤ 4 by omega)
  · intro e he
    obtain ⟨v,hv,rfl⟩ := ((tree I R).mem_queryEdges_iff e).mp he
    have hb := tree_bounded I hR v
    apply center_strict hc ha hN
    change -4 ≤ (tree I R).edgeLog {v,(tree I R).parent v} - 1 ∧
      (tree I R).edgeLog {v,(tree I R).parent v} - 1 ≤ 4
    rw [TreeData.edgeLog_eq _ v hv]; omega

/-- The buffered reduction for a fixed choice `a > 4/c` and `m ≥ 8a`. The
only noise assumptions are the two simultaneous log envelopes. The YES plan
and the NO obstruction are derived, not additional promises about optimizers. -/
theorem amplified {a : ℕ} (ha : 0 < a) (hm : 8*a ≤ m)
    (z : Coeff (Vertex I (repetitions a m)) ℝ)
    (h : Envelopes (tree I (repetitions a m)).problem z
      (scale a (Fintype.card (Vertex I (repetitions a m)))) (repetitions a m)) :
    let d := tree I (repetitions a m)
    let ℓ := scale a (Fintype.card (Vertex I (repetitions a m)))
    let value := cost (noisyProduct d.problem d.coeff z ℓ)
    ((∃ A, I.Cover A) → ∃ t, IsValidPlan d.problem t ∧ value t < 2 ^ ℓ) ∧
    ((¬∃ A, I.Cover A) → ∀ t, IsValidPlan d.problem t → 2 ^ ℓ < value t) := by
  obtain ⟨hd,hb⟩ := repetitions_spec a m
  have hR : 0 < repetitions a m := by omega
  have hN := (size_bounds I hR).1
  have hg := (tree I (repetitions a m)).isTree.isAcyclic
  constructor
  · rintro ⟨A,hc⟩
    obtain ⟨t,ht,hy⟩ := (compile hR hc.run).witness hR hd
    exact ⟨t,ht,(amplified_separation ha hm hN hg h ht _).1 hy⟩
  · intro hn t ht
    exact (amplified_separation ha hm hN hg h ht _).2 (violation hR hn ht)

/-- One positive rational multiplier per factor. The `COut` table is constructed
from the input, without assuming that arbitrary real draws are rational. -/
theorem amplified_rational {a : ℕ} (ha : 0 < a) (hm : 8*a ≤ m)
    (q : Coeff (Vertex I (repetitions a m)) ℚ) (hv : ∀ v, 0 < q.vertex v)
    (he : ∀ e ∈ queryEdges (tree I (repetitions a m)).problem, 0 < q.edge e)
    (h : Envelopes (tree I (repetitions a m)).problem (logErrors q)
      (scale a (Fintype.card (Vertex I (repetitions a m)))) (repetitions a m)) :
    let d := tree I (repetitions a m)
    let ℓ := scale a (Fintype.card (Vertex I (repetitions a m)))
    let p := rationalProblem d.problem d.coeff q ℓ
    ∀ t, IsOptimalPlan p t →
      ((∃ A, I.Cover A) → COut p t < 2 ^ ℓ) ∧ ((¬∃ A, I.Cover A) → 2 ^ ℓ < COut p t) := by
  intro d ℓ p
  have repr := rational_represents d.coeff q ℓ hv he
  have graph : (queryGraph p).IsAcyclic := d.isTree.isAcyclic
  have valid (t) : IsValidPlan p t ↔ IsValidPlan d.problem t := by
    suffices NoCrossProducts p t ↔ NoCrossProducts d.problem t by
      exact and_congr_right (fun _ => this)
    induction t with
    | leaf => exact Iff.rfl
    | join l r il ir => rw [NoCrossProducts, NoCrossProducts, il, ir]; rfl
  have eq {t} (ht : IsValidPlan p t) :
      cost (noisyProduct d.problem d.coeff (logErrors q) ℓ) t = (COut p t : ℝ) := by
    rw [cout_eq graph ht repr]
    exact product_cost d.isTree.isAcyclic ((valid t).mp ht) _ _ _
  intro t ht
  obtain ⟨yes,no⟩ := amplified I ha hm (logErrors q) h
  constructor
  · intro hy
    obtain ⟨s,hs,hlt⟩ := yes hy
    have hvs := (valid s).mpr hs
    apply lt_of_le_of_lt (ht.2 _ hvs)
    rw [eq hvs] at hlt
    exact_mod_cast hlt
  · intro hn
    have hgt := no hn _ ((valid t).mp ht.1)
    rw [eq ht.1] at hgt
    exact_mod_cast hgt

end JoinOrder.Bottleneck.Unary
