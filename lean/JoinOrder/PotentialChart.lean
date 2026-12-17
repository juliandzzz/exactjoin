import JoinOrder.QueryGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Telescoping potentials, abstract quotient charts, and Support-BnB certificates

Unifies Support-BnB Bellman backups, tree edge-bijection bounds, proper-cost size
envelopes, Lagrangian edge/root-share pricing, and abstract min-plus quotient charts
behind two short master theorems:
1. `reweightedCost_eq`: any singleton-zero support potential `ψ` telescopes across
   every join tree (`reweightedCost p ψ t = COut p t + ψ.val t.leafSet`).
2. `ChartDerives.project_le` & `ChartDerives.lower_of_closed`: any state homomorphism
   covered by local min-plus transitions projects valid plans to chart derivations
   bounded by `COut p t + ψ.val t.leafSet`, certified by local Bellman inequalities.
-/

open scoped BigOperators
open JoinOrder.QueryGraph

namespace JoinOrder.PotentialChart

universe u v
variable {Rel : Type u} [Fintype Rel] [DecidableEq Rel]

/-! ## 1. Support-BnB certificates and strict-cap dominance -/

/-- Equality of a feasible full witness and a certified lower bound proves full optimality. -/
theorem rootCertificate {p : Problem Rel} {t : JoinTree Rel}
    (ht : On p Finset.univ t) (h : Lower p Finset.univ (COut p t)) : IsOptimalPlan p t :=
  ⟨on_univ_iff_valid.mp ht, fun t' h' => h t' (on_univ_iff_valid.mpr h')⟩

/-- A strict-budget probe may omit a cut when its summed lower bound reaches `cap`. -/
theorem strictPrune {p : Problem Rel} {L R : Finset Rel} {l r : JoinTree Rel}
    {bL bR cap : Rat} (hL : Lower p L bL) (hR : Lower p R bR)
    (hcap : cap ≤ p.card (L ∪ R) + bL + bR)
    (hl : On p L l) (hr : On p R r) : cap ≤ COut p (.join l r) := by
  rw [COut_join, hl.1, hr.1]
  exact hcap.trans (add_le_add (add_le_add_right (hL l hl) _) (hR r hr))

/-- Bellman lower-bound backup over all legal cuts of a nonsingleton support `S`. -/
theorem lowerBackup {p : Problem Rel} {S : Finset Rel} {cap : Rat}
    (hlarge : 2 ≤ S.card)
    (hcuts : ∀ L R, Legal p S L R → ∃ bL bR, Lower p L bL ∧ Lower p R bR ∧
      cap ≤ p.card S + bL + bR) : Lower p S cap := by
  intro t ht
  cases t with
  | leaf a =>
      have hS : S = {a} := ht.1.symm.trans (JoinTree.leafSet_leaf a)
      simp [hS] at hlarge
  | join l r =>
      obtain ⟨hl, hr, hleg⟩ := joinChildren ht
      obtain ⟨bL, bR, hL, hR, hcap⟩ := hcuts _ _ hleg
      exact strictPrune hL hR (by simpa only [hleg.1] using hcap) hl hr

/-- Exact backup certifies an attained optimum when a legal cut matches the lower backup. -/
theorem exactBackup {p : Problem Rel} {S : Finset Rel} {z : Rat}
    (hlarge : 2 ≤ S.card)
    (hcuts : ∀ L R, Legal p S L R → ∃ bL bR, Lower p L bL ∧ Lower p R bR ∧
      z ≤ p.card S + bL + bR)
    (hbest : ∃ L R zL zR, Legal p S L R ∧ Attained p L zL ∧ Attained p R zR ∧
      z = p.card S + zL + zR) : Attained p S z := by
  refine ⟨?_, lowerBackup hlarge hcuts⟩
  obtain ⟨L, R, zL, zR, hc, ⟨⟨l, hl, hzl⟩, _⟩, ⟨⟨r, hr, hzr⟩, _⟩, hz⟩ := hbest
  exact ⟨.join l r, glue hc hl hr, by rw [COut_join, hl.1, hr.1, hc.1, hzl, hzr, hz]⟩

/-- Budget-valid lower bound invariant (`valid_until = θ`). -/
theorem budgetValidLower {p : Problem Rel} {S : Finset Rel} {z θ : Rat}
    (hsub : ∀ t, On p S t → COut p t < θ → z ≤ COut p t) : Lower p S (min z θ) := by
  intro t ht
  by_cases hlt : COut p t < θ
  · exact (min_le_left z θ).trans (hsub t ht hlt)
  · exact (min_le_right z θ).trans (le_of_not_gt hlt)

/-- Promote a contextual lower certificate once every strict improver has an admitted representative. -/
theorem lower_of_restrictedDominance {p : Problem Rel} {S : Finset Rel}
    {accept : JoinTree Rel → Prop} {cap : Rat} (h : RestrictedLower p S accept cap)
    (hdom : ∀ t, On p S t → COut p t < cap → ∃ u, On p S u ∧ accept u ∧ COut p u ≤ COut p t) :
    Lower p S cap := by
  intro t ht
  by_contra! hlt
  obtain ⟨u, hu, ha, hab⟩ := hdom t ht hlt
  exact (not_le_of_gt hlt) ((h u hu ha).trans hab)

/-- Budget-valid exact certification: witness `z ≤ θ` + lower bound below `θ` proves optimality. -/
theorem budgetValidExact {p : Problem Rel} {S : Finset Rel} {z θ : Rat}
    (hwit : ∃ t, On p S t ∧ COut p t = z) (hle : z ≤ θ)
    (hsub : ∀ t, On p S t → COut p t < θ → z ≤ COut p t) : Attained p S z :=
  ⟨hwit, by simpa [min_eq_left hle] using budgetValidLower hsub⟩

/-- Strict-cap decision lower/attained/optimal wrappers. -/
theorem decisionLower {p : Problem Rel} [DecidableRel p.Adj] {S : Finset Rel} {cap : Rat}
    (hcard : ∀ X, 0 ≤ p.card X)
    (hsearch : RestrictedLower p S (Allowed p S cap) cap) : Lower p S cap :=
  lower_of_restrictedDominance hsearch fun t ht hcap => ⟨t, ht, decideSearch_sound hcard ht hcap, le_rfl⟩

theorem decisionAttained {p : Problem Rel} [DecidableRel p.Adj] {S : Finset Rel} {cap z : Rat}
    (hcard : ∀ X, 0 ≤ p.card X) (hwit : ∃ t, On p S t ∧ COut p t = z) (hz : z ≤ cap)
    (hsearch : RestrictedLower p S (Allowed p S cap) z) : Attained p S z :=
  budgetValidExact hwit hz fun t ht hcap => hsearch t ht (decideSearch_sound hcard ht hcap)

theorem decisionOptimal {p : Problem Rel} [DecidableRel p.Adj] {t : JoinTree Rel}
    (ht : IsValidPlan p t) (hcard : ∀ X, 0 ≤ p.card X)
    (hsearch : ∀ u, IsValidPlan p u → Allowed p Finset.univ (COut p t) u → COut p t ≤ COut p u) :
    IsOptimalPlan p t :=
  rootCertificate (on_univ_iff_valid.mpr ht) (decisionLower hcard fun u hu => hsearch u (on_univ_iff_valid.mp hu))

/-! ## 2. Telescoping support potentials -/

/-- Any support potential vanishing on singletons telescopes cleanly across join trees. -/
structure Potential (Rel : Type u) [DecidableEq Rel] where
  val : Finset Rel → Rat
  leaf_zero : ∀ a, val {a} = 0

/-- Telescoped local join weight `c(L ∪ R) + ψ(L ∪ R) - ψ(L) - ψ(R)`. -/
def localWeight (p : Problem Rel) (ψ : Potential Rel) (L R : Finset Rel) : Rat :=
  p.card (L ∪ R) + ψ.val (L ∪ R) - ψ.val L - ψ.val R

/-- Tree cost accumulated from `localWeight` at every internal join. -/
def reweightedCost (p : Problem Rel) (ψ : Potential Rel) : JoinTree Rel → Rat
  | .leaf _ => 0
  | .join l r => localWeight p ψ l.leafSet r.leafSet + reweightedCost p ψ l + reweightedCost p ψ r

/-- **Master Telescoping Identity**: reweighted internal join weights sum to `COut + ψ(root)`. -/
theorem reweightedCost_eq (p : Problem Rel) (ψ : Potential Rel) (t : JoinTree Rel) :
    reweightedCost p ψ t = COut p t + ψ.val t.leafSet := by
  induction t with
  | leaf a => simp [reweightedCost, ψ.leaf_zero]
  | join l r ihl ihr =>
      simp only [reweightedCost, localWeight, COut_join, JoinTree.leafSet_join, ihl, ihr]
      ring

/-- Standard potentials recovering raw `COut`, proper cost, edge bijection, and dual pricing. -/
def Potential.zero : Potential Rel where
  val _ := 0
  leaf_zero _ := rfl

def Potential.proper (p : Problem Rel) : Potential Rel where
  val X := -rootCharge p X
  leaf_zero a := by simp

def Potential.edgeSum (E : Finset (Finset Rel)) (hE : ∀ e ∈ E, 2 ≤ e.card)
    (w : Finset Rel → Rat) : Potential Rel where
  val X := ∑ e ∈ edgesIn E X, w e
  leaf_zero a := by simp [edgesIn_singleton hE]

def Potential.pricing (p : Problem Rel) (E : Finset (Finset Rel)) (hE : ∀ e ∈ E, 2 ≤ e.card)
    (share : Nat → Rat) (price : Finset Rel → Rat) : Potential Rel where
  val X := -share X.card * rootCharge p X + ∑ e ∈ edgesIn E X, price e
  leaf_zero a := by simp [edgesIn_singleton hE]

theorem localWeight_zero (p : Problem Rel) (L R : Finset Rel) :
    localWeight p Potential.zero L R = p.card (L ∪ R) := by
  simp [localWeight, Potential.zero]

theorem localWeight_proper (p : Problem Rel) {L R : Finset Rel}
    (hd : Disjoint L R) (hL : L.Nonempty) (hR : R.Nonempty) :
    localWeight p (Potential.proper p) L R = rootCharge p L + rootCharge p R := by
  have h2 : 2 ≤ (L ∪ R).card := by
    rw [Finset.card_union_of_disjoint hd]
    have := Finset.card_pos.mpr hL; have := Finset.card_pos.mpr hR; omega
  simp only [localWeight, Potential.proper, rootCharge_of_two_le p h2]
  ring

theorem localWeight_edgeSum (p : Problem Rel) {E : Finset (Finset Rel)}
    (hE : ∀ e ∈ E, 2 ≤ e.card) (w : Finset Rel → Rat) {L R e : Finset Rel}
    (hd : Disjoint L R) (hb : Bridge E L R e) :
    localWeight p (Potential.edgeSum E hE w) L R = p.card (L ∪ R) + w e := by
  have hnotU : e ∉ edgesIn E L ∪ edgesIn E R := by simp [hb.2.1, hb.2.2.1]
  simp only [localWeight, Potential.edgeSum, hb.2.2.2,
    Finset.sum_insert hnotU, Finset.sum_union (edgesIn_disjoint hE hd)]
  ring

theorem localWeight_pricing (p : Problem Rel) {E : Finset (Finset Rel)}
    (hE : ∀ e ∈ E, 2 ≤ e.card) (share : Nat → Rat) (price : Finset Rel → Rat)
    {L R e : Finset Rel} (hd : Disjoint L R) (hL : L.Nonempty) (hR : R.Nonempty)
    (hb : Bridge E L R e) :
    localWeight p (Potential.pricing p E hE share price) L R =
      share L.card * rootCharge p L + share R.card * rootCharge p R +
        (1 - share (L.card + R.card)) * rootCharge p (L ∪ R) + price e := by
  have hcard : (L ∪ R).card = L.card + R.card := Finset.card_union_of_disjoint hd
  have h2 : 2 ≤ (L ∪ R).card := by
    have := Finset.card_pos.mpr hL; have := Finset.card_pos.mpr hR; omega
  have hnotU : e ∉ edgesIn E L ∪ edgesIn E R := by simp [hb.2.1, hb.2.2.1]
  simp only [localWeight, Potential.pricing, hcard, rootCharge_of_two_le p h2,
    hb.2.2.2, Finset.sum_insert hnotU, Finset.sum_union (edgesIn_disjoint hE hd)]
  ring

/-! ### Edge-bijection lower bounds as instant corollaries of `Potential.edgeSum` -/

/-- Base edge-bijection lower bound: on any tree-edge-split plan, `∑_{e ∈ E(t)} λ(e) ≤ COut p t`. -/
theorem edgeBijectionBase {p : Problem Rel} {E : Finset (Finset Rel)} {lam : Finset Rel → Rat}
    (hE : ∀ e ∈ E, 2 ≤ e.card)
    (hlam : ∀ e ∈ E, ∀ U : Finset Rel, e ⊆ U → lam e ≤ p.card U)
    {t : JoinTree Rel} (hn : t.leaves.Nodup) (hs : TreeEdgeSplit E t) :
    (∑ e ∈ edgesIn E t.leafSet, lam e) ≤ COut p t := by
  let ψ := Potential.edgeSum E hE (fun e => -lam e)
  have hnonneg : ∀ u : JoinTree Rel, u.leaves.Nodup → TreeEdgeSplit E u → 0 ≤ reweightedCost p ψ u := by
    intro u; induction u with
    | leaf _ => intro _ _; simp [reweightedCost]
    | join l r ihl ihr =>
        intro hnu ⟨⟨ecut, hb⟩, hsl, hsr⟩
        have hd := children_leafSets_disjoint l r hnu
        have hloc : 0 ≤ localWeight p ψ l.leafSet r.leafSet := by
          rw [localWeight_edgeSum p hE _ hd hb]
          have he := Finset.mem_filter.mp hb.1
          linarith [hlam ecut he.1 (l.leafSet ∪ r.leafSet) he.2]
        rw [reweightedCost]
        linarith [ihl (List.nodup_append.mp hnu).1 hsl, ihr (List.nodup_append.mp hnu).2.1 hsr]
  have h := hnonneg t hn hs
  rw [reweightedCost_eq] at h
  simpa [ψ, Potential.edgeSum, Finset.sum_neg_distrib] using h

/-- Cherry-strengthened edge-bijection on any nonleaf tree: at least one cherry edge pays
    its full `p.card ec` instead of `lam ec`. -/
theorem edgeBijectionNonleafCherry {p : Problem Rel} {E : Finset (Finset Rel)}
    {lam : Finset Rel → Rat} (hE : ∀ e ∈ E, 2 ≤ e.card)
    (hlam : ∀ e ∈ E, ∀ U : Finset Rel, e ⊆ U → lam e ≤ p.card U)
    {t : JoinTree Rel} (hn : t.leaves.Nodup) (hs : TreeEdgeSplit E t)
    (hnonleaf : ∃ l r, t = .join l r) :
    ∃ ec ∈ edgesIn E t.leafSet,
      (∑ e ∈ edgesIn E t.leafSet, lam e) + (p.card ec - lam ec) ≤ COut p t := by
  let ψ := Potential.edgeSum E hE (fun e => -lam e)
  suffices h : ∃ ec ∈ edgesIn E t.leafSet, p.card ec - lam ec ≤ reweightedCost p ψ t by
    obtain ⟨ec, hec, hle⟩ := h
    rw [reweightedCost_eq] at hle
    refine ⟨ec, hec, ?_⟩
    simp only [ψ, Potential.edgeSum, Finset.sum_neg_distrib] at hle
    linarith
  have hpos : ∀ u : JoinTree Rel, u.leaves.Nodup → TreeEdgeSplit E u → 0 ≤ reweightedCost p ψ u := by
    intro u hnu hsu
    have hbase := edgeBijectionBase hE hlam hnu hsu
    rw [reweightedCost_eq]; simp only [ψ, Potential.edgeSum, Finset.sum_neg_distrib]; linarith
  induction t with
  | leaf _ => obtain ⟨_, _, hc⟩ := hnonleaf; cases hc
  | join l r ihl ihr =>
      obtain ⟨⟨ecut, hb⟩, hsl, hsr⟩ := hs
      have hd := children_leafSets_disjoint l r hn
      have hndL := (List.nodup_append.mp hn).1
      have hndR := (List.nodup_append.mp hn).2.1
      have hloc : 0 ≤ localWeight p ψ l.leafSet r.leafSet := by
        rw [localWeight_edgeSum p hE _ hd hb]
        have he := Finset.mem_filter.mp hb.1
        linarith [hlam ecut he.1 (l.leafSet ∪ r.leafSet) he.2]
      cases l with
      | join a b =>
          obtain ⟨ec, hec, hle⟩ := ihl hndL hsl ⟨a, b, rfl⟩
          refine ⟨ec, by rw [JoinTree.leafSet_join]; exact edgesIn_mono Finset.subset_union_left hec, ?_⟩
          rw [reweightedCost]; linarith [hpos r hndR hsr]
      | leaf a =>
          cases r with
          | join c d =>
              obtain ⟨ec, hec, hle⟩ := ihr hndR hsr ⟨c, d, rfl⟩
              refine ⟨ec, by rw [JoinTree.leafSet_join]; exact edgesIn_mono Finset.subset_union_right hec, ?_⟩
              rw [reweightedCost]; linarith [hpos (.leaf a) hndL hsl]
          | leaf b =>
              have hpair : ecut = ({a, b} : Finset Rel) := by
                have hsub : ecut ⊆ ({a, b} : Finset Rel) := by
                  simpa [JoinTree.leafSet_leaf, Finset.singleton_union] using (Finset.mem_filter.mp hb.1).2
                have h2 := hE ecut (Finset.mem_filter.mp hb.1).1
                exact Finset.eq_of_subset_of_card_le hsub (by have := Finset.card_le_two (a := a) (b := b); omega)
              refine ⟨ecut, by simpa [JoinTree.leafSet_join] using hb.1, ?_⟩
              rw [reweightedCost, localWeight_edgeSum p hE _ hd hb, reweightedCost, reweightedCost]
              have hu : (JoinTree.leaf a).leafSet ∪ (JoinTree.leaf b).leafSet = ecut := by
                simpa [JoinTree.leafSet_leaf, Finset.singleton_union] using hpair.symm
              rw [hu]; ring_nf; exact le_rfl

/-- Combined Tree Edge-Bijection + Cherry lower bound on supports of size `≥ 3`. -/
theorem edgeBijectionCherryLower {p : Problem Rel} {S : Finset Rel}
    {E : Finset (Finset Rel)} {lam : Finset Rel → Rat} {delta_min : Rat}
    (hsize : 3 ≤ S.card) (hE : ∀ e ∈ E, 2 ≤ e.card)
    (hlam : ∀ e ∈ E, ∀ U : Finset Rel, e ⊆ U → lam e ≤ p.card U)
    (hroot_min : ∀ e ∈ edgesIn E S, lam e ≤ p.card S)
    (hdelta : ∀ e ∈ edgesIn E S, delta_min ≤ p.card e - lam e)
    {t : JoinTree Rel} (ht : On p S t) (hs : TreeEdgeSplit E t) :
    (∑ e ∈ edgesIn E S, lam e) + delta_min ≤ COut p t := by
  cases t with
  | leaf a =>
      have hS : S = {a} := ht.1.symm.trans (JoinTree.leafSet_leaf a); simp [hS] at hsize
  | join l r =>
      obtain ⟨⟨ecut, hb⟩, hsl, hsr⟩ := hs
      have hd := children_leafSets_disjoint l r ht.2.1
      have hu : l.leafSet ∪ r.leafSet = S := (JoinTree.leafSet_join l r).symm.trans ht.1
      have hnotU : ecut ∉ edgesIn E l.leafSet ∪ edgesIn E r.leafSet := by simp [hb.2.1, hb.2.2.1]
      have hsum : (∑ e ∈ edgesIn E S, lam e) =
          lam ecut + (∑ e ∈ edgesIn E l.leafSet, lam e) + (∑ e ∈ edgesIn E r.leafSet, lam e) := by
        rw [← hu, hb.2.2.2, Finset.sum_insert hnotU, Finset.sum_union (edgesIn_disjoint hE hd)]; ring
      have hroot : lam ecut ≤ p.card S := hroot_min ecut (hu ▸ hb.1)
      have hndL := (List.nodup_append.mp ht.2.1).1
      have hndR := (List.nodup_append.mp ht.2.1).2.1
      rw [COut_join, hu, hsum]
      cases l with
      | join a b =>
          obtain ⟨ec, hec, hle⟩ := edgeBijectionNonleafCherry hE hlam hndL hsl ⟨a, b, rfl⟩
          have hR := edgeBijectionBase hE hlam hndR hsr
          have hd_ec := hdelta ec (hu ▸ edgesIn_mono Finset.subset_union_left hec)
          linarith
      | leaf a =>
          cases r with
          | join c d =>
              obtain ⟨ec, hec, hle⟩ := edgeBijectionNonleafCherry hE hlam hndR hsr ⟨c, d, rfl⟩
              have hL := edgeBijectionBase hE hlam hndL hsl
              have hd_ec := hdelta ec (hu ▸ edgesIn_mono Finset.subset_union_right hec)
              linarith
          | leaf b =>
              have hle : S.card ≤ 2 := by
                have h1 := Finset.card_union_le ({a} : Finset Rel) ({b} : Finset Rel)
                have h2 : ({a} ∪ {b} : Finset Rel) = S := by simpa [JoinTree.leafSet_leaf] using hu
                rw [h2, Finset.card_singleton, Finset.card_singleton] at h1; exact h1
              omega

/-! ## 3. Abstract min-plus quotient charts (the master DP soundness theorem) -/

/-- Min-plus derivation semantics over an arbitrary abstract state space `State`. -/
inductive ChartDerives {State : Type v}
    (base : State → Rat → Prop) (step : State → State → State → Rat → Prop) :
    State → Rat → Prop where
  | base {s : State} {z : Rat} : base s z → ChartDerives base step s z
  | step {s₁ s₂ s : State} {x y w : Rat} :
      step s₁ s₂ s w → ChartDerives base step s₁ x → ChartDerives base step s₂ y →
      ChartDerives base step s (x + y + w)

/-- `b` bounds every abstract chart derivation ending in state `s`. -/
def ChartLower {State : Type v}
    (base : State → Rat → Prop) (step : State → State → State → Rat → Prop)
    (s : State) (b : Rat) : Prop :=
  ∀ z, ChartDerives base step s z → b ≤ z

/-- **Master Bellman Certification**: local base & step inequalities certify a full table `L`. -/
theorem ChartDerives.lower_of_closed {State : Type v}
    {base : State → Rat → Prop} {step : State → State → State → Rat → Prop}
    {L : State → Rat}
    (hbase : ∀ s z, base s z → L s ≤ z)
    (hstep : ∀ s₁ s₂ s w, step s₁ s₂ s w → L s ≤ L s₁ + L s₂ + w)
    {s : State} : ChartLower base step s (L s) := by
  intro z hd
  induction hd with
  | base hb => exact hbase _ _ hb
  | step hs _ _ ih₁ ih₂ => exact (hstep _ _ _ _ hs).trans (by linarith)

/-- **Master Projection Theorem**: any plan abstraction `α` covered by `base`/`step` relative to
    potential `ψ` maps every invariant-satisfying tree `t` to a derivation `z ≤ COut p t + ψ(t)`.
    Parameterized by any reflexive add-monotone relation `R` (`≤` for relaxation, `=` for exactness). -/
theorem ChartDerives.project_rel {State : Type v} {p : Problem Rel}
    {base : State → Rat → Prop} {step : State → State → State → Rat → Prop}
    (ψ : Potential Rel) (α : JoinTree Rel → State) (Inv : JoinTree Rel → Prop)
    (R : Rat → Rat → Prop) (hadd : ∀ {a b c d}, R a b → R c d → R (a + c) (b + d))
    (hchild : ∀ {l r}, Inv (.join l r) → Inv l ∧ Inv r)
    (hleaf : ∀ a, Inv (.leaf a) → ∃ z, base (α (.leaf a)) z ∧ R z 0)
    (hjoin : ∀ {l r}, Inv (.join l r) →
      ∃ w, step (α l) (α r) (α (.join l r)) w ∧ R w (localWeight p ψ l.leafSet r.leafSet))
    {t : JoinTree Rel} (ht : Inv t) :
    ∃ z, ChartDerives base step (α t) z ∧ R z (COut p t + ψ.val t.leafSet) := by
  rw [← reweightedCost_eq p ψ t]
  induction t with
  | leaf a =>
      obtain ⟨z, hb, hR⟩ := hleaf a ht
      exact ⟨z, .base hb, hR⟩
  | join l r ihl ihr =>
      obtain ⟨hIl, hIr⟩ := hchild ht
      obtain ⟨zl, hdl, hRl⟩ := ihl hIl
      obtain ⟨zr, hdr, hRr⟩ := ihr hIr
      obtain ⟨w, hs, hRw⟩ := hjoin ht
      refine ⟨zl + zr + w, .step hs hdl hdr, ?_⟩
      have hsum : R (zl + zr + w) (reweightedCost p ψ l + reweightedCost p ψ r +
          localWeight p ψ l.leafSet r.leafSet) := hadd (hadd hRl hRr) hRw
      have heq : reweightedCost p ψ (.join l r) =
          reweightedCost p ψ l + reweightedCost p ψ r + localWeight p ψ l.leafSet r.leafSet := by
        simp only [reweightedCost]; ring
      rwa [heq]

/-- Relaxation specialization (`R := (· ≤ ·)`): any chart lower bound immediately yields a `COut` bound. -/
theorem ChartLower.sound {State : Type v} {p : Problem Rel}
    {base : State → Rat → Prop} {step : State → State → State → Rat → Prop}
    (ψ : Potential Rel) (α : JoinTree Rel → State) (Inv : JoinTree Rel → Prop)
    (hchild : ∀ {l r}, Inv (.join l r) → Inv l ∧ Inv r)
    (hleaf : ∀ a, Inv (.leaf a) → ∃ z, base (α (.leaf a)) z ∧ z ≤ 0)
    (hjoin : ∀ {l r}, Inv (.join l r) →
      ∃ w, step (α l) (α r) (α (.join l r)) w ∧ w ≤ localWeight p ψ l.leafSet r.leafSet)
    {t : JoinTree Rel} (ht : Inv t) {b : Rat}
    (hLB : ChartLower base step (α t) b) :
    b - ψ.val t.leafSet ≤ COut p t := by
  obtain ⟨z, hd, hle⟩ := ChartDerives.project_rel ψ α Inv (· ≤ ·) add_le_add hchild hleaf hjoin ht
  have := hLB z hd
  linarith

end JoinOrder.PotentialChart
