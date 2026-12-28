import JoinOrder.QueryGraph
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.List.Sort

/-! # Spine exchange, rank-prefix normalization, and factorized star certificates -/

namespace JoinOrder.Spine

open JoinTree
variable {Rel Job : Type*} [Fintype Rel] [DecidableEq Rel]

/-- A sequence maps input `x` to `x*T` and charges `x*C`. The empty sequence charges zero. -/
@[ext] structure AffOp where
  T : Rat
  C : Rat
  hT : 0 ≤ T
  hC : 0 ≤ C

instance : Monoid AffOp where
  one := ⟨1, 0, zero_le_one, le_rfl⟩
  mul a b := ⟨a.T * b.T, a.C + a.T * b.C, mul_nonneg a.hT b.hT,
    add_nonneg a.hC (mul_nonneg a.hT b.hC)⟩
  one_mul a := by
    apply AffOp.ext
    · exact one_mul a.T
    · exact (zero_add (1 * a.C)).trans (one_mul a.C)
  mul_one a := by
    apply AffOp.ext
    · exact mul_one a.T
    · change a.C + a.T * 0 = a.C
      rw [mul_zero, add_zero]
  mul_assoc a b c := by
    apply AffOp.ext
    · exact mul_assoc a.T b.T c.T
    · change a.C + a.T * b.C + a.T * b.T * c.C = a.C + a.T * (b.C + b.T * c.C)
      ring

@[simp] theorem AffOp.mul_T (a b : AffOp) : (a * b).T = a.T * b.T := rfl
@[simp] theorem AffOp.mul_C (a b : AffOp) : (a * b).C = a.C + a.T * b.C := rfl
@[simp] theorem AffOp.one_T : (1 : AffOp).T = 1 := rfl
@[simp] theorem AffOp.one_C : (1 : AffOp).C = 0 := rfl

private theorem middle_le (pre u v post : AffOp) (ht : u.T = v.T) (hc : u.C ≤ v.C) :
    (pre * u * post).C ≤ (pre * v * post).C := by
  simp only [AffOp.mul_C, AffOp.mul_T, ht]
  linarith [mul_le_mul_of_nonneg_left hc pre.hT]

/-- Nonempty blocks satisfy `T ≤ C`; unlike affine sequences they have no identity. -/
@[ext] structure SpineOp where
  T : Rat
  C : Rat
  hT : 0 ≤ T
  hTC : T ≤ C

theorem SpineOp.hC (a : SpineOp) : 0 ≤ a.C := a.hT.trans a.hTC

def SpineOp.toAff (a : SpineOp) : AffOp := ⟨a.T, a.C, a.hT, a.hC⟩

@[simp] theorem SpineOp.toAff_T (a : SpineOp) : a.toAff.T = a.T := rfl
@[simp] theorem SpineOp.toAff_C (a : SpineOp) : a.toAff.C = a.C := rfl

def atomicOp (q : Rat) (hq : 0 ≤ q) : SpineOp := ⟨q, q, hq, le_rfl⟩

def opComp (a b : SpineOp) : SpineOp :=
  let m := a.toAff * b.toAff
  ⟨m.T, m.C, m.hT, le_add_of_nonneg_of_le a.hC (mul_le_mul_of_nonneg_left b.hTC a.hT)⟩

@[simp] theorem toAff_comp (a b : SpineOp) : (opComp a b).toAff = a.toAff * b.toAff := rfl

theorem opComp_assoc (a b c : SpineOp) : opComp (opComp a b) c = opComp a (opComp b c) := by
  exact SpineOp.ext (congrArg AffOp.T (mul_assoc a.toAff b.toAff c.toAff))
    (congrArg AffOp.C (mul_assoc a.toAff b.toAff c.toAff))

instance : Semigroup SpineOp where
  mul := opComp
  mul_assoc := opComp_assoc

def spineCost (P : Rat) (op : SpineOp) : Rat := P * op.C

/-- Division-free rank includes zero-multiplier blocks. -/
def rankLe (a b : SpineOp) : Prop :=
  (a.T - 1) * b.C ≤ (b.T - 1) * a.C

theorem rankLe_total (a b : SpineOp) : rankLe a b ∨ rankLe b a :=
  le_total _ _

theorem rankLe_trans {a b c : SpineOp} (hab : rankLe a b) (hbc : rankLe b c) : rankLe a c := by
  unfold rankLe at hab hbc ⊢
  by_cases hb0 : b.C = 0
  · have hbt : b.T = 0 := le_antisymm (hb0 ▸ b.hTC) b.hT
    rw [hb0, hbt] at hab
    have hac0 : a.C = 0 := le_antisymm (by linarith) a.hC
    have hat0 : a.T = 0 := le_antisymm (hac0 ▸ a.hTC) a.hT
    rw [hac0, hat0]
    linarith [c.hC]
  · have hbpos : 0 < b.C := lt_of_le_of_ne b.hC (Ne.symm hb0)
    have h1 : (a.T - 1) * b.C * c.C ≤ (b.T - 1) * a.C * c.C :=
      mul_le_mul_of_nonneg_right hab c.hC
    have h2 : (b.T - 1) * c.C * a.C ≤ (c.T - 1) * b.C * a.C :=
      mul_le_mul_of_nonneg_right hbc a.hC
    have h3 : (a.T - 1) * c.C * b.C ≤ (c.T - 1) * a.C * b.C := by linarith
    exact le_of_mul_le_mul_right h3 hbpos

theorem comp_cost_le_iff_rankLe (a b : SpineOp) :
    (opComp a b).C ≤ (opComp b a).C ↔ rankLe a b := by
  change a.C + a.T * b.C ≤ b.C + b.T * a.C ↔ _
  unfold rankLe
  constructor <;> intro h <;> linarith

theorem asiSwap {P : Rat} (hP : 0 ≤ P) {a b : SpineOp} (h : rankLe a b) :
    spineCost P (opComp a b) ≤ spineCost P (opComp b a) :=
  mul_le_mul_of_nonneg_left ((comp_cost_le_iff_rankLe a b).mpr h) hP

theorem spineCost_middle_le {P : Rat} (hP : 0 ≤ P) (pre m1 m2 suf : SpineOp)
    (hT : m1.T = m2.T) (hC : m1.C ≤ m2.C) :
    spineCost P (opComp (opComp pre m1) suf) ≤ spineCost P (opComp (opComp pre m2) suf) := by
  exact mul_le_mul_of_nonneg_left (middle_le pre.toAff m1.toAff m2.toAff suf.toAff hT hC) hP

private theorem swap_right {a b : SpineOp} (h : rankLe a b) (s : SpineOp) :
    (opComp (opComp a b) s).C ≤ (opComp (opComp b a) s).C := by
  change (a.C + a.T * b.C) + a.T * b.T * s.C ≤ (b.C + b.T * a.C) + b.T * a.T * s.C
  rw [mul_comm b.T a.T]; exact add_le_add_left ((comp_cost_le_iff_rankLe _ _).mpr h) _

private theorem swap_left (s : SpineOp) {a b : SpineOp} (h : rankLe a b) :
    (opComp (opComp s a) b).C ≤ (opComp (opComp s b) a).C := by
  rw [opComp_assoc, opComp_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_left ((comp_cost_le_iff_rankLe _ _).mpr h) s.hT) _

theorem bushyInterleavedBlockMerge {P : Rat} (hP : 0 ≤ P) {a b m : SpineOp}
    (hinv : rankLe b a) :
    spineCost P (opComp (opComp m a) b) ≤ spineCost P (opComp (opComp a m) b) ∨
    spineCost P (opComp (opComp a b) m) ≤ spineCost P (opComp (opComp a m) b) := by
  rcases rankLe_total m a with h | h
  · exact Or.inl (mul_le_mul_of_nonneg_left (swap_right h b) hP)
  · exact Or.inr (mul_le_mul_of_nonneg_left (swap_left a (rankLe_trans hinv h)) hP)

theorem sameAnchorRankOrder {P : Rat} (hP : 0 ≤ P) {a b m : SpineOp}
    (hab : rankLe a b) :
    spineCost P (opComp (opComp m a) b) ≤ spineCost P (opComp (opComp b m) a) ∨
    spineCost P (opComp (opComp a b) m) ≤ spineCost P (opComp (opComp b m) a) := by
  exact (bushyInterleavedBlockMerge hP (m := m) hab).imp
    (le_trans (mul_le_mul_of_nonneg_left (swap_left m hab) hP))
    (le_trans (mul_le_mul_of_nonneg_left (swap_right hab m) hP))

theorem floorFreeIdentity {F Pmin raw : Rat} (hF : F ≤ Pmin) (hP : Pmin ≤ raw) :
    max F raw = raw :=
  max_eq_right (hF.trans hP)

/-- The continuation slope can be signed: reorders preserve the outgoing cardinality. -/
def affineContextCost (input fixed slope : Rat) (op : AffOp) : Rat :=
  fixed + input * op.C + slope * (input * op.T)

theorem affineCutExchange {input fixed slope : Rat} (hinput : 0 ≤ input)
    {a b cut : SpineOp} (hab : rankLe a b) :
    affineContextCost input fixed slope (opComp (opComp a b) cut).toAff ≤
      affineContextCost input fixed slope (opComp (opComp b cut) a).toAff ∨
    affineContextCost input fixed slope (opComp (opComp cut a) b).toAff ≤
      affineContextCost input fixed slope (opComp (opComp b cut) a).toAff := by
  have lift {u v : SpineOp} (ht : u.T = v.T) (hc : spineCost input u ≤ spineCost input v) :
      affineContextCost input fixed slope u.toAff ≤ affineContextCost input fixed slope v.toAff := by
    unfold affineContextCost
    change fixed + spineCost input u + slope * (input * u.T) ≤
      fixed + spineCost input v + slope * (input * v.T)
    rw [ht]
    exact add_le_add_left (add_le_add_right hc _) _
  rcases sameAnchorRankOrder hinput (m := cut) hab with h | h
  · exact Or.inr (lift (show cut.T * a.T * b.T = b.T * cut.T * a.T by ring) h)
  · exact Or.inl (lift (show a.T * b.T * cut.T = b.T * cut.T * a.T by ring) h)

section RankPrefix

private def blockProd (op : Job → SpineOp) (xs : List Job) : AffOp :=
  (xs.map (SpineOp.toAff ∘ op)).prod

def multiplier (op : Job → SpineOp) (xs : List Job) : Rat := (blockProd op xs).T
def coefficient (op : Job → SpineOp) (xs : List Job) : Rat := (blockProd op xs).C

@[simp] private theorem blockProd_nil (op : Job → SpineOp) : blockProd op [] = 1 := rfl
@[simp] private theorem blockProd_cons (op : Job → SpineOp) (a : Job) (xs : List Job) :
    blockProd op (a :: xs) = (op a).toAff * blockProd op xs := rfl
private theorem blockProd_append (op : Job → SpineOp) (xs ys : List Job) :
    blockProd op (xs ++ ys) = blockProd op xs * blockProd op ys := by
  simp only [blockProd, List.map_append, List.prod_append]

private def tHom : AffOp →* Rat where
  toFun := AffOp.T
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem multiplier_perm (op : Job → SpineOp) {xs ys : List Job} (h : xs.Perm ys) :
    (blockProd op xs).T = (blockProd op ys).T := by
  change tHom (blockProd op xs) = tHom (blockProd op ys)
  simp only [blockProd, map_list_prod, List.map_map]
  exact (h.map _).prod_eq

private def compound (op : Job → SpineOp) (a : Job) : List Job → SpineOp
  | [] => op a
  | b :: xs => opComp (op a) (compound op b xs)

private theorem compound_toAff (op : Job → SpineOp) (a : Job) (xs : List Job) :
    (compound op a xs).toAff = blockProd op (a :: xs) := by
  induction xs generalizing a with
  | nil => simp [compound]
  | cons b xs ih => simp only [compound, toAff_comp, ih, blockProd_cons]

private theorem perm_before (a b : Job) (gap : List Job) :
    (gap ++ [a, b]).Perm ([b] ++ gap ++ [a]) := by
  simpa [List.append_assoc] using (List.perm_middle (l₁ := gap ++ [a]) (l₂ := []) (a := b))

private theorem perm_after (a b : Job) (gap : List Job) :
    ([a, b] ++ gap).Perm ([b] ++ gap ++ [a]) := by
  simpa using (List.perm_middle (l₁ := b :: gap) (l₂ := []) (a := a)).symm

private theorem middle_choice (op : Job → SpineOp) {a b : Job} (gap : List Job)
    (hab : rankLe (op a) (op b)) :
    coefficient op (gap ++ [a, b]) ≤ coefficient op ([b] ++ gap ++ [a]) ∨
    coefficient op ([a, b] ++ gap) ≤ coefficient op ([b] ++ gap ++ [a]) := by
  cases gap with
  | nil => exact Or.inl (by
      simpa only [List.nil_append, List.cons_append, coefficient, blockProd_cons, blockProd_nil,
        mul_one, ← toAff_comp, SpineOp.toAff_C] using (comp_cost_le_iff_rankLe (op a) (op b)).mpr hab)
  | cons z zs =>
      have h := sameAnchorRankOrder (P := 1) zero_le_one (m := compound op z zs) hab
      simp only [spineCost, one_mul] at h
      rw [← SpineOp.toAff_C (opComp (opComp (compound op z zs) (op a)) (op b)),
        ← SpineOp.toAff_C (opComp (opComp (op a) (op b)) (compound op z zs)),
        ← SpineOp.toAff_C (opComp (opComp (op b) (compound op z zs)) (op a))] at h
      simpa only [coefficient, blockProd_append, blockProd_cons, blockProd_nil, mul_one,
        toAff_comp, compound_toAff, mul_assoc] using h

private theorem context_le (op : Job → SpineOp) (pre post : List Job) {u v : List Job}
    (hp : u.Perm v) (hc : coefficient op u ≤ coefficient op v) :
    coefficient op (pre ++ u ++ post) ≤ coefficient op (pre ++ v ++ post) := by
  simp only [coefficient, blockProd_append]
  exact middle_le _ _ _ _ (multiplier_perm op hp) hc

/-- Exchange two adjacent selected blocks, moving the foreign gap intact to one side. -/
inductive Exchange (keep : Job → Bool) (op : Job → SpineOp) : List Job → List Job → Prop
  | before {a b : Job} {pre gap post : List Job}
      (ha : keep a = true) (hb : keep b = true) (hg : gap.filter keep = [])
      (hr : rankLe (op a) (op b))
      (hc : coefficient op (gap ++ [a, b]) ≤ coefficient op ([b] ++ gap ++ [a])) :
      Exchange keep op (pre ++ ([b] ++ gap ++ [a]) ++ post) (pre ++ (gap ++ [a, b]) ++ post)
  | after {a b : Job} {pre gap post : List Job}
      (ha : keep a = true) (hb : keep b = true) (hg : gap.filter keep = [])
      (hr : rankLe (op a) (op b))
      (hc : coefficient op ([a, b] ++ gap) ≤ coefficient op ([b] ++ gap ++ [a])) :
      Exchange keep op (pre ++ ([b] ++ gap ++ [a]) ++ post) (pre ++ ([a, b] ++ gap) ++ post)

abbrev Reach (keep : Job → Bool) (op : Job → SpineOp) := Relation.ReflTransGen (Exchange keep op)

private theorem exchange_invariants {keep : Job → Bool} {op : Job → SpineOp} {xs ys : List Job}
    (h : Exchange keep op xs ys) : ys.Perm xs ∧
      ys.filter (fun a => !keep a) = xs.filter (fun a => !keep a) ∧
      coefficient op ys ≤ coefficient op xs := by
  cases h with
  | @before a b pre gap post ha hb _ _ hc =>
    refine ⟨((perm_before a b gap).append_left pre).append_right post, ?_, context_le op pre post (perm_before a b gap) hc⟩
    simp [ha, hb, List.append_assoc]
  | @after a b pre gap post ha hb _ _ hc =>
    refine ⟨((perm_after a b gap).append_left pre).append_right post, ?_, context_le op pre post (perm_after a b gap) hc⟩
    simp [ha, hb, List.append_assoc]

theorem reach_invariants {keep : Job → Bool} {op : Job → SpineOp} {xs ys : List Job}
    (h : Reach keep op xs ys) : ys.Perm xs ∧
      ys.filter (fun a => !keep a) = xs.filter (fun a => !keep a) ∧
      coefficient op ys ≤ coefficient op xs := by
  induction h with
  | refl => exact ⟨List.Perm.refl _, rfl, le_rfl⟩
  | tail _ hstep ih =>
    obtain ⟨hp, hf, hc⟩ := exchange_invariants hstep
    exact ⟨hp.trans ih.1, hf.trans ih.2.1, hc.trans ih.2.2⟩

private theorem adjacent_violation (r : Job → Job → Prop) (htrans : ∀ {a b c}, r a b → r b c → r a c)
    {xs : List Job} (h : ¬ xs.Pairwise r) : ∃ pre b a post, xs = pre ++ b :: a :: post ∧ ¬ r b a := by
  let : IsTrans Job r := ⟨fun _ _ _ => htrans⟩
  rw [← List.isChain_iff_pairwise] at h
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
    cases xs with
    | nil => simp at h
    | cons a xs =>
      simp only [List.isChain_cons_cons, not_and_or] at h
      rcases h with h | h
      · exact ⟨[], b, a, xs, rfl, h⟩
      · obtain ⟨pre, u, v, post, he, huv⟩ := ih h
        exact ⟨b :: pre, u, v, post, congrArg (b :: ·) he, huv⟩

private theorem split_filter (keep : Job → Bool) {xs pre post : List Job} {a : Job}
    (h : xs.filter keep = pre ++ a :: post) :
    ∃ p s, xs = p ++ a :: s ∧ p.filter keep = pre ∧ keep a = true ∧ s.filter keep = post := by
  obtain ⟨p, tail, rfl, hp, ht⟩ := List.filter_eq_append_iff.mp h
  obtain ⟨q, s, rfl, hq, ha, hs⟩ := List.filter_eq_cons_iff.mp ht
  have hq' : q.filter keep = [] := List.filter_eq_nil_iff.mpr hq
  exact ⟨p ++ q, s, by simp [List.append_assoc], by simp [hp, hq'], ha, hs⟩

private noncomputable def violation (r : Job → Job → Prop) (a b : Job) : Nat := by
  classical
  exact if r a b then 0 else 1

private noncomputable def inversions (r : Job → Job → Prop) : List Job → Nat
  | [] => 0
  | a :: xs => (xs.map (violation r a)).sum + inversions r xs

private theorem inversion_step {r : Job → Job → Prop} (pre post : List Job) {a b : Job}
    (hab : r a b) (hba : ¬ r b a) :
    inversions r (pre ++ a :: b :: post) + 1 = inversions r (pre ++ b :: a :: post) := by
  induction pre with
  | nil => simp [inversions, violation, hab, hba]; omega
  | cons x pre ih =>
    simp only [List.cons_append, inversions, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at *
    omega

private theorem exists_sortedReach (keep : Job → Bool) (op : Job → SpineOp)
    (r : Job → Job → Prop) (htrans : ∀ {a b c}, r a b → r b c → r a c)
    (htotal : ∀ a b, r a b ∨ r b a) (hrefine : ∀ {a b}, r a b → rankLe (op a) (op b))
    (xs : List Job) : ∃ ys, Reach keep op xs ys ∧ (ys.filter keep).Pairwise r := by
  classical
  by_cases hs : (xs.filter keep).Pairwise r
  · exact ⟨xs, .refl, hs⟩
  · obtain ⟨p, b, a, s, hxs, hba⟩ := adjacent_violation r htrans hs
    obtain ⟨pre, rest, hx, hpre, hb, hrest⟩ := split_filter keep hxs
    have hrest' : rest.filter keep = [] ++ a :: s := hrest
    obtain ⟨gap, post, he, hg, ha, hpost⟩ := split_filter keep hrest'
    have hab := (htotal a b).resolve_right hba
    have hdec := inversion_step p s hab hba
    have hx' : xs = pre ++ ([b] ++ gap ++ [a]) ++ post := by simp [hx, he, List.append_assoc]
    obtain ⟨ys, hstep, hfilter⟩ : ∃ ys, Exchange keep op xs ys ∧ ys.filter keep = p ++ a :: b :: s := by
      rcases middle_choice op gap (hrefine hab) with hc | hc
      · exact ⟨_, hx'.symm ▸ Exchange.before ha hb hg (hrefine hab) hc,
          by simp [hpre, hg, hpost, ha, hb, List.append_assoc]⟩
      · exact ⟨_, hx'.symm ▸ Exchange.after ha hb hg (hrefine hab) hc,
          by simp [hpre, hg, hpost, ha, hb, List.append_assoc]⟩
    obtain ⟨zs, hz, hzsorted⟩ := exists_sortedReach keep op r htrans htotal hrefine ys
    exact ⟨zs, hz.head hstep, hzsorted⟩
  termination_by inversions r (xs.filter keep)
  decreasing_by rw [hfilter, hxs]; omega

/-- Normalize the selected projection while preserving foreign order and all cut prefixes. -/
theorem exists_rankCutPrefix (keep : Job → Bool) (op : Job → SpineOp)
    (r : Job → Job → Prop) (htrans : ∀ {a b c}, r a b → r b c → r a c)
    (htotal : ∀ a b, r a b ∨ r b a) (hrefine : ∀ {a b}, r a b → rankLe (op a) (op b))
    (xs : List Job) : ∃ ys sorted, Reach keep op xs ys ∧ ys.Perm xs ∧
      ys.filter (fun a => !keep a) = xs.filter (fun a => !keep a) ∧
      coefficient op ys ≤ coefficient op xs ∧ sorted = ys.filter keep ∧
      sorted.Pairwise r ∧ sorted.Perm (xs.filter keep) ∧
      ∀ pre post, ys = pre ++ post → ∃ tail, sorted = pre.filter keep ++ tail := by
  obtain ⟨ys, hreach, hsorted⟩ := exists_sortedReach keep op r htrans htotal hrefine xs
  obtain ⟨hp, hf, hc⟩ := reach_invariants hreach
  refine ⟨ys, ys.filter keep, hreach, hp, hf, hc, rfl, hsorted, hp.filter keep, ?_⟩
  intro pre post hy
  exact ⟨post.filter keep, by simp [hy]⟩

end RankPrefix

section PlanExchange

theorem canonicalSpineSwap_valid {p : Problem Rel} {S : Finset Rel} {t₀ b₁ b₂ : JoinTree Rel}
    (hvalid : On p S (.join (.join t₀ b₂) b₁))
    (hnonadj : ∀ x ∈ b₁.leafSet, ∀ y ∈ b₂.leafSet, ¬ CrossAdj p x y) :
    On p S (.join (.join t₀ b₁) b₂) := by
  obtain ⟨hs, hn, hnc⟩ := hvalid
  have hp := (List.perm_append_comm (l₁ := b₁.leaves) (l₂ := b₂.leaves)).append_left t₀.leaves
  refine ⟨?_, ?_, ?_⟩
  · simpa only [leafSet_join, Finset.union_right_comm t₀.leafSet b₁.leafSet b₂.leafSet] using hs
  · simpa only [leaves_join, List.append_assoc] using
      hp.nodup_iff.mpr (by simpa only [leaves_join, List.append_assoc] using hn)
  · obtain ⟨x, hx, y, hy, hxy⟩ := hnc.1
    obtain ⟨a, ha, b, hb, hab⟩ := hnc.2.1.1
    refine ⟨⟨a, by rw [leafSet_join]; exact Finset.mem_union_left _ ha, b, hb, hab⟩,
      ⟨?_, hnc.2.1.2.1, hnc.2.2⟩, hnc.2.1.2.2⟩
    rcases Finset.mem_union.mp (by simpa only [leafSet_join] using hx) with hx | hx
    · exact ⟨x, hx, y, hy, hxy⟩
    · exact (hnonadj y hy x hx hxy.symm).elim

private theorem leftChild_on {p : Problem Rel} {S : Finset Rel} {l r : JoinTree Rel}
    (h : On p S (.join l r)) : On p l.leafSet l := (joinChildren h).1

private theorem replaceLeft_on {p : Problem Rel} {S : Finset Rel} {l l' r : JoinTree Rel}
    (h : On p S (.join l r)) (hl' : On p l.leafSet l') : On p S (.join l' r) :=
  QueryGraph.glue (joinChildren h).2.2 hl' (joinChildren h).2.1

def SpineFactors (p : Problem Rel) (S : Finset Rel) : List (JoinTree Rel × Rat) → Prop
  | [] => True
  | (r, q) :: steps =>
      p.card (S ∪ r.leafSet) = p.card S * q ∧ SpineFactors p (S ∪ r.leafSet) steps

def spineCharges (p : Problem Rel) (input : Rat) : List (JoinTree Rel × Rat) → Rat
  | [] => 0
  | (r, q) :: steps => input * q + COut p r + spineCharges p (input * q) steps

theorem appendSpine_cost {p : Problem Rel} {t : JoinTree Rel}
    {steps : List (JoinTree Rel × Rat)} (h : SpineFactors p t.leafSet steps) :
    COut p (t.appendSpine (steps.map Prod.fst)) = COut p t + spineCharges p (p.card t.leafSet) steps := by
  induction steps generalizing t with
  | nil => simp [spineCharges]
  | cons step steps ih =>
      obtain ⟨r, q⟩ := step
      obtain ⟨hq, hrest⟩ := h
      rw [show t.appendSpine (((r, q) :: steps).map Prod.fst) = (.join t r : JoinTree Rel).appendSpine (steps.map Prod.fst) from rfl,
        ih (by simpa only [JoinTree.leafSet_join] using hrest), COut_join,
        JoinTree.leafSet_join, hq]
      simp only [spineCharges]
      ring

theorem syntheticChild_cost {p : Problem Rel} {t r : JoinTree Rel} {edge : Rat}
    {steps : List (JoinTree Rel × Rat)}
    (hcut : p.card (t.leafSet ∪ r.leafSet) = p.card t.leafSet * (edge * p.card r.leafSet))
    (hrest : SpineFactors p (t.leafSet ∪ r.leafSet) steps) :
    COut p ((.join t r : JoinTree Rel).appendSpine (steps.map Prod.fst)) =
      COut p t + COut p r + p.card t.leafSet * (edge * p.card r.leafSet) +
        spineCharges p (p.card t.leafSet * (edge * p.card r.leafSet)) steps := by
  rw [appendSpine_cost (by simpa only [JoinTree.leafSet_join] using hrest), COut_join,
    JoinTree.leafSet_join, hcut]
  ring

private theorem appendThree_cost {p : Problem Rel} {t a b c : JoinTree Rel}
    {qa qb qc : Rat} (hqa : 0 ≤ qa) (hqb : 0 ≤ qb) (hqc : 0 ≤ qc)
    (h : SpineFactors p t.leafSet [(a, qa), (b, qb), (c, qc)]) :
    COut p (.join (.join (.join t a) b) c) = COut p t + COut p a + COut p b + COut p c +
      spineCost (p.card t.leafSet) (opComp (opComp (atomicOp qa hqa) (atomicOp qb hqb))
        (atomicOp qc hqc)) := by
  change COut p (t.appendSpine ([(a, qa), (b, qb), (c, qc)].map Prod.fst)) = _
  rw [appendSpine_cost h]
  simp only [spineCharges, spineCost, opComp, atomicOp, SpineOp.toAff, AffOp.mul_C, AffOp.mul_T]
  ring

theorem fixedChild_cutExchange {p : Problem Rel} {S : Finset Rel} {t a b r : JoinTree Rel}
    {qa qb qr : Rat} (ht : 0 ≤ p.card t.leafSet)
    (hqa : 0 ≤ qa) (hqb : 0 ≤ qb) (hqr : 0 ≤ qr)
    (hrank : rankLe (atomicOp qa hqa) (atomicOp qb hqb))
    (hvalid : On p S (.join (.join (.join t b) r) a))
    (hab : ∀ x ∈ a.leafSet, ∀ y ∈ b.leafSet, ¬ CrossAdj p x y)
    (har : ∀ x ∈ a.leafSet, ∀ y ∈ r.leafSet, ¬ CrossAdj p x y)
    (hrb : ∀ x ∈ r.leafSet, ∀ y ∈ b.leafSet, ¬ CrossAdj p x y)
    (hsplit : SpineFactors p t.leafSet [(b, qb), (r, qr), (a, qa)])
    (hbelow : SpineFactors p t.leafSet [(a, qa), (b, qb), (r, qr)])
    (habove : SpineFactors p t.leafSet [(r, qr), (a, qa), (b, qb)]) :
    (On p S (.join (.join (.join t a) b) r) ∧
      COut p (.join (.join (.join t a) b) r) ≤ COut p (.join (.join (.join t b) r) a)) ∨
    (On p S (.join (.join (.join t r) a) b) ∧
      COut p (.join (.join (.join t r) a) b) ≤ COut p (.join (.join (.join t b) r) a)) := by
  have hcost :
      COut p (.join (.join (.join t a) b) r) ≤ COut p (.join (.join (.join t b) r) a) ∨
      COut p (.join (.join (.join t r) a) b) ≤ COut p (.join (.join (.join t b) r) a) := by
    rw [appendThree_cost hqa hqb hqr hbelow, appendThree_cost hqr hqa hqb habove,
      appendThree_cost hqb hqr hqa hsplit,
      show COut p t + COut p r + COut p a + COut p b =
        COut p t + COut p a + COut p b + COut p r by ring,
      show COut p t + COut p b + COut p r + COut p a =
        COut p t + COut p a + COut p b + COut p r by ring]
    simpa only [affineContextCost, SpineOp.toAff, spineCost, zero_mul, add_zero] using affineCutExchange ht
      (fixed := COut p t + COut p a + COut p b + COut p r) (slope := 0)
      (cut := atomicOp qr hqr) hrank
  rcases hcost with hc | hc
  · have hmove := canonicalSpineSwap_valid hvalid har
    have hsort := canonicalSpineSwap_valid (leftChild_on hmove) hab
    exact Or.inl ⟨replaceLeft_on hmove hsort, hc⟩
  · have hmove := canonicalSpineSwap_valid (leftChild_on hvalid) hrb
    have habove := canonicalSpineSwap_valid (replaceLeft_on hvalid hmove) hab
    exact Or.inr ⟨habove, hc⟩

private def swapProblem : Problem (Fin 7) where
  Adj x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3) ∨
    (x = 1 ∧ y = 4) ∨ (x = 1 ∧ y = 5) ∨ (x = 5 ∧ y = 6)
  card S :=
    (if 1 ∈ S then 100 else 1) * (if 2 ∈ S then 100 else 1) *
    (if 4 ∈ S then 3 else 1) * (if 5 ∈ S then 100 else 1) *
    (if 0 ∈ S ∧ 1 ∈ S then 1 / 100 else 1) * (if 1 ∈ S ∧ 2 ∈ S then 1 / 25 else 1) *
    (if 2 ∈ S ∧ 3 ∈ S then 1 / 2 else 1) * (if 1 ∈ S ∧ 4 ∈ S then 1 / 2 else 1) *
    (if 1 ∈ S ∧ 5 ∈ S then 1 / 10 else 1) * (if 5 ∈ S ∧ 6 ∈ S then 1 / 100 else 1)

private def swapLeft : JoinTree (Fin 7) := .join (.leaf 0) (.leaf 1)
private def swapRight : JoinTree (Fin 7) := .join (.leaf 5) (.leaf 6)
private def swapA (t : JoinTree (Fin 7)) : JoinTree (Fin 7) := .join (.join t (.leaf 2)) (.leaf 3)
private def swapB (t : JoinTree (Fin 7)) : JoinTree (Fin 7) := .join t (.leaf 4)

private theorem swapPlans_valid :
    IsValidPlan swapProblem (swapA (.join (swapB swapLeft) swapRight)) ∧
    IsValidPlan swapProblem (swapB (.join (swapA swapLeft) swapRight)) ∧
    IsValidPlan swapProblem (swapB (swapA (.join swapLeft swapRight))) := by
  simp only [swapA, swapB, swapLeft, swapRight, IsValidPlan, IsFullPlan, NoCrossProducts,
    HasCrossingEdge, CrossAdj, swapProblem, JoinTree.leafSet_join, JoinTree.leafSet_leaf,
    JoinTree.leaves_join, JoinTree.leaves_leaf, Finset.mem_union, Finset.mem_singleton]
  repeat' apply And.intro
  all_goals decide

theorem literalSwap_modelWitness :
    let split := swapA (.join (swapB swapLeft) swapRight)
    let swapped := swapB (.join (swapA swapLeft) swapRight)
    let above := swapB (swapA (.join swapLeft swapRight))
    rankLe (opComp (atomicOp 4 (by norm_num)) (atomicOp (1 / 2) (by norm_num)))
      (atomicOp (3 / 2) (by norm_num)) ∧
      (IsValidPlan swapProblem split ∧ IsValidPlan swapProblem swapped ∧ IsValidPlan swapProblem above) ∧
      SpineFactors swapProblem swapLeft.leafSet
        [(.leaf 4, 3 / 2), (swapRight, 1 / 10), (.leaf 2, 4), (.leaf 3, 1 / 2)] ∧
      SpineFactors swapProblem swapLeft.leafSet
        [(.leaf 2, 4), (.leaf 3, 1 / 2), (swapRight, 1 / 10), (.leaf 4, 3 / 2)] ∧
      SpineFactors swapProblem swapLeft.leafSet
        [(swapRight, 1 / 10), (.leaf 2, 4), (.leaf 3, 1 / 2), (.leaf 4, 3 / 2)] ∧
      COut swapProblem split = 91 / 20 ∧ COut swapProblem swapped = 17 / 2 ∧
      COut swapProblem above = 3 := by
  refine ⟨?_, swapPlans_valid, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [rankLe, opComp, atomicOp, SpineOp.toAff]
  all_goals
    simp only [SpineFactors, swapA, swapB, swapLeft, swapRight, swapProblem, COut_join,
      COut_leaf, JoinTree.leafSet_join, JoinTree.leafSet_leaf]
    simp (config := { decide := true }) only [ite_eq_left, ite_eq_right, and_true]
    norm_num

/-- Source annotations may be signed; positivity is only required by the rank certificate. -/
def appendMultiplier {Rel : Type*} : List (JoinTree Rel × Rat) → Rat
  | [] => 1
  | (_, q) :: xs => q * appendMultiplier xs

def appendCoefficient {Rel : Type*} : List (JoinTree Rel × Rat) → Rat
  | [] => 0
  | (_, q) :: xs => q + q * appendCoefficient xs

private def fixedCharge (p : Problem Rel) (xs : List (JoinTree Rel × Rat)) : Rat :=
  (xs.map (fun x => COut p x.1)).sum

private theorem spineCharges_affine (p : Problem Rel) (xs : List (JoinTree Rel × Rat)) (input : Rat) :
    spineCharges p input xs = input * appendCoefficient xs + fixedCharge p xs := by
  induction xs generalizing input with
  | nil => simp [spineCharges, appendCoefficient, fixedCharge]
  | cons x xs ih =>
    obtain ⟨t, q⟩ := x
    simp only [spineCharges, ih, appendCoefficient, fixedCharge, List.map_cons, List.sum_cons]
    ring

private theorem spineCharges_append (p : Problem Rel) (xs ys : List (JoinTree Rel × Rat)) (input : Rat) :
    spineCharges p input (xs ++ ys) =
      spineCharges p input xs + spineCharges p (input * appendMultiplier xs) ys := by
  induction xs generalizing input with
  | nil => simp [spineCharges, appendMultiplier]
  | cons x xs ih =>
    obtain ⟨t, q⟩ := x
    simp only [List.cons_append, spineCharges, ih, appendMultiplier, add_assoc, mul_assoc]

private theorem flatMap_charges (p : Problem Rel) (op : Job → SpineOp)
    (payload : Job → List (JoinTree Rel × Rat))
    (hT : ∀ a, appendMultiplier (payload a) = (op a).T)
    (hC : ∀ a, appendCoefficient (payload a) = (op a).C)
    (xs : List Job) (input : Rat) :
    spineCharges p input (xs.flatMap payload) =
      input * coefficient op xs + (xs.map (fixedCharge p ∘ payload)).sum := by
  induction xs generalizing input with
  | nil => simp [spineCharges, coefficient]
  | cons x xs ih =>
    simp only [List.flatMap_cons, spineCharges_append, hT, ih, spineCharges_affine p (payload x),
      hC, coefficient, blockProd_cons, AffOp.mul_C, SpineOp.toAff_C, SpineOp.toAff_T, List.map_cons, List.sum_cons, Function.comp_apply]
    ring

/-- Transfer rank normalization to source plans under caller-certified legality and factors. -/
theorem exists_rankCutPrefix_model (p : Problem Rel) (seed : JoinTree Rel)
    (keep : Job → Bool) (op : Job → SpineOp) (payload : Job → List (JoinTree Rel × Rat))
    (hT : ∀ a, appendMultiplier (payload a) = (op a).T)
    (hC : ∀ a, appendCoefficient (payload a) = (op a).C)
    (r : Job → Job → Prop) (htrans : ∀ {a b c}, r a b → r b c → r a c)
    (htotal : ∀ a b, r a b ∨ r b a) (hrefine : ∀ {a b}, r a b → rankLe (op a) (op b))
    (xs : List Job) (hseed : 0 ≤ p.card seed.leafSet)
    (hlegal : ∀ ys, Reach keep op xs ys → IsValidPlan p (seed.appendSpine ((ys.flatMap payload).map Prod.fst)))
    (hfact : ∀ ys, Reach keep op xs ys → SpineFactors p seed.leafSet (ys.flatMap payload)) :
    ∃ ys sorted, Reach keep op xs ys ∧ IsValidPlan p (seed.appendSpine ((ys.flatMap payload).map Prod.fst)) ∧
      COut p (seed.appendSpine ((ys.flatMap payload).map Prod.fst)) ≤
        COut p (seed.appendSpine ((xs.flatMap payload).map Prod.fst)) ∧
      ys.filter (fun a => !keep a) = xs.filter (fun a => !keep a) ∧
      sorted = ys.filter keep ∧ sorted.Pairwise r ∧ sorted.Perm (xs.filter keep) ∧
      ∀ pre post, ys = pre ++ post → ∃ tail, sorted = pre.filter keep ++ tail := by
  obtain ⟨ys, sorted, hr, hp, hf, hc, he, hs, hps, hprefix⟩ :=
    exists_rankCutPrefix keep op r htrans htotal hrefine xs
  refine ⟨ys, sorted, hr, hlegal ys hr, ?_, hf, he, hs, hps, hprefix⟩
  rw [appendSpine_cost (hfact ys hr), appendSpine_cost (hfact xs .refl),
    flatMap_charges p op payload hT hC, flatMap_charges p op payload hT hC,
    (hp.map (fixedCharge p ∘ payload)).sum_eq]
  exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left hc hseed) le_rfl)

end PlanExchange

section Star

def IsStar (p : Problem Rel) (c : Rel) : Prop :=
  ∀ x y, CrossAdj p x y ↔ (x = c ∧ y ≠ c) ∨ (y = c ∧ x ≠ c)

def IsFactorizedStar (p : Problem Rel) (c : Rel) (b : Rat) (q : Rel → Rat) (F : Rat) : Prop :=
  0 ≤ b ∧ (∀ v, 0 ≤ q v) ∧ 0 ≤ F ∧
    ∀ S : Finset Rel, 2 ≤ S.card → c ∈ S →
      p.card S = max F (b * ∏ v ∈ S.erase c, q v)

theorem star_without_center_is_leaf {p : Problem Rel} {c : Rel} (hstar : IsStar p c)
    {t : JoinTree Rel} (hnc : NoCrossProducts p t) (hc : c ∉ t.leafSet) :
    ∃ v, t = .leaf v := by
  cases t with
  | leaf v => exact ⟨v, rfl⟩
  | join l r =>
      exfalso
      obtain ⟨x, hx, y, hy, hxy⟩ := hnc.1
      rcases (hstar x y).mp hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hc (by rw [JoinTree.leafSet_join]; exact Finset.mem_union_left _ hx)
      · exact hc (by rw [JoinTree.leafSet_join]; exact Finset.mem_union_right _ hy)

def catCost (p : Problem Rel) (S : Finset Rel) : List Rel → Rat
  | [] => 0
  | x :: xs => p.card (S ∪ {x}) + catCost p (S ∪ {x}) xs

theorem COut_caterpillar (p : Problem Rel) (base : JoinTree Rel) (xs : List Rel) :
    COut p (caterpillar base xs) = COut p base + catCost p base.leafSet xs := by
  induction xs generalizing base with
  | nil => simp [catCost]
  | cons x xs ih =>
      simp only [caterpillar_cons, catCost, ih, COut_join, COut_leaf, JoinTree.leafSet_join,
        JoinTree.leafSet_leaf]
      ring

private theorem catCost_snoc (p : Problem Rel) (S : Finset Rel) (xs : List Rel) (x : Rel) :
    catCost p S (xs ++ [x]) = catCost p S xs + p.card (S ∪ xs.toFinset ∪ {x}) := by
  induction xs generalizing S with
  | nil => simp [catCost]
  | cons y ys ih =>
    have h : S ∪ {y} ∪ ys.toFinset = S ∪ (y :: ys).toFinset := by
      ext z; simp
    simp only [List.cons_append, catCost, ih, h]; ring

private theorem star_snoc {p : Problem Rel} {c v : Rel} {t : JoinTree Rel}
    (hc : c ∈ t.leafSet) (hv : v ∉ t.leafSet) {xs : List Rel}
    (hn : xs.Nodup) (hcx : c ∉ xs) (hs : xs.toFinset = t.leafSet.erase c)
    (hcost : COut p t = catCost p {c} xs) :
    (xs ++ [v]).Nodup ∧ c ∉ xs ++ [v] ∧
      (xs ++ [v]).toFinset = (t.leafSet ∪ {v}).erase c ∧
      COut p t + p.card (t.leafSet ∪ {v}) = catCost p {c} (xs ++ [v]) := by
  have hvc : v ≠ c := fun h => hv (h ▸ hc)
  have hvx : v ∉ xs := fun h => hv (Finset.mem_of_mem_erase (hs ▸ List.mem_toFinset.mpr h))
  refine ⟨?_, by simp [hcx, Ne.symm hvc], ?_, ?_⟩
  · exact (List.perm_append_comm (l₁ := xs) (l₂ := [v])).nodup_iff.mpr (List.nodup_cons.mpr ⟨hvx, hn⟩)
  · simp [hs, Finset.union_singleton, Finset.erase_insert_of_ne hvc]
  · rw [catCost_snoc, ← hcost, hs, Finset.singleton_union, Finset.insert_erase hc]

theorem star_has_caterpillar_form {p : Problem Rel} {c : Rel} (hstar : IsStar p c)
    {t : JoinTree Rel} (hnodup : t.leaves.Nodup) (hnc : NoCrossProducts p t)
    (hc : c ∈ t.leafSet) :
    ∃ xs : List Rel, xs.Nodup ∧ c ∉ xs ∧ xs.toFinset = t.leafSet.erase c ∧
      COut p t = catCost p {c} xs := by
  induction t with
  | leaf a =>
    have : c = a := by simpa using hc
    subst a; exact ⟨[], by simp [catCost]⟩
  | join l r ihl ihr =>
    obtain ⟨hl, hr, _, hd, _, _, _⟩ := joinChildren (show On p (l.join r).leafSet (l.join r) from
      ⟨rfl, hnodup, hnc⟩)
    rw [leafSet_join] at hc
    rcases Finset.mem_union.mp hc with hcl | hcr
    · obtain ⟨v, rfl⟩ := star_without_center_is_leaf hstar hr.2.2 (Finset.disjoint_left.mp hd hcl)
      obtain ⟨xs, hn, hcx, hs, hcost⟩ := ihl hl.2.1 hl.2.2 hcl
      exact ⟨xs ++ [v], by simpa [add_comm] using
        (star_snoc hcl (Finset.disjoint_right.mp hd (by simp : v ∈ (leaf v).leafSet)) hn hcx hs hcost)⟩
    · obtain ⟨v, rfl⟩ := star_without_center_is_leaf hstar hl.2.2 (Finset.disjoint_right.mp hd hcr)
      obtain ⟨xs, hn, hcx, hs, hcost⟩ := ihr hr.2.1 hr.2.2 hcr
      exact ⟨xs ++ [v], by simpa [Finset.union_comm, add_comm] using
        (star_snoc hcr (Finset.disjoint_left.mp hd (by simp : v ∈ (leaf v).leafSet)) hn hcx hs hcost)⟩

-- The floor clamps each charge, not the input propagated to subsequent joins.
private def rawCost (F input : Rat) : List Rat → Rat
  | [] => 0
  | x :: xs => max F (input * x) + rawCost F (input * x) xs

private def rawInput (b : Rat) (q : Rel → Rat) (c : Rel) (S : Finset Rel) : Rat :=
  b * ∏ v ∈ S.erase c, q v

omit [Fintype Rel] in
private theorem rawInput_append {b : Rat} {q : Rel → Rat} {c x : Rel} {S : Finset Rel}
    (hc : c ∈ S) (hx : x ∉ S) : rawInput b q c (S ∪ {x}) = rawInput b q c S * q x := by
  unfold rawInput
  rw [Finset.union_singleton, Finset.erase_insert_of_ne (show x ≠ c from fun h => hx (h ▸ hc)),
    Finset.prod_insert (fun h => hx (Finset.mem_of_mem_erase h))]
  ring

private theorem star_append_card {p : Problem Rel} {c x : Rel} {b F : Rat} {q : Rel → Rat}
    (hf : IsFactorizedStar p c b q F) {S : Finset Rel} (hc : c ∈ S) (hx : x ∉ S) :
    p.card (S ∪ {x}) = max F (rawInput b q c S * q x) := by
  have hcard : 2 ≤ (S ∪ {x}).card := by
    rw [Finset.union_singleton, Finset.card_insert_of_notMem hx]
    have := Finset.one_le_card.mpr ⟨c, hc⟩; omega
  rw [← rawInput_append hc hx]; exact hf.2.2.2 _ hcard (Finset.mem_union_left _ hc)

private theorem rawInput_nonneg {p : Problem Rel} {c : Rel} {b F : Rat} {q : Rel → Rat}
    (hf : IsFactorizedStar p c b q F) (S : Finset Rel) : 0 ≤ rawInput b q c S :=
  mul_nonneg hf.1 (Finset.prod_nonneg (fun v _ => hf.2.1 v))

private theorem catCost_eq_rawCost {p : Problem Rel} {c : Rel} {b : Rat} {q : Rel → Rat} {F : Rat}
    (hf : IsFactorizedStar p c b q F) {S : Finset Rel} (hc : c ∈ S) {xs : List Rel}
    (hn : xs.Nodup) (hd : ∀ z ∈ xs, z ∉ S) :
    catCost p S xs = rawCost F (rawInput b q c S) (xs.map q) := by
  induction xs generalizing S with
  | nil => rfl
  | cons x xs ih =>
    have hx := hd x List.mem_cons_self
    obtain ⟨hxx, hnx⟩ := List.nodup_cons.mp hn
    have hd' : ∀ z ∈ xs, z ∉ S ∪ {x} := by
      intro z hz h
      rcases Finset.mem_union.mp h with h | h
      · exact hd z (List.mem_cons_of_mem _ hz) h
      · exact hxx (Finset.mem_singleton.mp h ▸ hz)
    rw [catCost, star_append_card hf hc hx, ih (Finset.mem_union_left _ hc) hnx hd', rawInput_append hc hx]
    rfl

private theorem rawCost_swap (F input : Rat) (hi : 0 ≤ input) {x y : Rat} (h : x ≤ y) (xs : List Rat) :
    rawCost F input (x :: y :: xs) ≤ rawCost F input (y :: x :: xs) := by
  simp only [rawCost, mul_right_comm input x y]
  exact add_le_add_left (max_le_max_left F (mul_le_mul_of_nonneg_left h hi)) _

theorem catCost_swap_le {p : Problem Rel} {c : Rel} {b : Rat} {q : Rel → Rat} {F : Rat}
    (hfact : IsFactorizedStar p c b q F)
    {S : Finset Rel} (hcS : c ∈ S) {x y : Rel}
    (hxS : x ∉ S) (hyS : y ∉ S) (_hxy : x ≠ y) (hq : q x ≤ q y) (rest : List Rel) :
    catCost p S (x :: y :: rest) ≤ catCost p S (y :: x :: rest) := by
  simp only [catCost, Finset.union_right_comm S {x} {y},
    star_append_card hfact hcS hxS, star_append_card hfact hcS hyS]
  exact add_le_add_left (max_le_max_left F (mul_le_mul_of_nonneg_left hq (rawInput_nonneg hfact S))) _

private theorem rawCost_insert_le (F input x : Rat) (hi : 0 ≤ input) (xs : List Rat)
    (hn : ∀ z ∈ xs, 0 ≤ z) :
    rawCost F input (xs.orderedInsert (· ≤ ·) x) ≤ rawCost F input (x :: xs) := by
  induction xs generalizing input with
  | nil => rfl
  | cons y ys ih =>
    rw [List.orderedInsert_cons]
    split_ifs with h
    · exact le_rfl
    · exact (add_le_add_right (ih (input * y) (mul_nonneg hi (hn y List.mem_cons_self))
        (fun z hz => hn z (List.mem_cons_of_mem y hz))) _).trans (rawCost_swap F input hi (le_of_not_ge h) ys)

private theorem rawCost_sort_le (F input : Rat) (hi : 0 ≤ input) (xs : List Rat)
    (hn : ∀ z ∈ xs, 0 ≤ z) : rawCost F input (xs.insertionSort (· ≤ ·)) ≤ rawCost F input xs := by
  induction xs generalizing input with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [List.insertionSort_cons]
    exact (rawCost_insert_le F input x hi _ (fun z hz => hn z (List.mem_cons_of_mem x
      ((List.perm_insertionSort _ _).mem_iff.mp hz)))).trans
      (add_le_add_right (ih _ (mul_nonneg hi (hn x List.mem_cons_self))
        (fun z hz => hn z (List.mem_cons_of_mem x hz))) _)

/-- Sorted permutations have the same multiplier list, including ties. -/
theorem sorted_perm_catCost_eq {p : Problem Rel} {c : Rel} {b : Rat} {q : Rel → Rat} {F : Rat}
    (hfact : IsFactorizedStar p c b q F)
    {S : Finset Rel} (hcS : c ∈ S) {xs ys : List Rel}
    (hperm : xs.Perm ys) (hnd : xs.Nodup) (hdisj : ∀ z ∈ xs, z ∉ S)
    (hxs : xs.Pairwise (fun u v => q u ≤ q v)) (hys : ys.Pairwise (fun u v => q u ≤ q v)) :
    catCost p S xs = catCost p S ys := by
  rw [catCost_eq_rawCost hfact hcS hnd hdisj,
    catCost_eq_rawCost hfact hcS (hperm.nodup_iff.mp hnd) (fun z hz => hdisj z (hperm.mem_iff.mpr hz))]
  exact congrArg (rawCost F _) ((hperm.map q).eq_of_pairwise'
    (List.pairwise_map.mpr hxs) (List.pairwise_map.mpr hys))

theorem caterpillar_valid_on_star {p : Problem Rel} {c : Rel} (hstar : IsStar p c)
    {xs : List Rel} (hnd : xs.Nodup) (hcx : c ∉ xs) (hset : xs.toFinset = Finset.univ.erase c) :
    IsValidPlan p (caterpillar (.leaf c) xs) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [caterpillar_leaves, JoinTree.leaves_leaf]
    exact List.nodup_cons.mpr ⟨hcx, hnd⟩
  · rw [caterpillar_leafSet, JoinTree.leafSet_leaf, hset]
    ext z; by_cases h : z = c <;> simp [h]
  · have haux : ∀ (base : JoinTree Rel) (ys : List Rel),
        NoCrossProducts p base → c ∈ base.leafSet → (∀ z ∈ ys, z ≠ c) →
        NoCrossProducts p (caterpillar base ys) := by
      intro base ys hnc hcb hne
      induction ys generalizing base with
      | nil => exact hnc
      | cons y ys ih =>
          apply ih
          · refine ⟨⟨c, hcb, y, by simp, (hstar c y).mpr (Or.inl ⟨rfl, hne y (by simp)⟩)⟩, hnc, trivial⟩
          · rw [JoinTree.leafSet_join]; exact Finset.mem_union_left _ hcb
          · intro z hz; exact hne z (List.mem_cons_of_mem y hz)
    exact haux (.leaf c) xs trivial (by simp) (fun z hz h => hcx (h ▸ hz))

theorem starCertificateOptimal {p : Problem Rel} {c : Rel} {b : Rat} {q : Rel → Rat} {F : Rat}
    (hstar : IsStar p c) (hfact : IsFactorizedStar p c b q F)
    {xs : List Rel} (hnd : xs.Nodup) (hcx : c ∉ xs) (hset : xs.toFinset = Finset.univ.erase c)
    (hsorted : xs.Pairwise (fun u v => q u ≤ q v)) :
    IsOptimalPlan p (caterpillar (.leaf c) xs) := by
  refine ⟨caterpillar_valid_on_star hstar hnd hcx hset, fun t ht => ?_⟩
  have hct : c ∈ t.leafSet := ht.1.2.symm ▸ Finset.mem_univ c
  obtain ⟨ys, hys_nd, hcy, hys_set, hys_cost⟩ := star_has_caterpillar_form hstar ht.1.1 ht.2 hct
  have hys_univ : ys.toFinset = Finset.univ.erase c := by rw [hys_set, ht.1.2]
  have hperm_ys : xs.Perm ys := by
    rw [List.perm_ext_iff_of_nodup hnd hys_nd]
    intro z
    rw [← List.mem_toFinset, ← List.mem_toFinset, hset, hys_univ]
  have hp := (hperm_ys.map q).trans (List.perm_insertionSort (· ≤ ·) (ys.map q)).symm
  have hsort : xs.map q = (ys.map q).insertionSort (· ≤ ·) :=
    hp.eq_of_pairwise' (List.pairwise_map.mpr hsorted) (List.pairwise_insertionSort _ _)
  rw [COut_caterpillar, COut_leaf, zero_add, leafSet_leaf, hys_cost,
    catCost_eq_rawCost hfact (S := {c}) (by simp) hnd (fun z hz h => hcx (Finset.mem_singleton.mp h ▸ hz)),
    catCost_eq_rawCost hfact (S := {c}) (by simp) hys_nd (fun z hz h => hcy (Finset.mem_singleton.mp h ▸ hz)), hsort]
  exact rawCost_sort_le F _ (rawInput_nonneg hfact _) _
    (by simpa only [List.mem_map] using fun z ⟨v, _, h⟩ => h ▸ hfact.2.1 v)

end Star

end JoinOrder.Spine
