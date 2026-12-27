import JoinOrderNext.BottleneckRadiusOrder
import JoinOrderNext.BottleneckRadiusStructure

/-!
# The signed radius-two threshold algorithm

For a closed target `U`, the normal prefix associated to already launched
branches contains exactly the hub, those centers and **all** their negative
leaves. Its weight is a lower bound even for prefixes with interleaved positive
or delayed negative leaves. Conversely we realize these very prefixes as valid
bushy plans and finish with the increasing tail.
-/

namespace JoinOrder.Bottleneck.Radius.Tree

open Finset

variable {V : Type*} [DecidableEq V] (d : Tree V)

def arms (S : Finset V) := S.filter fun x => x ≠ d.hub ∧ d.parent x = d.hub

def negative (U : Finset V) (x : V) := U.filter fun v => d.parent v = x ∧ d.inc v < 0

def pack (U : Finset V) (x : V) := insert x (d.negative U x)

def core (U A : Finset V) := insert d.hub (A.biUnion (d.pack U))

/-- Equivalent to testing the smallest negative increment; no minimum on `∅`. -/
def canPrepare (U : Finset V) (B : ℤ) (x : V) : Bool :=
  decide (∃ v ∈ d.negative U x, d.vertex x + d.inc v ≤ B)

def block (U : Finset V) (B : ℤ) (x : V) : Block :=
  let s := ∑ v ∈ d.pack U x, d.inc v
  ⟨s, if d.canPrepare U B x then s else d.inc x⟩

variable {d} {x y : V} {A S T U : Finset V} {B : ℤ}

@[simp] theorem mem_arms : x ∈ d.arms U ↔ x ∈ U ∧ x ≠ d.hub ∧ d.parent x = d.hub :=
  mem_filter

@[simp] theorem mem_pack : y ∈ d.pack U x ↔
    y = x ∨ y ∈ U ∧ d.parent y = x ∧ d.inc y < 0 := by
  simp only [pack, negative, mem_insert, mem_filter]

theorem pack_star (hx : x ∈ d.arms U) : d.Star x (d.pack U x) := by
  obtain ⟨_, hn, he⟩ := mem_arms.mp hx
  have hh : d.hub ∉ d.pack U x := by simp [Ne.symm hn]
  exact ⟨by simp, hh, he.symm ▸ hh, fun _ hv hvx => ((mem_pack.mp hv).resolve_left hvx).2.1⟩

theorem pack_subset (hx : x ∈ d.arms U) : d.pack U x ⊆ U := by
  intro v hv
  rcases mem_pack.mp hv with rfl | hv
  · exact (mem_arms.mp hx).1
  · exact hv.1

theorem core_insert (d : Tree V) (U A : Finset V) (x : V) :
    d.core U (insert x A) = d.pack U x ∪ d.core U A := by
  simp only [core, biUnion_insert, union_insert]

theorem core_closed (h : A ⊆ d.arms U) : d.Closed (d.core U A) := by
  refine ⟨mem_insert_self _ _, ?_⟩
  intro v hv
  rcases mem_insert.mp hv with rfl | hv
  · simp [core]
  obtain ⟨x, hx, hv⟩ := mem_biUnion.mp hv
  rcases mem_pack.mp hv with rfl | hv
  · rw [(mem_arms.mp (h hx)).2.2]; exact mem_insert_self _ _
  · rw [hv.2.1]
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨x, hx, by simp⟩)

theorem pack_disjoint (hx : x ∈ d.arms U) (hy : y ∈ d.arms U) (hn : x ≠ y) :
    Disjoint (d.pack U x) (d.pack U y) := by
  obtain ⟨_, hxn, hxf⟩ := mem_arms.mp hx
  obtain ⟨_, hyn, hyf⟩ := mem_arms.mp hy
  apply disjoint_left.mpr
  intro v hv hw
  rcases mem_pack.mp hv with rfl | hv
  · exact hyn ((mem_pack.mp hw |>.resolve_left hn).2.1.symm.trans hxf)
  rcases mem_pack.mp hw with rfl | hw
  · exact hxn (hv.2.1.symm.trans hyf)
  · exact hn (hv.2.1.symm.trans hw.2.1)

theorem fresh (h : A ⊆ d.arms U) (hx : x ∈ d.arms U) (hn : x ∉ A) :
    Disjoint (d.pack U x) (d.core U A) := by
  apply disjoint_left.mpr
  intro v hv hw
  rcases mem_insert.mp hw with rfl | hw
  · exact (pack_star hx).away hv
  obtain ⟨y, hy, hvy⟩ := mem_biUnion.mp hw
  exact disjoint_left.mp (pack_disjoint hx (h hy) (fun e => hn (e.symm ▸ hy))) hv hvy

theorem core_cost (h : A ⊆ d.arms U) (B : ℤ) :
    d.weight (d.core U A) = d.vertex d.hub + ∑ x ∈ A, (d.block U B x).net := by
  rw [(core_closed h).weight_eq, core, sum_insert, inc_hub, sum_biUnion]
  · rfl
  · exact fun _ hx _ hy hn => pack_disjoint (h hx) (h hy) hn
  · intro hm
    obtain ⟨x, hx, hv⟩ := mem_biUnion.mp hm
    exact (pack_star (h hx)).away hv

/-- Every omitted vertex is a nonnegative outer leaf with an exposed parent. -/
theorem omitted (h : d.Closed S) (hs : S ⊆ U) (hx : x ∈ S)
    (hn : x ∉ d.core U (d.arms S)) :
    d.parent x ∈ d.core U (d.arms S) ∧ 0 ≤ d.inc x := by
  have hne : x ≠ d.hub := by rintro rfl; exact hn (mem_insert_self _ _)
  have hf : d.parent x ≠ d.hub := by
    intro he
    exact hn (mem_insert_of_mem (mem_biUnion.mpr ⟨x, mem_arms.mpr ⟨hx, hne, he⟩, by simp⟩))
  have ha := mem_arms.mpr ⟨h.2 _ hx, hf, d.depth x⟩
  refine ⟨mem_insert_of_mem (mem_biUnion.mpr ⟨_, ha, by simp⟩), le_of_not_gt fun hlt => ?_⟩
  exact hn (mem_insert_of_mem (mem_biUnion.mpr ⟨_, ha, mem_pack.mpr (.inr ⟨hs hx, rfl, hlt⟩)⟩))

private theorem compare_sums (f : V → ℤ) (h : ∀ v ∈ S, v ∉ T → f v ≤ 0)
    (h' : ∀ v ∈ T, v ∉ S → 0 ≤ f v) : ∑ v ∈ S, f v ≤ ∑ v ∈ T, f v := by
  apply le_trans (b := ∑ v ∈ S ∩ T, f v)
  · apply sum_le_sum_of_subset_of_nonpos inter_subset_left
    exact fun v hv hn => h v hv fun ht => hn (mem_inter.mpr ⟨hv, ht⟩)
  · apply sum_le_sum_of_subset_of_nonneg inter_subset_right
    exact fun v hv hn => h' v hv fun hs => hn (mem_inter.mpr ⟨hs, hv⟩)

theorem core_lower (h : d.Closed S) (hs : S ⊆ U) :
    ∑ v ∈ d.core U (d.arms S), d.inc v ≤ ∑ v ∈ S, d.inc v := by
  apply compare_sums _ _ (fun _ hx hn => (omitted h hs hx hn).2)
  intro v hv hn
  rcases mem_insert.mp hv with rfl | hv
  · exact (hn h.1).elim
  obtain ⟨x, hx, hv⟩ := mem_biUnion.mp hv
  rcases mem_pack.mp hv with rfl | hv
  · exact (hn (mem_arms.mp hx).1).elim
  · exact hv.2.2.le

/-- Even an arbitrary private subset must pay at least our optimized peak.
If no negative starter fits but a private edge was used, its nonnegative
increment would have made every negative starter feasible. -/
theorem peak_lower (h : d.Star x S) (hs : S ⊆ U) (ht : d.Start B x S) :
    (d.block U B x).peak ≤ ∑ v ∈ S, d.inc v := by
  simp only [block, canPrepare, decide_eq_true_eq]
  split
  · apply compare_sums
    · intro v hv hn
      rcases mem_pack.mp hv with rfl | hv
      · exact (hn h.center).elim
      · exact hv.2.2.le
    · intro v hv hn
      have hnx : v ≠ x := fun e => hn (mem_pack.mpr (.inl e))
      exact le_of_not_gt fun hl => hn (mem_pack.mpr (.inr ⟨hs hv, h.spokes v hv hnx, hl⟩))
  · rename_i hn
    rw [← add_sum_erase _ _ h.center]
    apply le_add_of_nonneg_right
    apply sum_nonneg
    intro v hv
    obtain ⟨hne, hv⟩ := mem_erase.mp hv
    by_contra! hlt
    rcases ht with rfl | ⟨w, hw, hwx, hb⟩
    · exact hne (mem_singleton.mp hv)
    by_cases hwneg : d.inc w < 0
    · exact hn ⟨w, mem_filter.mpr ⟨hs hw, h.spokes w hw hwx, hwneg⟩, hb⟩
    · exact hn ⟨v, mem_filter.mpr ⟨hs hv, h.spokes v hv hne, hlt⟩, by omega⟩

theorem arms_mono (d : Tree V) (hs : S ⊆ U) : d.arms S ⊆ d.arms U :=
  fun _ hx => mem_arms.mpr ⟨hs (mem_arms.mp hx).1, (mem_arms.mp hx).2⟩

theorem Star.arms_eq (h : d.Star x S) :
    d.arms (S ∪ T) = if d.parent x = d.hub then insert x (d.arms T) else d.arms T := by
  have hne : x ≠ d.hub := by rintro rfl; exact h.away h.center
  have ha : d.arms S = if d.parent x = d.hub then {x} else ∅ := by
    ext v
    rw [mem_arms]
    by_cases hv : v = x
    · subst v; split <;> simp [h.center, *]
    · split <;> simp only [mem_singleton, hv, notMem_empty, iff_false] <;>
        exact fun hm => hne ((h.spokes v hm.1 hv).symm.trans hm.2.2)
  rw [arms, filter_union]
  change d.arms S ∪ d.arms T = _
  rw [ha]
  split <;> simp

private theorem fits_snoc {xs : List V} (hn : xs.Nodup) (hs : xs.toFinset ⊆ d.arms U) :
    fits (d.block U B) B (d.vertex d.hub) (xs ++ [x]) = true ↔
    fits (d.block U B) B (d.vertex d.hub) xs = true ∧
      d.weight (d.core U xs.toFinset) + (d.block U B x).peak ≤ B := by
  rw [fits_append, fits_cons, core_cost hs B, List.sum_toFinset _ hn]
  simp only [fits, and_true]

variable [Fintype V] {p : Problem V}

/-- From any bushy feasible plan extract a feasible block order, without
assuming that the submitted plan has consecutive or complete branch blocks. -/
theorem Models.normalize (hp : d.Models p) (h : d.Realized p B U) (hu : d.Closed U) :
    ∃ xs : List V, xs.Nodup ∧ xs.toFinset = d.arms U ∧
      fits (d.block U B) B (d.vertex d.hub) xs = true := by
  let C := fun S => S ⊆ U → ∃ xs : List V, xs.Nodup ∧ xs.toFinset = d.arms S ∧
    fits (d.block U B) B (d.vertex d.hub) xs = true
  have base : C {d.hub} := fun _ =>
    ⟨[], by simp, by ext x; by_cases hx : x = d.hub <;> simp [hx], rfl⟩
  suffices d.Normal B C U by
    rcases this with ⟨_, hC⟩ | ⟨_, hs, _⟩
    · exact hC Subset.rfl
    · exact (hs.away hu.1).elim
  apply hp.hub_induction h base
  intro x S T hS ht hT ih hf hd hc hst
  obtain ⟨hs, hsub⟩ := union_subset_iff.mp hst
  obtain ⟨xs, hn, he, hfit⟩ := ih hsub
  rw [hS.arms_eq]
  split
  · have hnx : x ∉ xs := by
      intro hx
      exact disjoint_left.mp hd hS.center (mem_arms.mp (he ▸ List.mem_toFinset.mpr hx)).1
    have hxs : xs.toFinset ⊆ d.arms U := he.symm ▸ d.arms_mono hsub
    refine ⟨xs ++ [x], List.nodup_append_comm.mpr (by simp [hnx, hn]),
      by simp [he], (fits_snoc hn hxs).mpr ⟨hfit, ?_⟩⟩
    have hall := hS.attach hT hf
    rw [hall.weight_eq, sum_union hd, add_comm] at hc
    rw [(core_closed hxs).weight_eq, he]
    exact (add_le_add (core_lower hT hsub) (peak_lower hS hs ht)).trans hc
  · exact ⟨xs, hn, he, hfit⟩

private theorem fill_closed (hp : d.Models p) (h : d.Closed S) (hs : d.Realized p B S)
    (hst : S ⊆ T) (hf : ∀ v ∈ T, v ∉ S → d.parent v ∈ S)
    (hS : d.weight S ≤ B) (hT : d.weight T ≤ B) : d.Realized p B T := by
  apply hp.fill_signed hs hst hf hS hT 0
  intro Y hy hy'
  rw [zero_add]
  apply Closed.weight_eq
  refine ⟨hy h.1, fun v hv => hy ?_⟩
  by_cases hm : v ∈ S
  · exact h.2 v hm
  · exact hf v (hy' hv) hm

theorem Models.prepare (hp : d.Models p) (hx : x ∈ d.arms U) (hc : d.canPrepare U B x) :
    d.Realized p B (d.pack U x) := by
  obtain ⟨v, hv, hb⟩ := of_decide_eq_true hc
  obtain ⟨_, hf, _⟩ := mem_filter.mp hv
  have hne : v ≠ x := by
    intro he
    exact (mem_arms.mp hx).2.1 (hf.symm.trans ((congrArg d.parent he).trans (mem_arms.mp hx).2.2))
  have hv' : v ∈ d.pack U x := mem_insert_of_mem hv
  apply hp.realize_star (pack_star hx) (.inr ⟨v, hv', hne, hb⟩)
  intro _
  rw [(pack_star hx).weight_eq]
  refine le_trans (add_le_add_right ?_ _) hb
  have hsub : {v} ⊆ (d.pack U x).erase x := singleton_subset_iff.mpr (mem_erase.mpr ⟨hne, hv'⟩)
  have hh := sum_le_sum_of_subset_of_nonpos (f := d.inc) hsub (by
    intro w hw _
    obtain ⟨hne, hw⟩ := mem_erase.mp hw
    exact ((mem_pack.mp hw).resolve_left hne).2.2.le)
  simpa using hh

/-- A launch is a single private join where possible. Otherwise the center
arrives alone and all its negative leaves can immediately follow it. -/
theorem Models.launch (hp : d.Models p) (h : A ⊆ d.arms U) (hx : x ∈ d.arms U) (hn : x ∉ A)
    (hs : d.Realized p B (d.core U A))
    (hc : d.weight (d.core U A) + (d.block U B x).peak ≤ B) :
    d.Realized p B (d.core U (insert x A)) := by
  have hstar := pack_star hx
  have hd := fresh h hx hn
  have hh := core_closed h
  have hf : d.parent x ∈ d.core U A := (mem_arms.mp hx).2.2.symm ▸ hh.1
  have hfull := hstar.attach hh hf
  have hcost : d.weight (d.pack U x ∪ d.core U A) =
      d.weight (d.core U A) + ∑ v ∈ d.pack U x, d.inc v := by
    rw [hfull.weight_eq, hh.weight_eq, sum_union hd, add_comm]
  rw [core_insert]
  simp only [block] at hc
  split at hc
  · rename_i hcan
    exact hp.combine (hp.prepare hx hcan) hs hd hstar.center hf (hcost.symm ▸ hc)
  · have hsub : {x} ⊆ d.pack U x := singleton_subset_iff.mpr hstar.center
    have hd' := Disjoint.mono_left hsub hd
    have hh' := (hstar.restrict (mem_singleton_self x) hsub).attach hh hf
    have hc' : d.weight ({x} ∪ d.core U A) ≤ B := by
      rw [hh'.weight_eq, sum_union hd', sum_singleton, add_comm, ← hh.weight_eq]
      exact hc
    have hr := hp.combine (singleton x) hs hd' (mem_singleton_self x) hf hc'
    apply fill_closed hp hh' hr (union_subset_union hsub Subset.rfl) _ hc'
    · rw [hcost]
      apply le_trans _ hc
      apply add_le_add_right
      have he := sum_le_sum_of_subset_of_nonpos (f := d.inc) hsub (by
        intro v hv hvx
        exact ((mem_pack.mp hv).resolve_left (by simpa using hvx)).2.2.le)
      simpa using he
    · intro v hv hn
      have hvx : v ≠ x := by rintro rfl; exact hn (by simp)
      have hm := (mem_union.mp hv).resolve_right (fun hm => hn (mem_union_right _ hm))
      rw [hstar.spokes v hm hvx]
      simp

theorem Models.realize_core (hp : d.Models p) {xs : List V} (hn : xs.Nodup)
    (hsub : xs.toFinset ⊆ d.arms U) (hfit : fits (d.block U B) B (d.vertex d.hub) xs) :
    d.Realized p B (d.core U xs.toFinset) := by
  induction xs using List.reverseRecOn with
  | nil => simpa [core] using (singleton d.hub : d.Realized p B {d.hub})
  | append_singleton xs x ih =>
    obtain ⟨hnx, hn⟩ := List.nodup_cons.mp (List.nodup_append_comm.mp hn)
    simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
      union_insert, union_empty] at hsub ⊢
    obtain ⟨hx, hsub⟩ := insert_subset_iff.mp hsub
    obtain ⟨hfit, hc⟩ := (fits_snoc hn hsub).mp hfit
    exact hp.launch hsub hx (by simpa using hnx) (ih hn hsub hfit) hc

/-- The nonnegative tail needs just the final endpoint. There is no charge
at all when the entire target consists of the hub. -/
theorem Models.finish (hp : d.Models p) (hu : d.Closed U)
    (hs : d.Realized p B (d.core U (d.arms U))) (hc : U ≠ {d.hub} → d.weight U ≤ B) :
    d.Realized p B U := by
  by_cases he : U = {d.hub}
  · rw [he]; exact singleton _
  have hsub : d.core U (d.arms U) ⊆ U := by
    apply insert_subset_iff.mpr
    refine ⟨hu.1, ?_⟩
    intro v hv
    obtain ⟨x, hx, hv⟩ := mem_biUnion.mp hv
    exact pack_subset hx hv
  have h := core_closed (d := d) (U := U) Subset.rfl
  apply fill_closed hp h hs hsub (fun v hv hn => (omitted hu Subset.rfl hv hn).1) _ (hc he)
  rw [h.weight_eq]
  exact (core_lower hu Subset.rfl).trans (hu.weight_eq ▸ hc he)

/-- Test a closed support (the whole query or a hub side of a cut). `vs` is
any enumeration of the vertices; its order only breaks priority ties. -/
def test (d : Tree V) (vs : List V) (U : Finset V) (B : ℤ) : Bool :=
  let xs := vs.filter fun x => x ∈ d.arms U
  let b := d.block U B
  fits b B (d.vertex d.hub) (schedule b xs) && decide (U = {d.hub} ∨ d.weight U ≤ B)

variable {vs : List V}

theorem Models.test_iff (hp : d.Models p) (hu : d.Closed U) (hn : vs.Nodup)
    (he : vs.toFinset = univ) : d.test vs U B = true ↔ d.Realized p B U := by
  let xs := vs.filter fun x => x ∈ d.arms U
  have hnx : xs.Nodup := hn.filter _
  have hex : xs.toFinset = d.arms U := by
    ext x; simp [xs, he]
  let b := d.block U B
  simp only [test, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hfit, hc⟩
    have hp' := schedule_perm b xs
    have he' : (schedule b xs).toFinset = d.arms U := by
      rw [← hex]; ext; simp only [List.mem_toFinset, hp'.mem_iff]
    apply hp.finish hu _ (fun h => hc.resolve_left h)
    rw [← he']
    exact hp.realize_core (hp'.nodup_iff.mpr hnx) he'.subset hfit
  · intro h
    obtain ⟨ys, hny, hey, hfit⟩ := hp.normalize h hu
    refine ⟨(fits_schedule_iff b B _ xs).mpr ⟨ys, ?_, hfit⟩, or_iff_not_imp_left.mpr ?_⟩
    · apply (List.perm_ext_iff_of_nodup hny hnx).mpr
      intro x
      rw [← List.mem_toFinset, hey, ← hex, List.mem_toFinset]
    · exact fun hne => h.cap hne hu.1

/-- Inclusive threshold decision on all valid plans, in the canonical vertex
plus induced undirected edge model of additive logs. -/
theorem Models.threshold_iff (hp : d.Models p) (hn : vs.Nodup) (he : vs.toFinset = univ) :
    d.test vs univ B = true ↔
    ∃ t, IsValidPlan p t ∧ Within (logWeight p d.vertex d.edge) B t := by
  rw [hp.test_iff (by simp [Closed]) hn he, Realized, funext hp.weight_eq]
  simp only [on_univ_iff_valid]

/-! ## Proper threshold: choose the final edge, then solve its two sides -/

/-- Lower side of the edge from `x ≠ hub` to its parent. At depth two,
`x` has no children, so the same formula also covers singleton cuts. -/
def cut (d : Tree V) (x : V) : Finset V := insert x (univ.filter fun v => d.parent v = x)

@[simp] theorem mem_cut : y ∈ d.cut x ↔ y = x ∨ d.parent y = x := by simp [cut]

theorem cut_star (hx : x ≠ d.hub) : d.Star x (d.cut x) := by
  refine ⟨by simp, by simp [Ne.symm hx], ?_, fun _ hv hn => (mem_cut.mp hv).resolve_left hn⟩
  simp [d.depth, Ne.symm hx, Ne.symm (d.ne_parent hx)]

theorem cut_closed (hx : x ≠ d.hub) : d.Closed (univ \ d.cut x) := by
  refine ⟨mem_sdiff.mpr ⟨mem_univ _, (cut_star hx).away⟩, ?_⟩
  intro v hv
  have hn := (mem_sdiff.mp hv).2
  refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
  intro h
  rcases mem_cut.mp h with e | e
  · exact hn (mem_cut.mpr (.inr e))
  · exact hx (e.symm.trans (d.depth v))

/-- Once a crossing edge is known, the supports of both children are forced. -/
theorem Models.root_cut (hp : d.Models p) (hs : d.Realized p B S) (ht : d.Realized p B T)
    (hd : Disjoint S T) (hu : S ∪ T = univ) (hx : x ∈ S) (hf : d.parent x ∈ T) :
    x ≠ d.hub ∧ S = d.cut x ∧ T = univ \ d.cut x := by
  have h := ((hp.classify hs).below hx (disjoint_right.mp hd hf)).1
  have ha (v : V) : v ∈ S ∨ v ∈ T := mem_union.mp (by rw [hu]; exact mem_univ _)
  have hc : d.Closed T := by
    rcases hp.classify ht with ⟨hc, _⟩ | ⟨_, hstar, _⟩
    · exact hc
    · exact (hstar.away ((ha d.hub).resolve_left h.away)).elim
  have he : S = d.cut x := by
    ext v
    rw [mem_cut]
    refine ⟨fun hv => or_iff_not_imp_left.mpr (h.spokes v hv), ?_⟩
    rintro (rfl | e)
    · exact hx
    · exact (ha v).resolve_right (fun hv => disjoint_left.mp hd hx (e ▸ hc.2 v hv))
  refine ⟨fun e => h.away (e ▸ hx), he, ?_⟩
  rw [← he]
  ext v
  simp only [mem_sdiff, mem_univ, true_and]
  exact ⟨fun hv => disjoint_right.mp hd hv, (ha v).resolve_left⟩

/-- Check each possible root edge. Only the two children are charged. -/
def properTest (d : Tree V) (vs : List V) (B : ℤ) : Bool :=
  decide (univ = {d.hub} ∨ ∃ x ∈ (univ : Finset V), x ≠ d.hub ∧
    d.Start B x (d.cut x) ∧
    (d.cut x ≠ {x} → d.weight (d.cut x) ≤ B) ∧ d.test vs (univ \ d.cut x) B = true)

private theorem properTest_iff (hp : d.Models p) (hn : vs.Nodup) (he : vs.toFinset = univ) :
    d.properTest vs B = true ↔ univ = {d.hub} ∨ ∃ x, x ≠ d.hub ∧
      d.Realized p B (d.cut x) ∧ d.Realized p B (univ \ d.cut x) := by
  rw [properTest, decide_eq_true_eq]
  apply or_congr_right
  constructor
  · rintro ⟨x, _, hx, hs, hc, h⟩
    exact ⟨x, hx, hp.realize_star (cut_star hx) hs hc, (hp.test_iff (cut_closed hx) hn he).mp h⟩
  · rintro ⟨x, hx, hs, h⟩
    obtain ⟨hs, hc⟩ := (hp.star_iff (cut_star hx)).mp hs
    exact ⟨x, mem_univ x, hx, hs, hc, (hp.test_iff (cut_closed hx) hn he).mpr h⟩

theorem Models.proper_threshold_iff (hp : d.Models p) (hn : vs.Nodup) (he : vs.toFinset = univ) :
    d.properTest vs B = true ↔ ∃ t, IsValidPlan p t ∧
      ∀ l r, ProperSubtree (.join l r) t →
        logWeight p d.vertex d.edge (JoinTree.join l r).leafSet ≤ B := by
  rw [properTest_iff hp hn he, ← funext hp.weight_eq]
  constructor
  · rintro (hu | ⟨x, hx, ⟨l, hl, wl⟩, ⟨r, hr, wr⟩⟩)
    · exact ⟨.leaf d.hub, ⟨⟨by simp, by rw [hu]; simp⟩, trivial⟩, by simp [ProperSubtree]⟩
    · have h := hp.join_on hl hr disjoint_sdiff (cut_star hx).center
        (mem_sdiff.mpr ⟨mem_univ _, (cut_star hx).top⟩)
      rw [union_sdiff_of_subset (subset_univ _)] at h
      refine ⟨.join l r, on_univ_iff_valid.mp h, ?_⟩
      rintro a b (hab | hab)
      · exact (within_iff_subtree _ _ _).mp wl a b hab
      · exact (within_iff_subtree _ _ _).mp wr a b hab
  · rintro ⟨t, hv, hw⟩
    cases t with
    | leaf v =>
      have hu := hv.1.2
      rw [JoinTree.leafSet_leaf] at hu
      have hh := mem_singleton.mp (hu.symm ▸ mem_univ d.hub : d.hub ∈ ({v} : Finset V))
      exact .inl (by rw [hh]; exact hu.symm)
    | join l r =>
      obtain ⟨hl, hr, hu, hd, ⟨x, hx, y, hy, ha⟩, _⟩ := joinChildren (on_univ_iff_valid.mpr hv)
      have hs : d.Realized p B l.leafSet :=
        ⟨l, hl, (within_iff_subtree _ _ _).mpr fun a b h => hw a b (.inl h)⟩
      have ht : d.Realized p B r.leafSet :=
        ⟨r, hr, (within_iff_subtree _ _ _).mpr fun a b h => hw a b (.inr h)⟩
      have hne : x ≠ y := fun e => disjoint_left.mp hd hx (e.symm ▸ hy)
      right
      rcases (hp _ _ hne).mp ha with e | e
      · obtain ⟨hnx, hS, hT⟩ := hp.root_cut hs ht hd hu hx (e.symm ▸ hy)
        exact ⟨x, hnx, hS ▸ hs, hT ▸ ht⟩
      · rw [union_comm] at hu
        obtain ⟨hny, hT, hS⟩ := hp.root_cut ht hs hd.symm hu hy (e.symm ▸ hx)
        exact ⟨y, hny, hT ▸ ht, hS ▸ hs⟩

end JoinOrder.Bottleneck.Radius.Tree
