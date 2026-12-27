import JoinOrder.PotentialChart
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Cast.Order.Field

/-! Cut, cherry, and colored certificates on a shared potential-weighted chart. -/

namespace JoinOrder.ColoredChart

open PotentialChart QueryGraph
open scoped BigOperators

universe u v
variable {Rel : Type u} [Fintype Rel] [DecidableEq Rel] {Color : Type v}

def CompatibleCuts (p : Problem Rel) (S : Finset Rel) (B : Nat → Nat → Option Rat) : Prop :=
  ∀ ⦃T⦄, T ⊆ S → ∀ ⦃L R⦄, Legal p T L R →
    ∃ b, B L.card R.card = some b ∧ b ≤ rootCharge p L + rootCharge p R

private theorem regionalChildren {p : Problem Rel} {S : Finset Rel} {l r : JoinTree Rel}
    (h : On p (JoinTree.join l r).leafSet (.join l r) ∧ (JoinTree.join l r).leafSet ⊆ S) :
    (On p l.leafSet l ∧ l.leafSet ⊆ S) ∧ (On p r.leafSet r ∧ r.leafSet ⊆ S) := by
  obtain ⟨hl, hr, hc⟩ := joinChildren h.1
  exact ⟨⟨hl, Finset.subset_union_left.trans (hc.1.symm ▸ h.2)⟩,
    ⟨hr, Finset.subset_union_right.trans (hc.1.symm ▸ h.2)⟩⟩

private theorem regionalWeight {p : Problem Rel} {S : Finset Rel} {B : Nat → Nat → Option Rat}
    (hcut : CompatibleCuts p S B) {l r : JoinTree Rel}
    (h : On p (JoinTree.join l r).leafSet (.join l r) ∧ (JoinTree.join l r).leafSet ⊆ S) :
    ∃ b, B l.leafSet.card r.leafSet.card = some b ∧
      b ≤ localWeight p (Potential.proper p) l.leafSet r.leafSet := by
  have hc := (joinChildren h.1).2.2
  simpa only [localWeight_proper p hc.2.1 (leafSet_nonempty l) (leafSet_nonempty r)]
    using hcut h.2 hc

theorem compatibleCutLower {p : Problem Rel} {S : Finset Rel} {B : Nat → Nat → Option Rat}
    {proper : Nat → Rat} (hbase : proper 1 ≤ 0) (hcut : CompatibleCuts p S B)
    (hstep : ∀ i j b, B i j = some b → proper (i + j) ≤ b + proper i + proper j)
    {T : Finset Rel} (hT : T ⊆ S) : JoinOrder.Lower p T (rootCharge p T + proper T.card) := by
  intro t ht
  have hsupport := ht.1
  subst T
  let base (i : Nat) (z : Rat) := i = 1 ∧ z = 0
  let step (i j k : Nat) (w : Rat) := k = i + j ∧ B i j = some w
  have hLB : ChartLower base step t.leafSet.card (proper t.leafSet.card) :=
    ChartDerives.lower_of_closed (by rintro _ _ ⟨rfl, rfl⟩; exact hbase)
      (by rintro i j _ w ⟨rfl, hw⟩; linarith only [hstep i j w hw])
  have hs := ChartLower.sound (Potential.proper p) (fun u => u.leafSet.card)
    (fun u => On p u.leafSet u ∧ u.leafSet ⊆ S) regionalChildren
    (fun a _ => ⟨0, ⟨Finset.card_singleton a, rfl⟩, le_rfl⟩)
    (fun {l r} h => by
      obtain ⟨b, hb, hle⟩ := regionalWeight hcut h
      exact ⟨b, ⟨(legalCard (joinChildren h.1).2.2).1, hb⟩, hle⟩) ⟨ht, hT⟩ hLB
  simpa [Potential.proper, add_comm] using hs

theorem compatibleCutJoinLower {p : Problem Rel} {L R SL SR : Finset Rel}
    {BL BR : Nat → Nat → Option Rat} {properL properR : Nat → Rat}
    (hL : L ⊆ SL) (hR : R ⊆ SR) (hbaseL : properL 1 ≤ 0) (hbaseR : properR 1 ≤ 0)
    (hcutL : CompatibleCuts p SL BL) (hcutR : CompatibleCuts p SR BR)
    (hstepL : ∀ i j b, BL i j = some b → properL (i + j) ≤ b + properL i + properL j)
    (hstepR : ∀ i j b, BR i j = some b → properR (i + j) ≤ b + properR i + properR j)
    {l r : JoinTree Rel} (hl : On p L l) (hr : On p R r) :
    p.card (L ∪ R) + (rootCharge p L + properL L.card) +
      (rootCharge p R + properR R.card) ≤ COut p (.join l r) :=
  strictPrune (compatibleCutLower hbaseL hcutL hstepL hL)
    (compatibleCutLower hbaseR hcutR hstepR hR) le_rfl hl hr

theorem compatibleCutMaxLower {ι : Type*} {p : Problem Rel} {T : Finset Rel}
    {charts : Finset ι} (hne : charts.Nonempty) {region : ι → Finset Rel}
    {B : ι → Nat → Nat → Option Rat} {proper : ι → Nat → Rat}
    (hchart : ∀ c ∈ charts, T ⊆ region c ∧ proper c 1 ≤ 0 ∧
      CompatibleCuts p (region c) (B c) ∧
      (∀ i j b, B c i j = some b → proper c (i + j) ≤ b + proper c i + proper c j)) :
    JoinOrder.Lower p T (charts.sup' hne (fun c => rootCharge p T + proper c T.card)) := by
  intro t ht
  apply (Finset.sup'_le_iff _ _).mpr
  intro c hc
  obtain ⟨hT, hbase, hcut, hstep⟩ := hchart c hc
  exact compatibleCutLower hbase hcut hstep hT t ht

/-- The cap is an overflow bucket representing every count at or above the cap. -/
def cherryMerge (d i j l r : Nat) : Nat :=
  min d (l + r + if i = 1 ∧ j = 1 then 1 else 0)

omit [Fintype Rel] in
private theorem cherryMerge_eq (d : Nat) {l r : JoinTree Rel}
    (hl : l.leaves.Nodup) (hr : r.leaves.Nodup) :
    cherryMerge d l.leafSet.card r.leafSet.card (min d (cherries l).length)
      (min d (cherries r).length) = min d (cherries (.join l r)).length := by
  rw [cherryLength_join hl hr, cherryMerge]; omega

/-- A compatible regional table must populate every realizable class. -/
theorem cherryCountLower {p : Problem Rel} {S : Finset Rel}
    {B proper : Nat → Nat → Option Rat} (hbase : ∃ d, proper 1 0 = some d ∧ d ≤ 0)
    (hcut : CompatibleCuts p S B)
    (hstep : ∀ i j a c b dl dr, B i j = some b →
      proper i a = some dl → proper j c = some dr →
      ∃ d, proper (i + j) (cherryMerge 3 i j a c) = some d ∧ d ≤ b + dl + dr)
    {T : Finset Rel} {t : JoinTree Rel} (hT : T ⊆ S) (ht : On p T t) :
    ∃ d, proper T.card (min 3 (cherries t).length) = some d ∧ rootCharge p T + d ≤ COut p t := by
  have hsupport := ht.1
  subst T
  let base (s : Nat × Nat) (z : Rat) := s = (1, 0) ∧ z = 0
  let step (s₁ s₂ s : Nat × Nat) (w : Rat) :=
    s = (s₁.1 + s₂.1, cherryMerge 3 s₁.1 s₂.1 s₁.2 s₂.2) ∧ B s₁.1 s₂.1 = some w
  obtain ⟨z, hz, hle⟩ := ChartDerives.project_rel (base := base) (step := step) (Potential.proper p)
    (fun u => (u.leafSet.card, min 3 (cherries u).length))
    (fun u => On p u.leafSet u ∧ u.leafSet ⊆ S) (· ≤ ·) add_le_add regionalChildren
    (fun a _ => ⟨0, by simp [base, cherries], le_rfl⟩) (fun {l r} h => by
      obtain ⟨b, hb, hle⟩ := regionalWeight hcut h
      obtain ⟨hl, hr, hc⟩ := joinChildren h.1
      exact ⟨b, ⟨Prod.ext (legalCard hc).1 (cherryMerge_eq 3 hl.2.1 hr.2.1).symm, hb⟩, hle⟩)
    (t := t) ⟨ht, hT⟩
  have table_sound {s w} (hw : ChartDerives base step s w) :
      ∃ d, proper s.1 s.2 = some d ∧ d ≤ w := by
    induction hw with
    | base hb => obtain ⟨rfl, rfl⟩ := hb; exact hbase
    | step hs _ _ ihl ihr =>
      obtain ⟨rfl, hb⟩ := hs
      obtain ⟨dl, hdl, hl⟩ := ihl
      obtain ⟨dr, hdr, hr⟩ := ihr
      obtain ⟨d, hd, h⟩ := hstep _ _ _ _ _ _ _ hb hdl hdr
      exact ⟨d, hd, by linarith only [h, hl, hr]⟩
  obtain ⟨d, hd, h⟩ := table_sound hz
  exact ⟨d, hd, by simp only [Potential.proper] at hle; linarith only [h, hle]⟩

abbrev compatibleCherryCutLower := @cherryCountLower

theorem cherryCount_le_two_of_compatibleCutCap {p : Problem Rel} {T : Finset Rel}
    {proper : Nat → Nat → Option Rat} {t : JoinTree Rel} {cap : Rat}
    (hchart : ∃ d, proper T.card (min 3 (cherries t).length) = some d ∧
      rootCharge p T + d ≤ COut p t)
    (hbin : ∀ d, proper T.card 3 = some d → cap ≤ rootCharge p T + d)
    (hcap : COut p t < cap) : (cherries t).length ≤ 2 := by
  by_contra! hCount
  obtain ⟨d, hd, hcost⟩ := hchart
  rw [min_eq_left (by omega : 3 ≤ (cherries t).length)] at hd
  exact (not_le_of_gt hcap) ((hbin d hd).trans hcost)

theorem cherryCount_le_one_of_compatibleCutCap {p : Problem Rel} {T : Finset Rel}
    {proper : Nat → Nat → Option Rat} {t : JoinTree Rel} {cap : Rat}
    (hchart : ∃ d, proper T.card (min 3 (cherries t).length) = some d ∧
      rootCharge p T + d ≤ COut p t)
    (hbin2 : ∀ d, proper T.card 2 = some d → cap ≤ rootCharge p T + d)
    (hbin3 : ∀ d, proper T.card 3 = some d → cap ≤ rootCharge p T + d)
    (hcap : COut p t < cap) : (cherries t).length ≤ 1 := by
  have hTwo := cherryCount_le_two_of_compatibleCutCap hchart hbin3 hcap
  by_contra! hCount
  have hlen : (cherries t).length = 2 := by omega
  obtain ⟨d, hd, hcost⟩ := hchart
  rw [min_eq_right (by omega : (cherries t).length ≤ 3), hlen] at hd
  exact (not_le_of_gt hcap) ((hbin2 d hd).trans hcost)

theorem compatibleCuts_of_directedProfiles {p : Problem Rel} {S : Finset Rel}
    {B : Nat → Nat → Option Rat} {profile : Rel → Rel → Nat → Option Rat}
    {Side : Rel → Rel → Finset Rel → Prop}
    (hcover : ∀ ⦃T⦄, T ⊆ S → ∀ ⦃L R⦄, Legal p T L R →
      ∃ u ∈ L, ∃ v ∈ R, CrossAdj p u v ∧ Side u v L ∧ Side v u R)
    (hprofile : ∀ ⦃u v X⦄, u ∈ X → X ⊆ S → (∃ t, On p X t) → Side u v X →
      ∃ a, profile u v X.card = some a ∧ a ≤ rootCharge p X)
    (hcombine : ∀ ⦃u v⦄, u ∈ S → v ∈ S → CrossAdj p u v → ∀ ⦃i j a c⦄,
      profile u v i = some a → profile v u j = some c →
      ∃ b, B i j = some b ∧ b ≤ a + c) : CompatibleCuts p S B := by
  intro T hT L R hlegal
  obtain ⟨u, hu, v, hv, huv, hsideL, hsideR⟩ := hcover hT hlegal
  have hL : L ⊆ T := hlegal.1 ▸ Finset.subset_union_left
  have hR : R ⊆ T := hlegal.1 ▸ Finset.subset_union_right
  obtain ⟨a, ha, hrootL⟩ := hprofile hu (hL.trans hT) hlegal.2.2.2.1 hsideL
  obtain ⟨c, hc, hrootR⟩ := hprofile hv (hR.trans hT) hlegal.2.2.2.2 hsideR
  obtain ⟨b, hb, hbc⟩ := hcombine (hT (hL hu)) (hT (hR hv)) huv ha hc
  exact ⟨b, hb, hbc.trans (add_le_add hrootL hrootR)⟩

private theorem leafSet_subset_of_edgeClosed {p : Problem Rel} {S D : Finset Rel} {v : Rel}
    (hclosed : ∀ ⦃x y⦄, x ∈ D → y ∈ S → y ≠ v → CrossAdj p x y → y ∈ D)
    {t : JoinTree Rel} (hn : t.leaves.Nodup) (ht : NoCrossProducts p t) (hsub : t.leafSet ⊆ S)
    (havoid : v ∉ t.leafSet) {a : Rel} (ha : a ∈ t.leafSet) (haD : a ∈ D) : t.leafSet ⊆ D := by
  let G := (queryGraph p).induce (↑t.leafSet : Set Rel)
  have hconn : G.Connected := connected_support hn ht
  have closedWalk {x y : ↑t.leafSet} (w : G.Walk x y) (hx : x.val ∈ D) : y.val ∈ D := by
    induction w with
    | nil => exact hx
    | @cons x y z hadj w ih =>
      have hy : y.val ∈ t.leafSet := y.property
      exact ih (hclosed hx (hsub hy) (fun h => havoid (h ▸ hy)) hadj.2)
  intro b hb
  obtain ⟨w⟩ := hconn ⟨a, ha⟩ ⟨b, hb⟩
  exact closedWalk w haD

theorem directedSideCover {p : Problem Rel} {S T L R : Finset Rel}
    {side : Rel → Rel → Finset Rel}
    (hside : ∀ ⦃u v⦄, u ∈ S → v ∈ S → CrossAdj p u v →
      u ∈ side u v ∧ ∀ ⦃x y⦄, x ∈ side u v → y ∈ S → y ≠ v → CrossAdj p x y → y ∈ side u v)
    (hT : T ⊆ S) (hc : Legal p T L R) :
    ∃ u ∈ L, ∃ v ∈ R, CrossAdj p u v ∧ L ⊆ side u v ∧ R ⊆ side v u := by
  obtain ⟨hu, hd, ⟨u, huL, v, hvR, he⟩, ⟨l, hl⟩, ⟨r, hr⟩⟩ := hc
  have hL : L ⊆ S := ((hu ▸ Finset.subset_union_left) : L ⊆ T).trans hT
  have hR : R ⊆ S := ((hu ▸ Finset.subset_union_right) : R ⊆ T).trans hT
  have hvL : v ∉ L := fun hvL => Finset.disjoint_left.mp hd hvL hvR
  have huR : u ∉ R := Finset.disjoint_left.mp hd huL
  obtain ⟨huSide, hcl⟩ := hside (hL huL) (hR hvR) he
  obtain ⟨hvSide, hcr⟩ := hside (hR hvR) (hL huL) he.symm
  refine ⟨u, huL, v, hvR, he, ?_, ?_⟩
  · rw [← hl.1] at hL hvL huL ⊢
    exact leafSet_subset_of_edgeClosed hcl hl.2.1 hl.2.2 hL hvL huL huSide
  · rw [← hr.1] at hR huR hvR ⊢
    exact leafSet_subset_of_edgeClosed hcr hr.2.1 hr.2.2 hR huR hvR hvSide

def EndpointSupport (p : Problem Rel) (D : Finset Rel) (u : Rel) (k : Nat) (X : Finset Rel) : Prop :=
  X ⊆ D ∧ X.card = k ∧ u ∈ X ∧ ∃ t, On p X t

private noncomputable def endpointValues (p : Problem Rel) (D : Finset Rel) (u : Rel)
    (value : Finset Rel → Rat) (k : Nat) : Finset Rat := by
  classical
  exact ((D.powersetCard k).filter (fun X => u ∈ X ∧ ∃ t, On p X t)).image value

private theorem mem_endpointValues {p : Problem Rel} {D : Finset Rel} {u : Rel}
    {value : Finset Rel → Rat} {k : Nat} {m : Rat} :
    m ∈ endpointValues p D u value k ↔ ∃ X, EndpointSupport p D u k X ∧ value X = m := by
  simp only [endpointValues, EndpointSupport, Finset.mem_image, Finset.mem_filter,
    Finset.mem_powersetCard, and_assoc]

/-- Exact side-profile minimum; `none` is the minimum of an empty row. -/
noncomputable def endpointProfile (p : Problem Rel) (D : Finset Rel) (u : Rel)
    (value : Finset Rel → Rat) (k : Nat) : Option Rat :=
  (endpointValues p D u value k).min

theorem endpointProfile_eq_some_iff {p : Problem Rel} {D : Finset Rel} {u : Rel}
    {value : Finset Rel → Rat} {k : Nat} {m : Rat} :
    endpointProfile p D u value k = some m ↔
      (∃ X, EndpointSupport p D u k X ∧ value X = m) ∧
        ∀ X, EndpointSupport p D u k X → m ≤ value X := by
  change (endpointValues p D u value k).min = (m : WithTop Rat) ↔ _
  constructor
  · intro hm
    exact ⟨mem_endpointValues.mp (Finset.mem_of_min hm),
      fun X hx => Finset.min_le_of_eq (mem_endpointValues.mpr ⟨X, hx, rfl⟩) hm⟩
  · rintro ⟨ha, hl⟩
    apply le_antisymm (Finset.min_le (mem_endpointValues.mpr ha)) (Finset.le_min fun a ha' => ?_)
    obtain ⟨X, hx, rfl⟩ := mem_endpointValues.mp ha'
    exact WithTop.coe_le_coe.mpr (hl X hx)

theorem endpointProfile_le {p : Problem Rel} {D : Finset Rel} {u : Rel}
    {value : Finset Rel → Rat} {k : Nat} {X : Finset Rel} (hx : EndpointSupport p D u k X) :
    ∃ m, endpointProfile p D u value k = some m ∧ m ≤ value X := by
  have hm : value X ∈ endpointValues p D u value k := mem_endpointValues.mpr ⟨X, hx, rfl⟩
  obtain ⟨m, he⟩ := Finset.min_of_mem hm
  exact ⟨m, he, Finset.min_le_of_eq hm he⟩

/-- The charges inspected from the root to the first join with two leaves or
    two nonleaves, following singleton peels for at most `k` steps. The center
    charges both child roots; a depth cutoff charges its own root only.
    The same edge `u, v` survives all recorded peels. -/
inductive PrefixCharge (p : Problem Rel) (u v : Rel) : Nat → Finset Rel → Rat → Prop
  | atCap {T} (hu : u ∈ T) (hv : v ∈ T) (hne : u ≠ v) (he : CrossAdj p u v) :
      PrefixCharge p u v 0 T (p.card T)
  | center {k T L R} (hc : Legal p T L R) (hu : u ∈ L) (hv : v ∈ R)
      (he : CrossAdj p u v) (hs : L.card = 1 ↔ R.card = 1) :
      PrefixCharge p u v (k + 1) T (p.card T + rootCharge p L + rootCharge p R)
  | peel {k T U x z} (hc : Legal p T {x} U ∨ Legal p T U {x})
      (hnext : PrefixCharge p u v k U z) :
      PrefixCharge p u v (k + 1) T (p.card T + z)

private theorem rootCharge_le {p : Problem Rel} (hcard : ∀ X, 0 ≤ p.card X)
    {T : Finset Rel} {t : JoinTree Rel} (ht : On p T t) : rootCharge p T ≤ COut p t := by
  cases t with
  | leaf a =>
      have hTa : T = {a} := ht.1.symm.trans (JoinTree.leafSet_leaf a)
      simp [rootCharge, hTa]
  | join l r =>
      have hc := (joinChildren ht).2.2
      obtain ⟨hsum, hL, hR⟩ := legalCard hc
      rw [rootCharge, ite_eq_right (by omega), COut_join, hc.1]
      linarith [costNonneg p hcard l, costNonneg p hcard r]

theorem exists_prefixCharge_le {p : Problem Rel} (hcard : ∀ X, 0 ≤ p.card X)
    {T : Finset Rel} {t : JoinTree Rel} (ht : On p T t) (hlarge : 2 ≤ T.card) (k : Nat) :
    ∃ u v z, PrefixCharge p u v k T z ∧ z ≤ COut p t := by
  induction t generalizing T k with
  | leaf a =>
      have hTa : T = {a} := ht.1.symm.trans (JoinTree.leafSet_leaf a)
      simp [hTa] at hlarge
  | join l r ihl ihr =>
      obtain ⟨hl, hr, hc⟩ := joinChildren ht
      obtain ⟨_, hL, hR⟩ := legalCard hc
      have cost_eq := COut_join p l r
      rw [hc.1] at cost_eq
      cases k with
      | zero =>
          obtain ⟨u, hu, v, hv, he⟩ := hc.2.2.1
          have hne : u ≠ v := by
            rintro rfl
            exact Finset.disjoint_left.mp hc.2.1 hu hv
          have huT : u ∈ T := hc.1 ▸ Finset.mem_union_left _ hu
          have hvT : v ∈ T := hc.1 ▸ Finset.mem_union_right _ hv
          exact ⟨u, v, _, .atCap huT hvT hne he, by
            linarith [costNonneg p hcard l, costNonneg p hcard r]⟩
      | succ k =>
          by_cases hsame : l.leafSet.card = 1 ↔ r.leafSet.card = 1
          · obtain ⟨u, hu, v, hv, he⟩ := hc.2.2.1
            exact ⟨u, v, _, .center hc hu hv he hsame, by
              linarith [rootCharge_le hcard hl, rootCharge_le hcard hr]⟩
          · by_cases hleaf : l.leafSet.card = 1
            · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hleaf
              have hnext : 2 ≤ r.leafSet.card := by omega
              obtain ⟨u, v, z, hz, hzle⟩ := ihr hr hnext k
              have hpeel : Legal p T {x} r.leafSet := hx ▸ hc
              exact ⟨u, v, _, .peel (.inl hpeel) hz, by
                linarith [costNonneg p hcard l]⟩
            · have hleafR : r.leafSet.card = 1 := by omega
              obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hleafR
              have hnext : 2 ≤ l.leafSet.card := by omega
              obtain ⟨u, v, z, hz, hzle⟩ := ihl hl hnext k
              have hpeel : Legal p T l.leafSet {x} := hx ▸ hc
              exact ⟨u, v, _, .peel (.inr hpeel) hz, by
                linarith [costNonneg p hcard r]⟩

theorem prefixChargeLower {p : Problem Rel} (hcard : ∀ X, 0 ≤ p.card X)
    {T : Finset Rel} (hlarge : 2 ≤ T.card) {k : Nat} {b : Rat}
    (hbound : ∀ ⦃u v z⦄, PrefixCharge p u v k T z → b ≤ z) : JoinOrder.Lower p T b := by
  intro t ht
  obtain ⟨_, _, _, hprefix, hle⟩ := exists_prefixCharge_le hcard ht hlarge k
  exact (hbound hprefix).trans hle

theorem clippedQuantizeDown_le {x : Rat} (hx : 0 ≤ x) {unit : Nat} (hunit : 0 < unit)
    (cap : Nat) : ((min cap (Nat.floor (x * (unit : Rat))) : Nat) : Rat) / unit ≤ x := by
  have hu : (0 : Rat) < unit := Nat.cast_pos.mpr hunit
  apply (div_le_iff₀ hu).mpr
  exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (mul_nonneg hx hu.le))

theorem saturatingProductDown_le {unit : Nat} (hunit : 0 < unit) (cap a b : Nat)
    {x y : Rat} (ha : (a : Rat) / unit ≤ x) (hb : (b : Rat) / unit ≤ y) :
    ((min cap (a * b / unit) : Nat) : Rat) / unit ≤ x * y := by
  have hu : (0 : Rat) < unit := Nat.cast_pos.mpr hunit
  have ha0 : 0 ≤ (a : Rat) / unit := div_nonneg (Nat.cast_nonneg _) hu.le
  have hb0 : 0 ≤ (b : Rat) / unit := div_nonneg (Nat.cast_nonneg _) hu.le
  calc
    ((min cap (a * b / unit) : Nat) : Rat) / unit ≤ ((a * b / unit : Nat) : Rat) / unit :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) hu.le
    _ ≤ ((a : Rat) * (b : Rat) / unit) / unit := by
      apply div_le_div_of_nonneg_right _ hu.le
      simpa only [Nat.cast_mul] using (Nat.cast_div_le (α := Rat) (m := a * b) (n := unit))
    _ = ((a : Rat) / unit) * ((b : Rat) / unit) := by rw [div_mul_div_comm, div_div]
    _ ≤ x * y := mul_le_mul ha hb hb0 (ha0.trans ha)

structure Shape (Rel : Type u) (Color : Type v) where
  top : Rel
  size : Nat
  counts : Color → Nat

/-- A support root minimizes depth from the chosen input-tree root. -/
def RootedAt (depth : Rel → Nat) (X : Finset Rel) (a : Rel) : Prop :=
  a ∈ X ∧ ∀ x ∈ X, depth a ≤ depth x

def shape (colors : Color → Finset Rel) (X : Finset Rel) (a : Rel) : Shape Rel Color :=
  ⟨a, X.card, fun c => (X ∩ colors c).card⟩

def Shape.merge (l r : Shape Rel Color) : Shape Rel Color :=
  ⟨l.top, l.size + r.size, fun c => l.counts c + r.counts c⟩

structure CutRow (Rel : Type u) (Color : Type v) where
  edge : Finset Rel
  left : Shape Rel Color
  right : Shape Rel Color
  leftCharge : Rat
  rightCharge : Rat
  parentCharge : Rat

structure Pricing (Rel : Type u) where
  price : Finset Rel → Rat
  share : Nat → Rat

def Pricing.unpriced : Pricing Rel := ⟨fun _ => 0, fun _ => 1⟩

def Pricing.admissible (q : Pricing Rel) : Prop := ∀ n, 0 ≤ q.share n ∧ q.share n ≤ 1
/-- At the full size there is no proper root charge to split. Normalizing its share
leaves every proper share and every signed edge price unchanged. -/
def Pricing.fullRoot (q : Pricing Rel) (n : Nat) : Pricing Rel :=
  ⟨q.price, fun k => if k = n then 1 else q.share k⟩

omit [Fintype Rel] [DecidableEq Rel] in
theorem Pricing.admissible_fullRoot {q : Pricing Rel} (hq : q.admissible) (n : Nat) :
    (q.fullRoot n).admissible := by
  intro k
  by_cases hk : k = n
  · simp [Pricing.fullRoot, hk]
  · simpa [Pricing.fullRoot, hk] using hq k
def CutRow.weight (r : CutRow Rel Color) (q : Pricing Rel) : Rat :=
  q.share r.left.size * r.leftCharge + q.share r.right.size * r.rightCharge +
    (1 - q.share (r.left.size + r.right.size)) * r.parentCharge + q.price r.edge

/-- Child order is immaterial to a derivation cost; the row still orients the cut. -/
private def coloredStep (rows : CutRow Rel Color → Prop) (q : Pricing Rel) (d : Nat)
    (x y s : Shape Rel Color × Nat) (w : Rat) : Prop :=
  ∃ r, rows r ∧
    ((x.1 = r.left ∧ y.1 = r.right) ∨ (y.1 = r.left ∧ x.1 = r.right)) ∧
    s = (r.left.merge r.right, cherryMerge d x.1.size y.1.size x.2 y.2) ∧ w = r.weight q

private def coloredBase (colors : Color → Finset Rel) (s : Shape Rel Color × Nat) (z : Rat) : Prop :=
  ∃ a, s = (shape colors {a} a, 0) ∧ z = 0

abbrev Derives (colors : Color → Finset Rel) (rows : CutRow Rel Color → Prop)
    (q : Pricing Rel) (d : Nat) (s : Shape Rel Color) (h : Nat) (z : Rat) : Prop :=
  ChartDerives (coloredBase colors) (coloredStep rows q d) (s, h) z

abbrev Lower (colors : Color → Finset Rel) (rows : CutRow Rel Color → Prop)
    (q : Pricing Rel) (d : Nat) (s : Shape Rel Color) (h : Nat) (b : Rat) : Prop :=
  ChartLower (coloredBase colors) (coloredStep rows q d) (s, h) b

omit [Fintype Rel] in
theorem Derives.singleton {colors : Color → Finset Rel} {rows : CutRow Rel Color → Prop}
    {q : Pricing Rel} {d : Nat} (a : Rel) : Derives colors rows q d (shape colors {a} a) 0 0 :=
  ChartDerives.base ⟨a, rfl, rfl⟩

omit [Fintype Rel] in
theorem Derives.cut {colors : Color → Finset Rel} {rows : CutRow Rel Color → Prop}
    {q : Pricing Rel} {d : Nat} {r : CutRow Rel Color} {i j : Nat} {x y : Rat}
    (hr : rows r) (hx : Derives colors rows q d r.left i x) (hy : Derives colors rows q d r.right j y) :
    Derives colors rows q d (r.left.merge r.right) (cherryMerge d r.left.size r.right.size i j)
      (x + y + r.weight q) := ChartDerives.step ⟨r, hr, .inl ⟨rfl, rfl⟩, rfl, rfl⟩ hx hy

private theorem cherryMerge_comm (d i j l r : Nat) : cherryMerge d i j l r = cherryMerge d j i r l := by
  simp only [cherryMerge, add_comm l r, and_comm (a := i = 1)]

omit [Fintype Rel] in
theorem lower_of_step {colors : Color → Finset Rel} {rows : CutRow Rel Color → Prop}
    {q : Pricing Rel} {d : Nat} {table : Shape Rel Color → Nat → Rat}
    (hleaf : ∀ a, table (shape colors {a} a) 0 ≤ 0)
    (hcut : ∀ r, rows r → ∀ i j,
      table (r.left.merge r.right) (cherryMerge d r.left.size r.right.size i j) ≤
        table r.left i + table r.right j + r.weight q)
    (s : Shape Rel Color) (h : Nat) : Lower colors rows q d s h (table s h) :=
  ChartDerives.lower_of_closed (base := coloredBase colors) (step := coloredStep rows q d)
    (L := fun s => table s.1 s.2) (by rintro _ _ ⟨a, rfl, rfl⟩; exact hleaf a) (by
    rintro ⟨x, i⟩ ⟨y, j⟩ _ _ ⟨r, hr, ho, rfl, rfl⟩
    rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcut r hr i j
    · rw [cherryMerge_comm d r.right.size r.left.size, add_comm (table r.right i)]
      exact hcut r hr j i)

abbrev lower_of_table := @lower_of_step

/-- Local profile certificate: every concrete directed cut has a row with matching
coordinates and lower charges. This does not require that any row be realizable. -/
def Covers (p : Problem Rel) (E : Finset (Finset Rel)) (depth : Rel → Nat)
    (colors : Color → Finset Rel) (rows : CutRow Rel Color → Prop) : Prop :=
  ∀ {L R e a b}, Legal p (L ∪ R) L R → Bridge E L R e →
    RootedAt depth (L ∪ R) a → a ∈ L → RootedAt depth R b →
    ∃ r, rows r ∧ r.edge = e ∧ r.left = shape colors L a ∧ r.right = shape colors R b ∧
      r.leftCharge ≤ rootCharge p L ∧ r.rightCharge ≤ rootCharge p R ∧
      r.parentCharge ≤ rootCharge p (L ∪ R)

def ExactRow (p : Problem Rel) (E : Finset (Finset Rel)) (depth : Rel → Nat)
    (colors : Color → Finset Rel) (r : CutRow Rel Color) : Prop :=
  ∃ L R a b, Legal p (L ∪ R) L R ∧ Bridge E L R r.edge ∧
    RootedAt depth (L ∪ R) a ∧ a ∈ L ∧ RootedAt depth R b ∧
    r.left = shape colors L a ∧ r.right = shape colors R b ∧
    r.leftCharge = rootCharge p L ∧ r.rightCharge = rootCharge p R ∧
    r.parentCharge = rootCharge p (L ∪ R)

theorem exactRow_covers (p : Problem Rel) (E : Finset (Finset Rel)) (depth : Rel → Nat)
    (colors : Color → Finset Rel) : Covers p E depth colors (ExactRow p E depth colors) := by
  intro L R e a b hleg hbridge ha haL hb
  let r : CutRow Rel Color := ⟨e, shape colors L a, shape colors R b,
    rootCharge p L, rootCharge p R, rootCharge p (L ∪ R)⟩
  exact ⟨r, ⟨L, R, a, b, hleg, hbridge, ha, haL, hb, rfl, rfl, rfl, rfl, rfl⟩,
    rfl, rfl, rfl, le_rfl, le_rfl, le_rfl⟩

omit [Fintype Rel] [DecidableEq Rel] in
private theorem rootedAt_exists (depth : Rel → Nat) {X : Finset Rel} (h : X.Nonempty) :
    ∃ x, RootedAt depth X x := by
  let y := (X.image depth).min' (h.image depth)
  have hy : y ∈ X.image depth := Finset.min'_mem _ _
  obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
  exact ⟨x, hx, fun z hz => hxy.symm ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem _ hz)⟩

/-- On a connected support in a rooted tree the depth-minimizing coordinate is unique. -/
theorem rootedAt_unique {Rel : Type*} {G : SimpleGraph Rel} (tree : G.IsTree) (root : Rel)
    {X : Finset Rel} (conn : (G.induce (↑X : Set Rel)).Connected) {a b : Rel}
    (ha : RootedAt (G.dist root) X a) (hb : RootedAt (G.dist root) X b) : a = b := by
  classical
  obtain ⟨p, hp, hpLen⟩ := (tree.connected root a).exists_path_of_dist
  obtain ⟨q0, hq0⟩ := conn.exists_isPath ⟨a, ha.1⟩ ⟨b, hb.1⟩
  let ι := SimpleGraph.Embedding.induce (G := G) (↑X : Set Rel)
  let q : G.Walk a b := q0.map ι.toHom
  have hq : q.IsPath := hq0.map ι.injective
  have hqX {v} (h : v ∈ q.support) : v ∈ X := by
    rw [show q.support = _ by exact q0.support_map ι.toHom] at h
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp h
    exact w.2
  have hpath : (p.append q).IsPath := by
    refine (SimpleGraph.Walk.isPath_append p q).mpr ⟨hp, hq.tail, ?_⟩
    intro v hvp hvq
    have hnd := hq.support_nodup
    rw [← q.cons_tail_support, List.nodup_cons] at hnd
    have hv : v ≠ a := fun e => hnd.1 (e ▸ hvq)
    obtain ⟨s, t, _, _, hst⟩ := hp.mem_support_iff_exists_append.mp hvp
    have hpos : 0 < t.length := Nat.pos_of_ne_zero (fun e => hv (t.eq_of_length_eq_zero e))
    have hle := ha.2 v (hqX (List.tail_subset _ hvq))
    have hshort := SimpleGraph.dist_le s
    rw [hst, SimpleGraph.Walk.length_append] at hpLen
    omega
  obtain ⟨r, hr, hrLen⟩ := (tree.connected root b).exists_path_of_dist
  have hEq : p.append q = r := Subtype.mk.inj ((tree.isAcyclic.subsingleton_path root b).allEq ⟨_, hpath⟩ ⟨_, hr⟩)
  have hNear := hb.2 a ha.1
  rw [← hEq, SimpleGraph.Walk.length_append] at hrLen
  exact q.eq_of_length_eq_zero (by omega)

theorem existsUnique_rootedAt {V : Type*} {G : SimpleGraph V} (tree : G.IsTree) (root : V)
    {X : Finset V} (conn : (G.induce (↑X : Set V)).Connected) :
    ∃! a, RootedAt (G.dist root) X a := by
  obtain ⟨v, hv⟩ := conn.nonempty
  obtain ⟨a, ha⟩ := rootedAt_exists (G.dist root) (show X.Nonempty from ⟨v, hv⟩)
  exact ⟨a, ha, fun _ hb => rootedAt_unique tree root conn hb ha⟩

omit [Fintype Rel] in
private theorem shape_merge {colors : Color → Finset Rel} {L R : Finset Rel}
    (h : Disjoint L R) (a b : Rel) :
    (shape colors L a).merge (shape colors R b) = shape colors (L ∪ R) a := by
  have hcounts (c : Color) : ((L ∪ R) ∩ colors c).card =
      (L ∩ colors c).card + (R ∩ colors c).card := by
    rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint]
    exact h.mono Finset.inter_subset_left Finset.inter_subset_left
  simp only [shape, Shape.merge, Finset.card_union_of_disjoint h, hcounts]

private def rootOf (score : Rel → Nat) : JoinTree Rel → Rel
  | .leaf a => a
  | .join l r =>
    if score (rootOf score l) ≤ score (rootOf score r) then rootOf score l else rootOf score r

omit [Fintype Rel] in
private theorem rootOf_rooted (score : Rel → Nat) (t : JoinTree Rel) :
    RootedAt score t.leafSet (rootOf score t) := by
  induction t with
  | leaf a => simp [RootedAt, rootOf]
  | join l r ihl ihr =>
    simp only [rootOf, JoinTree.leafSet_join]
    split
    · exact ⟨Finset.mem_union_left _ ihl.1, fun x hx =>
        (Finset.mem_union.mp hx).elim (ihl.2 x) (fun h => le_trans ‹_› (ihr.2 x h))⟩
    · exact ⟨Finset.mem_union_right _ ihr.1, fun x hx =>
        (Finset.mem_union.mp hx).elim (fun h => (Nat.le_of_not_ge ‹_›).trans (ihl.2 x h)) (ihr.2 x)⟩

/-- Break depth ties in favor of the requested root; all other ties may go either way. -/
private def rootScore (depth : Rel → Nat) (a x : Rel) : Nat := 2 * depth x + if x = a then 0 else 1

omit [Fintype Rel] in
private theorem rootOf_depth (depth : Rel → Nat) (a : Rel) (t : JoinTree Rel) :
    RootedAt depth t.leafSet (rootOf (rootScore depth a) t) := by
  obtain ⟨hm, hmin⟩ := rootOf_rooted (rootScore depth a) t
  refine ⟨hm, fun x hx => ?_⟩
  have h := hmin x hx
  unfold rootScore at h
  unfold rootScore
  split at h <;> split at h <;> omega

omit [Fintype Rel] in
private theorem rootOf_eq {depth : Rel → Nat} {t : JoinTree Rel} {a : Rel}
    (ha : RootedAt depth t.leafSet a) : rootOf (rootScore depth a) t = a := by
  have h := (rootOf_rooted (rootScore depth a) t).2 a ha.1
  by_contra hn
  simp [rootScore, hn] at h
  have hdepth := ha.2 _ (rootOf_depth depth a t).1
  omega

private def rootedState (depth : Rel → Nat) (colors : Color → Finset Rel) (a : Rel) (d : Nat)
    (t : JoinTree Rel) : Shape Rel Color × Nat :=
  (shape colors t.leafSet (rootOf (rootScore depth a) t), min d (cherries t).length)

private theorem coveredCut {p : Problem Rel} {E : Finset (Finset Rel)} {depth : Rel → Nat}
    {colors : Color → Finset Rel} {rows : CutRow Rel Color → Prop} {q : Pricing Rel} {d : Nat}
    (hc : Covers p E depth colors rows) (hq : q.admissible) (hE : ∀ e ∈ E, 2 ≤ e.card)
    {l r : JoinTree Rel} {e : Finset Rel} {a b : Rel}
    (hleg : Legal p (l.leafSet ∪ r.leafSet) l.leafSet r.leafSet) (he : Bridge E l.leafSet r.leafSet e)
    (ha : RootedAt depth (l.leafSet ∪ r.leafSet) a) (haL : a ∈ l.leafSet) (hb : RootedAt depth r.leafSet b)
    (hnl : l.leaves.Nodup) (hnr : r.leaves.Nodup) :
    ∃ w, coloredStep rows q d (shape colors l.leafSet a, min d (cherries l).length)
      (shape colors r.leafSet b, min d (cherries r).length)
      (shape colors (l.leafSet ∪ r.leafSet) a, min d (cherries (.join l r)).length) w ∧
      w ≤ localWeight p (Potential.pricing p E hE q.share q.price) l.leafSet r.leafSet := by
  obtain ⟨row, hr, hedge, hl, hright, hpL, hpR, hpP⟩ := hc hleg he ha haL hb
  refine ⟨row.weight q, ⟨row, hr, .inl ⟨hl.symm, hright.symm⟩, ?_, rfl⟩, ?_⟩
  · exact Prod.ext (by rw [hl, hright, shape_merge hleg.2.1]) (cherryMerge_eq d hnl hnr).symm
  · rw [localWeight_pricing p hE q.share q.price hleg.2.1 (leafSet_nonempty l) (leafSet_nonempty r) he]
    have hL := mul_le_mul_of_nonneg_left hpL (hq l.leafSet.card).1
    have hR := mul_le_mul_of_nonneg_left hpR (hq r.leafSet.card).1
    have hP := mul_le_mul_of_nonneg_left hpP (sub_nonneg.mpr (hq (l.leafSet.card + r.leafSet.card)).2)
    rw [CutRow.weight, hl, hright, hedge]
    exact add_le_add_left (add_le_add (add_le_add hL hR) hP) _

private theorem coloredJoin {p : Problem Rel} {E : Finset (Finset Rel)} {depth : Rel → Nat}
    {colors : Color → Finset Rel} {rows : CutRow Rel Color → Prop} {q : Pricing Rel} {d : Nat}
    (hc : Covers p E depth colors rows) (hq : q.admissible) (hE : ∀ e ∈ E, 2 ≤ e.card)
    (a : Rel) {l r : JoinTree Rel}
    (ht : On p (JoinTree.join l r).leafSet (.join l r) ∧ TreeEdgeSplit E (.join l r)) :
    ∃ w, coloredStep rows q d (rootedState depth colors a d l) (rootedState depth colors a d r)
      (rootedState depth colors a d (.join l r)) w ∧
      w ≤ localWeight p (Potential.pricing p E hE q.share q.price) l.leafSet r.leafSet := by
  obtain ⟨hl, hr, hleg⟩ := joinChildren ht.1
  simp only [JoinTree.leafSet_join] at hleg
  obtain ⟨e, he⟩ := ht.2.1
  have hroot := rootOf_depth depth a (.join l r)
  by_cases h : rootScore depth a (rootOf (rootScore depth a) l) ≤
      rootScore depth a (rootOf (rootScore depth a) r)
  · simp only [rootOf, ite_eq_left h, JoinTree.leafSet_join] at hroot
    simpa only [rootedState, rootOf, ite_eq_left h, JoinTree.leafSet_join] using
      coveredCut (d := d) hc hq hE hleg he hroot (rootOf_depth depth a l).1
        (rootOf_depth depth a r) hl.2.1 hr.2.1
  · simp only [rootOf, ite_eq_right h, JoinTree.leafSet_join, Finset.union_comm l.leafSet r.leafSet] at hroot
    have hleg' : Legal p (r.leafSet ∪ l.leafSet) r.leafSet l.leafSet := by
      obtain ⟨u, hu, v, hv, hadj⟩ := hleg.2.2.1
      exact ⟨rfl, hleg.2.1.symm, ⟨v, hv, u, hu, hadj.symm⟩, ⟨r, hr⟩, ⟨l, hl⟩⟩
    have he' : Bridge E r.leafSet l.leafSet e :=
      ⟨by simpa only [Finset.union_comm] using he.1, he.2.2.1, he.2.1,
        by simpa only [Finset.union_comm] using he.2.2.2⟩
    obtain ⟨w, ⟨row, hrow, horder, hstate, rfl⟩, hle⟩ := coveredCut (d := d) hc hq hE hleg' he'
      hroot (rootOf_depth depth a r).1 (rootOf_depth depth a l) hr.2.1 hl.2.1
    have hcount : (cherries (.join r l)).length = (cherries (.join l r)).length := by
      simp only [← profile_cherries, profile, Profile.join_comm (profile r) (profile l)]
    refine ⟨_, ⟨row, hrow, horder.symm, ?_, rfl⟩, ?_⟩
    simpa only [rootedState, rootOf, ite_eq_right h, JoinTree.leafSet_join, hcount, shape,
      Finset.union_comm r.leafSet l.leafSet,
      cherryMerge_comm d r.leafSet.card l.leafSet.card] using hstate
    · simp only [localWeight, Finset.union_comm r.leafSet l.leafSet] at hle ⊢
      linarith only [hle]

private theorem pricedLower {p : Problem Rel} {E : Finset (Finset Rel)} {depth : Rel → Nat}
    {colors : Color → Finset Rel} {rows : CutRow Rel Color → Prop} {q : Pricing Rel} {d : Nat} {b : Rat}
    (hc : Covers p E depth colors rows) (hq : q.admissible) (hE : ∀ e ∈ E, 2 ≤ e.card)
    {t : JoinTree Rel} (hn : t.leaves.Nodup) (hnc : NoCrossProducts p t) (hs : TreeEdgeSplit E t)
    {a : Rel} (ha : RootedAt depth t.leafSet a)
    (hLB : Lower colors rows q d (shape colors t.leafSet a) (min d (cherries t).length) b) :
    b - (Potential.pricing p E hE q.share q.price).val t.leafSet ≤ COut p t := by
  apply ChartLower.sound (base := coloredBase colors) (step := coloredStep rows q d)
    (Potential.pricing p E hE q.share q.price) (rootedState depth colors a d)
    (fun u => On p u.leafSet u ∧ TreeEdgeSplit E u)
  · intro l r ht
    obtain ⟨hl, hr, _⟩ := joinChildren ht.1
    exact ⟨⟨hl, ht.2.2.1⟩, ⟨hr, ht.2.2.2⟩⟩
  · intro x _
    exact ⟨0, ⟨x, by simp [rootedState, rootOf, cherries], rfl⟩, le_rfl⟩
  · exact fun {_ _} h => coloredJoin hc hq hE a h
  · exact ⟨⟨rfl, hn, hnc⟩, hs⟩
  · simpa only [rootedState, rootOf_eq ha] using hLB

theorem properCost_chart_sound {p : Problem Rel} {E : Finset (Finset Rel)} {depth : Rel → Nat}
    {colors : Color → Finset Rel} {rows : CutRow Rel Color → Prop} {d : Nat} {b : Rat}
    (hc : Covers p E depth colors rows) (hE : ∀ e ∈ E, 2 ≤ e.card)
    {t : JoinTree Rel} (hn : t.leaves.Nodup) (hnc : NoCrossProducts p t) (hs : TreeEdgeSplit E t)
    {a : Rel} (ha : RootedAt depth t.leafSet a)
    (hLB : Lower colors rows Pricing.unpriced d (shape colors t.leafSet a)
      (min d (cherries t).length) b) : b ≤ properCost p t := by
  have h := pricedLower hc (fun _ => ⟨zero_le_one, le_rfl⟩) hE hn hnc hs ha hLB
  simp only [Potential.pricing, Pricing.unpriced, neg_mul, one_mul, Finset.sum_const_zero, add_zero,
    sub_neg_eq_add] at h
  unfold properCost; linarith only [h]

theorem cherryCount_lt_of_strict_class_exclusion {p : Problem Rel} {E : Finset (Finset Rel)}
    {depth : Rel → Nat} {colors : Color → Finset Rel} {rows : CutRow Rel Color → Prop}
    {d k : Nat} {cap : Rat} (hkd : k ≤ d)
    (hc : Covers p E depth colors rows) (hE : ∀ e ∈ E, 2 ≤ e.card)
    {t : JoinTree Rel} (hn : t.leaves.Nodup) (hnc : NoCrossProducts p t) (hs : TreeEdgeSplit E t)
    {a : Rel} (ha : RootedAt depth t.leafSet a)
    (hclass : ∀ j, k ≤ j → j ≤ d →
      Lower colors rows Pricing.unpriced d (shape colors t.leafSet a) j cap)
    (hcap : properCost p t < cap) : (cherries t).length < k := by
  by_contra! hmany
  have hLB := hclass (min d (cherries t).length) (le_min hkd hmany) (min_le_left _ _)
  exact (not_le_of_gt hcap) (properCost_chart_sound hc hE hn hnc hs ha hLB)

theorem linear_of_strict_class_exclusion {p : Problem Rel} {E : Finset (Finset Rel)}
    {depth : Rel → Nat} {colors : Color → Finset Rel} {rows : CutRow Rel Color → Prop}
    {d : Nat} {cap : Rat} (hd : 2 ≤ d) (hc : Covers p E depth colors rows)
    (hE : ∀ e ∈ E, 2 ≤ e.card) {t : JoinTree Rel} (hn : t.leaves.Nodup)
    (hnc : NoCrossProducts p t) (hs : TreeEdgeSplit E t) (ht : 1 < t.leafSet.card)
    {a : Rel} (ha : RootedAt depth t.leafSet a)
    (hclass : ∀ j, 2 ≤ j → j ≤ d →
      Lower colors rows Pricing.unpriced d (shape colors t.leafSet a) j cap)
    (hcap : properCost p t < cap) : (cherries t).length = 1 ∧ ¬ IsBushy t := by
  have hlt := cherryCount_lt_of_strict_class_exclusion hd hc hE hn hnc hs ha hclass hcap
  have hpos : 0 < (cherries t).length := by
    by_contra! hzero
    have hnil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hzero)
    obtain ⟨a, rfl⟩ := (cherries_eq_nil_iff t).mp hnil
    simp at ht
  exact ⟨by omega, fun h => (not_le_of_gt hlt) ((bushy_iff_two_cherries t).mp h)⟩

theorem at_most_two_of_strict_class_exclusion {p : Problem Rel} {E : Finset (Finset Rel)}
    {depth : Rel → Nat} {colors : Color → Finset Rel} {rows : CutRow Rel Color → Prop}
    {d : Nat} {cap : Rat} (hd : 3 ≤ d) (hc : Covers p E depth colors rows)
    (hE : ∀ e ∈ E, 2 ≤ e.card) {t : JoinTree Rel} (hn : t.leaves.Nodup)
    (hnc : NoCrossProducts p t) (hs : TreeEdgeSplit E t) {a : Rel}
    (ha : RootedAt depth t.leafSet a)
    (hclass : ∀ j, 3 ≤ j → j ≤ d →
      Lower colors rows Pricing.unpriced d (shape colors t.leafSet a) j cap)
    (hcap : properCost p t < cap) : (cherries t).length ≤ 2 := by
  have hlt := cherryCount_lt_of_strict_class_exclusion hd hc hE hn hnc hs ha hclass hcap
  omega

theorem repriced_full_lower_bound {p : Problem Rel} {E : Finset (Finset Rel)} {depth : Rel → Nat}
    {colors : Color → Finset Rel} {rows : CutRow Rel Color → Prop} {q : Pricing Rel}
    {d : Nat} {b : Rat} (hc : Covers p E depth colors rows) (hq : q.admissible)
    (hE : ∀ e ∈ E, 2 ≤ e.card) {t : JoinTree Rel} (ht : IsValidPlan p t)
    (hs : TreeEdgeSplit E t) {a : Rel} (ha : RootedAt depth Finset.univ a)
    (hLB : Lower colors rows (q.fullRoot (Fintype.card Rel)) d (shape colors Finset.univ a)
      (min d (cherries t).length) b) :
    b - (∑ e ∈ E, q.price e) ≤ properCost p t ∧
      rootCharge p Finset.univ + b - (∑ e ∈ E, q.price e) ≤ COut p t := by
  rw [← ht.1.2] at ha hLB
  have h := pricedLower hc (Pricing.admissible_fullRoot hq _) hE ht.1.1 ht.2 hs ha hLB
  simp [Potential.pricing, Pricing.fullRoot, ht.1.2, edgesIn] at h
  unfold properCost
  rw [ht.1.2]
  constructor <;> linarith only [h]

theorem tree_repriced_full_lower_bound {p : Problem Rel} {E : Finset (Finset Rel)}
    {depth : Rel → Nat} {colors : Color → Finset Rel} {rows : CutRow Rel Color → Prop}
    {q : Pricing Rel} {d : Nat} {b : Rat} (hc : Covers p E depth colors rows) (hq : q.admissible)
    (hE : TreeInventory p E) {t : JoinTree Rel} (ht : IsValidPlan p t)
    {a : Rel} (ha : RootedAt depth Finset.univ a)
    (hLB : Lower colors rows (q.fullRoot (Fintype.card Rel)) d (shape colors Finset.univ a)
      (min d (cherries t).length) b) :
    b - (∑ e ∈ E, q.price e) ≤ properCost p t ∧
      rootCharge p Finset.univ + b - (∑ e ∈ E, q.price e) ≤ COut p t :=
  repriced_full_lower_bound hc hq hE.edgeSize ht (treeEdgeSplit_of_inventory hE ht) ha hLB

theorem tree_repriced_unrestricted_lower_bound {p : Problem Rel} {E : Finset (Finset Rel)}
    {depth : Rel → Nat} {colors : Color → Finset Rel} {rows : CutRow Rel Color → Prop}
    {q : Pricing Rel} {d : Nat} {b : Rat} (hc : Covers p E depth colors rows) (hq : q.admissible)
    (hE : TreeInventory p E) {a : Rel} (ha : RootedAt depth Finset.univ a)
    (hLB : ∀ h ≤ d, Lower colors rows (q.fullRoot (Fintype.card Rel)) d (shape colors Finset.univ a) h b) :
    JoinOrder.Lower p Finset.univ (rootCharge p Finset.univ + b - (∑ e ∈ E, q.price e)) := by
  intro t ht
  exact (tree_repriced_full_lower_bound hc hq hE (on_univ_iff_valid.mp ht) ha (hLB _ (min_le_left _ _))).2

theorem tree_repriced_strict_class_exclusion {p : Problem Rel} {E : Finset (Finset Rel)}
    {depth : Rel → Nat} {colors : Color → Finset Rel} {rows : CutRow Rel Color → Prop}
    {q : Pricing Rel} {d k : Nat} {U : Rat} (hkd : k ≤ d)
    (hc : Covers p E depth colors rows) (hq : q.admissible)
    (hE : TreeInventory p E) {t : JoinTree Rel} (ht : IsValidPlan p t)
    {a : Rel} (ha : RootedAt depth Finset.univ a)
    (hclass : ∀ h, k ≤ h → h ≤ d → ∃ b,
      Lower colors rows (q.fullRoot (Fintype.card Rel)) d (shape colors Finset.univ a) h b ∧
      U ≤ rootCharge p Finset.univ + b - (∑ e ∈ E, q.price e))
    (hcap : COut p t < U) : (cherries t).length < k := by
  by_contra! hmany
  obtain ⟨b, hLB, hU⟩ := hclass (min d (cherries t).length) (le_min hkd hmany) (min_le_left _ _)
  have hbound := (tree_repriced_full_lower_bound hc hq hE ht ha hLB).2
  linarith

end JoinOrder.ColoredChart
