import JoinOrder.QueryGraph
import JoinOrder.InventoryProduct

/-!
# Counted pendant inventories

A footprint records the exact core and counts of original pendant vertices by
color. The structural derivation is independent of the choice of root charge.
Heterogeneous classes give lower bounds; when colors determine anchors, global
sorted prefixes attain the chart costs. Homogeneous classes admit both exact
projection and exact lifting, even across different anchors.
-/

namespace JoinOrder.LeafQuotient

open scoped BigOperators
open Finset QueryGraph

variable {R C : Type*} [Fintype R] [DecidableEq R] [DecidableEq C]

/-- `H` is an independent set of original pendants. The complement is the core. -/
structure Layout (p : Problem R) (C : Type*) where
  H : Finset R
  anchor : R → R
  color : R → C
  anchor_core : ∀ v ∈ H, anchor v ∉ H
  pendant : ∀ v ∈ H, ∀ w, CrossAdj p v w ↔ w = anchor v

variable {p : Problem R}

def core (d : Layout p C) (S : Finset R) : Finset R := S \ d.H

def colorClass (d : Layout p C) (S : Finset R) (c : C) : Finset R :=
  (S ∩ d.H).filter fun v => d.color v = c

def eligible (d : Layout p C) (A : Finset R) (c : C) : Finset R :=
  (d.H.filter fun v => d.color v = c).filter fun v => d.anchor v ∈ A

def inventory (d : Layout p C) (S : Finset R) (c : C) : Nat :=
  (colorClass d S c).card

def capacity (d : Layout p C) (A : Finset R) (c : C) : Nat :=
  (eligible d A c).card

/-- Every selected pendant has its anchor in the selected core. A pendant-only
    singleton is deliberately not represented as a footprint. -/
def Anchored (d : Layout p C) (S : Finset R) : Prop :=
  ∀ v ∈ S, v ∈ d.H → d.anchor v ∈ core d S

private theorem crossing_symm {A B : Finset R} : HasCrossingEdge p A B → HasCrossingEdge p B A := by
  rintro ⟨x, hx, y, hy, hxy⟩
  exact ⟨y, hy, x, hx, hxy.symm⟩

omit [DecidableEq C] in
@[simp] theorem core_union (d : Layout p C) (A B : Finset R) :
    core d (A ∪ B) = core d A ∪ core d B := union_sdiff_distrib ..

omit [DecidableEq C] in
private theorem core_subset (d : Layout p C) (S : Finset R) : core d S ⊆ S := sdiff_subset

@[simp] theorem mem_colorClass (d : Layout p C) {S : Finset R} {v : R} {c : C} :
    v ∈ colorClass d S c ↔ (v ∈ S ∧ v ∈ d.H) ∧ d.color v = c := by
  simp [colorClass]

@[simp] theorem mem_eligible (d : Layout p C) {A : Finset R} {v : R} {c : C} :
    v ∈ eligible d A c ↔ (v ∈ d.H ∧ d.color v = c) ∧ d.anchor v ∈ A := by
  simp [eligible]

private theorem colorClass_subset (d : Layout p C) {S : Finset R} {c : C} :
    colorClass d S c ⊆ S := fun _ hv => ((mem_colorClass d).mp hv).1.1

private theorem eligible_subset_of_anchored (d : Layout p C) {S : Finset R}
    (h : Anchored d S) (c : C) : colorClass d S c ⊆ eligible d (core d S) c := by
  intro v hv
  obtain ⟨⟨hvS, hvH⟩, hvc⟩ := (mem_colorClass d).mp hv
  exact (mem_eligible d).mpr ⟨⟨hvH, hvc⟩, h v hvS hvH⟩

/-- In a concrete footprint every counted leaf uses one eligible slot. -/
theorem inventory_le_capacity (d : Layout p C) {S : Finset R}
    (h : Anchored d S) (c : C) : inventory d S c ≤ capacity d (core d S) c :=
  card_le_card (eligible_subset_of_anchored d h c)

/-- Distinct core operands have disjoint eligible inventories, color by color. -/
theorem capacity_union (d : Layout p C) {A B : Finset R} (hd : Disjoint A B) (c : C) :
    capacity d (A ∪ B) c = capacity d A c + capacity d B c := by
  simp only [capacity, eligible, mem_union, filter_or]
  rw [card_union_of_disjoint]
  exact disjoint_left.mpr fun _ hv hw => disjoint_left.mp hd
    ((mem_eligible d).mp hv).2 ((mem_eligible d).mp hw).2

theorem inventory_union (d : Layout p C) {A B : Finset R} (hd : Disjoint A B) :
    inventory d (A ∪ B) = fun c => inventory d A c + inventory d B c := by
  funext c
  simp only [inventory, colorClass, union_inter_distrib_right, filter_union]
  exact card_union_of_disjoint (hd.mono (colorClass_subset d) (colorClass_subset d))

omit [DecidableEq C] in
private theorem core_singleton (d : Layout p C) {v : R} (hv : v ∉ d.H) :
    core d {v} = {v} := Finset.sdiff_eq_self_iff_disjoint.mpr (by simpa using hv)

omit [DecidableEq C] in
private theorem core_pendant (d : Layout p C) {v : R} (hv : v ∈ d.H) :
    core d {v} = ∅ := sdiff_eq_empty_iff_subset.mpr (by simpa using hv)

omit [DecidableEq C] in
private theorem anchored_singleton (d : Layout p C) {v : R} (hv : v ∉ d.H) :
    Anchored d {v} := by
  simpa only [Anchored, mem_singleton, forall_eq] using
    (fun hv' : v ∈ d.H => (hv hv').elim : v ∈ d.H → d.anchor v ∈ core d {v})

def bump (h : C → Nat) (c : C) : C → Nat := fun j => h j + if c = j then 1 else 0

private theorem inventory_core_singleton (d : Layout p C) {v : R} (hv : v ∉ d.H) :
    inventory d {v} = fun _ => 0 := by
  funext c
  simp [inventory, colorClass, singleton_inter_of_notMem hv]

private theorem inventory_pendant_union (d : Layout p C) {S : Finset R} {v : R}
    (hv : v ∈ d.H) (hfresh : v ∉ S) :
    inventory d (S ∪ {v}) = bump (inventory d S) (d.color v) := by
  have hd : Disjoint S {v} := by simpa using hfresh
  rw [inventory_union d hd]
  funext c
  by_cases hc : d.color v = c <;>
    simp [inventory, colorClass, singleton_inter_of_mem hv, filter_singleton, bump, hc]

omit [DecidableEq C] in
private theorem anchored_union (d : Layout p C) {S T : Finset R}
    (hs : Anchored d S) (ht : Anchored d T) : Anchored d (S ∪ T) := by
  intro v hv hvH
  rw [core_union]
  exact (mem_union.mp hv).elim (fun h => mem_union_left _ (hs _ h hvH))
    (fun h => mem_union_right _ (ht _ h hvH))

omit [DecidableEq C] in
private theorem anchored_append (d : Layout p C) {S : Finset R} {v : R}
    (hs : Anchored d S) (hv : v ∈ d.H) (ha : d.anchor v ∈ core d S) :
    Anchored d (S ∪ {v}) := by
  intro w hw hwH
  rw [core_union, core_pendant d hv, union_empty]
  exact (mem_union.mp hw).elim (fun h => hs _ h hwH) (fun h => mem_singleton.mp h ▸ ha)

omit [DecidableEq C] in
private theorem disjoint_of_disjoint_cores (d : Layout p C) {S T : Finset R}
    (hs : Anchored d S) (ht : Anchored d T) (hd : Disjoint (core d S) (core d T)) :
    Disjoint S T := by
  refine disjoint_left.mpr fun v hvS hvT => ?_
  by_cases hv : v ∈ d.H
  · exact disjoint_left.mp hd (hs v hvS hv) (ht v hvT hv)
  · exact disjoint_left.mp hd (mem_sdiff.mpr ⟨hvS, hv⟩) (mem_sdiff.mpr ⟨hvT, hv⟩)

omit [DecidableEq C] in
private theorem core_crossing (d : Layout p C) {S T : Finset R}
    (hs : Anchored d S) (ht : Anchored d T) (hd : Disjoint S T)
    (he : HasCrossingEdge p S T) : HasCrossingEdge p (core d S) (core d T) := by
  have mem_core {A B : Finset R} {x y : R} (ha : Anchored d A) (hab : Disjoint A B)
      (hx : x ∈ A) (hy : y ∈ B) (hxy : CrossAdj p x y) : x ∈ core d A :=
    mem_sdiff.mpr ⟨hx, fun hv => disjoint_left.mp hab
      (core_subset d A (((d.pendant x hv y).mp hxy) ▸ ha x hx hv)) hy⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := he
  exact ⟨x, mem_core hs hd hx hy hxy, y, mem_core ht hd.symm hy hx hxy.symm, hxy⟩

private theorem fresh_pendant (d : Layout p C) {S : Finset R} {c : C}
    (h : inventory d S c < capacity d (core d S) c) :
    ∃ v, v ∉ S ∧ v ∈ d.H ∧ d.color v = c ∧ d.anchor v ∈ core d S := by
  obtain ⟨v, hE, hC⟩ := Finset.not_subset.mp fun hsub => (not_le_of_gt h) (card_le_card hsub)
  obtain ⟨⟨hvH, hvc⟩, hva⟩ := (mem_eligible d).mp hE
  exact ⟨v, fun hvS => hC ((mem_colorClass d).mpr ⟨⟨hvS, hvH⟩, hvc⟩), hvH, hvc, hva⟩

abbrev RootCharge (R C : Type*) := Finset R → (C → Nat) → Rat

/-- Min-plus chart derivations: a core singleton, an append with a free
    inventory slot, or a legal core split. A pendant singleton is implicit in
    the append rule, never an empty-core footprint. -/
inductive Derives (d : Layout p C) (charge : RootCharge R C) :
    Finset R → (C → Nat) → Profile → Rat → Prop where
  | singleton {v : R} : v ∉ d.H → Derives d charge {v} (fun _ => 0) .leaf 0
  | append {A h s z c} : Derives d charge A h s z → h c < capacity d A c →
      Derives d charge A (bump h c) (s.join .leaf) (charge A (bump h c) + z)
  | split {A B h k s t z w} : Derives d charge A h s z → Derives d charge B k t w →
      Disjoint A B → HasCrossingEdge p A B →
      Derives d charge (A ∪ B) (fun c => h c + k c) (s.join t)
        (charge (A ∪ B) (fun c => h c + k c) + z + w)

/-- A concrete valid subtree in the family represented by one footprint. -/
def Realises (d : Layout p C) (A : Finset R) (h : C → Nat)
    (t : JoinTree R) : Prop :=
  core d t.leafSet = A ∧ inventory d t.leafSet = h ∧ Anchored d t.leafSet ∧
  t.leaves.Nodup ∧ NoCrossProducts p t

omit [Fintype R] in
private theorem nodup_join {l r : JoinTree R} (hl : l.leaves.Nodup) (hr : r.leaves.Nodup)
    (hd : Disjoint l.leafSet r.leafSet) : (JoinTree.join l r).leaves.Nodup := by
  rw [JoinTree.leaves_join, List.nodup_append]
  refine ⟨hl, hr, fun a ha b hb hab => ?_⟩
  subst b
  exact disjoint_left.mp hd (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)

private theorem Realises.join {d : Layout p C} {A B : Finset R} {h k : C → Nat}
    {l r : JoinTree R} (hl : Realises d A h l) (hr : Realises d B k r)
    (hd : Disjoint A B) (he : HasCrossingEdge p A B) :
    Realises d (A ∪ B) (fun c => h c + k c) (.join l r) := by
  obtain ⟨hAl, hhl, hal, hnl, hcl⟩ := hl
  obtain ⟨hBr, hkr, har, hnr, hcr⟩ := hr
  have hdis := disjoint_of_disjoint_cores d hal har (by rwa [hAl, hBr])
  obtain ⟨a, ha, b, hb, hab⟩ := he
  refine ⟨by simp [hAl, hBr], by simp [inventory_union d hdis, hhl, hkr],
    by simpa using anchored_union d hal har, nodup_join hnl hnr hdis,
    ⟨⟨a, core_subset d _ (hAl.symm ▸ ha), b, core_subset d _ (hBr.symm ▸ hb), hab⟩, hcl, hcr⟩⟩

private theorem Realises.append {d : Layout p C} {A : Finset R} {h : C → Nat}
    {t : JoinTree R} {v : R} (ht : Realises d A h t) (hv : v ∈ d.H)
    (hf : v ∉ t.leafSet) (ha : d.anchor v ∈ A) :
    Realises d A (bump h (d.color v)) (.join t (.leaf v)) := by
  obtain ⟨hA, hh, han, hn, hnc⟩ := ht
  have hanch : d.anchor v ∈ core d t.leafSet := hA.symm ▸ ha
  refine ⟨by rw [JoinTree.leafSet_join, JoinTree.leafSet_leaf, core_union, core_pendant d hv, union_empty, hA],
    by rw [JoinTree.leafSet_join, JoinTree.leafSet_leaf, inventory_pendant_union d hv hf, hh],
    by simpa only [JoinTree.leafSet_join, JoinTree.leafSet_leaf] using anchored_append d han hv hanch,
    nodup_join hn (by simp) (by simpa using hf), ?_⟩
  exact ⟨⟨d.anchor v, core_subset d _ hanch, v, by simp,
    ((d.pendant v hv _).mpr rfl).symm⟩, hnc, trivial⟩

private theorem Derives.lift_with_charge {d : Layout p C} {charge : RootCharge R C}
    (hcharge : ∀ S, Anchored d S → p.card S = charge (core d S) (inventory d S))
    {A h s z} (hr : Derives d charge A h s z) :
    ∃ t, Realises d A h t ∧ profile t = s ∧ COut p t = z := by
  induction hr with
  | @singleton v hv =>
    exact ⟨.leaf v, ⟨core_singleton d hv, inventory_core_singleton d hv,
      anchored_singleton d hv, by simp, trivial⟩, rfl, rfl⟩
  | @append A h s z c _ hc ih =>
    obtain ⟨t, ht, hst, hzt⟩ := ih
    obtain ⟨v, hfv, hv, hvc, hva⟩ := fresh_pendant d (S := t.leafSet) (c := c) (by rwa [ht.1, ht.2.1])
    have htj := ht.append hv hfv (ht.1 ▸ hva)
    rw [hvc] at htj
    refine ⟨.join t (.leaf v), htj, by simp [profile, hst], ?_⟩
    simp only [COut, hcharge _ htj.2.2.1, htj.1, htj.2.1, hzt, add_zero]
  | split _ _ hd he ihl ihr =>
    obtain ⟨l, hl, hsl, hzl⟩ := ihl
    obtain ⟨r, hr, hsr, hzr⟩ := ihr
    have htj := hl.join hr hd he
    exact ⟨.join l r, htj, by simp [profile, hsl, hsr],
      by simp only [COut, hcharge _ htj.2.2.1, htj.1, htj.2.1, hzl, hzr]⟩

private theorem append_capacity (d : Layout p C) {S : Finset R} {v : R}
    (hS : Anchored d S) (hv : v ∈ d.H) (hf : v ∉ S) (ha : d.anchor v ∈ core d S) :
    inventory d S (d.color v) < capacity d (core d S) (d.color v) := by
  apply card_lt_card
  exact (ssubset_iff_of_subset (eligible_subset_of_anchored d hS _)).mpr
    ⟨v, (mem_eligible d).mpr ⟨⟨hv, rfl⟩, ha⟩, fun h => hf (colorClass_subset d h)⟩

omit [DecidableEq C] in
private theorem pendant_crossing (d : Layout p C) {S : Finset R} {v : R}
    (hv : v ∈ d.H) (he : HasCrossingEdge p S {v}) : d.anchor v ∈ core d S := by
  obtain ⟨a, ha, b, hb, hab⟩ := he
  rw [mem_singleton.mp hb] at hab
  exact mem_sdiff.mpr ⟨((d.pendant v hv a).mp hab.symm) ▸ ha, d.anchor_core v hv⟩

private def Projects (d : Layout p C) (charge : RootCharge R C)
    (rel : Rat → Rat → Prop) (t : JoinTree R) : Prop :=
  Anchored d t.leafSet ∧ ∃ z, Derives d charge (core d t.leafSet)
    (inventory d t.leafSet) (profile t) z ∧ rel z (COut p t)

private theorem Projects.append {d : Layout p C} {charge : RootCharge R C} {rel : Rat → Rat → Prop}
    (hadd : ∀ {a b c e}, rel a b → rel c e → rel (a + c) (b + e))
    (hcharge : ∀ S, Anchored d S → rel (charge (core d S) (inventory d S)) (p.card S))
    {t : JoinTree R} (ht : Projects d charge rel t) {v : R}
    (hv : v ∈ d.H) (hf : v ∉ t.leafSet) (ha : d.anchor v ∈ core d t.leafSet) :
    Projects d charge rel (.join t (.leaf v)) := by
  obtain ⟨han, z, hd, hz⟩ := ht
  have hS := anchored_append d han hv ha
  have hA : core d (t.leafSet ∪ {v}) = core d t.leafSet := by
    rw [core_union, core_pendant d hv, union_empty]
  have hh := inventory_pendant_union d hv hf
  refine ⟨by simpa only [JoinTree.leafSet_join, JoinTree.leafSet_leaf] using hS, ?_⟩
  simp only [JoinTree.leafSet_join, JoinTree.leafSet_leaf, hA, hh, profile, COut_join, COut_leaf, add_zero]
  have hb := hcharge _ hS
  rw [hA, hh] at hb
  exact ⟨_, hd.append (append_capacity d han hv hf ha), hadd hb hz⟩

private theorem project_with {d : Layout p C} {charge : RootCharge R C}
    (rel : Rat → Rat → Prop) (hzero : rel 0 0)
    (hadd : ∀ {a b c e}, rel a b → rel c e → rel (a + c) (b + e))
    (hcharge : ∀ S, Anchored d S → rel (charge (core d S) (inventory d S)) (p.card S))
    (t : JoinTree R) (hn : t.leaves.Nodup) (hc : NoCrossProducts p t) :
    (∃ v ∈ d.H, t = .leaf v) ∨ Projects d charge rel t := by
  induction t with
  | leaf v =>
    by_cases hv : v ∈ d.H
    · exact Or.inl ⟨v, hv, rfl⟩
    · refine Or.inr ⟨anchored_singleton d hv, 0, ?_, hzero⟩
      simpa only [JoinTree.leafSet_leaf, core_singleton d hv, inventory_core_singleton d hv, profile]
        using Derives.singleton (d := d) (charge := charge) hv
  | join l r ihl ihr =>
    obtain ⟨hl, hr, _, hdis, he, _, _⟩ := joinChildren (p := p) (T := (.join l r : JoinTree R).leafSet)
      ⟨rfl, hn, hc⟩
    rcases ihl hl.2.1 hl.2.2 with ⟨v, hv, rfl⟩ | hpl <;>
      rcases ihr hr.2.1 hr.2.2 with ⟨w, hw, rfl⟩ | hpr
    · have h := pendant_crossing d hw he
      simp [core_pendant d hv] at h
    · have hnot : v ∉ r.leafSet := by simpa using hdis
      have happ := hpr.append @hadd hcharge hv hnot (pendant_crossing d hv (crossing_symm he))
      exact Or.inr (by simpa only [Projects, JoinTree.leafSet_join, COut_join, COut_leaf,
        zero_add, add_zero, union_comm, profile, Profile.join_comm Profile.leaf] using happ)
    · have hnot : w ∉ l.leafSet := by simpa using hdis
      exact Or.inr (hpl.append @hadd hcharge hw hnot (pendant_crossing d hw he))
    · obtain ⟨hal, zl, hdl, hzl⟩ := hpl
      obtain ⟨har, zr, hdr, hzr⟩ := hpr
      have han := anchored_union d hal har
      have hcore := hdis.mono (core_subset d _) (core_subset d _)
      refine Or.inr ⟨by simpa only [JoinTree.leafSet_join] using han, ?_⟩
      simp only [JoinTree.leafSet_join, core_union, inventory_union d hdis, profile, COut_join]
      have hb := hcharge _ han
      rw [core_union, inventory_union d hdis] at hb
      exact ⟨_, hdl.split hdr hcore (core_crossing d hal har hdis he), hadd (hadd hb hzl) hzr⟩

/-- A concrete subtree is either an implicit pendant terminal or projects to a
    chart derivation no dearer than its concrete root-inclusive cost. -/
theorem project {d : Layout p C} {charge : RootCharge R C}
    (hcharge : ∀ S, Anchored d S → charge (core d S) (inventory d S) ≤ p.card S)
    (t : JoinTree R) (hn : t.leaves.Nodup) (hc : NoCrossProducts p t) :
    (∃ v ∈ d.H, t = .leaf v) ∨
      (Anchored d t.leafSet ∧ ∃ z, Derives d charge (core d t.leafSet)
        (inventory d t.leafSet) (profile t) z ∧ z ≤ COut p t) :=
  project_with (· ≤ ·) le_rfl (fun hab hcd => add_le_add hab hcd) hcharge t hn hc

private theorem project_exact {d : Layout p C} {charge : RootCharge R C}
    (hcharge : ∀ S, Anchored d S → p.card S = charge (core d S) (inventory d S))
    (t : JoinTree R) (hn : t.leaves.Nodup) (hc : NoCrossProducts p t) :
    (∃ v ∈ d.H, t = .leaf v) ∨
      (Anchored d t.leafSet ∧ Derives d charge (core d t.leafSet)
        (inventory d t.leafSet) (profile t) (COut p t)) := by
  rcases project_with Eq rfl (fun hab hcd => congrArg₂ (· + ·) hab hcd)
      (fun S h => (hcharge S h).symm) t hn hc with h | ⟨h, z, hz, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, hz⟩

/-- At the full core every pendant is eligible; the full footprint saturates
    the color capacities. -/
theorem inventory_univ_eq_capacity (d : Layout p C) :
    inventory d univ = capacity d (core d univ) := by
  funext c
  unfold inventory capacity
  congr 1
  ext v
  simp only [mem_colorClass, mem_eligible, mem_univ, true_and, core, mem_sdiff]
  exact ⟨fun h => ⟨h, d.anchor_core v h.1⟩, And.left⟩

/-- Full core coverage and full color inventories force the physical support
    to contain every original vertex. -/
theorem eq_univ_of_full_counts (d : Layout p C) {S : Finset R}
    (hA : core d S = core d univ) (hh : inventory d S = inventory d univ) : S = univ := by
  apply eq_univ_of_forall
  intro v
  by_cases hv : v ∈ d.H
  · have hcount := congrFun hh (d.color v)
    have hsub : colorClass d S (d.color v) ⊆ colorClass d univ (d.color v) := by
      intro w hw
      simpa only [mem_colorClass, mem_univ, true_and] using
        And.intro ((mem_colorClass d).mp hw).1.2 ((mem_colorClass d).mp hw).2
    have heq := eq_of_subset_of_card_le hsub (le_of_eq hcount.symm)
    have hmem : v ∈ colorClass d univ (d.color v) := (mem_colorClass d).mpr ⟨⟨mem_univ _, hv⟩, rfl⟩
    exact colorClass_subset d (heq.symm ▸ hmem)
  · exact core_subset d S (hA.symm ▸ mem_sdiff.mpr ⟨mem_univ v, hv⟩)

omit [DecidableEq C] in
private theorem nonempty_core_not_pendant {d : Layout p C} {S : Finset R} {v : R}
    (hK : (core d S).Nonempty) (hv : v ∈ d.H) : S ≠ {v} := by
  rintro rfl; exact hK.ne_empty (core_pendant d hv)

/-- A root chart bound is a source bound, retaining the exact shape tags. -/
theorem project_full {d : Layout p C} {charge : RootCharge R C}
    (hK : (core d univ).Nonempty)
    (hcharge : ∀ S, Anchored d S → charge (core d S) (inventory d S) ≤ p.card S)
    {t : JoinTree R} (ht : IsValidPlan p t) :
    ∃ z, Derives d charge (core d univ) (inventory d univ) (profile t) z ∧ z ≤ COut p t := by
  rcases project hcharge t ht.1.1 ht.2 with ⟨v, hv, rfl⟩ | ⟨_, z, hz, hle⟩
  · exact (nonempty_core_not_pendant hK hv ht.1.2.symm).elim
  · exact ⟨z, by simpa only [ht.1.2] using hz, hle⟩

/-- Every derivation represents a feasible count vector over a nonempty core. -/
theorem Derives.feasible {d : Layout p C} {charge : RootCharge R C} {A h s z}
    (hd : Derives d charge A h s z) : A.Nonempty ∧ Disjoint A d.H ∧ ∀ c, h c ≤ capacity d A c := by
  induction hd with
  | @singleton v hv => exact ⟨singleton_nonempty _, by simpa using hv, fun _ => Nat.zero_le _⟩
  | @append A h s z c _ hc ih =>
    refine ⟨ih.1, ih.2.1, fun j => ?_⟩
    by_cases hj : c = j
    · subst j
      simpa [bump] using Nat.succ_le_of_lt hc
    · simpa [bump, hj] using ih.2.2 j
  | split _ _ hd _ ihl ihr =>
    refine ⟨ihl.1.mono subset_union_left, disjoint_union_left.mpr ⟨ihl.2.1, ihr.2.1⟩, fun c => ?_⟩
    rw [capacity_union _ hd]
    exact Nat.add_le_add (ihl.2.2 c) (ihr.2.2 c)

/-- Every derivable core is connected in the induced undirected query graph. -/
theorem Derives.core_connected {d : Layout p C} {charge : RootCharge R C} {A h s z}
    (hd : Derives d charge A h s z) :
    ∀ a ∈ A, ∀ b ∈ A,
      Relation.ReflTransGen (fun v w => v ∈ A ∧ w ∈ A ∧ CrossAdj p v w) a b := by
  have hplan : ∃ t, On p A t := by
    induction hd with
    | @singleton v _ => exact ⟨.leaf v, rfl, by simp, trivial⟩
    | append _ _ ih => exact ih
    | split _ _ hdis he ihl ihr =>
      obtain ⟨l, hl⟩ := ihl
      obtain ⟨r, hr⟩ := ihr
      exact ⟨.join l r, glue ⟨rfl, hdis, he, ⟨l, hl⟩, ⟨r, hr⟩⟩ hl hr⟩
  obtain ⟨t, ht⟩ := hplan
  have hconn := connected_support ht.2.1 ht.2.2
  rw [ht.1] at hconn
  intro a ha b hb
  have hreach := (((queryGraph p).induce (↑A : Set R)).reachable_iff_reflTransGen
    ⟨a, ha⟩ ⟨b, hb⟩).mp (hconn.preconnected _ _)
  exact Relation.ReflTransGen.lift Subtype.val (fun x y h => ⟨x.2, y.2, h.2⟩) _ _ hreach

/-- Multipliers are a multiset: equal values at different vertices occupy
    distinct inventory slots. The only truncation is the take after sorting. -/
def sortedMultipliers (q : R → Rat) (S : Finset R) : List Rat :=
  (S.val.map q).sort (· ≤ ·)

def prefixProduct (q : R → Rat) (S : Finset R) (n : Nat) : Rat :=
  ((sortedMultipliers q S).take n).prod

private theorem prefix_prod_le_sublist {xs ys : List Rat}
    (hsub : xs.Sublist ys) (hs : ys.Pairwise (· ≤ ·)) (hn : ∀ a ∈ ys, 0 ≤ a) :
    (ys.take xs.length).prod ≤ xs.prod := by
  induction ys generalizing xs with
  | nil => simp_all
  | cons y ys ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      have hx : x ∈ y :: ys := hsub.subset (by simp)
      have hyx : y ≤ x := by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact le_rfl
        · exact List.rel_of_pairwise_cons hs hx
      have htail : xs.Sublist ys := by
        cases hsub with
        | cons _ h => exact (List.sublist_cons_self _ _).trans h
        | cons_cons _ h => exact h
      have hp := ih htail hs.tail (fun a ha => hn a (List.mem_cons_of_mem _ ha))
      have hprod : 0 ≤ (ys.take xs.length).prod :=
        List.prod_nonneg (fun a ha => hn a (List.mem_cons_of_mem _ ((List.take_sublist _ _).subset ha)))
      simpa only [List.length_cons, List.take_succ_cons, List.prod_cons] using
        mul_le_mul hyx hp hprod (hn x hx)

omit [Fintype R] [DecidableEq R] in
private theorem sortedMultipliers_mem {q : R → Rat} {S : Finset R} {a : Rat} :
    a ∈ sortedMultipliers q S ↔ ∃ v ∈ S, q v = a := by
  simp [sortedMultipliers, Multiset.mem_map]

omit [Fintype R] [DecidableEq R] in
/-- A cardinality-sized subset cannot have smaller product than the same
    number of the least eligible nonnegative multipliers. -/
theorem prefixProduct_le {q : R → Rat} {S T : Finset R} (hST : S ⊆ T)
    (hq : ∀ v ∈ T, 0 ≤ q v) : prefixProduct q T S.card ≤ ∏ v ∈ S, q v := by
  have hsub : (sortedMultipliers q S).Sublist (sortedMultipliers q T) := by
    apply List.sublist_of_subperm_of_pairwise (r := fun a b : Rat => a ≤ b)
    · rw [← Multiset.coe_le]
      simpa [sortedMultipliers] using Multiset.map_le_map (f := q) (val_le_iff.mpr hST)
    · exact Multiset.pairwise_sort _ _
    · exact Multiset.pairwise_sort _ _
  have hlen : (sortedMultipliers q S).length = S.card := by simp [sortedMultipliers]
  have hprod : (sortedMultipliers q S).prod = ∏ v ∈ S, q v := by
    rw [prod_eq_multiset_prod, ← Multiset.prod_coe (sortedMultipliers q S)]
    simp [sortedMultipliers]
  have hnon : ∀ a ∈ sortedMultipliers q T, 0 ≤ a := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := sortedMultipliers_mem.mp ha
    exact hq v hv
  simpa only [hlen, hprod, prefixProduct] using
    prefix_prod_le_sublist hsub (Multiset.pairwise_sort _ _) hnon

omit [Fintype R] [DecidableEq R] in
private theorem prefixProduct_eq_pow {q : R → Rat} {S : Finset R} {x : Rat}
    {n : Nat} (hn : n ≤ S.card) (hq : ∀ v ∈ S, q v = x) :
    prefixProduct q S n = x ^ n := by
  unfold prefixProduct
  rw [← List.prod_replicate]; congr 1
  refine List.eq_replicate_iff.mpr ⟨by simp [sortedMultipliers, Nat.min_eq_left hn], ?_⟩
  intro a ha
  obtain ⟨v, hv, rfl⟩ := sortedMultipliers_mem.mp ((List.take_sublist _ _).subset ha)
  exact hq v hv

def rawProduct (d : Layout p C) (P : Finset R → Rat) (q : R → Rat) (S : Finset R) : Rat :=
  P (core d S) * ∏ v ∈ S ∩ d.H, q v

/-- The unordered anchor pair which contributes a pendant’s edge factor. -/
def anchorEdge (d : Layout p C) (v : R) : Finset R := {v, d.anchor v}

omit [DecidableEq C] in
private theorem anchorEdge_injOn (d : Layout p C) : Set.InjOn (anchorEdge d) ↑d.H := by
  intro v hv w hw he
  have hmem : v ∈ anchorEdge d w := by rw [← he]; simp [anchorEdge]
  rcases (by simpa [anchorEdge] using hmem : v = w ∨ v = d.anchor w) with h | h
  · exact h
  · exact False.elim (d.anchor_core w hw (h ▸ hv))

omit [DecidableEq C] in
private theorem edgesIn_decompose (d : Layout p C) {E : Finset (Finset R)}
    (hE : ∀ e, e ∈ E ↔ EdgeWithin p univ e) {S : Finset R} (hS : Anchored d S) :
    edgesIn E S = edgesIn E (core d S) ∪ (S ∩ d.H).image (anchorEdge d) := by
  ext e
  constructor
  · intro he
    obtain ⟨heE, heS⟩ := mem_filter.mp he
    obtain ⟨v, _, w, _, _, hvw, rfl⟩ := (hE e).mp heE
    have hvS : v ∈ S := heS (by simp)
    have hwS : w ∈ S := heS (by simp)
    by_cases hv : v ∈ d.H
    · apply mem_union_right
      refine mem_image.mpr ⟨v, mem_inter.mpr ⟨hvS, hv⟩, ?_⟩
      rw [anchorEdge, ← (d.pendant v hv w).mp hvw]
    by_cases hw : w ∈ d.H
    · apply mem_union_right
      refine mem_image.mpr ⟨w, mem_inter.mpr ⟨hwS, hw⟩, ?_⟩
      rw [anchorEdge, ← (d.pendant w hw v).mp hvw.symm, pair_comm]
    · apply mem_union_left
      refine mem_filter.mpr ⟨heE, ?_⟩
      exact insert_subset (mem_sdiff.mpr ⟨hvS, hv⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hwS, hw⟩))
  · intro he
    rcases mem_union.mp he with he | he
    · exact edgesIn_mono (core_subset d S) he
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp he
      obtain ⟨hvS, hvH⟩ := mem_inter.mp hv
      have hva : d.anchor v ∈ S := core_subset d S (hS v hvS hvH)
      have hne : v ≠ d.anchor v := fun h => d.anchor_core v hvH (h ▸ hvH)
      exact mem_filter.mpr ⟨(hE _).mpr ⟨v, mem_univ _, d.anchor v, mem_univ _, hne,
        (d.pendant v hvH _).mpr rfl, rfl⟩, insert_subset hvS (singleton_subset_iff.mpr hva)⟩

omit [DecidableEq C] in
private theorem disjoint_core_pendant_edges (d : Layout p C) (E : Finset (Finset R)) (S : Finset R) :
    Disjoint (edgesIn E (core d S)) ((S ∩ d.H).image (anchorEdge d)) := by
  refine disjoint_left.mpr fun e heK heH => ?_
  obtain ⟨v, hv, rfl⟩ := mem_image.mp heH
  have hvK : v ∈ core d S := (mem_filter.mp heK).2 (by simp [anchorEdge])
  exact (mem_sdiff.mp hvK).2 (mem_inter.mp hv).2

omit [DecidableEq C] in
/-- The usual vertex-times-induced-edge product factors as the core product
    and one independent append multiplier for each selected pendant. -/
theorem induced_product_factor (d : Layout p C) {E : Finset (Finset R)}
    (hE : ∀ e, e ∈ E ↔ EdgeWithin p univ e)
    (base : R → Rat) (factor : Finset R → Rat) {S : Finset R} (hS : Anchored d S) :
    (∏ v ∈ S, base v) * (∏ e ∈ edgesIn E S, factor e) =
      rawProduct d (fun A => (∏ v ∈ A, base v) * (∏ e ∈ edgesIn E A, factor e))
        (fun v => base v * factor (anchorEdge d v)) S := by
  have hvertex : (∏ v ∈ S, base v) = (∏ v ∈ core d S, base v) * ∏ v ∈ S ∩ d.H, base v := by
    unfold core
    rw [← prod_union (disjoint_sdiff_inter S d.H)]
    simp [sdiff_union_inter]
  have hinj : Set.InjOn (anchorEdge d) ↑(S ∩ d.H) :=
    (anchorEdge_injOn d).mono fun _ hv => (mem_inter.mp hv).2
  rw [hvertex, edgesIn_decompose d hE hS, prod_union (disjoint_core_pendant_edges d E S),
    prod_image hinj, rawProduct, prod_mul_distrib, mul_mul_mul_comm]

variable [Fintype C]

/-- The floor is applied once, after multiplying the core and all colors. -/
def relaxedCharge (d : Layout p C) (P : Finset R → Rat) (q : R → Rat) (floor : Rat) :
    RootCharge R C := fun A h =>
  max floor (P A * ∏ c : C, prefixProduct q (eligible d A c) (h c))

def homogeneousCharge (P : Finset R → Rat) (qcolor : C → Rat) (floor : Rat) :
    RootCharge R C := fun A h => max floor (P A * ∏ c : C, qcolor c ^ h c)

/-- Floor monotonicity transfers the per-color prefix bounds to the full root charge. -/
theorem relaxedCharge_le (d : Layout p C) (P : Finset R → Rat) (q : R → Rat) (floor : Rat)
    (hP : ∀ A, 0 ≤ P A) (hq : ∀ v ∈ d.H, 0 ≤ q v)
    {S : Finset R} (hS : Anchored d S) :
    relaxedCharge d P q floor (core d S) (inventory d S) ≤ max floor (rawProduct d P q S) := by
  unfold relaxedCharge rawProduct
  apply max_le_max_left
  apply mul_le_mul_of_nonneg_left _ (hP _)
  rw [← prod_fiberwise (S ∩ d.H) d.color q]
  apply prod_le_prod₀
  · intro c _
    apply List.prod_nonneg
    intro a ha
    obtain ⟨v, hv, rfl⟩ := sortedMultipliers_mem.mp ((List.take_sublist _ _).subset ha)
    exact hq v ((mem_eligible d).mp hv).1.1
  · intro c _
    exact prefixProduct_le (eligible_subset_of_anchored d hS c)
      (fun v hv => hq v ((mem_eligible d).mp hv).1.1)

/-- Homogeneity gives exact root charges without requiring equal anchors. -/
theorem homogeneousCharge_eq (d : Layout p C) (P : Finset R → Rat) (q : R → Rat)
    (qc : C → Rat) (floor : Rat) (hq : ∀ v ∈ d.H, q v = qc (d.color v)) (S : Finset R) :
    homogeneousCharge P qc floor (core d S) (inventory d S) = max floor (rawProduct d P q S) := by
  unfold homogeneousCharge rawProduct
  congr 2
  exact prod_fiber_powers (S ∩ d.H) d.color q qc (fun v hv => hq v (mem_inter.mp hv).2)

/-- At feasible counts, sorting gives the same charge as color powers when
    all eligible members of a color have exactly equal multipliers. -/
theorem relaxedCharge_eq_homogeneous (d : Layout p C) (P : Finset R → Rat) (q : R → Rat)
    (qc : C → Rat) (floor : Rat) (hq : ∀ v ∈ d.H, q v = qc (d.color v))
    {A : Finset R} {h : C → Nat} (hcap : ∀ c, h c ≤ capacity d A c) :
    relaxedCharge d P q floor A h = homogeneousCharge P qc floor A h := by
  unfold relaxedCharge homogeneousCharge
  congr 2
  apply prod_congr rfl
  intro c _
  apply prefixProduct_eq_pow (hcap c)
  intro v hv
  obtain ⟨⟨hvH, hvc⟩, _⟩ := (mem_eligible d).mp hv
  rw [hq v hvH, hvc]

/-- Factorized oracle contract; `q v` is the append multiplier of `v`, namely
    its base cardinality times the selectivity of its unique anchor edge. `P`
    contains the core vertex and core edge factors. -/
def HasProductCard (d : Layout p C) (P : Finset R → Rat) (q : R → Rat) (floor : Rat) : Prop :=
  ∀ S, Anchored d S → p.card S = max floor (rawProduct d P q S)

omit [DecidableEq C] [Fintype C] in
/-- A floor on an ordinary vertex-times-edge oracle supplies the factorized
    contract used by both the relaxed and the exact chart. -/
theorem hasProductCard_of_induced (d : Layout p C) {E : Finset (Finset R)}
    (hE : ∀ e, e ∈ E ↔ EdgeWithin p univ e)
    (base : R → Rat) (factor : Finset R → Rat) (floor : Rat)
    (hcard : ∀ S, p.card S = max floor
      ((∏ v ∈ S, base v) * (∏ e ∈ edgesIn E S, factor e))) :
    HasProductCard d
      (fun A => (∏ v ∈ A, base v) * (∏ e ∈ edgesIn E A, factor e))
      (fun v => base v * factor (anchorEdge d v)) floor := by
  intro S hs
  rw [hcard S, induced_product_factor d hE base factor hs]

section ProductChart

variable {d : Layout p C} {P : Finset R → Rat} {q : R → Rat} {floor : Rat} {qc : C → Rat}

private theorem HasProductCard.relaxed_bound (hcard : HasProductCard d P q floor)
    (hP : ∀ A, 0 ≤ P A) (hq : ∀ v ∈ d.H, 0 ≤ q v) (S : Finset R) (hs : Anchored d S) :
    relaxedCharge d P q floor (core d S) (inventory d S) ≤ p.card S :=
  (hcard S hs).symm ▸ relaxedCharge_le d P q floor hP hq hs

/-- Project to a quotient bin or to the zero-cost pendant singleton terminal. -/
theorem relaxed_on_admissible (hcard : HasProductCard d P q floor)
    (hP : ∀ A, 0 ≤ P A) (hq : ∀ v ∈ d.H, 0 ≤ q v)
    {S : Finset R} {t : JoinTree R} (ht : On p S t) :
    (∃ v ∈ d.H, S = {v} ∧ t = .leaf v ∧ COut p t = 0) ∨
      (∃ z, Derives d (relaxedCharge d P q floor) (core d S) (inventory d S) (profile t) z ∧
        z ≤ COut p t) := by
  rcases project (hcard.relaxed_bound hP hq) t ht.2.1 ht.2.2 with ⟨v, hv, rfl⟩ | ⟨_, z, hz, hle⟩
  · exact Or.inl ⟨v, hv, ht.1.symm.trans (JoinTree.leafSet_leaf v), rfl, rfl⟩
  · exact Or.inr ⟨z, by simpa only [ht.1] using hz, hle⟩

/-- Lower certificate for all quotient derivations in one observable bin.
    The observer may retain the whole profile, cap cherries, or keep only bushiness. -/
def BinLower {Tag : Type*} (d : Layout p C) (charge : RootCharge R C)
    (A : Finset R) (h : C → Nat) (observe : Profile → Tag) (tag : Tag) (b : Rat) : Prop :=
  ∀ s z, observe s = tag → Derives d charge A h s z → b ≤ z

/-- A bin bound certifies every admitted source plan on its physical support.
    Pendant-only singleton subproblems must instead check the terminal cost zero. -/
theorem relaxed_on_bin_lower (hcard : HasProductCard d P q floor)
    (hP : ∀ A, 0 ≤ P A) (hq : ∀ v ∈ d.H, 0 ≤ q v)
    {S : Finset R} {Tag : Type*} (observe : Profile → Tag) {tag : Tag} {b : Rat}
    (bin : BinLower d (relaxedCharge d P q floor) (core d S) (inventory d S) observe tag b)
    (terminal : ∀ v ∈ d.H, S = {v} → observe Profile.leaf = tag → b ≤ 0) :
    RestrictedLower p S (fun t => observe (profile t) = tag) b := by
  intro t ht hs
  rcases relaxed_on_admissible hcard hP hq ht with ⟨v, hv, hS, rfl, hc⟩ | ⟨z, hz, hle⟩
  · exact hc.symm ▸ terminal v hv hS hs
  · exact (bin _ _ hs hz).trans hle

/-- A nonempty core excludes the pendant-only terminal, so only the bin
    certificate is needed on such supports. -/
theorem relaxed_on_core_bin_lower (hcard : HasProductCard d P q floor)
    (hP : ∀ A, 0 ≤ P A) (hq : ∀ v ∈ d.H, 0 ≤ q v)
    {S : Finset R} (hA : (core d S).Nonempty) {Tag : Type*} (observe : Profile → Tag) {tag : Tag} {b : Rat}
    (bin : BinLower d (relaxedCharge d P q floor) (core d S) (inventory d S) observe tag b) :
    RestrictedLower p S (fun t => observe (profile t) = tag) b := by
  exact relaxed_on_bin_lower hcard hP hq observe bin fun v hv hS _ =>
    (nonempty_core_not_pendant hA hv hS).elim

/-- The heterogeneous chart is admissible at the full, saturated footprint. -/
theorem relaxed_full_admissible (hK : (core d univ).Nonempty) (hcard : HasProductCard d P q floor)
    (hP : ∀ A, 0 ≤ P A) (hq : ∀ v ∈ d.H, 0 ≤ q v)
    {t : JoinTree R} (ht : IsValidPlan p t) :
    ∃ z, Derives d (relaxedCharge d P q floor) (core d univ) (inventory d univ) (profile t) z ∧
      z ≤ COut p t :=
  project_full hK (hcard.relaxed_bound hP hq) ht

private theorem exact_relaxed_charge (hcard : HasProductCard d P q floor)
    (hq : ∀ v ∈ d.H, q v = qc (d.color v)) :
    ∀ S, Anchored d S → p.card S = relaxedCharge d P q floor (core d S) (inventory d S) := by
  intro S hs
  rw [relaxedCharge_eq_homogeneous d P q qc floor hq (inventory_le_capacity d hs),
    homogeneousCharge_eq d P q qc floor hq, hcard S hs]

/-- The homogeneous chart has exactly the attainable costs and tags of the
    concrete support family, not just its minimum. -/
theorem homogeneous_footprint_exact
    (hcard : HasProductCard d P q floor) (hq : ∀ v ∈ d.H, q v = qc (d.color v))
    {A : Finset R} (hA : A.Nonempty) {h : C → Nat} {s : Profile} {z : Rat} :
    Derives d (relaxedCharge d P q floor) A h s z ↔
      ∃ t, Realises d A h t ∧ profile t = s ∧ COut p t = z := by
  refine ⟨Derives.lift_with_charge (exact_relaxed_charge hcard hq), ?_⟩
  rintro ⟨t, ⟨htA, hth, _, htn, htc⟩, hts, htz⟩
  rcases project_exact (exact_relaxed_charge hcard hq) t htn htc with ⟨v, hv, rfl⟩ | ⟨_, hd⟩
  · exact (nonempty_core_not_pendant (htA.symm ▸ hA) hv rfl).elim
  · simpa only [htA, hth, hts, htz] using hd

/-- Full homogeneous derivations lift to source plans using each input exactly once. -/
theorem homogeneous_full_exact (hK : (core d univ).Nonempty) (hcard : HasProductCard d P q floor)
    (hq : ∀ v ∈ d.H, q v = qc (d.color v)) {s : Profile} {z : Rat} :
    Derives d (relaxedCharge d P q floor) (core d univ) (inventory d univ) s z ↔
      ∃ t, IsValidPlan p t ∧ profile t = s ∧ COut p t = z := by
  rw [homogeneous_footprint_exact hcard hq hK]
  constructor
  · rintro ⟨t, ⟨htA, hth, _, htn, htc⟩, hts, htz⟩
    exact ⟨t, ⟨⟨htn, eq_univ_of_full_counts d htA hth⟩, htc⟩, hts, htz⟩
  · rintro ⟨t, ht, hts, htz⟩
    have han : Anchored d t.leafSet := by
      rw [ht.1.2]
      exact fun v _ hv => mem_sdiff.mpr ⟨mem_univ _, d.anchor_core v hv⟩
    exact ⟨t, ⟨congrArg (core d) ht.1.2, congrArg (inventory d) ht.1.2, han, ht.1.1, ht.2⟩, hts, htz⟩

/-- Taking the minimum of the homogeneous full chart is exact for `COut`. -/
theorem homogeneous_optimum_iff (hK : (core d univ).Nonempty) (hcard : HasProductCard d P q floor)
    (hq : ∀ v ∈ d.H, q v = qc (d.color v)) (z : Rat) :
    ((∃ s, Derives d (relaxedCharge d P q floor) (core d univ) (inventory d univ) s z) ∧
      (∀ s w, Derives d (relaxedCharge d P q floor) (core d univ) (inventory d univ) s w → z ≤ w)) ↔
      IsOptimumValue p z := by
  constructor
  · rintro ⟨⟨s, hs⟩, hmin⟩
    obtain ⟨t, ht, _, hz⟩ := (homogeneous_full_exact hK hcard hq).mp hs
    refine ⟨⟨t, ht, hz⟩, fun t ht => ?_⟩
    exact hmin (profile t) (COut p t) ((homogeneous_full_exact hK hcard hq).mpr ⟨t, ht, rfl, rfl⟩)
  · rintro ⟨⟨t, ht, htz⟩, hmin⟩
    refine ⟨⟨profile t, (homogeneous_full_exact hK hcard hq).mpr ⟨t, ht, rfl, htz⟩⟩, ?_⟩
    intro s w hw
    obtain ⟨v, hv, _, hvw⟩ := (homogeneous_full_exact hK hcard hq).mp hw
    exact hvw ▸ hmin v hv

/-- Sort vertices, not just multipliers: equal weights still occupy distinct slots.
    Each color uses the same tie order at every footprint. -/
noncomputable def sortedPendants (d : Layout p C) (q : R → Rat) (c : C) : List R :=
  (colorClass d univ c).toList.mergeSort fun u v => decide (q u ≤ q v)

def UsesPrefixes (d : Layout p C) (q : R → Rat) (S : Finset R) (h : C → Nat) : Prop :=
  ∀ c, colorClass d S c = ((sortedPendants d q c).take (h c)).toFinset

omit [Fintype C] in
private theorem sortedPendants_nodup (d : Layout p C) (q : R → Rat) (c : C) :
    (sortedPendants d q c).Nodup :=
  List.nodup_mergeSort.mpr (nodup_toList _)

omit [Fintype C] in
private theorem colorClass_union (d : Layout p C) (S T : Finset R) (c : C) :
    colorClass d (S ∪ T) c = colorClass d S c ∪ colorClass d T c := by
  simp only [colorClass, union_inter_distrib_right, filter_union]

variable (hpa : ∀ u ∈ d.H, ∀ v ∈ d.H, d.color u = d.color v → d.anchor u = d.anchor v)
include hpa

omit [Fintype C] in
private theorem eligible_eq_full {A : Finset R} {c : C} (hc : 0 < capacity d A c) :
    eligible d A c = colorClass d univ c := by
  obtain ⟨u, hu⟩ := card_pos.mp hc
  obtain ⟨⟨huH, huc⟩, hua⟩ := (mem_eligible d).mp hu
  ext v
  simp only [mem_eligible, mem_colorClass, mem_univ, true_and, and_iff_left_iff_imp]
  rintro ⟨hvH, hvc⟩
  exact hpa u huH v hvH (huc.trans hvc.symm) ▸ hua

omit [Fintype C] in
private theorem separated_counts {S T : Finset R} (hs : Anchored d S) (ht : Anchored d T)
    (hd : Disjoint (core d S) (core d T)) (c : C) :
    inventory d S c = 0 ∨ inventory d T c = 0 := by
  by_contra! h
  obtain ⟨u, hu⟩ := card_pos.mp (Nat.pos_of_ne_zero h.1)
  obtain ⟨v, hv⟩ := card_pos.mp (Nat.pos_of_ne_zero h.2)
  obtain ⟨⟨huS, huH⟩, huc⟩ := (mem_colorClass d).mp hu
  obtain ⟨⟨hvT, hvH⟩, hvc⟩ := (mem_colorClass d).mp hv
  have ha := hpa u huH v hvH (huc.trans hvc.symm)
  exact disjoint_left.mp hd (hs u huS huH) (ha.symm ▸ ht v hvT hvH)

omit [Fintype C] in
private theorem UsesPrefixes.next {A S : Finset R} {h : C → Nat} {c : C}
    (hp : UsesPrefixes d q S h) (hc : h c < capacity d A c) :
    ∃ v, v ∉ S ∧ v ∈ d.H ∧ d.color v = c ∧ d.anchor v ∈ A ∧
      UsesPrefixes d q (S ∪ {v}) (bump h c) := by
  have he := eligible_eq_full hpa ((Nat.zero_le _).trans_lt hc)
  have hn : h c < (sortedPendants d q c).length := by
    simpa [capacity, he, sortedPendants] using hc
  let v := (sortedPendants d q c)[h c]
  have hv : v ∈ sortedPendants d q c := List.getElem_mem hn
  rw [sortedPendants, List.mem_mergeSort, mem_toList, ← he] at hv
  obtain ⟨⟨hvH, hvc⟩, hva⟩ := (mem_eligible d).mp hv
  have hf : v ∉ S := by
    intro hvS
    have hmem := (mem_colorClass d).mpr ⟨⟨hvS, hvH⟩, hvc⟩
    rw [hp c, List.mem_toFinset] at hmem
    obtain ⟨j, hj, hjv⟩ := List.mem_take_iff_getElem.mp hmem
    exact (Nat.ne_of_lt (lt_min_iff.mp hj).1) ((sortedPendants_nodup d q c).getElem_inj_iff.mp hjv)
  refine ⟨v, hf, hvH, hvc, hva, fun j => ?_⟩
  rw [colorClass_union, hp j]
  have hvj : colorClass d {v} j = if c = j then {v} else ∅ := by
    simp [colorClass, singleton_inter_of_mem hvH, filter_singleton, hvc]
  rw [hvj]
  by_cases hj : c = j
  · subst j
    rw [show bump h c c = h c + 1 by simp [bump], List.take_succ_eq_append_getElem hn,
      List.toFinset_append]
    simp [v]
  · simp [bump, hj]

private theorem Realises.prefix_charge {A h t} (ht : Realises d A h t)
    (hcard : HasProductCard d P q floor) (hp : UsesPrefixes d q t.leafSet h) :
    p.card t.leafSet = relaxedCharge d P q floor A h := by
  rw [hcard _ ht.2.2.1]
  unfold relaxedCharge rawProduct
  rw [ht.1, ← prod_fiberwise (t.leafSet ∩ d.H) d.color q]
  congr 2
  apply prod_congr rfl
  intro c _
  change (∏ v ∈ colorClass d t.leafSet c, q v) = prefixProduct q (eligible d A c) (h c)
  rw [hp c, sortedPendants, prod_sorted_prefix]
  by_cases hc : h c = 0
  · simp [hc, prefixProduct]
  · have hcap := inventory_le_capacity d ht.2.2.1 c
    rw [ht.1, ht.2.1] at hcap
    rw [eligible_eq_full hpa ((Nat.pos_of_ne_zero hc).trans_le hcap)]
    rfl

/-- When color determines anchor, the chart cost is attained using the global
    sorted prefix of every color. A split cannot divide a color between its
    children; an append therefore extends exactly one such prefix. -/
theorem per_anchor_prefix_lift (hcard : HasProductCard d P q floor) {A h s z}
    (hd : Derives d (relaxedCharge d P q floor) A h s z) :
    ∃ t, Realises d A h t ∧ profile t = s ∧ COut p t = z ∧ UsesPrefixes d q t.leafSet h := by
  induction hd with
  | @singleton v hv =>
    refine ⟨.leaf v, ⟨core_singleton d hv, inventory_core_singleton d hv,
      anchored_singleton d hv, by simp, trivial⟩, rfl, rfl, fun c => ?_⟩
    simp [colorClass, singleton_inter_of_notMem hv]
  | append _ hc ih =>
    obtain ⟨t, ht, hst, hzt, hp⟩ := ih
    obtain ⟨v, hfv, hv, hvc, hva, hpj⟩ := hp.next hpa hc
    have htj := ht.append hv hfv hva
    rw [hvc] at htj
    rw [← JoinTree.leafSet_leaf v, ← JoinTree.leafSet_join] at hpj
    refine ⟨.join t (.leaf v), htj, by simp [profile, hst], ?_, hpj⟩
    simp only [COut, htj.prefix_charge hpa hcard hpj, hzt, add_zero]
  | @split A B h k s t z w _ _ hd he ihl ihr =>
    obtain ⟨l, hl, hsl, hzl, hpl⟩ := ihl
    obtain ⟨r, hr, hsr, hzr, hpr⟩ := ihr
    have htj := hl.join hr hd he
    have hpj : UsesPrefixes d q (JoinTree.join l r).leafSet (fun c => h c + k c) := by
      intro c
      have hzero := separated_counts hpa hl.2.2.1 hr.2.2.1 (by rwa [hl.1, hr.1]) c
      rw [hl.2.1, hr.2.1] at hzero
      rw [JoinTree.leafSet_join, colorClass_union, hpl c, hpr c]
      rcases hzero with h0 | h0 <;> simp [h0]
    exact ⟨.join l r, htj, by simp [profile, hsl, hsr],
      by simp only [COut, htj.prefix_charge hpa hcard hpj, hzl, hzr], hpj⟩

theorem per_anchor_footprint_lift (hcard : HasProductCard d P q floor) {A h s z}
    (hd : Derives d (relaxedCharge d P q floor) A h s z) :
    ∃ t, Realises d A h t ∧ profile t = s ∧ COut p t = z := by
  obtain ⟨t, ht, hs, hz, _⟩ := per_anchor_prefix_lift hpa hcard hd
  exact ⟨t, ht, hs, hz⟩

theorem per_anchor_full_lift (hcard : HasProductCard d P q floor) {s z}
    (hd : Derives d (relaxedCharge d P q floor) (core d univ) (inventory d univ) s z) :
    ∃ t, IsValidPlan p t ∧ profile t = s ∧ COut p t = z := by
  obtain ⟨t, ⟨htA, hth, _, htn, htc⟩, hts, htz⟩ := per_anchor_footprint_lift hpa hcard hd
  exact ⟨t, ⟨⟨htn, eq_univ_of_full_counts d htA hth⟩, htc⟩, hts, htz⟩

/-- Projection can lower a concrete cost, but not below the minimum in its own
    profile bin: every projected cost lifts to a concrete witness in that bin. -/
theorem per_anchor_bin_optimum_iff (hcard : HasProductCard d P q floor)
    (hP : ∀ A, 0 ≤ P A) (hq : ∀ v ∈ d.H, 0 ≤ q v)
    {Tag : Type*} (observe : Profile → Tag) (tag : Tag) (z : Rat) :
    ((∃ s, observe s = tag ∧
        Derives d (relaxedCharge d P q floor) (core d univ) (inventory d univ) s z) ∧
      BinLower d (relaxedCharge d P q floor) (core d univ) (inventory d univ) observe tag z) ↔
    ((∃ t, IsValidPlan p t ∧ observe (profile t) = tag ∧ COut p t = z) ∧
      ∀ t, IsValidPlan p t → observe (profile t) = tag → z ≤ COut p t) := by
  constructor
  · rintro ⟨⟨s, hs, hd⟩, hmin⟩
    obtain ⟨t, ht, hts, htz⟩ := per_anchor_full_lift hpa hcard hd
    refine ⟨⟨t, ht, hts.symm ▸ hs, htz⟩, fun v hv hvs => ?_⟩
    obtain ⟨w, hw, hle⟩ := relaxed_full_admissible hd.feasible.1 hcard hP hq hv
    exact (hmin _ _ hvs hw).trans hle
  · rintro ⟨⟨t, ht, hs, htz⟩, hmin⟩
    have hK : (core d univ).Nonempty := by
      obtain ⟨v, _⟩ := leafSet_nonempty t
      by_cases hv : v ∈ d.H
      · exact ⟨_, mem_sdiff.mpr ⟨mem_univ _, d.anchor_core v hv⟩⟩
      · exact ⟨v, mem_sdiff.mpr ⟨mem_univ _, hv⟩⟩
    have hlower : BinLower d (relaxedCharge d P q floor) (core d univ) (inventory d univ)
        observe tag z := by
      intro s w htag hw
      obtain ⟨v, hv, hvs, hvw⟩ := per_anchor_full_lift hpa hcard hw
      exact hvw ▸ hmin v hv (hvs.symm ▸ htag)
    obtain ⟨w, hw, hle⟩ := relaxed_full_admissible hK hcard hP hq ht
    have hwz := le_antisymm (hle.trans_eq htz) (hlower _ _ hs hw)
    exact ⟨⟨_, hs, hwz ▸ hw⟩, hlower⟩

/-- The single-bin instance gives the unrestricted optimum, with no shape constraint. -/
theorem per_anchor_optimum_iff (hcard : HasProductCard d P q floor)
    (hP : ∀ A, 0 ≤ P A) (hq : ∀ v ∈ d.H, 0 ≤ q v) (z : Rat) :
    ((∃ s, Derives d (relaxedCharge d P q floor) (core d univ) (inventory d univ) s z) ∧
      (∀ s w, Derives d (relaxedCharge d P q floor) (core d univ) (inventory d univ) s w → z ≤ w)) ↔
      IsOptimumValue p z := by
  simpa [BinLower, IsOptimumValue] using
    per_anchor_bin_optimum_iff hpa hcard hP hq (fun _ => ()) () z

end ProductChart

/-- The residual strict cap after reserving lower bounds for the root and sister. -/
def residual (cap rootLower sisterLower : Rat) : Rat := cap - rootLower - sisterLower

theorem child_lt_residual {cap rootLower sisterLower root sister child : Rat}
    (hroot : rootLower ≤ root) (hsister : sisterLower ≤ sister)
    (himproves : root + sister + child < cap) : child < residual cap rootLower sisterLower := by
  unfold residual
  linarith

/-- Sending only the maximum incoming cap along an outgoing arc gives exactly
    the same maximum as sending all incoming caps separately. -/
theorem residual_max {incoming : Finset Rat} (hne : incoming.Nonempty) (rootLower sisterLower : Rat) :
    residual (incoming.max' hne) rootLower sisterLower =
      (incoming.image (fun cap => residual cap rootLower sisterLower)).max' (hne.image _) := by
  exact (show Monotone (fun cap => residual cap rootLower sisterLower) from
    fun _ _ hab => sub_le_sub_right (sub_le_sub_right hab _) _).map_finset_max' hne

/-- A strict comparison against some incoming cap is exactly a comparison
    against their maximum; equality is not an improvement. -/
theorem lt_max_cap_iff {incoming : Finset Rat} (hne : incoming.Nonempty) (z : Rat) :
    z < incoming.max' hne ↔ ∃ b ∈ incoming, z < b := by
  constructor
  · exact fun hz => ⟨incoming.max' hne, max'_mem _ _, hz⟩
  · rintro ⟨b, hb, hz⟩
    exact hz.trans_le (le_max' _ _ hb)

/-- Merging incoming residuals by maximum never prunes a strictly improving
    original context, regardless of other, tighter incoming bounds. -/
theorem improving_child_lt_max_cap {incoming : Finset Rat} (hne : incoming.Nonempty)
    {cap rootLower sisterLower root sister child : Rat}
    (hmem : residual cap rootLower sisterLower ∈ incoming)
    (hroot : rootLower ≤ root) (hsister : sisterLower ≤ sister)
    (himproves : root + sister + child < cap) : child < incoming.max' hne :=
  (lt_max_cap_iff hne child).mpr ⟨_, hmem, child_lt_residual hroot hsister himproves⟩

end JoinOrder.LeafQuotient
