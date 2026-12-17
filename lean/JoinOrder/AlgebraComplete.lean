import JoinOrder.Spine
import JoinOrder.Contraction

/-! Multiplicative tree cardinalities, anchor exchanges, and expanding kernels. -/

namespace JoinOrder.AlgebraComplete

open QueryGraph JoinTree Spine

variable {Rel : Type*} [Fintype Rel] [DecidableEq Rel] {p : Problem Rel}
  {S X K : Finset Rel} {u v : Rel}

abbrev Connected (p : Problem Rel) (S : Finset Rel) :=
  ((queryGraph p).induce (S : Set Rel)).Connected

private theorem connected_on {t : JoinTree Rel} (h : On p S t) : Connected p S := by
  rw [← h.1]
  exact connected_support h.2.1 h.2.2

private theorem crosses (h : Connected p S) (hx : X.Nonempty) (hs : X ⊂ S) :
    ∃ x ∈ X, ∃ y ∈ S, y ∉ X ∧ (queryGraph p).Adj x y := by
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, hy, hn⟩ := Finset.exists_of_ssubset hs
  obtain ⟨w⟩ := h ⟨x, hs.1 hx⟩ ⟨y, hy⟩
  by_contra! hno
  have stay : ∀ {a b : (S : Set Rel)}, ((queryGraph p).induce (S : Set Rel)).Walk a b →
      a.val ∈ X → b.val ∈ X := by
    intro a b path
    induction path with
    | nil => exact id
    | @cons a b c e _ ih =>
      intro ha
      exact ih (by_contra fun hb => hno a ha b b.property hb e)
  exact hn (stay w hx)

private theorem grow (h : Connected p S) (hu : u ∈ S) (P : Finset Rel → Prop)
    (base : P {u}) (step : ∀ {A : Finset Rel} {x y : Rel}, P A → Connected p A →
      x ∈ A → y ∉ A → (queryGraph p).Adj x y → P (insert y A)) : P S := by
  suffices aux : ∀ n : Nat, ∀ A : Finset Rel, S.card - A.card ≤ n → A ⊆ S → A.Nonempty →
      Connected p A → P A → P S by
    exact aux _ {u} le_rfl (Finset.singleton_subset_iff.mpr hu) (by simp) (connected_on
      (show On p {u} (.leaf u) from ⟨rfl, by simp, trivial⟩)) base
  intro n
  induction n with
  | zero =>
    intro A hn hsub _ _ hp
    rwa [← Finset.eq_of_subset_of_card_le hsub (by omega)]
  | succ n ih =>
    intro A hn hsub hne hc hp
    by_cases he : A = S
    · exact he ▸ hp
    obtain ⟨x, hx, y, hy, hny, hadj⟩ := crosses h hne (lt_of_le_of_ne hsub he)
    have hcy := connected_on (show On p {y} (.leaf y) from ⟨rfl, by simp, trivial⟩)
    refine ih (insert y A) (by rw [Finset.card_insert_of_notMem hny]; omega)
      (Finset.insert_subset_iff.mpr ⟨hy, hsub⟩) (by simp) ?_ (step hp hc hx hny hadj)
    rw [← Finset.union_singleton]
    unfold Connected
    rw [Finset.coe_union]
    exact SimpleGraph.connected_induce_union hc.preconnected hcy.preconnected hx (by simp) hadj

private theorem has_plan (h : Connected p S) : ∃ t, On p S t := by
  obtain ⟨⟨x, hx⟩⟩ := h.nonempty
  refine grow h (u := x) hx (fun A => ∃ t, On p A t) ⟨.leaf x, rfl, by simp, trivial⟩ ?_
  rintro A a b ⟨t, ht⟩ _ ha hb hadj
  have hb' : On p {b} (.leaf b) := ⟨rfl, by simp, trivial⟩
  exact ⟨_, glue ⟨by simp, Finset.disjoint_singleton_right.mpr hb,
    ⟨a, ha, b, by simp, hadj.2⟩, ⟨_, ht⟩, ⟨_, hb'⟩⟩ ht hb'⟩

/-- The factor on an edge is indexed by its unordered endpoint set. -/
structure Factors (p : Problem Rel) where
  base : Rel → Rat
  edge : Finset Rel → Rat
  floor : Rat
  base_nn : ∀ x, 0 ≤ base x
  edge_nn : ∀ e ∈ queryEdges p, 0 ≤ edge e
  floor_nn : 0 ≤ floor
  formula : ∀ A, p.card A = max floor ((∏ x ∈ A, base x) *
    ∏ e ∈ edgesIn (queryEdges p) A, edge e)

namespace Factors

variable (d : Factors p)

noncomputable def raw (A : Finset Rel) : Rat :=
  (∏ x ∈ A, d.base x) * ∏ e ∈ edgesIn (queryEdges p) A, d.edge e

def q (v u : Rel) : Rat := d.base v * d.edge {v, u}

theorem card_eq (A : Finset Rel) : p.card A = max d.floor (d.raw A) := d.formula A

theorem raw_nn (A : Finset Rel) : 0 ≤ d.raw A :=
  mul_nonneg (Finset.prod_nonneg fun x _ => d.base_nn x)
    (Finset.prod_nonneg fun e h => d.edge_nn e (Finset.mem_filter.mp h).1)

include d in
theorem card_nn (A : Finset Rel) : 0 ≤ p.card A := (d.floor_nn.trans (le_max_left _ _)).trans_eq
  (d.card_eq A).symm

end Factors

/-- The unique neighbor is taken within the current induced support. -/
structure LeafAt (p : Problem Rel) (S : Finset Rel) (v u : Rel) : Prop where
  mem : v ∈ S
  neighbor : u ∈ S
  adj : (queryGraph p).Adj v u
  unique : ∀ x ∈ S, (queryGraph p).Adj v x → x = u

namespace LeafAt

variable (h : LeafAt p S v u)
include h

theorem size : 2 ≤ S.card := by
  have hsub : ({v, u} : Finset Rel) ⊆ S := by simp [Finset.insert_subset_iff, h.mem, h.neighbor]
  simpa only [Finset.card_pair h.adj.ne] using Finset.card_le_card hsub

theorem restrict (hv : v ∈ X) (hu : u ∈ X) (hs : X ⊆ S) : LeafAt p X v u :=
  ⟨hv, hu, h.adj, fun x hx => h.unique x (hs hx)⟩

theorem edges : edgesIn (queryEdges p) S =
    insert {v, u} (edgesIn (queryEdges p) (S.erase v)) := by
  ext e
  simp only [edgesIn, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨he, hsub⟩
    by_cases hv : v ∈ e
    · left
      obtain ⟨a, b, hab, hadj, rfl⟩ := mem_queryEdges.mp he
      have ha := hsub (show a ∈ ({a,b} : Finset Rel) by simp)
      have hb := hsub (show b ∈ ({a,b} : Finset Rel) by simp)
      rcases Finset.mem_insert.mp hv with rfl | hv
      · rw [h.unique b hb ⟨hab, hadj⟩]
      obtain rfl := Finset.mem_singleton.mp hv
      rw [h.unique a ha ⟨hab.symm, hadj.symm⟩, Finset.pair_comm]
    · exact Or.inr ⟨he, fun x hx => Finset.mem_erase.mpr ⟨fun h => hv (h ▸ hx), hsub hx⟩⟩
  · rintro (rfl | ⟨he, hsub⟩)
    · exact ⟨mem_queryEdges.mpr ⟨v, u, h.adj.ne, h.adj.2, rfl⟩, by simp [Finset.insert_subset_iff, h.mem, h.neighbor]⟩
    · exact ⟨he, hsub.trans (Finset.erase_subset _ _)⟩

theorem raw (d : Factors p) : d.raw S = d.raw (S.erase v) * d.q v u := by
  unfold Factors.raw Factors.q
  rw [h.edges, Finset.prod_insert (by simp [edgesIn, Finset.insert_subset_iff]), ← Finset.prod_erase_mul _ d.base h.mem]
  ring

end LeafAt

private theorem newLeaf (hg : (queryGraph p).IsAcyclic) (hc : Connected p X)
    (hu : u ∈ X) (hv : v ∉ X) (ha : (queryGraph p).Adj u v) : LeafAt p (insert v X) v u := by
  have cv := connected_on (show On p {v} (.leaf v) from ⟨rfl, by simp, trivial⟩)
  refine ⟨by simp, by simp [hu], ha.symm, ?_⟩
  intro x hx hax
  have hx' := (Finset.mem_insert.mp hx).resolve_left hax.ne.symm
  exact (connected_crossing_unique hg hc cv (Finset.disjoint_coe.mpr
    (Finset.disjoint_singleton_right.mpr hv)) hu (by simp) ha hx' (by simp) hax.symm).1


/-- Minimum charge over all supports that contain the indicated endpoints. -/
noncomputable def lambda (p : Problem Rel) (e : Finset Rel) : Rat :=
  let xs := (Finset.univ.filter (fun A : Finset Rel => e ⊆ A)).image p.card
  xs.min' ⟨p.card e, Finset.mem_image.mpr ⟨e, by simp, rfl⟩⟩

theorem lambda_le (p : Problem Rel) {e A : Finset Rel} (hs : e ⊆ A) : lambda p e ≤ p.card A :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨A, by simp [hs], rfl⟩)

/-- No connectivity restriction on X is needed, even for a nonzero floor. -/
theorem expanding_card_factorized (d : Factors p) (h : LeafAt p S v u) (hq : 1 ≤ d.q v u)
    (hs : X ⊆ S.erase v) (hu : u ∈ X) : p.card X ≤ p.card (insert v X) := by
  have hv : v ∉ X := fun hh => (Finset.mem_erase.mp (hs hh)).1 rfl
  have he := h.restrict (X := insert v X) (by simp) (by simp [hu])
    (Finset.insert_subset_iff.mpr ⟨h.mem, hs.trans (Finset.erase_subset _ _)⟩)
  rw [d.card_eq, d.card_eq, he.raw, Finset.erase_insert hv]
  exact max_le_max le_rfl (le_mul_of_one_le_right (d.raw_nn _) hq)

variable (d : Factors p)

/-- Simplicity is needed because the source model allows arbitrary raw adjacency. -/
def Loopless (p : Problem Rel) : Prop := ∀ x, ¬ CrossAdj p x x

private theorem unique_cross (hs : Loopless p) (h : LeafAt p S v u) :
    ∀ x ∈ S, CrossAdj p v x → x = u := by
  intro x hx ha
  exact h.unique x hx ⟨fun he => hs x (he ▸ ha), ha⟩

theorem expanding_leaf_deletion_factorized (hs : Loopless p) (h : LeafAt p S v u)
    (hq : 1 ≤ d.q v u) {t : JoinTree Rel} (ht : On p S t) :
    ∃ t', Contraction.deleteLeaf v t = some t' ∧ On p (S.erase v) t' ∧
      COut p t' - p.card (S.erase v) ≤ COut p t - p.card S ∧
      COut p t' + lambda p {v,u} ≤ COut p t := by
  obtain ⟨t', hdel, ht', hex, hlam⟩ := Contraction.deleteLeaf_spec d.card_nn (unique_cross hs h)
    (fun _ => expanding_card_factorized d h hq) (lam_vp := lambda p {v,u})
    (fun A hv hu => lambda_le p (by simp [Finset.insert_subset_iff, hv, hu]))
    ht.1.subset ht.2.1 ht.2.2 (ht.1.symm ▸ h.mem) (ht.1.symm ▸ h.size)
  rw [ht.1] at ht' hex
  exact ⟨t', hdel, ht', by linarith, hlam⟩

/-- One step records the induced degree, not the degree in the original problem. -/
inductive Expands : Finset Rel → Finset Rel → Prop
  | peel {A : Finset Rel} {v u : Rel} (h : LeafAt p A v u) (hq : 1 ≤ d.q v u) :
      Expands A (A.erase v)

variable {d}

theorem Expands.decreases (h : Expands d S X) : X.card < S.card := by
  cases h with
  | peel h _ => exact Finset.card_erase_lt_of_mem h.mem

theorem Expands.connected (hs : Loopless p) (hc : Connected p S) (h : Expands d S X) :
    Connected p X := by
  obtain ⟨t, ht⟩ := has_plan hc
  cases h with
  | peel h hq =>
    obtain ⟨_, _, hOn, _⟩ := expanding_leaf_deletion_factorized d hs h hq ht
    exact connected_on hOn

private theorem separated (hc : Connected p S) (hsize : 3 ≤ S.card)
    {w z : Rel} (h : LeafAt p S v u) (h' : LeafAt p S w z) (hne : v ≠ w) : u ≠ w := by
  rintro rfl
  have he := h'.unique v h.mem h.adj.symm
  subst z
  have hsub : ({v, u} : Finset Rel) ⊂ S := Finset.ssubset_iff_of_subset
    (by simp [Finset.insert_subset_iff, h.mem, h.neighbor]) |>.mpr (by
      by_contra! hno
      have hb : S ⊆ ({v, u} : Finset Rel) := fun x hx => hno x hx
      have := Finset.card_le_card hb
      rw [Finset.card_pair hne] at this
      omega)
  obtain ⟨x, hx, y, hy, hn, ha⟩ := crosses hc (by simp) hsub
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hn
  rcases hx with rfl | rfl
  · exact hn (.inr (h.unique y hy ha))
  · exact hn (.inl (h'.unique y hy ha))

/-- Distinct reductions commute, except that either endpoint of the final edge
may survive. The two singleton states represent the same empty edge set. -/
theorem expanding_kernel_confluent (hc : Connected p S) {Y : Finset Rel}
    (a : Expands d S X) (b : Expands d S Y) :
    X = Y ∨ (X.card = 1 ∧ Y.card = 1) ∨ ∃ Z, Expands d X Z ∧ Expands d Y Z := by
  cases a with
  | @peel v u hv hq =>
    cases b with
    | @peel w z hw hr =>
      by_cases he : v = w
      · exact Or.inl (by rw [he])
      right
      by_cases hn : 3 ≤ S.card
      · right
        have hz := separated hc hn hw hv (Ne.symm he)
        have hu := separated hc hn hv hw he
        refine ⟨_, .peel (hw.restrict (Finset.mem_erase.mpr ⟨Ne.symm he, hw.mem⟩)
          (Finset.mem_erase.mpr ⟨hz, hw.neighbor⟩) (Finset.erase_subset _ _)) hr, ?_⟩
        rw [Finset.erase_right_comm]
        exact .peel (hv.restrict (Finset.mem_erase.mpr ⟨he, hv.mem⟩)
          (Finset.mem_erase.mpr ⟨hu, hv.neighbor⟩) (Finset.erase_subset _ _)) hq
      · left
        rw [Finset.card_erase_of_mem hv.mem, Finset.card_erase_of_mem hw.mem]
        have := hv.size
        omega

abbrev Peels (d : Factors p) := Relation.ReflTransGen (Expands d)

def Normal (d : Factors p) (A : Finset Rel) : Prop := ∀ B, ¬ Expands d A B

def Kernel (d : Factors p) (A B : Finset Rel) : Prop := Peels d A B ∧ Normal d B

theorem expanding_kernel_exists (d : Factors p) (S : Finset Rel) : ∃ K, Kernel d S K := by
  by_cases hn : Normal d S
  · exact ⟨S, .refl, hn⟩
  unfold Normal at hn
  push Not at hn
  obtain ⟨X, h⟩ := hn
  obtain ⟨K, ht, hk⟩ := expanding_kernel_exists d X
  exact ⟨K, ht.head h, hk⟩
termination_by S.card
decreasing_by exact h.decreases

private theorem small_normal (d : Factors p) (h : S.card ≤ 1) : Normal d S := by
  intro X hx
  cases hx with
  | peel he _ => have := he.size; omega

private theorem normal_stop (hn : Normal d S) (h : Peels d S K) : S = K := by
  rcases h.cases_head with he | ⟨X, hs, _⟩
  · exact he
  · exact (hn X hs).elim

theorem expanding_kernel_unique {S X K : Finset Rel} (hs : Loopless p) (hc : Connected p S)
    (a : Kernel d S X) (b : Kernel d S K) : X = K ∨ (X.card = 1 ∧ K.card = 1) := by
  rcases a.1.cases_head with rfl | ⟨A, ha, ta⟩
  · exact Or.inl (normal_stop a.2 b.1)
  rcases b.1.cases_head with rfl | ⟨B, hb, tb⟩
  · exact (b.2 A ha).elim
  rcases expanding_kernel_confluent hc ha hb with rfl | ⟨ha', hb'⟩ | ⟨C, hA, hB⟩
  · exact expanding_kernel_unique hs (ha.connected hs hc) ⟨ta, a.2⟩ ⟨tb, b.2⟩
  · rw [← normal_stop (small_normal d ha'.le) ta, ← normal_stop (small_normal d hb'.le) tb]
    exact Or.inr ⟨ha', hb'⟩
  obtain ⟨Z, tz, hz⟩ := expanding_kernel_exists d C
  have ax := expanding_kernel_unique hs (ha.connected hs hc) ⟨ta, a.2⟩ ⟨tz.head hA, hz⟩
  have kb := expanding_kernel_unique hs (hb.connected hs hc) ⟨tb, b.2⟩ ⟨tz.head hB, hz⟩
  grind
termination_by S.card
decreasing_by all_goals first | exact ha.decreases | exact hb.decreases

noncomputable def edgeBill (p : Problem Rel) (A : Finset Rel) : Rat :=
  ∑ e ∈ edgesIn (queryEdges p) A, lambda p e

private theorem bill_erase (h : LeafAt p S v u) :
    edgeBill p S = lambda p {v,u} + edgeBill p (S.erase v) := by
  unfold edgeBill
  rw [h.edges, Finset.sum_insert (by simp [edgesIn, Finset.insert_subset_iff])]

theorem singleton_bill (p : Problem Rel) (h : K.card = 1) : edgeBill p K = 0 := by
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h
  rw [edgeBill, edgesIn_singleton (fun _ he => (queryEdges_card he).ge), Finset.sum_empty]

private theorem peels_subset (h : Peels d S K) : K ⊆ S := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | tail _ h ih => cases h; exact (Finset.erase_subset _ _).trans ih

theorem expanding_kernel_trace (hs : Loopless p) (h : Peels d S K) :
    Contraction.ExpandingKernelTrace p S K (edgeBill p S - edgeBill p K) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => rw [sub_self]; exact .refl _
  | head h _ ih =>
    cases h with
    | peel h hq =>
      rw [bill_erase h, add_sub_assoc]
      exact .step h.mem h.size (unique_cross hs h) (fun _ => expanding_card_factorized d h hq)
        (fun A hv hu => lambda_le p (by simp [Finset.insert_subset_iff, hv, hu])) ih

private theorem peels_connected (hs : Loopless p) (hc : Connected p S) (h : Peels d S X) :
    Connected p X := by
  induction h with
  | refl => exact hc
  | tail _ h ih => exact h.connected hs ih

/-- Restrict a peeling order to a connected intermediate support. -/
theorem restrict_peeling (hs : Loopless p) (h : Peels d S K) (hc : Connected p X)
    (hk : K.Nonempty) (hx : K ⊆ X) (hxs : X ⊆ S) : Peels d X K := by
  induction h using Relation.ReflTransGen.head_induction_on generalizing X with
  | refl => rw [Finset.Subset.antisymm hx hxs]
  | @head A B step rest ih =>
    cases step with
    | @peel v u h hq =>
      have hks := peels_subset rest
      by_cases hv : v ∈ X
      · obtain ⟨z, hz⟩ := hk
        have hne := (Finset.mem_erase.mp (hks hz)).1
        have hsub : ({v} : Finset Rel) ⊂ X :=
          (Finset.ssubset_iff_of_subset (Finset.singleton_subset_iff.mpr hv)).mpr ⟨z, hx hz, by simpa using hne⟩
        obtain ⟨x, hx', y, hy, _, ha⟩ := crosses hc (by simp) hsub
        obtain rfl := Finset.mem_singleton.mp hx'
        have hu := h.unique y (hxs hy) ha
        subst y
        have st : Expands d X (X.erase x) := .peel (h.restrict hv hy hxs) hq
        exact (ih (st.connected hs hc) (fun w hw => Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp (hks hw)).1, hx hw⟩) (Finset.erase_subset_erase _ hxs)).head st
      · exact ih hc hx (fun w hw => Finset.mem_erase.mpr ⟨fun he => hv (he ▸ hw), hxs hw⟩)

/-- The kernel certificate transfers to *every* intermediate superset;
disconnected supersets have no legal plans. -/
theorem expanding_kernel_lower (hs : Loopless p) (hc : Connected p S) (h : Peels d S K)
    {b : Rat} (hl : Lower p K b) (hx : K ⊆ X) (hxs : X ⊆ S) :
    Lower p X (max (p.card X + b - p.card K) (b + (edgeBill p X - edgeBill p K))) := by
  intro t ht
  obtain ⟨⟨z, hz⟩⟩ := (peels_connected hs hc h).nonempty
  have tr := restrict_peeling hs h (connected_on ht) ⟨z, hz⟩ hx hxs
  exact Contraction.expandingKernelLower d.card_nn (expanding_kernel_trace hs tr) hl t ht

theorem singleton_kernel_lower (hs : Loopless p) (hc : Connected p S) (h : Peels d S K)
    (hk : K.card = 1) : Lower p S (edgeBill p S) := by
  have hl : Lower p K 0 := fun t _ => costNonneg p d.card_nn t
  intro t ht
  have hbound := expanding_kernel_lower hs hc h hl (peels_subset h) (Finset.Subset.refl _) t ht
  simpa only [singleton_bill p hk, sub_zero, zero_add] using (le_max_right _ _).trans hbound

/-- All supports obtained by retaining some of the deleted vertices. -/
def supersets (K S : Finset Rel) := (S \ K).powerset.image (fun A => K ∪ A)

omit [Fintype Rel] in
theorem mem_supersets (h : K ⊆ S) : X ∈ supersets K S ↔ K ⊆ X ∧ X ⊆ S := by
  constructor
  · intro hx
    obtain ⟨A, ha, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨Finset.subset_union_left, Finset.union_subset h
      ((Finset.mem_powerset.mp ha).trans Finset.sdiff_subset)⟩
  · rintro ⟨hx, hs⟩
    exact Finset.mem_image.mpr ⟨X \ K, Finset.mem_powerset.mpr
      (Finset.sdiff_subset_sdiff hs (Finset.Subset.refl _)), Finset.union_sdiff_of_subset hx⟩

omit [Fintype Rel] in
theorem supersets_card (K S : Finset Rel) : (supersets K S).card = 2 ^ (S \ K).card := by
  rw [← Finset.card_powerset]
  apply Finset.card_image_iff.mpr
  intro A hA B hB he
  have recover (Y : Finset Rel) (hy : Y ∈ (S \ K).powerset) : (K ∪ Y) \ K = Y := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun h => h.1.resolve_left h.2, fun hx => ⟨Or.inr hx,
      (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hy hx)).2⟩⟩
  exact (recover A hA).symm.trans ((congrArg (fun Z => Z \ K) he).trans (recover B hB))

/-- Theorem 4.2, iterated form. The argument uses only connectivity of the
initial induced support; tree acyclicity is not required for this part. -/
theorem expanding_kernel_factorized (d : Factors p) (hs : Loopless p) (hc : Connected p S) :
    ∃ K, Kernel d S K ∧ K ⊆ S ∧ Connected p K ∧
      (∀ J, Kernel d S J → K = J ∨ (K.card = 1 ∧ J.card = 1)) ∧
      (K.card = 1 → Lower p S (edgeBill p S)) ∧
      (supersets K S).card = 2 ^ (S \ K).card ∧
      ∀ b, Lower p K b → ∀ X, K ⊆ X → X ⊆ S →
        Lower p X (max (p.card X + b - p.card K) (b + (edgeBill p X - edgeBill p K))) := by
  obtain ⟨K, h⟩ := expanding_kernel_exists d S
  exact ⟨K, h, peels_subset h.1, peels_connected hs hc h.1, fun _ => expanding_kernel_unique hs hc h,
    singleton_kernel_lower hs hc h.1, supersets_card _ _,
    fun _ hb _ => expanding_kernel_lower hs hc h.1 hb⟩

/-! ## Rerooted minimum-product certificate -/

noncomputable def neighbors (p : Problem Rel) (x : Rel) : Finset Rel := by
  classical exact Finset.univ.filter ((queryGraph p).Adj x)

@[simp] theorem mem_neighbors {x y : Rel} : y ∈ neighbors p x ↔ (queryGraph p).Adj x y := by
  classical simp [neighbors]

/-- The two passes supply one nonnegative message per directed edge. -/
structure Messages (d : Factors p) where
  alpha : Rel → Rel → Rat
  nn : ∀ x y, (queryGraph p).Adj x y → 0 ≤ alpha x y
  recurrence : ∀ x y, (queryGraph p).Adj x y → alpha x y =
    d.q y x * ∏ z ∈ neighbors p y \ {x}, min 1 (alpha y z)

/-- Size of the branch on the far side of a directed edge. -/
private noncomputable def away (p : Problem Rel) (x y : Rel) : Finset Rel := by
  classical exact Finset.univ.filter (((queryGraph p).deleteEdges {s(x,y)}).Reachable y)

private theorem away_decreases (hg : (queryGraph p).IsAcyclic) {x y z : Rel}
    (hz : z ∈ neighbors p y \ {x}) : (away p y z).card < (away p x y).card := by
  classical
  obtain ⟨hyz, hne⟩ := Finset.mem_sdiff.mp hz
  have ha := mem_neighbors.mp hyz
  let G := (queryGraph p).deleteEdges {s(y,z)}
  let H := (queryGraph p).deleteEdges {s(x,y)}
  have hno : ¬ G.Reachable z y := fun h => SimpleGraph.isBridge_iff.mp
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hg ha) h.symm
  have hy : H.Adj y z := by
    refine SimpleGraph.deleteEdges_adj.mpr ⟨ha, ?_⟩
    intro he
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with e | e
    · exact ha.ne e.2.symm
    · exact hne (Finset.mem_singleton.mpr e.2)
  have lift {v w : Rel} (path : G.Walk v w) (hn : ¬ G.Reachable v y) : H.Reachable v w := by
    induction path with
    | nil => exact .rfl
    | @cons a b c e _ ih =>
      have hn' : ¬ G.Reachable b y := fun h => hn (e.reachable.trans h)
      have he : H.Adj a b := by
        refine SimpleGraph.deleteEdges_adj.mpr ⟨(SimpleGraph.deleteEdges_adj.mp e).1, ?_⟩
        intro eq
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp eq) with he | he
        · exact hn' (he.2 ▸ SimpleGraph.Reachable.rfl)
        · exact hn (he.1 ▸ SimpleGraph.Reachable.rfl)
      exact he.reachable.trans (ih hn')
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨y, ?_, ?_⟩
  · intro w hw
    obtain ⟨path⟩ := (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.reachable.trans (lift path hno)⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.rfl⟩
  · exact fun h => hno (Finset.mem_filter.mp h).2

/-- The directed dependency graph is well-founded. The usual inward and
outward passes are a topological ordering of these same equations. -/
private noncomputable def message (d : Factors p) (hg : (queryGraph p).IsAcyclic)
    (x y : Rel) : {v : Rat // 0 ≤ v} := by
  classical
  by_cases ha : (queryGraph p).Adj x y
  · refine ⟨d.q y x * ∏ z ∈ (neighbors p y \ {x}).attach, min 1 (message d hg y z.val).val, ?_⟩
    exact mul_nonneg (mul_nonneg (d.base_nn _) (d.edge_nn _ (mem_queryEdges.mpr
      ⟨_, _, ha.ne.symm, ha.2.symm, rfl⟩))) (Finset.prod_nonneg fun z _ =>
      le_min zero_le_one (message d hg y z.val).property)
  · exact ⟨0, le_rfl⟩
termination_by (away p x y).card
decreasing_by all_goals exact away_decreases hg z.property

noncomputable def Factors.twoPass (d : Factors p) (hg : (queryGraph p).IsAcyclic) : Messages d where
  alpha x y := (message d hg x y).val
  nn x y _ := (message d hg x y).property
  recurrence x y h := by
    rw [message]
    simp only [dite_eq_left h]
    exact congrArg (d.q y x * ·) (Finset.prod_attach _ (fun z => min 1 (message d hg y z).val))

namespace Messages

variable (m : Messages d)

noncomputable def pMin (u : Rel) : Rat :=
  d.base u * ∏ v ∈ neighbors p u, min 1 (m.alpha u v)

private noncomputable def fan (A : Finset Rel) (x : Rel) : Rat :=
  ∏ y ∈ neighbors p x \ A, min 1 (m.alpha x y)

private theorem fan_nn (A : Finset Rel) (x : Rel) : 0 ≤ m.fan A x :=
  Finset.prod_nonneg fun y hy => le_min zero_le_one
    (m.nn x y (mem_neighbors.mp (Finset.mem_sdiff.mp hy).1))

private theorem fan_le (A : Finset Rel) (x : Rel) : m.fan A x ≤ 1 :=
  Finset.prod_le_one₀ (fun y hy => le_min zero_le_one
    (m.nn x y (mem_neighbors.mp (Finset.mem_sdiff.mp hy).1))) (fun _ _ => min_le_left _ _)

private noncomputable def bound (A : Finset Rel) := d.raw A * ∏ x ∈ A, m.fan A x

private theorem singleton_bound (u : Rel) : m.bound {u} = m.pMin u := by
  have he : neighbors p u \ {u} = neighbors p u := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem]
    simp
  simp [bound, fan, he, pMin, Factors.raw, edgesIn_singleton (E := queryEdges p)
    (fun _ h => (queryEdges_card h).ge)]

private theorem bound_step (hv : v ∉ X) (hu : u ∈ X) (h : LeafAt p (insert v X) v u) :
    m.bound X ≤ m.bound (insert v X) ∧ (m.alpha u v ≤ 1 → m.bound X = m.bound (insert v X)) := by
  have hvn : v ∈ neighbors p u \ X := Finset.mem_sdiff.mpr ⟨mem_neighbors.mpr h.adj.symm, hv⟩
  have old : m.fan X u = m.fan (insert v X) u * min 1 (m.alpha u v) := by
    have he : neighbors p u \ insert v X = (neighbors p u \ X).erase v := by
      ext; simp; tauto
    unfold fan
    rw [he, Finset.prod_erase_mul _ _ hvn]
  have incoming : m.alpha u v = d.q v u * m.fan (insert v X) v := by
    have he : neighbors p v \ insert v X = neighbors p v \ {u} := by
      ext y
      simp only [Finset.mem_sdiff, mem_neighbors, Finset.mem_singleton]
      exact ⟨fun ⟨ha, hn⟩ => ⟨ha, fun he => hn (he.symm ▸ h.neighbor)⟩,
        fun ⟨ha, hn⟩ => ⟨ha, fun hy => hn (h.unique y hy ha)⟩⟩
    rw [m.recurrence _ _ h.adj.symm, fan, he]
  have rest : (∏ x ∈ X.erase u, m.fan X x) = ∏ x ∈ X.erase u, m.fan (insert v X) x := by
    refine Finset.prod_congr rfl ?_
    intro x hx
    obtain ⟨hne, hx⟩ := Finset.mem_erase.mp hx
    have ha : ¬ (queryGraph p).Adj x v := fun ha =>
      hne (h.unique x (Finset.mem_insert_of_mem hx) ha.symm)
    have he : neighbors p x \ insert v X = neighbors p x \ X := by
      ext y
      by_cases hy : y = v <;> simp [hy, ha]
    rw [fan, fan, he]
  unfold bound
  rw [h.raw, Finset.erase_insert hv, Finset.prod_insert hv,
    ← Finset.prod_erase_mul _ (m.fan X) hu, ← Finset.prod_erase_mul _ (m.fan (insert v X)) hu,
    old, rest]
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (m.fan_nn _ _))
      (Finset.prod_nonneg fun _ _ => m.fan_nn _ _)) (d.raw_nn _)) ?_
    rw [incoming]
    exact le_of_eq (by ring)
  · intro hm
    rw [min_eq_right hm, incoming]
    ring

/-- Extending a connected partial support replaces one optional message by
its inclusion branch. This proof never divides, including at zero factors. -/
theorem pMin_le_raw (hg : (queryGraph p).IsAcyclic) (hc : Connected p S) (hu : u ∈ S) :
    m.pMin u ≤ d.raw S := by
  have h : m.pMin u ≤ m.bound S := by
    refine grow hc hu (fun A => m.pMin u ≤ m.bound A) (m.singleton_bound u).ge ?_
    intro A x y ih ha hx hy he
    exact ih.trans (m.bound_step hy hx (newLeaf hg ha hx hy he)).1
  exact h.trans (mul_le_of_le_one_right (d.raw_nn _) (Finset.prod_le_one₀
    (fun _ _ => m.fan_nn _ _) (fun _ _ => m.fan_le _ _)))

/-- Conversely, repeatedly include any frontier branch with message below one.
Each step preserves the bound; a terminal frontier has all factors equal to one. -/
theorem pMin_attained (hg : (queryGraph p).IsAcyclic) (u : Rel) :
    ∃ S : Finset Rel, Connected p S ∧ u ∈ S ∧ m.pMin u = d.raw S := by
  suffices aux : ∀ n : Nat, ∀ A : Finset Rel, Fintype.card Rel - A.card ≤ n → Connected p A →
      u ∈ A → m.pMin u = m.bound A → ∃ S : Finset Rel, Connected p S ∧ u ∈ S ∧ m.pMin u = d.raw S by
    exact aux _ {u} le_rfl (connected_on (show On p {u} (.leaf u) from ⟨rfl, by simp, trivial⟩))
      (by simp) (m.singleton_bound _).symm
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A hn hc hu he
    by_cases h : ∀ x ∈ A, ∀ y ∈ neighbors p x \ A, 1 ≤ m.alpha x y
    · refine ⟨A, hc, hu, he.trans ?_⟩
      have e : ∏ x ∈ A, m.fan A x = 1 := Finset.prod_eq_one fun x hx =>
        Finset.prod_eq_one fun y hy => min_eq_left (h x hx y hy)
      rw [bound, e, mul_one]
    push Not at h
    obtain ⟨x, hx, y, hy, hlt⟩ := h
    obtain ⟨hyx, hny⟩ := Finset.mem_sdiff.mp hy
    have hadj := mem_neighbors.mp hyx
    have hcy := connected_on (show On p {y} (.leaf y) from ⟨rfl, by simp, trivial⟩)
    have hsm : Fintype.card Rel - (insert y A).card < n := by
      have := Finset.card_le_univ (insert y A)
      rw [Finset.card_insert_of_notMem hny] at this ⊢
      omega
    refine ih _ hsm _ le_rfl ?_ (Finset.mem_insert_of_mem hu)
      (he.trans ((m.bound_step hny hx (newLeaf hg hc hx hny hadj)).2 hlt.le))
    rw [← Finset.union_singleton]
    unfold Connected
    rw [Finset.coe_union]
    exact SimpleGraph.connected_induce_union hc.preconnected hcy.preconnected hx (by simp) hadj

theorem certificate_iff (hg : (queryGraph p).IsAcyclic) (u : Rel) :
    d.floor ≤ m.pMin u ↔ ∀ S : Finset Rel, Connected p S → u ∈ S → d.floor ≤ d.raw S := by
  refine ⟨fun h _ hc hu => h.trans (m.pMin_le_raw hg hc hu), ?_⟩
  obtain ⟨S, hS, hu, he⟩ := m.pMin_attained hg u
  exact fun h => (h S hS hu).trans_eq he.symm

theorem floor_free (hg : (queryGraph p).IsAcyclic) (hf : d.floor ≤ m.pMin u)
    (hc : Connected p S) (hu : u ∈ S) : p.card S = d.raw S := by
  rw [d.card_eq, max_eq_right (hf.trans (m.pMin_le_raw hg hc hu))]

end Messages

/-! ## Uniform IKKBZ normalization under forest precedence -/

namespace IK
variable {A : Type*}

def Before (op : A → SpineOp) (a b : List A) : Prop :=
  (multiplier op a - 1) * coefficient op b ≤ (multiplier op b - 1) * coefficient op a

def Needs (R : A → A → Prop) (a b : List A) : Prop :=
  ∃ x ∈ a, ∃ y ∈ b, R x y

/-- A nonempty compound job. Each contraction has a direct prerequisite edge and a weak rank inversion. -/
inductive Block (op : A → SpineOp) (R : A → A → Prop) : List A → Prop
  | atom (x) : Block op R [x]
  | merge {a b} : Block op R a → Block op R b → Needs R b a → Before op b a →
      Block op R (a ++ b)

variable {op : A → SpineOp} {R : A → A → Prop} {k : A → Bool}
  {a b c g xs ys zs : List A} {p q r : List (List A)}

theorem Block.ne (h : Block op R a) : a ≠ [] := by
  induction h with
  | atom => simp
  | merge _ _ _ _ ih _ => simp [ih]

private def prod (op : A → SpineOp) (a : List A) := (a.map (SpineOp.toAff ∘ op)).prod

private theorem prod_app (op : A → SpineOp) (a b : List A) :
    prod op (a ++ b) = prod op a * prod op b := by simp [prod]

private theorem realize (op : A → SpineOp) (ha : a ≠ []) :
    ∃ x : SpineOp, prod op a = x.toAff := by
  induction a with
  | nil => contradiction
  | cons x xs ih =>
    by_cases he : xs = []
    · exact ⟨op x, by simp [prod, he]⟩
    obtain ⟨t, ht⟩ := ih he
    exact ⟨opComp (op x) t, congrArg ((op x).toAff * ·) ht⟩

private theorem total (op : A → SpineOp) (a b : List A) : Before op a b ∨ Before op b a :=
  le_total _ _

private theorem trans (ha : a ≠ []) (hb : b ≠ []) (hc : c ≠ [])
    (h : Before op a b) (j : Before op b c) : Before op a c := by
  obtain ⟨x, hx⟩ := realize op ha
  obtain ⟨y, hy⟩ := realize op hb
  obtain ⟨z, hz⟩ := realize op hc
  unfold Before at *
  change ((prod op a).T - 1) * (prod op b).C ≤ ((prod op b).T - 1) * (prod op a).C at h
  change ((prod op b).T - 1) * (prod op c).C ≤ ((prod op c).T - 1) * (prod op b).C at j
  change ((prod op a).T - 1) * (prod op c).C ≤ ((prod op c).T - 1) * (prod op a).C
  rw [hx, hy] at h
  rw [hy, hz] at j
  rw [hx, hz]
  exact rankLe_trans (a := x) (b := y) (c := z) h j

private theorem compound (h : Before op c a) (j : Before op c b) : Before op c (a ++ b) := by
  have hT : multiplier op (a ++ b) = multiplier op a * multiplier op b :=
    congrArg AffOp.T (prod_app op a b)
  have hC : coefficient op (a ++ b) = coefficient op a + multiplier op a * coefficient op b :=
    congrArg AffOp.C (prod_app op a b)
  unfold Before at *
  rw [hT, hC]
  linarith [mul_le_mul_of_nonneg_left j (show 0 ≤ multiplier op a from (prod op a).hT)]

private theorem cost_swap (h : Before op a b) : coefficient op (a ++ b) ≤ coefficient op (b ++ a) := by
  change (prod op _).C ≤ (prod op _).C
  rw [prod_app, prod_app, AffOp.mul_C, AffOp.mul_C]
  change ((prod op a).T - 1) * (prod op b).C ≤ ((prod op b).T - 1) * (prod op a).C at h
  linarith

private theorem cost_ctx (l r : List A) (hp : ys.Perm xs) (hc : coefficient op ys ≤ coefficient op xs) :
    coefficient op (l ++ ys ++ r) ≤ coefficient op (l ++ xs ++ r) := by
  let f : AffOp →* Rat := ⟨⟨AffOp.T, rfl⟩, fun _ _ => rfl⟩
  have ht : (prod op ys).T = (prod op xs).T := by
    change f (prod op ys) = f (prod op xs)
    simp only [prod, map_list_prod, List.map_map]
    exact (hp.map _).prod_eq
  change (prod op _).C ≤ (prod op _).C
  simp only [prod_app, AffOp.mul_C, AffOp.mul_T, ht]
  change (prod op ys).C ≤ (prod op xs).C at hc
  linarith [mul_le_mul_of_nonneg_left hc (prod op l).hT]

private abbrev Legal (R : A → A → Prop) (xs : List A) := xs.Pairwise (fun a b => ¬ R a b)
private abbrev Sep (k : A → Bool) (R : A → A → Prop) (xs : List A) :=
  ∀ a ∈ xs, ∀ b ∈ xs, R a b → k a = k b
private abbrev Color (k : A → Bool) (a : List A) (v : Bool) := ∀ x ∈ a, k x = v

private structure Can (op : A → SpineOp) (k : A → Bool) (R : A → A → Prop)
    (ys xs : List A) : Prop where
  perm : ys.Perm xs
  safe : Sep k R xs → Legal R xs → Legal R ys
  foreign : ys.filter (fun x => !k x) = xs.filter (fun x => !k x)
  cost : coefficient op ys ≤ coefficient op xs

private theorem Can.id : Can op k R xs xs := ⟨.refl _, fun _ h => h, rfl, le_rfl⟩

private theorem Can.trans (h : Can op k R zs ys) (j : Can op k R ys xs) : Can op k R zs xs :=
  ⟨h.perm.trans j.perm, fun s l => h.safe (fun x hx y hy => s x (j.perm.subset hx) y
    (j.perm.subset hy)) (j.safe s l), h.foreign.trans j.foreign, h.cost.trans j.cost⟩

private theorem Can.ctx (h : Can op k R ys xs) (l r : List A) :
    Can op k R (l ++ ys ++ r) (l ++ xs ++ r) := by
  refine ⟨(h.perm.append_left l).append_right r, ?_, by simp only [List.filter_append, h.foreign],
    cost_ctx l r h.perm h.cost⟩
  intro s j
  obtain ⟨h1, h2, h3⟩ := List.pairwise_append.mp j
  obtain ⟨h4, h5, h6⟩ := List.pairwise_append.mp h1
  have sub : xs ⊆ l ++ xs ++ r := fun _ hx => List.mem_append_left _ (List.mem_append_right _ hx)
  exact List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨h4,
    h.safe (fun x hx y hy => s x (sub hx) y (sub hy)) h5,
    fun x hx y hy => h6 x hx y (h.perm.subset hy)⟩, h2,
    fun x hx => h3 x ((h.perm.append_left l).subset hx)⟩

private theorem exchange (h : Before op a b)
    (hi : Color k a true ∨ Color k b true)
    (hn : ∀ x ∈ a, ∀ y ∈ b, k x = k y → ¬ R x y) : Can op k R (a ++ b) (b ++ a) := by
  refine ⟨List.perm_append_comm, ?_, ?_, cost_swap h⟩
  · intro s l
    obtain ⟨u, v, _⟩ := List.pairwise_append.mp l
    exact List.pairwise_append.mpr ⟨v, u, fun x hx y hy e => hn x hx y hy
      (s x (List.mem_append_right _ hx) y (List.mem_append_left _ hy) e) e⟩
  · have f {t : List A} (ht : Color k t true) : t.filter (fun x => !k x) = [] :=
      List.filter_eq_nil_iff.mpr (fun x hx => by simp [ht x hx])
    rcases hi with h | h <;> simp [f h]

private theorem closeGap (ha : Color k a true) (hb : Color k b true) (hg : Color k g false)
    (ra : a ≠ []) (rb : b ≠ []) (h : Before op a b) :
    Can op k R (g ++ b ++ a) (b ++ g ++ a) ∨ Can op k R (b ++ a ++ g) (b ++ g ++ a) := by
  by_cases e : g = []
  · left; simp [e, Can.id]
  rcases total op g b with hgb | hbg
  · have j : Can op k R (g ++ b) (b ++ g) := exchange hgb (.inr hb)
      (fun x hx y hy eq => by simp [hg x hx, hb y hy] at eq)
    exact .inl (by simpa using j.ctx [] a)
  · have j : Can op k R (a ++ g) (g ++ a) := exchange (trans ra rb e h hbg) (.inl ha)
      (fun x hx y hy eq => by simp [ha x hx, hg y hy] at eq)
    exact .inr (by simpa [List.append_assoc] using j.ctx b [])

/-- An ordered list of contiguous jobs, separated and flanked by arbitrary foreign gaps. -/
private inductive Lay (k : A → Bool) : List (List A) → List A → Prop
  | gap {g : List A} : Color k g false → Lay k [] g
  | step {g a : List A} {r : List (List A)} {xs : List A} : Color k g false → Lay k r xs → Lay k (a :: r) (g ++ a ++ xs)

private theorem Lay.one (k : A → Bool) (a : List A) : Lay k [a] a := by
  simpa using Lay.step (a := a) (k := k) (g := []) (by simp [Color])
    (Lay.gap (g := []) (by simp [Color]))

private theorem Lay.app (l : Lay k p xs) (j : Lay k q ys) : Lay k (p ++ q) (xs ++ ys) := by
  have add {x y : List A} (u : Color k x false) (v : Color k y false) : Color k (x ++ y) false := by
    intro a ha
    exact (List.mem_append.mp ha).elim (u a) (v a)
  induction l with
  | gap h =>
    cases j with
    | gap h2 => exact .gap (add h h2)
    | step h2 hs => simpa [List.append_assoc] using Lay.step (add h h2) hs (a := _)
  | step h _ ih => simpa [List.append_assoc] using Lay.step h ih (a := _)

private theorem Lay.split (l : Lay k (p ++ a :: r) xs) :
    ∃ x y, xs = x ++ a ++ y ∧ Lay k p x ∧ Lay k r y := by
  induction p generalizing xs with
  | nil =>
    cases l with
    | step h j => exact ⟨_, _, rfl, .gap h, j⟩
  | cons b p ih =>
    cases l with
    | @step g _ _ _ h j =>
      obtain ⟨x, y, rfl, u, v⟩ := ih j
      exact ⟨g ++ b ++ x, y, by simp [List.append_assoc], .step h u, v⟩

private theorem Lay.extract (l : Lay k p xs) (h : ∀ b ∈ p, Color k b true) :
    p.flatten = xs.filter k := by
  have e {g : List A} (hg : Color k g false) : g.filter k = [] :=
    List.filter_eq_nil_iff.mpr (fun x hx => by simp [hg x hx])
  induction l with
  | gap hg => simp [e hg]
  | @step g a r xs hg _ ih =>
    simp [e hg, List.filter_eq_self.mpr (h a (by simp)), ih (fun b hb => h b (by simp [hb]))]

private theorem Lay.initial (k : A → Bool) (xs : List A) :
    Lay k ((xs.filter k).map (fun x => [x])) xs := by
  induction xs with
  | nil => exact .gap (by simp [Color])
  | cons x xs ih =>
    by_cases h : k x = true
    · simpa [h] using (Lay.one k [x]).app ih
    · simpa [h] using (Lay.gap (k := k) (g := [x]) (by simp [Color, h])).app ih

private def Good (op : A → SpineOp) (k : A → Bool) (R : A → A → Prop) (a : List A) : Prop :=
  Block op R a ∧ Color k a true

private def Finish (k : A → Bool) (R : A → A → Prop) (a : List A) (p : List (List A)) (ys : List A) :=
  Lay k (a :: p) ys ∨ ∃ b s t, Needs R a b ∧ (b :: (s ++ t)).Perm p ∧ Lay k (s ++ (b ++ a) :: t) ys

/-- Slide the minimum left through independent jobs, closing each intervening gap on the cheaper side.
Stop at the first required predecessor and contract, or leave the minimum first. -/
private theorem slide (ha : Good op k R a) (l : Lay k (p ++ a :: r) xs)
    (hp : ∀ b ∈ p, Good op k R b ∧ Before op a b) :
    ∃ ys, Can op k R ys xs ∧ Finish k R a (p ++ r) ys := by
  induction p using List.reverseRecOn generalizing xs r with
  | nil => exact ⟨_, .id, .inl l⟩
  | append_singleton p b ih =>
    obtain ⟨hb, h⟩ := hp b (by simp)
    have ihp : ∀ c ∈ p, Good op k R c ∧ Before op a c :=
      fun c hc => hp c (List.mem_append_left _ hc)
    rw [List.append_assoc, List.singleton_append] at l ⊢
    obtain ⟨x, y, rfl, lx, ly⟩ := l.split
    cases ly with
    | @step g _ _ z hg lz =>
      have adj {u v : List A} (lu : Lay k p u) (lv : Lay k r v)
          (j : Can op k R (u ++ (b ++ a) ++ v) (x ++ b ++ (g ++ a ++ z))) :
          ∃ ys, Can op k R ys (x ++ b ++ (g ++ a ++ z)) ∧ Finish k R a (p ++ b :: r) ys := by
        by_cases d : Needs R a b
        · refine ⟨_, j, .inr ⟨b, p, r, d, List.perm_middle.symm, ?_⟩⟩
          simpa using (lu.app (Lay.one k (b ++ a))).app lv
        have sw : Can op k R (a ++ b) (b ++ a) := exchange h (.inl ha.2)
          (fun t ht w hw _ e => d ⟨t, ht, w, hw, e⟩)
        have ln : Lay k (p ++ a :: b :: r) (u ++ (a ++ b) ++ v) := by
          simpa [List.append_assoc] using (lu.app ((Lay.one k a).app (Lay.one k b))).app lv
        obtain ⟨ys, i, f⟩ := ih ln ihp
        exact ⟨ys, i.trans ((sw.ctx u v).trans j), f⟩
      rcases closeGap (R := R) ha.2 hb.2 hg ha.1.ne hb.1.ne h with j | j
      · exact adj (by simpa using lx.app (.gap hg) : Lay k p (x ++ g)) lz
          (by simpa [List.append_assoc] using j.ctx x z)
      · exact adj lx ((Lay.gap hg).app lz) (by simpa [List.append_assoc] using j.ctx x z)

private abbrev Unique (R : A → A → Prop) (xs : List A) :=
  ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, R a b → R a c → b = c

/-- A contracted child has already used its unique external prerequisite inside the new job.
Hence any remaining external prerequisite must come from the parent. -/
private theorem external (h : Block op R a) (hu : Unique R xs) (nd : a.Nodup) (sub : a ⊆ xs)
    {y z : A} (hy : y ∈ xs) (hz : z ∈ xs) (ny : y ∉ a) (nz : z ∉ a)
    (dy : ∃ t ∈ a, R t y) (dz : ∃ t ∈ a, R t z) : y = z := by
  induction h generalizing y z with
  | atom x =>
    simp only [List.mem_singleton, exists_eq_left] at dy dz
    exact hu x (sub (by simp)) y hy z hz dy dz
  | @merge a b _ _ d _ ia ib =>
    obtain ⟨u, hub, v, hva, huv⟩ := d
    have sa : a ⊆ xs := fun _ h => sub (List.mem_append_left _ h)
    have sb : b ⊆ xs := fun _ h => sub (List.mem_append_right _ h)
    obtain ⟨na, nb, dis⟩ := List.nodup_append.mp nd
    have hvb : v ∉ b := fun h => dis _ hva _ h rfl
    have lift {w : A} (hw : w ∈ xs) (nw : w ∉ a ++ b) (dw : ∃ t ∈ a ++ b, R t w) :
        ∃ t ∈ a, R t w := by
      obtain ⟨t, ht, e⟩ := dw
      rcases List.mem_append.mp ht with h | h
      · exact ⟨t, h, e⟩
      have eq := ib nb sb hw (sa hva) (fun h => nw (List.mem_append_right _ h)) hvb
        ⟨t, h, e⟩ ⟨u, hub, huv⟩
      exact False.elim (nw (eq.symm ▸ List.mem_append_left _ hva))
    exact ia na sa hy hz (fun h => ny (List.mem_append_left _ h))
      (fun h => nz (List.mem_append_left _ h)) (lift hy ny dy) (lift hz nz dz)

private theorem same (hn : p.flatten.Nodup) (hb : b ∈ p) (hc : c ∈ p)
    {x : A} (xb : x ∈ b) (xc : x ∈ c) : b = c := by
  induction p with
  | nil => simp at hb
  | cons a p ih =>
    obtain ⟨_, nd, dis⟩ := List.nodup_append.mp hn
    rcases List.mem_cons.mp hb with rfl | hb <;> rcases List.mem_cons.mp hc with he | hc
    · exact he.symm
    · exact False.elim (dis x xb x (List.mem_flatten.mpr ⟨c, hc, xc⟩) rfl)
    · subst c; exact False.elim (dis x xc x (List.mem_flatten.mpr ⟨b, hb, xb⟩) rfl)
    · exact ih nd hb hc

private theorem parent (ha : Block op R a) (hn : (a ++ p.flatten).Nodup)
    (hu : Unique R (a ++ p.flatten)) (hb : b ∈ p) (hc : c ∈ p)
    (d : Needs R a b) (e : Needs R a c) : b = c := by
  obtain ⟨na, np, dis⟩ := List.nodup_append.mp hn
  obtain ⟨t, ht, y, hy, dy⟩ := d
  obtain ⟨u, hu', z, hz, dz⟩ := e
  have yp := List.mem_flatten.mpr ⟨b, hb, hy⟩
  have zp := List.mem_flatten.mpr ⟨c, hc, hz⟩
  have eq := external ha hu na (fun _ h => List.mem_append_left _ h)
    (List.mem_append_right _ yp) (List.mem_append_right _ zp)
    (fun h => dis _ h _ yp rfl) (fun h => dis _ h _ zp rfl) ⟨t, ht, dy⟩ ⟨u, hu', dz⟩
  exact same np hb hc hy (eq.symm ▸ hz)

private theorem minimum (ne : p ≠ []) (hg : ∀ b ∈ p, Good op k R b) :
    ∃ a ∈ p, ∀ b ∈ p, Before op a b := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    by_cases e : p = []
    · exact ⟨a, by simp, by simp [e, Before]⟩
    obtain ⟨b, hb, h⟩ := ih e (fun x hx => hg x (by simp [hx]))
    have n : ∀ b ∈ a :: p, b ≠ [] := fun b hb => (hg b hb).1.ne
    rcases total op a b with t | t
    · refine ⟨a, by simp, fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact le_rfl
      · exact trans (n _ (by simp)) (n _ (by simp [hb])) (n _ (by simp [hc])) t (h c hc)
    · refine ⟨b, by simp [hb], fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact t
      · exact h c hc

private theorem focus (ha : Good op k R a) (hg : ∀ b ∈ p, Good op k R b)
    (hm : ∀ b ∈ p, Before op a b) (perm : q.Perm (a :: p)) (l : Lay k q xs) :
    ∃ ys u, Can op k R ys xs ∧ u.Perm p ∧ Finish k R a u ys := by
  obtain ⟨s, t, rfl⟩ := List.mem_iff_append.mp (perm.symm.subset (List.mem_cons_self ..))
  have pe : (s ++ t).Perm p := (List.perm_middle.symm.trans perm).cons_inv
  obtain ⟨ys, j, f⟩ := slide ha l (fun b hb =>
    let h := pe.subset (List.mem_append_left _ hb)
    ⟨hg b h, hm b h⟩)
  exact ⟨ys, _, j, pe, f⟩

/-- The output works for all feasible permutations and preserves every lower rank bound,
so a minimum root removed before recursion can be prepended afterwards. -/
private structure Normal (op : A → SpineOp) (k : A → Bool) (R : A → A → Prop)
    (p q : List (List A)) : Prop where
  good : ∀ b ∈ q, Good op k R b
  sorted : q.Pairwise (Before op)
  lower : ∀ c, (∀ b ∈ p, Before op c b) → ∀ b ∈ q, Before op c b
  apply : ∀ {s xs}, s.Perm p → Lay k s xs → Sep k R xs → Legal R xs →
    ∃ ys, Can op k R ys xs ∧ Lay k q ys

private theorem rootStep (ha : Good op k R a) (hg : ∀ b ∈ p, Good op k R b)
    (hm : ∀ b ∈ p, Before op a b) (root : ¬ ∃ b ∈ p, Needs R a b)
    (n : Normal op k R p q) : Normal op k R (a :: p) (a :: q) where
  good b hb := (List.mem_cons.mp hb).elim (fun e => e.symm ▸ ha) (n.good b)
  sorted := List.pairwise_cons.mpr ⟨n.lower a hm, n.sorted⟩
  lower c hc b hb := (List.mem_cons.mp hb).elim (fun e => hc b (by simp [e]))
    (n.lower c (fun x hx => hc x (List.mem_cons_of_mem _ hx)) b)
  apply perm l sep leg := by
    obtain ⟨ys, u, j, pe, f⟩ := focus ha hg hm perm l
    rcases f with l | ⟨b, s, t, d, e, _⟩
    · cases l with
      | @step g _ _ zs h ls =>
        have sz : Sep k R zs := fun x hx y hy => sep x (j.perm.subset (List.mem_append_right _ hx))
          y (j.perm.subset (List.mem_append_right _ hy))
        obtain ⟨w, i, lw⟩ := n.apply pe ls sz (List.pairwise_append.mp (j.safe sep leg)).2.1
        have ii : Can op k R (g ++ a ++ w) (g ++ a ++ zs) := by simpa using i.ctx (g ++ a) []
        exact ⟨_, ii.trans j, .step h lw⟩
    · exact False.elim (root ⟨b, (e.trans pe).subset (by simp), d⟩)

private theorem mergeStep (ha : Good op k R a) (hg : ∀ c ∈ b :: p, Good op k R c)
    (hm : ∀ c ∈ b :: p, Before op a c) (d : Needs R a b)
    (hn : (a ++ (b :: p).flatten).Nodup) (hu : Unique R (a ++ (b :: p).flatten))
    (n : Normal op k R ((b ++ a) :: p) q) : Normal op k R (a :: b :: p) q where
  good := n.good
  sorted := n.sorted
  lower c hc := n.lower c (by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact compound (hc b (by simp)) (hc a (by simp))
    · exact hc x (by simp [hx]))
  apply perm l sep leg := by
    obtain ⟨ys, u, j, pe, f⟩ := focus ha hg hm perm l
    have sepy : Sep k R ys := fun x hx y hy => sep x (j.perm.subset hx) y (j.perm.subset hy)
    have ly := j.safe sep leg
    rcases f with l | ⟨c, s, t, e, pc, lc⟩
    · cases l with
      | step _ ls =>
        obtain ⟨x, hx, y, hy, edge⟩ := d
        have yf := List.mem_flatten.mpr ⟨b, pe.symm.subset (by simp), hy⟩
        rw [ls.extract (fun c hc => (hg c (pe.subset hc)).2)] at yf
        exact False.elim ((List.pairwise_append.mp ly).2.2 x (List.mem_append_right _ hx)
          y (List.mem_filter.mp yf).1 edge)
    · have eq := parent ha.1 hn hu (List.mem_cons_self ..) ((pc.trans pe).subset (by simp)) d e
      subst c
      obtain ⟨w, i, lw⟩ := n.apply (List.perm_middle.trans
        (((pc.trans pe).cons_inv).cons (b ++ a))) lc sepy ly
      exact ⟨w, i.trans j, lw⟩

private theorem uniqueSub (h : Unique R xs) (s : ys ⊆ xs) : Unique R ys :=
  fun x hx y hy z hz => h x (s hx) y (s hy) z (s hz)

private theorem Normal.reorder (h : Normal op k R q r) (e : p.Perm q) : Normal op k R p r where
  good := h.good
  sorted := h.sorted
  lower c hc := h.lower c (fun b hb => hc b (e.symm.subset hb))
  apply u := h.apply (u.trans e)

private theorem build (p : List (List A)) (hg : ∀ b ∈ p, Good op k R b)
    (hn : p.flatten.Nodup) (hu : Unique R p.flatten) : ∃ q, Normal op k R p q := by
  by_cases ne : p = []
  · subst p
    refine ⟨[], hg, .nil, fun _ h => h, ?_⟩
    intro s xs e l _ _
    have : s = [] := by simpa using e
    subst s
    exact ⟨_, .id, l⟩
  obtain ⟨a, ha, hm⟩ := minimum ne hg
  have ga := hg a ha
  obtain ⟨u, v, ep⟩ := List.mem_iff_append.mp ha
  let t := u ++ v
  have e : p.Perm (a :: t) := ep ▸ List.perm_middle
  have gt : ∀ b ∈ t, Good op k R b := fun b hb => hg b (e.symm.subset (List.mem_cons_of_mem _ hb))
  have mt : ∀ b ∈ t, Before op a b := fun b hb => hm b (e.symm.subset (List.mem_cons_of_mem _ hb))
  have len : t.length + 1 = p.length := e.length_eq.symm
  by_cases d : ∃ b ∈ t, Needs R a b
  · obtain ⟨b, hb, db⟩ := d
    obtain ⟨i, j, et⟩ := List.mem_iff_append.mp hb
    let w := i ++ j
    have f : t.Perm (b :: w) := et ▸ List.perm_middle
    have g := e.trans (f.cons a)
    have gb := gt b hb
    have gm : Good op k R (b ++ a) := ⟨.merge gb.1 ga.1 db (mt b hb),
      fun x hx => (List.mem_append.mp hx).elim (gb.2 x) (ga.2 x)⟩
    have gw : ∀ c ∈ (b ++ a) :: w, Good op k R c := fun c hc =>
      (List.mem_cons.mp hc).elim (fun eq => eq.symm ▸ gm)
        (fun h => gt c (f.symm.subset (List.mem_cons_of_mem _ h)))
    have perm : p.flatten.Perm ((b ++ a) :: w).flatten := by
      refine g.flatten.trans ?_
      simpa [List.append_assoc] using (List.perm_append_comm (l₁ := a) (l₂ := b)).append_right w.flatten
    have shorter : ((b ++ a) :: w).length < p.length := by
      rw [← len, f.length_eq]; simp
    obtain ⟨q, n⟩ := build _ gw (perm.nodup hn) (uniqueSub hu perm.symm.subset)
    exact ⟨q, (mergeStep ga (fun c hc => gt c (f.symm.subset hc)) (fun c hc => mt c
      (f.symm.subset hc)) db (g.flatten.nodup hn) (uniqueSub hu g.flatten.symm.subset) n).reorder g⟩
  · have sub : t.flatten ⊆ p.flatten := fun _ h => e.flatten.symm.subset (List.mem_append_right _ h)
    obtain ⟨q, n⟩ := build t gt (List.nodup_append.mp (e.flatten.nodup hn)).2.1 (uniqueSub hu sub)
    exact ⟨_, (rootStep ga gt mt d n).reorder e⟩
termination_by p.length
decreasing_by all_goals first | exact shorter | exact Nat.lt_of_succ_le len.le

/-- Choose one block sequence for all schedules with the same selected multiset.
Foreign atoms and their multiplicities may vary; each schedule keeps its own foreign order. -/
theorem normalizeUniform (op : A → SpineOp) (keep : A → Bool) (requires : A → A → Prop)
    (xs : List A) (hn : xs.Nodup)
    (huniq : ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, requires a b → requires a c → b = c) :
    ∃ blocks : List (List A), ∀ zs : List A, (zs.filter keep).Perm (xs.filter keep) →
      zs.Pairwise (fun a b => ¬ requires a b) →
      (∀ a ∈ zs, ∀ b ∈ zs, requires a b → keep a = keep b) →
      ∃ ys : List A, ys.Perm zs ∧ ys.Pairwise (fun a b => ¬ requires a b) ∧
        ys.filter (fun a => !keep a) = zs.filter (fun a => !keep a) ∧
        coefficient op ys ≤ coefficient op zs ∧
        blocks.flatten = ys.filter keep ∧ (∀ b ∈ blocks, b ≠ []) ∧
        blocks.Pairwise (fun a b => (multiplier op a - 1) * coefficient op b ≤
          (multiplier op b - 1) * coefficient op a) ∧
        (∀ b ∈ blocks, Block op requires b ∧ ∃ l r, ys = l ++ b ++ r) := by
  let p := (xs.filter keep).map (fun x => [x])
  have hg : ∀ b ∈ p, Good op keep requires b := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    exact ⟨.atom x, by simp [Color, (List.mem_filter.mp hx).2]⟩
  have e : p.flatten = xs.filter keep := (Lay.initial keep xs).extract (fun b hb => (hg b hb).2)
  obtain ⟨q, n⟩ := build p hg (by rw [e]; exact hn.filter _)
    (uniqueSub huniq (by rw [e]; exact fun _ h => (List.mem_filter.mp h).1))
  refine ⟨q, fun zs pe leg sep => ?_⟩
  obtain ⟨ys, j, l⟩ := n.apply (pe.map (fun x => [x])) (Lay.initial keep zs) sep leg
  refine ⟨ys, j.perm, j.safe sep leg, j.foreign, j.cost, l.extract (fun b hb => (n.good b hb).2),
    fun b hb => (n.good b hb).1.ne, n.sorted, fun b hb => ⟨(n.good b hb).1, ?_⟩⟩
  obtain ⟨s, t, rfl⟩ := List.mem_iff_append.mp hb
  obtain ⟨x, y, he, _, _⟩ := l.split
  exact ⟨x, y, he⟩

end IK

/-! ## Concrete spine decomposition

A frame remembers the actual crossing edge and a whole (possibly bushy)
operand. The only order constraint is that its parent has already appeared. -/

structure Frame (p : Problem Rel) where
  tree : JoinTree Rel
  parent : Rel
  child : Rel
  legal : On p tree.leafSet tree
  inside : child ∈ tree.leafSet
  outside : parent ∉ tree.leafSet
  link : (queryGraph p).Adj parent child

namespace Frame

def needs (a b : Frame p) : Prop := a.parent ∈ b.tree.leafSet

def Ordered (xs : List (Frame p)) : Prop := xs.Pairwise (fun a b => ¬ a.needs b)

def assemble (seed : JoinTree Rel) (xs : List (Frame p)) := seed.appendSpine (xs.map tree)

@[simp] theorem assemble_nil (seed : JoinTree Rel) : assemble (p := p) seed [] = seed := rfl

@[simp] theorem assemble_cons (seed : JoinTree Rel) (a : Frame p) (xs : List (Frame p)) :
    assemble seed (a :: xs) = assemble (seed.join a.tree) xs := rfl

theorem assemble_append (seed : JoinTree Rel) (xs ys : List (Frame p)) :
    assemble seed (xs ++ ys) = assemble (assemble seed xs) ys := by
  simp [assemble, appendSpine_append]

theorem leaves_assemble (seed : JoinTree Rel) (xs : List (Frame p)) :
    (assemble seed xs).leaves = seed.leaves ++ xs.flatMap (fun a => a.tree.leaves) := by
  induction xs generalizing seed with
  | nil => simp
  | cons a xs ih => simp [ih, List.append_assoc]

theorem mem_assemble {seed : JoinTree Rel} {xs : List (Frame p)} {x : Rel} :
    x ∈ (assemble seed xs).leafSet ↔ x ∈ seed.leafSet ∨ ∃ a ∈ xs, x ∈ a.tree.leafSet := by
  simp [leafSet, leaves_assemble]

theorem proper_operand {a : Frame p} {xs : List (Frame p)} (ha : a ∈ xs) (seed : JoinTree Rel) :
    ProperSubtree a.tree (assemble seed xs) := by
  obtain ⟨l, r, rfl⟩ := List.append_of_mem ha
  rw [assemble_append, assemble_cons]
  suffices ∀ (t : JoinTree Rel) (zs : List (Frame p)), ProperSubtree a.tree t →
      ProperSubtree a.tree (assemble t zs) from this _ _ (Or.inr (.refl _))
  intro t zs
  induction zs generalizing t with
  | nil => exact id
  | cons z zs ih =>
    intro h
    apply ih
    left
    cases t with
    | leaf => exact False.elim h
    | join => exact Or.elim h Subtree.left Subtree.right

omit [Fintype Rel] in
private theorem cherries_replace {a a' : JoinTree Rel} (b : JoinTree Rel)
    (hn : a.leaves.Nodup) (hn' : a'.leaves.Nodup) (he : a'.leafSet = a.leafSet)
    (hc : (cherries a').Perm (cherries a)) :
    (cherries (a'.join b)).Perm (cherries (a.join b)) := by
  by_cases h : a.leafSet.card = 1
  · obtain ⟨x, rfl⟩ := (leafSet_card_eq_one_iff_leaf hn).mp h
    obtain ⟨y, rfl⟩ := (leafSet_card_eq_one_iff_leaf hn').mp (he ▸ h)
    simp only [leafSet_leaf, Finset.singleton_inj] at he
    rw [he]
  · have h' : a'.leafSet.card ≠ 1 := by rw [he]; exact h
    cases a with
    | leaf => simp at h
    | join =>
      cases a' with
      | leaf => simp at h'
      | join => exact hc.append_right (cherries b)

omit [Fintype Rel] in
private theorem cherries_join (a b c : JoinTree Rel) :
    cherries ((a.join b).join c) = cherries (a.join b) ++ cherries c := rfl

omit [Fintype Rel] in
private theorem cherries_join_right (a b c : JoinTree Rel) :
    cherries (a.join (b.join c)) = cherries a ++ cherries (b.join c) := by cases a <;> rfl

omit [Fintype Rel] in
private theorem cherries_comm (a b : JoinTree Rel) :
    (cherries (a.join b)).Perm (cherries (b.join a)) := by
  cases a <;> cases b
  · rename_i x y
    change List.Perm ([{x,y}] : List (Finset Rel)) [{y,x}]
    rw [Finset.pair_comm]
  · rw [cherries_join_right, cherries_join]; exact List.perm_append_comm
  · rw [cherries_join, cherries_join_right]; exact List.perm_append_comm
  · rw [cherries_join, cherries_join]; exact List.perm_append_comm

/-- Actual siblings from the anchor leaf up to the root, in source order. -/
def siblings (u : Rel) : JoinTree Rel → List (JoinTree Rel)
  | .leaf _ => []
  | .join l r => if u ∈ l.leafSet then siblings u l ++ [r] else siblings u r ++ [l]

/-- Commuting children to put the anchor on the left does not change cost. -/
theorem decompose {t : JoinTree Rel} (ht : On p S t) (hu : u ∈ S) :
    ∃ xs : List (Frame p), Ordered xs ∧ (∀ i ∈ xs, i.parent ∈ S) ∧ On p S (assemble (.leaf u) xs) ∧
      COut p (assemble (.leaf u) xs) = COut p t ∧ (cherries (assemble (.leaf u) xs)).Perm (cherries t) ∧
      xs.map tree = siblings u t := by
  induction t generalizing S with
  | leaf x =>
    have h : u = x := Finset.mem_singleton.mp (ht.1.symm ▸ hu : u ∈ (leaf x).leafSet)
    subst x
    exact ⟨[], List.Pairwise.nil, by simp, ht, rfl, .refl _, rfl⟩
  | join l r ihl ihr =>
    obtain ⟨hl, hr, hc⟩ := joinChildren ht
    have extend {a b : JoinTree Rel} (ha : On p a.leafSet a) (hb : On p b.leafSet b)
        (hab : Legal p S a.leafSet b.leafSet)
        (ih : ∃ xs : List (Frame p), Ordered xs ∧ (∀ i ∈ xs, i.parent ∈ a.leafSet) ∧ On p a.leafSet (assemble (.leaf u) xs) ∧
        COut p (assemble (.leaf u) xs) = COut p a ∧ (cherries (assemble (.leaf u) xs)).Perm (cherries a) ∧
        xs.map tree = siblings u a)
        (he : COut p (a.join b) = COut p (l.join r))
        (hch : (cherries (a.join b)).Perm (cherries (l.join r)))
        (hor : siblings u (l.join r) = siblings u a ++ [b]) :
        ∃ xs : List (Frame p), Ordered xs ∧ (∀ i ∈ xs, i.parent ∈ S) ∧ On p S (assemble (.leaf u) xs) ∧
        COut p (assemble (.leaf u) xs) = COut p (l.join r) ∧
          (cherries (assemble (.leaf u) xs)).Perm (cherries (l.join r)) ∧
          xs.map tree = siblings u (l.join r) := by
      obtain ⟨xs, ho, hp, hon, hcost, hperm, horig⟩ := ih
      obtain ⟨x, hx, y, hy, hxy⟩ := hab.2.2.1
      have hn := Finset.disjoint_left.mp hab.2.1 hx
      let f : Frame p := ⟨b, x, y, hb, hy, hn, fun eq => hn (eq.symm ▸ hy), hxy⟩
      refine ⟨xs ++ [f], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine List.pairwise_append.mpr ⟨ho, by simp, ?_⟩
        intro i hi j hj
        obtain rfl := List.mem_singleton.mp hj
        exact Finset.disjoint_left.mp hab.2.1 (hp i hi)
      · intro i hi
        rw [← hab.1]
        apply Finset.mem_union_left
        rcases List.mem_append.mp hi with hi | hi
        · exact hp i hi
        · obtain rfl := List.mem_singleton.mp hi
          exact hx
      · rw [assemble_append]; exact glue hab hon hb
      · rw [assemble_append, ← he, assemble_cons, assemble_nil, COut_join, hcost, hon.1, COut_join]
      · rw [assemble_append]
        exact (cherries_replace b ha.2.1 hon.2.1 hon.1 hperm).trans hch
      · rw [List.map_append, horig, hor]; rfl
    have hu' := Finset.mem_union.mp (hc.1.symm ▸ hu : u ∈ l.leafSet ∪ r.leafSet)
    rcases hu' with hul | hur
    · exact extend hl hr hc (ihl hl hul) rfl (.refl _) (by simp [siblings, hul])
    · obtain ⟨x, hx, y, hy, hxy⟩ := hc.2.2.1
      exact extend hr hl ⟨(Finset.union_comm _ _).trans hc.1, hc.2.1.symm,
        ⟨y, hy, x, hx, hxy.symm⟩, ⟨_, hr⟩, ⟨_, hl⟩⟩ (ihr hr hur)
        (by simp [Finset.union_comm, add_right_comm]) (cherries_comm _ _)
        (by simp [siblings, Finset.disjoint_right.mp hc.2.1 hur])

variable (d : Factors p)

noncomputable def factor (a : Frame p) : Rat := d.raw a.tree.leafSet * d.edge {a.parent, a.child}

theorem factor_nn (a : Frame p) : 0 ≤ a.factor d := by
  exact mul_nonneg (d.raw_nn _) (d.edge_nn _ (mem_queryEdges.mpr
    ⟨_, _, a.link.ne, a.link.2, rfl⟩))

noncomputable def op (a : Frame p) : SpineOp := atomicOp (a.factor d) (a.factor_nn d)

private theorem join_raw (hg : (queryGraph p).IsAcyclic) {seed : JoinTree Rel} {a : Frame p}
    (h : On p (seed.leafSet ∪ a.tree.leafSet) (seed.join a.tree)) (hp : a.parent ∈ seed.leafSet) :
    d.raw (seed.leafSet ∪ a.tree.leafSet) = d.raw seed.leafSet * a.factor d := by
  obtain ⟨⟨e, _, hnL, hnR, he⟩, _⟩ := treeEdgeSplit_of_isAcyclic hg h.2.1 h.2.2
  have hd := children_leafSets_disjoint _ _ h.2.1
  have he' : ({a.parent, a.child} : Finset Rel) ∈ edgesIn (queryEdges p)
      (seed.leafSet ∪ a.tree.leafSet) := Finset.mem_filter.mpr
    ⟨mem_queryEdges.mpr ⟨_, _, a.link.ne, a.link.2, rfl⟩, Finset.insert_subset_iff.mpr
      ⟨Finset.mem_union_left _ hp, Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ a.inside)⟩⟩
  rw [he] at he'
  have eq : {a.parent, a.child} = e := by
    rcases Finset.mem_insert.mp he' with heq | hm
    · exact heq
    rcases Finset.mem_union.mp hm with hm | hm
    · exact (Finset.disjoint_left.mp hd ((Finset.mem_filter.mp hm).2 (by simp)) a.inside).elim
    · exact (a.outside ((Finset.mem_filter.mp hm).2 (by simp))).elim
  unfold factor Factors.raw
  rw [eq, he, Finset.prod_insert (by simp [hnL, hnR]), Finset.prod_union hd,
    Finset.prod_union (edgesIn_disjoint (fun _ hh => (queryEdges_card hh).ge) hd)]
  ring

noncomputable def payload (a : Frame p) := (a.tree, a.factor d)

variable {d}

/-- The order constraint is purely combinatorial. Cardinality factors and
validity of the resulting join are derived together. -/
theorem realize {m : Messages d} (hg : (queryGraph p).IsAcyclic) (hf : d.floor ≤ m.pMin u)
    {seed : JoinTree Rel} (hs : On p seed.leafSet seed) (hu : u ∈ seed.leafSet)
    {xs : List (Frame p)} (ho : Ordered xs) (hn : (assemble seed xs).leaves.Nodup)
    (hp : ∀ a ∈ xs, a.parent ∈ (assemble seed xs).leafSet) :
    NoCrossProducts p (assemble seed xs) ∧ SpineFactors p seed.leafSet (xs.map (payload d)) := by
  induction xs generalizing seed with
  | nil => exact ⟨hs.2.2, trivial⟩
  | cons a xs ih =>
    obtain ⟨ha, ho⟩ := List.pairwise_cons.mp ho
    have hpar : a.parent ∈ seed.leafSet := by
      rcases mem_assemble.mp (hp a List.mem_cons_self) with h | ⟨b, hb, hh⟩
      · exact h
      rcases List.mem_cons.mp hb with rfl | hb
      · exact (b.outside hh).elim
      · exact (ha b hb hh).elim
    have hnd : (seed.join a.tree).leaves.Nodup := by
      rw [assemble_cons, leaves_assemble] at hn
      exact (List.nodup_append.mp hn).1
    have hj : On p (seed.leafSet ∪ a.tree.leafSet) (seed.join a.tree) :=
      ⟨leafSet_join _ _, hnd, ⟨a.parent, hpar, a.child, a.inside, a.link.2⟩, hs.2.2, a.legal.2.2⟩
    have hu' := Finset.mem_union_left a.tree.leafSet hu
    obtain ⟨hvalid, hrest⟩ := ih ⟨rfl, hj.2⟩ (by rw [leafSet_join]; exact hu') ho hn
      (fun b hb => hp b (List.mem_cons_of_mem _ hb))
    refine ⟨hvalid, ?_, by simpa only [leafSet_join] using hrest⟩
    rw [m.floor_free hg hf (connected_on hj) hu', m.floor_free hg hf (connected_on hs) hu,
      join_raw d hg hj hpar]

private theorem charges (p : Problem Rel) (d : Factors p) (xs : List (Frame p)) (P : Rat) :
    spineCharges p P (xs.map (payload d)) = P * coefficient (op d) xs +
      (xs.map (fun a => COut p a.tree)).sum := by
  induction xs generalizing P with
  | nil => change 0 = P * 0 + 0; ring
  | cons a xs ih =>
    have he : coefficient (op d) (a :: xs) = a.factor d + a.factor d * coefficient (op d) xs := rfl
    rw [he, List.map_cons, List.map_cons, List.sum_cons]
    change P * a.factor d + COut p a.tree + spineCharges p (P * a.factor d) (xs.map (payload d)) = _
    rw [ih]
    ring

theorem realized_cost {seed : JoinTree Rel} {xs : List (Frame p)}
    (h : SpineFactors p seed.leafSet (xs.map (payload d))) :
    COut p (assemble seed xs) = COut p seed + (p.card seed.leafSet * coefficient (op d) xs +
      (xs.map (fun a => COut p a.tree)).sum) := by
  have he := appendSpine_cost (t := seed) h
  rw [charges, List.map_map] at he
  exact he

/-- A new placement is legal as soon as it respects the edge precedence.
The foreign costs are unchanged, even if an operand is itself floored. -/
theorem reorder {m : Messages d} (hg : (queryGraph p).IsAcyclic) (hf : d.floor ≤ m.pMin u)
    {seed : JoinTree Rel} (hs : On p seed.leafSet seed) (hu : u ∈ seed.leafSet)
    {xs ys : List (Frame p)} (ht : On p S (assemble seed xs)) (ho : Ordered xs)
    (hp : ∀ a ∈ xs, a.parent ∈ S) (hperm : ys.Perm xs) (hy : Ordered ys)
    (hc : coefficient (op d) ys ≤ coefficient (op d) xs) :
    On p S (assemble seed ys) ∧ COut p (assemble seed ys) ≤ COut p (assemble seed xs) := by
  have he : (assemble seed ys).leafSet = S := by
    rw [← ht.1]
    ext x; simp only [mem_assemble, hperm.mem_iff]
  have hn : (assemble seed ys).leaves.Nodup := by
    rw [leaves_assemble]
    exact ((hperm.flatMap_right _).append_left _).nodup_iff.mpr (by
      rw [← leaves_assemble]; exact ht.2.1)
  obtain ⟨hnc, hfy⟩ := realize hg hf hs hu hy hn (by
    rw [he]; exact fun a ha => hp a (hperm.mem_iff.mp ha))
  have hfx := (realize hg hf hs hu ho ht.2.1 (by rw [ht.1]; exact hp)).2
  refine ⟨⟨he, hn, hnc⟩, ?_⟩
  rw [realized_cost hfx, realized_cost hfy, (hperm.map (fun a => COut p a.tree)).sum_eq]
  exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left hc (d.card_nn _)) le_rfl)

/-! ## ASI inside arbitrary prefix and continuation contexts -/

noncomputable def product (d : Factors p) : List (Frame p) → AffOp := IK.prod (op d)

theorem product_append (d : Factors p) (xs ys : List (Frame p)) :
    product d (xs ++ ys) = product d xs * product d ys := IK.prod_app _ _ _

private theorem proper (d : Factors p) (xs : List (Frame p)) (hn : xs ≠ []) :
    ∃ a : SpineOp, product d xs = a.toAff := IK.realize _ hn

def rank (d : Factors p) : List (Frame p) → List (Frame p) → Prop := IK.Before (op d)

theorem rank_iff (d : Factors p) (a b : List (Frame p)) : rank d a b ↔
    (product d (a ++ b)).C ≤ (product d (b ++ a)).C := by
  change ((product d a).T - 1) * (product d b).C ≤
    ((product d b).T - 1) * (product d a).C ↔ _
  rw [product_append, product_append, AffOp.mul_C, AffOp.mul_C]
  constructor <;> intro h <;> linarith

private theorem push_context (pre post : List (Frame p)) {xs ys : List (Frame p)}
    (ht : (product d ys).T = (product d xs).T) (hc : (product d ys).C ≤ (product d xs).C) :
    coefficient (op d) (pre ++ ys ++ post) ≤ coefficient (op d) (pre ++ xs ++ post) := by
  change (product d _).C ≤ (product d _).C
  simp only [product_append, AffOp.mul_C, AffOp.mul_T, ht]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (product d pre).hT)) le_rfl

def Before (xs ys : List (Frame p)) : Prop := ∀ a ∈ xs, ∀ b ∈ ys, ¬ a.needs b

private theorem ordered_swap {pre xs ys post : List (Frame p)}
    (ho : Ordered (pre ++ (xs ++ ys) ++ post)) (hb : Before ys xs) :
    Ordered (pre ++ (ys ++ xs) ++ post) := by
  simp only [Ordered, List.pairwise_append, List.mem_append] at ho ⊢
  unfold Before at hb
  grind

def Improves (p : Problem Rel) (S : Finset Rel) (seed : JoinTree Rel)
    (xs ys : List (Frame p)) : Prop :=
  On p S (assemble seed ys) ∧ COut p (assemble seed ys) ≤ COut p (assemble seed xs)

/-- Adjacent independent blocks, including arbitrary bushy operands. -/
theorem adjacent_exchange {m : Messages d} (hg : (queryGraph p).IsAcyclic)
    (hf : d.floor ≤ m.pMin u) {seed : JoinTree Rel} (hs : On p seed.leafSet seed)
    (hu : u ∈ seed.leafSet) (pre a b post : List (Frame p))
    (ht : On p S (assemble seed (pre ++ (b ++ a) ++ post)))
    (hp : ∀ i ∈ pre ++ (b ++ a) ++ post, i.parent ∈ S)
    (ho : Ordered (pre ++ (b ++ a) ++ post)) (hb : Before a b) (hr : rank d a b) :
    Improves p S seed (pre ++ (b ++ a) ++ post) (pre ++ (a ++ b) ++ post) := by
  refine reorder hg hf hs hu ht ho hp ((List.perm_append_comm.append_left pre).append_right post)
    (ordered_swap ho hb) (push_context pre post ?_ ((rank_iff d a b).mp hr))
  rw [product_append, product_append, AffOp.mul_T, AffOp.mul_T, mul_comm]

private theorem merge_choice (a b gap : List (Frame p)) (ha : a ≠ []) (hb : b ≠ [])
    (hr : rank d b a) :
    (product d (gap ++ a ++ b)).C ≤ (product d (a ++ gap ++ b)).C ∨
    (product d (a ++ b ++ gap)).C ≤ (product d (a ++ gap ++ b)).C := by
  by_cases hg : gap = []
  · simp [hg]
  obtain ⟨A, hA⟩ := proper d a ha
  obtain ⟨B, hB⟩ := proper d b hb
  obtain ⟨M, hM⟩ := proper d gap hg
  have h : rankLe B A := by
    change ((product d b).T - 1) * (product d a).C ≤
      ((product d a).T - 1) * (product d b).C at hr
    rw [hA, hB] at hr
    exact hr
  have hc := bushyInterleavedBlockMerge (m := M) (P := 1) zero_le_one h
  simp only [product_append, hA, hB, hM, ← toAff_comp, SpineOp.toAff_C]
  simpa only [spineCost, one_mul] using hc

/-- Merge an inverted dependency without commuting the dependent blocks.
Only the outside gap moves, as a whole. -/
theorem interleaved_merge {m : Messages d} (hg : (queryGraph p).IsAcyclic)
    (hf : d.floor ≤ m.pMin u) {seed : JoinTree Rel} (hs : On p seed.leafSet seed)
    (hu : u ∈ seed.leafSet) (pre a gap b post : List (Frame p)) (ha : a ≠ []) (hb : b ≠ [])
    (ht : On p S (assemble seed (pre ++ (a ++ gap ++ b) ++ post)))
    (hp : ∀ i ∈ pre ++ (a ++ gap ++ b) ++ post, i.parent ∈ S)
    (ho : Ordered (pre ++ (a ++ gap ++ b) ++ post))
    (hga : Before gap a) (hbg : Before b gap) (hr : rank d b a) :
    Improves p S seed (pre ++ (a ++ gap ++ b) ++ post) (pre ++ (gap ++ a ++ b) ++ post) ∨
    Improves p S seed (pre ++ (a ++ gap ++ b) ++ post) (pre ++ (a ++ b ++ gap) ++ post) := by
  rcases merge_choice a b gap ha hb hr with hc | hc
  · left
    refine reorder hg hf hs hu ht ho hp
      (((List.perm_append_comm.append_right b).append_left pre).append_right post) ?_
      (push_context pre post ?_ hc)
    · simpa only [List.append_assoc] using ordered_swap (pre := pre) (post := b ++ post)
        (by simpa only [List.append_assoc] using ho) hga
    · simp only [product_append, AffOp.mul_T]; ring
  · right
    have hperm : (a ++ b ++ gap).Perm (a ++ gap ++ b) := by
      rw [List.append_assoc, List.append_assoc]
      exact List.perm_append_comm.append_left _
    refine reorder hg hf hs hu ht ho hp ((hperm.append_left _).append_right _) ?_
      (push_context pre post ?_ hc)
    · simpa only [List.append_assoc] using ordered_swap (pre := pre ++ a) (post := post)
        (by simpa only [List.append_assoc] using ho) hbg
    · simp only [product_append, AffOp.mul_T]; ring

/-- Same-anchor exchange is a disjunction, not a literal swap through `gap`.
The gap may contain arbitrarily many bushy joins. -/
theorem bushy_asi_exchange {m : Messages d} (hg : (queryGraph p).IsAcyclic)
    (hf : d.floor ≤ m.pMin u) {seed : JoinTree Rel} (hs : On p seed.leafSet seed)
    (hu : u ∈ seed.leafSet) (pre a gap b post : List (Frame p)) (ha : a ≠ []) (hb : b ≠ [])
    (ht : On p S (assemble seed (pre ++ (b ++ gap ++ a) ++ post)))
    (hp : ∀ i ∈ pre ++ (b ++ gap ++ a) ++ post, i.parent ∈ S)
    (ho : Ordered (pre ++ (b ++ gap ++ a) ++ post)) (hab : Before a b)
    (hgb : Before gap b) (hag : Before a gap) (hr : rank d a b) :
    Improves p S seed (pre ++ (b ++ gap ++ a) ++ post) (pre ++ (gap ++ a ++ b) ++ post) ∨
    Improves p S seed (pre ++ (b ++ gap ++ a) ++ post) (pre ++ (a ++ b ++ gap) ++ post) := by
  rcases interleaved_merge hg hf hs hu pre b gap a post hb ha ht hp ho hgb hag hr with h | h
  · left
    have h' := adjacent_exchange hg hf hs hu (pre ++ gap) a b post (S := S)
      (by simpa only [List.append_assoc] using h.1)
      (by simp only [List.mem_append] at hp ⊢; grind)
      (by simpa only [List.append_assoc] using ordered_swap (pre := pre) (post := a ++ post)
             (by simpa only [List.append_assoc] using ho) hgb) hab hr
    simp only [Improves, List.append_assoc] at h h' ⊢
    exact ⟨h'.1, h'.2.trans h.2⟩
  · right
    have h' := adjacent_exchange hg hf hs hu pre a b (gap ++ post) (S := S)
      (by simpa only [List.append_assoc] using h.1)
      (by simp only [List.mem_append] at hp ⊢; grind)
      (by simpa only [List.append_assoc] using ordered_swap (pre := pre ++ b) (post := post)
             (by simpa only [List.append_assoc] using ho) hag) hab hr
    simp only [Improves, List.append_assoc] at h h' ⊢
    exact ⟨h'.1, h'.2.trans h.2⟩

/-- The rank and the fixed internal charges come from the concrete operands;
the downstream slope need not be nonnegative. -/
theorem affine_exchange {m : Messages d} (hf : d.floor ≤ m.pMin u)
    (hg : (queryGraph p).IsAcyclic) (hc : Connected p S) (hu : u ∈ S)
    (a gap b : List (Frame p)) (ha : a ≠ []) (hb : b ≠ []) (hg' : gap ≠ [])
    (hr : rank d a b) (F₀ σ : Rat) :
    affineContextCost (d.raw S) F₀ σ (product d (a ++ b ++ gap)) ≤
      affineContextCost (p.card S) F₀ σ (product d (b ++ gap ++ a)) ∨
    affineContextCost (d.raw S) F₀ σ (product d (gap ++ a ++ b)) ≤
      affineContextCost (p.card S) F₀ σ (product d (b ++ gap ++ a)) := by
  obtain ⟨A, hA⟩ := proper d a ha
  obtain ⟨B, hB⟩ := proper d b hb
  obtain ⟨M, hM⟩ := proper d gap hg'
  change ((product d a).T - 1) * (product d b).C ≤
    ((product d b).T - 1) * (product d a).C at hr
  rw [hA, hB] at hr
  simp only [m.floor_free hg hf hc hu, product_append, hA, hB, hM, ← toAff_comp]
  exact affineCutExchange (d.raw_nn _) (a := A) (b := B) hr

end Frame

/-! ## Heavy branches under a strict residual cap -/

/-- Any union of components hanging off u, not necessarily a star. -/
structure Branch (p : Problem Rel) (u : Rel) (T : Finset Rel) : Prop where
  outside : u ∉ T
  boundary : ∀ x ∈ T, ∀ y, CrossAdj p x y → y ∉ T → y = u

variable {T : Finset Rel}

private theorem Branch.closed (h : Branch p u T) (hc : Connected p S) (hu : u ∉ S)
    (x : Rel) (hx : x ∈ S) (ht : x ∈ T) : S ⊆ T := by
  refine grow hc hx (fun A => A ⊆ S → A ⊆ T) ?_ ?_ (Finset.Subset.refl _)
  · exact fun _ => Finset.singleton_subset_iff.mpr ht
  · intro A a b ih _ ha _ hadj hs
    obtain ⟨hb, hs⟩ := Finset.insert_subset_iff.mp hs
    exact Finset.insert_subset_iff.mpr ⟨by_contra (fun hn =>
      hu ((h.boundary a (ih hs ha) b hadj.2 hn) ▸ hb)), ih hs⟩

namespace Frame

def heavy (T : Finset Rel) (a : Frame p) : Bool := decide (a.child ∈ T)

variable {xs : List (Frame p)}

private theorem distinct (hn : (assemble (.leaf u) xs).leaves.Nodup) :
    (∀ a ∈ xs, u ∉ a.tree.leafSet) ∧ xs.Nodup ∧
    ∀ a ∈ xs, ∀ b ∈ xs, ∀ x ∈ a.tree.leafSet, x ∈ b.tree.leafSet → a = b := by
  rw [leaves_assemble, leaves_leaf, List.nodup_append] at hn
  refine ⟨?_, ?_⟩
  · intro a ha hu
    exact hn.2.2 u (by simp) u (List.mem_flatMap.mpr ⟨a, ha, by simpa [leafSet] using hu⟩) rfl
  have hd : xs.Pairwise (fun a b => Disjoint a.tree.leafSet b.tree.leafSet) := by
    refine (List.nodup_flatMap.mp hn.2.1).2.imp ?_
    intro a b h
    change List.Disjoint a.tree.leaves b.tree.leaves at h
    simpa [Finset.disjoint_left, leafSet, List.disjoint_left] using h
  have aux {a b : Frame p} (h : Disjoint a.tree.leafSet b.tree.leafSet) : a ≠ b := by
    rintro rfl
    exact Finset.disjoint_left.mp h a.inside a.inside
  refine ⟨hd.imp aux, ?_⟩
  intro a ha b hb x hx hy
  by_contra he
  let : Std.Symm (fun a b : Frame p => Disjoint a.tree.leafSet b.tree.leafSet) :=
    ⟨fun _ _ h => h.symm⟩
  have hd' := hd.forall ha hb he
  exact Finset.disjoint_left.mp hd' hx hy

private theorem heavy_facts (d : Factors p) (hbr : Branch p u T) {B : Rat}
    (hheavy : ∀ x ∈ T, ∀ y ∈ T, CrossAdj p x y → B ≤ p.card {x,y})
    (ht : On p S (assemble (.leaf u) xs)) (hcap : COut p (assemble (.leaf u) xs) < p.card S + B) :
    (∀ a ∈ xs, ∀ x ∈ a.tree.leafSet, x ∈ T ↔ heavy T a = true) ∧
    (∀ a ∈ xs, heavy T a = true → a.tree = .leaf a.child) ∧
    (∀ a ∈ xs, ∀ b ∈ xs, needs a b → heavy T a = heavy T b) := by
  have hu := (distinct ht.2.1).1
  have hall (a : Frame p) (ha : a ∈ xs) (x : Rel) (hx : x ∈ a.tree.leafSet) :
      x ∈ T ↔ heavy T a = true := by
    simp only [heavy, decide_eq_true_eq]
    exact ⟨fun h => hbr.closed (connected_on a.legal) (hu a ha) x hx h a.inside,
      fun h => hbr.closed (connected_on a.legal) (hu a ha) _ a.inside h hx⟩
  refine ⟨hall, ?_, ?_⟩
  · intro a ha hh
    obtain ⟨v, hv⟩ := heavySubtreeMustBeLeaf d.card_nn hheavy ht hcap
      (proper_operand ha _) (fun x hx => (hall a ha x hx).mpr hh)
    have he := a.inside
    rw [hv, leafSet_leaf, Finset.mem_singleton] at he
    rw [hv, he]
  · intro a ha b hb hab
    have hpa : a.parent ∈ T ↔ a.child ∈ T := by
      constructor
      · intro hp
        by_contra hn
        exact hu a ha ((hbr.boundary _ hp _ a.link.2 hn) ▸ a.inside)
      · intro hc
        by_contra hn
        exact hu b hb ((hbr.boundary _ hc _ a.link.2.symm hn) ▸ (show a.parent ∈ b.tree.leafSet from hab))
    exact Bool.eq_iff_iff.mpr ((hall a ha _ a.inside).symm.trans (hpa.symm.trans (hall b hb _ hab)))

def projection (T : Finset Rel) (xs : List (Frame p)) : List Rel :=
  (xs.filter (heavy T)).map child

theorem projection_nodup (T : Finset Rel) (hn : (assemble (.leaf u) xs).leaves.Nodup) :
    (projection T xs).Nodup := by
  obtain ⟨_, hd, hu⟩ := distinct hn
  refine (hd.filter _).map_on ?_
  intro a ha b hb he
  exact hu a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 a.child a.inside
    (by rw [he]; exact b.inside)

private theorem support_projection (hbr : Branch p u T)
    (ha : ∀ a ∈ xs, ∀ x ∈ a.tree.leafSet, x ∈ T ↔ heavy T a = true)
    (hl : ∀ a ∈ xs, heavy T a = true → a.tree = .leaf a.child) :
    (assemble (.leaf u) xs).leafSet ∩ T = (projection T xs).toFinset := by
  ext x
  simp only [Finset.mem_inter, mem_assemble, leafSet_leaf, Finset.mem_singleton, projection,
    List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨rfl | ⟨a, h, hx⟩, ht⟩
    · exact (hbr.outside ht).elim
    have he := (ha a h x hx).mp ht
    rw [hl a h he, leafSet_leaf, Finset.mem_singleton] at hx
    exact ⟨a, ⟨h, he⟩, hx.symm⟩
  · rintro ⟨a, ⟨h, he⟩, rfl⟩
    exact ⟨Or.inr ⟨a, h, a.inside⟩, (ha a h _ a.inside).mpr he⟩

omit [Fintype Rel] in
private theorem subtree_subset {s t : JoinTree Rel} (h : Subtree s t) : s.leafSet ⊆ t.leafSet := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | left _ ih => rw [leafSet_join]; exact ih.trans Finset.subset_union_left
  | right _ ih => rw [leafSet_join]; exact ih.trans Finset.subset_union_right

theorem anchor_subtree (hn : (assemble (.leaf u) xs).leaves.Nodup)
    {z : JoinTree Rel} (hz : Subtree z (assemble (.leaf u) xs)) (hu : u ∈ z.leafSet) :
    ∃ pre post, xs = pre ++ post ∧ z = assemble (.leaf u) pre := by
  induction xs using List.reverseRecOn with
  | nil =>
    rw [assemble_nil] at hz
    cases hz
    exact ⟨[], [], rfl, rfl⟩
  | append_singleton ys a ih =>
    have hne := (distinct hn).1 a (by simp)
    rw [assemble_append, assemble_cons, assemble_nil] at hn hz
    cases hz with
    | refl => exact ⟨ys ++ [a], [], by simp, by simp [assemble_append]⟩
    | left h =>
      obtain ⟨pre, post, hsplit, rfl⟩ := ih (List.nodup_append.mp hn).1 h
      exact ⟨pre, post ++ [a], by simp [hsplit], rfl⟩
    | right h => exact (hne (subtree_subset h hu)).elim

/-- Even supports internal to a compound block are prefixes of its expansion. -/
theorem anchor_prefix (hbr : Branch p u T)
    (ha : ∀ a ∈ xs, ∀ x ∈ a.tree.leafSet, x ∈ T ↔ heavy T a = true)
    (hl : ∀ a ∈ xs, heavy T a = true → a.tree = .leaf a.child)
    (hn : (assemble (.leaf u) xs).leaves.Nodup)
    {z : JoinTree Rel} (hz : Subtree z (assemble (.leaf u) xs)) (hu : u ∈ z.leafSet) :
    ∃ n ≤ (projection T xs).length, z.leafSet ∩ T = ((projection T xs).take n).toFinset := by
  obtain ⟨pre, post, rfl, rfl⟩ := anchor_subtree hn hz hu
  have he : projection T (pre ++ post) = projection T pre ++ projection T post := by
    simp [projection]
  rw [he]
  refine ⟨(projection T pre).length, by simp, ?_⟩
  rw [List.take_left]
  exact support_projection hbr (fun a h => ha a (List.mem_append_left _ h))
    (fun a h => hl a (List.mem_append_left _ h))

end Frame

def prefixStates (xs : List Rel) : Finset (Finset Rel) :=
  (Finset.range (xs.length + 1)).image (fun n => (xs.take n).toFinset)

omit [Fintype Rel] in
theorem prefixStates_card (xs : List Rel) : (prefixStates xs).card ≤ xs.length + 1 := by
  exact Finset.card_image_le.trans (Finset.card_range _).le

namespace Frame

private theorem cherries_spine (a b : JoinTree Rel) (xs : List (Frame p)) :
    cherries (assemble (a.join b) xs) = cherries (a.join b) ++
      xs.flatMap (fun x => cherries x.tree) := by
  induction xs generalizing a b with
  | nil => simp
  | cons x xs ih => rw [assemble_cons, ih, cherries_join, List.flatMap_cons, List.append_assoc]

private theorem head_light (d : Factors p) {B : Rat}
    (hheavy : ∀ x ∈ T, ∀ y, CrossAdj p x y → B ≤ p.card {x,y})
    {a b : Frame p} {xs : List (Frame p)} (ht : On p S (assemble (.leaf u) (a :: b :: xs)))
    (hcap : COut p (assemble (.leaf u) (a :: b :: xs)) < p.card S + B)
    (hl : heavy T a = true → a.tree = .leaf a.child) : heavy T a = false := by
  by_contra! h
  have h := Bool.eq_true_of_not_eq_false h
  have hsub : ProperSubtree ((leaf u).join a.tree) (assemble (.leaf u) (a :: b :: xs)) := by
    suffices ∀ (z : JoinTree Rel) (f : Frame p) (ys : List (Frame p)),
        ProperSubtree z (assemble z (f :: ys)) from this _ _ _
    intro z f ys
    induction ys using List.reverseRecOn with
    | nil => exact Or.inl (.refl _)
    | append_singleton ys g ih =>
      rw [← List.cons_append, assemble_append, assemble_cons, assemble_nil]
      left
      generalize assemble z (f :: ys) = w at *
      cases w with
      | leaf => exact False.elim ih
      | join => exact Or.elim ih Subtree.left Subtree.right
  have hnc := subtree_noCrossProducts (s := (leaf u).join a.tree) (t := assemble (.leaf u) (a :: b :: xs))
    (by
      generalize assemble (.leaf u) (a :: b :: xs) = w at hsub ⊢
      cases w with
      | leaf => exact False.elim hsub
      | join => exact Or.elim hsub Subtree.left Subtree.right) ht.2.2
  have hcost := properSubtree_cost_add_root_le d.card_nn hsub
  rw [ht.1, hl h] at hcost
  obtain ⟨x, hx, y, hy, hadj⟩ := hnc.1
  rw [hl h] at hy
  have hx' : x = u := Finset.mem_singleton.mp hx
  have hy' : y = a.child := Finset.mem_singleton.mp hy
  subst x y
  have he := hheavy a.child (of_decide_eq_true h) u hadj.symm
  simp only [COut_join, leafSet_leaf, Finset.singleton_union, COut_leaf, add_zero] at hcost
  rw [Finset.pair_comm] at he
  linarith

/-- The budget excludes a new cherry at u: the first operand must be foreign
if at least one further join follows. All other cherries are internal to operands. -/
private theorem preserve_cherries (d : Factors p) {B : Rat}
    (hheavy : ∀ x ∈ T, ∀ y, CrossAdj p x y → B ≤ p.card {x,y})
    {xs ys : List (Frame p)} (ht : On p S (assemble (.leaf u) xs))
    (hcap : COut p (assemble (.leaf u) xs) < p.card S + B)
    (hl : ∀ a ∈ xs, heavy T a = true → a.tree = .leaf a.child)
    (hp : ys.Perm xs) (hf : ys.filter (fun a => !heavy T a) = xs.filter (fun a => !heavy T a))
    (hgood : Improves p S (.leaf u) xs ys) :
    (cherries (assemble (.leaf u) ys)).Perm (cherries (assemble (.leaf u) xs)) := by
  have hlen := hp.length_eq
  have small : xs.length ≤ 1 → ys = xs := by
    cases xs with
    | nil => simp_all
    | cons a xs => cases xs <;> simp_all
  by_cases hn : xs.length ≤ 1
  · rw [small hn]
  obtain _ | ⟨a, _ | ⟨b, xs⟩⟩ := xs <;> try simp at hn
  obtain _ | ⟨a', _ | ⟨b', ys⟩⟩ := ys <;> try simp at hlen
  have ha := head_light d hheavy ht hcap (hl a (by simp))
  have ha' := head_light d hheavy hgood.1 (hgood.2.trans_lt hcap) (hl a' (hp.mem_iff.mp (by simp)))
  simp only [List.filter_cons, ha, ha', Bool.not_false, ↓reduceIte, List.cons.injEq] at hf
  obtain rfl := hf.1
  rw [assemble_cons, assemble_cons (seed := .leaf u), cherries_spine, cherries_spine]
  exact ((hp.cons_inv).flatMap_right _).append_left _

end Frame

namespace Frame

/-- The selected frames of a legal below-cap plan. No scheduling or
factorization assumptions appear in `of_plan`. -/
structure AtAnchor (p : Problem Rel) (S T : Finset Rel) (u : Rel) (xs : List (Frame p)) : Prop where
  order : Ordered xs
  parents : ∀ i ∈ xs, i.parent ∈ S
  valid : On p S (assemble (.leaf u) xs)
  classifies : ∀ a ∈ xs, ∀ x ∈ a.tree.leafSet, x ∈ T ↔ heavy T a = true
  single : ∀ a ∈ xs, heavy T a = true → a.tree = .leaf a.child
  separate : ∀ a ∈ xs, ∀ b ∈ xs, needs a b → heavy T a = heavy T b

variable {xs ys : List (Frame p)}

theorem of_plan (d : Factors p) (hbr : Branch p u T) (hu : u ∈ S) {B : Rat}
    (hh : ∀ x ∈ T, ∀ y, CrossAdj p x y → B ≤ p.card {x,y})
    {t : JoinTree Rel} (ht : On p S t) (hcap : COut p t < p.card S + B) :
    ∃ xs : List (Frame p), AtAnchor p S T u xs ∧ COut p (assemble (.leaf u) xs) = COut p t ∧
      (cherries (assemble (.leaf u) xs)).Perm (cherries t) ∧
      xs.map tree = siblings u t := by
  obtain ⟨xs, ho, hp, hv, hc, hch, hsib⟩ := decompose ht hu
  obtain ⟨ha, hl, hs⟩ := heavy_facts d hbr (fun x hx y _ => hh x hx y) hv (hc.trans_lt hcap)
  exact ⟨xs, ⟨ho, hp, hv, ha, hl, hs⟩, hc, hch, hsib⟩

private theorem seed_subtree (seed : JoinTree Rel) (xs : List (Frame p)) :
    Subtree seed (assemble seed xs) := by
  induction xs using List.reverseRecOn with
  | nil => exact .refl _
  | append_singleton ys a ih => rw [assemble_append]; exact .left ih

private theorem AtAnchor.earlier (h : AtAnchor p S T u xs) {a : Frame p} (ha : a ∈ xs) :
    ∃ A : Finset Rel, Connected p A ∧ u ∈ A ∧ a.parent ∈ A ∧ a.child ∉ A := by
  obtain ⟨pre, post, rfl⟩ := List.mem_iff_append.mp ha
  let z := assemble (.leaf u) pre
  have ht := h.valid
  rw [assemble_append, assemble_cons] at ht
  have hsub := seed_subtree (z.join a.tree) post
  have hnd := subtree_nodup hsub ht.2.1
  have hc := subtree_noCrossProducts hsub ht.2.2
  refine ⟨z.leafSet, connected_support (List.nodup_append.mp hnd).1 hc.2.1,
    mem_assemble.mpr (Or.inl (by simp)), ?_, fun hf =>
      Finset.disjoint_left.mp (children_leafSets_disjoint _ _ hnd) hf a.inside⟩
  have hp := h.parents a ha
  rw [← h.valid.1, assemble_append, mem_assemble] at hp
  rcases hp with hp | ⟨b, hb, hp⟩
  · exact hp
  rcases List.mem_cons.mp hb with rfl | hb
  · exact (b.outside hp).elim
  · exact ((List.pairwise_cons.mp (List.pairwise_append.mp h.order).2.1).1 b hb hp).elim

private theorem AtAnchor.parent_unique (hg : (queryGraph p).IsAcyclic)
    (h : AtAnchor p S T u xs) (j : AtAnchor p S T u ys) {a b : Frame p}
    (ha : a ∈ xs) (hb : b ∈ ys) (he : a.child = b.child) : a.parent = b.parent := by
  obtain ⟨A, hA, huA, hpA, hnA⟩ := h.earlier ha
  obtain ⟨B, hB, huB, hpB, hnB⟩ := j.earlier hb
  rw [← he] at hnB
  have pa := reachable_delete_of_induce_connected (x := a.parent) (y := a.child) hA
    (fun h => hnA h.2) hpA huA
  have pb := reachable_delete_of_induce_connected (x := a.parent) (y := a.child) hB
    (fun h => hnB h.2) huB hpB
  by_contra hn
  have e : ((queryGraph p).deleteEdges {s(a.parent, a.child)}).Adj b.parent a.child := by
    refine SimpleGraph.deleteEdges_adj.mpr ⟨by rw [he]; exact b.link, ?_⟩
    intro h
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h) with h | h
    · exact hn h.1.symm
    · exact a.link.ne h.2.symm
  exact SimpleGraph.isBridge_iff.mp (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hg a.link)
    (pa.trans (pb.trans e.reachable))

private theorem AtAnchor.contains (hbr : Branch p u T) (hg : (queryGraph p).IsAcyclic)
    (h : AtAnchor p S T u xs) (j : AtAnchor p S T u ys) {a : Frame p}
    (ha : a ∈ xs.filter (heavy T)) : a ∈ ys.filter (heavy T) := by
  obtain ⟨ha, ht⟩ := List.mem_filter.mp ha
  have hx := (h.classifies a ha _ a.inside).mpr ht
  have hmem : a.child ∈ (assemble (.leaf u) ys).leafSet := by
    rw [j.valid.1, ← h.valid.1]
    exact mem_assemble.mpr (Or.inr ⟨a, ha, a.inside⟩)
  rcases mem_assemble.mp hmem with he | ⟨b, hb, hchild⟩
  · exact (hbr.outside ((Finset.mem_singleton.mp he) ▸ hx)).elim
  have ht' := (j.classifies b hb _ hchild).mp hx
  have htree := j.single b hb ht'
  rw [htree, leafSet_leaf, Finset.mem_singleton] at hchild
  have hp := h.parent_unique hg j ha hb hchild
  have htEq : a.tree = b.tree := by rw [h.single a ha ht, htree, hchild]
  have eq : a = b := by cases a; cases b; simp_all only
  exact List.mem_filter.mpr ⟨eq.symm ▸ hb, ht⟩

/-- The heavy multiset, including its edge annotations, is independent of
the input plan. In particular no tie choice depends on the external joins. -/
theorem AtAnchor.same (hbr : Branch p u T) (hg : (queryGraph p).IsAcyclic)
    (h : AtAnchor p S T u xs) (j : AtAnchor p S T u ys) :
    (xs.filter (heavy T)).Perm (ys.filter (heavy T)) := by
  rw [List.perm_ext_iff_of_nodup ((distinct h.valid.2.1).2.1.filter _)
    ((distinct j.valid.2.1).2.1.filter _)]
  exact fun _ => ⟨h.contains hbr hg j, j.contains hbr hg h⟩

end Frame

open Frame

/-- The projections at all cuts, including those inside compound jobs, belong
to one chain fixed before choosing the external bushy plan. -/
structure RankChain (d : Factors p) (T : Finset Rel) (blocks : List (List (Frame p))) : Prop where
  compound : ∀ b ∈ blocks, IK.Block (Frame.op d) Frame.needs b
  sorted : blocks.Pairwise (Frame.rank d)
  covers : (blocks.flatten.map child).toFinset = T
  unique : (blocks.flatten.map child).Nodup
  count : blocks.length ≤ T.card
  bound : (prefixStates (blocks.flatten.map child)).card ≤ T.card + 1

/-- Both the original siblings and the untouched foreign projection are
witnessed; preserving cherry supports is stronger than preserving their count. -/
structure Normalized (u : Rel) (T : Finset Rel) (blocks : List (List (Frame p)))
    (t t' : JoinTree Rel) : Prop where
  cherries : (QueryGraph.cherries t').Perm (QueryGraph.cherries t)
  siblings : ∃ xs ys : List (Frame p), xs.map tree = Frame.siblings u t ∧ ys.Perm xs ∧
    t' = assemble (.leaf u) ys ∧ ys.filter (fun a => !heavy T a) = xs.filter (fun a => !heavy T a) ∧
    blocks.flatten = ys.filter (heavy T) ∧ ∀ b ∈ blocks, ∃ l r, ys = l ++ b ++ r
  cuts : ∀ z, Subtree z t' → u ∈ z.leafSet →
    z.leafSet ∩ T ∈ prefixStates (blocks.flatten.map child)

private theorem chain_of_schedule (hbr : Branch p u T) (hsub : T ⊆ S)
    {xs ys : List (Frame p)} (h : AtAnchor p S T u xs) (hp : ys.Perm xs)
    {blocks : List (List (Frame p))} (he : blocks.flatten = ys.filter (heavy T))
    (hs : blocks.Pairwise (Frame.rank d)) (hb : ∀ b ∈ blocks, IK.Block (Frame.op d) Frame.needs b) :
    RankChain d T blocks := by
  have hcov := support_projection hbr h.classifies h.single
  rw [h.valid.1, Finset.inter_eq_right.mpr hsub] at hcov
  have perm : (blocks.flatten.map child).Perm (projection T xs) := by
    rw [he]; exact (hp.filter (heavy T)).map child
  have hu := perm.symm.nodup (projection_nodup T h.valid.2.1)
  have ht : (blocks.flatten.map child).toFinset = T := by
    rw [hcov]; ext; simp only [List.mem_toFinset, perm.mem_iff]
  have hlen : (blocks.flatten.map child).length = T.card := by
    rw [← List.toFinset_card_of_nodup hu, ht]
  refine ⟨hb, hs, ht, hu, ?_, (prefixStates_card _).trans (by rw [hlen])⟩
  rw [← hlen, List.length_map]
  suffices ∀ bs : List (List (Frame p)), (∀ b ∈ bs, b ≠ []) → bs.length ≤ bs.flatten.length from
    this _ (fun b h => (hb b h).ne)
  intro bs
  induction bs with
  | nil => simp
  | cons b bs ih =>
    intro hn
    have hpos := List.length_pos_iff.mpr (hn b (by simp))
    have := ih (fun a ha => hn a (by simp [ha]))
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

/-- A single choice of IKKBZ blocks works for all strict-budget plans on S.
The reference witness only shows that the probe has at least one such plan. -/
theorem uniform_anchor_prefix {m : Messages d} (hg : (queryGraph p).IsAcyclic)
    (hf : d.floor ≤ m.pMin u) (hbr : Branch p u T) (hu : u ∈ S) (hsub : T ⊆ S) {B : Rat}
    (hh : ∀ x ∈ T, ∀ y, CrossAdj p x y → B ≤ p.card {x,y})
    (hw : ∃ t, On p S t ∧ COut p t < p.card S + B) :
    ∃ blocks, RankChain d T blocks ∧ ∀ t, On p S t → COut p t < p.card S + B →
      ∃ t', On p S t' ∧ COut p t' ≤ COut p t ∧ Normalized u T blocks t t' := by
  obtain ⟨t₀, ht₀, hc₀⟩ := hw
  obtain ⟨xs, h₀, _⟩ := of_plan d hbr hu hh ht₀ hc₀
  obtain ⟨_, hn, huq⟩ := distinct h₀.valid.2.1
  obtain ⟨blocks, hall⟩ := IK.normalizeUniform (Frame.op d) (heavy T) Frame.needs xs hn
    (fun a _ b hb c hc => huq b hb c hc a.parent)
  refine ⟨blocks, ?_, ?_⟩
  · obtain ⟨ys, hp, _, _, _, he, _, hs, hb⟩ := hall xs (.refl _) h₀.order h₀.separate
    exact chain_of_schedule hbr hsub h₀ hp he hs (fun b h => (hb b h).1)
  intro t ht hc
  obtain ⟨zs, hz, heq, hch, hsib⟩ := of_plan d hbr hu hh ht hc
  obtain ⟨ys, hp, ho, hext, hcost, he, _, _, hb⟩ :=
    hall zs (hz.same hbr hg h₀) hz.order hz.separate
  have good := reorder hg hf (seed := .leaf u) ⟨rfl, by simp, trivial⟩ (by simp)
    hz.valid hz.order hz.parents hp ho hcost
  refine ⟨_, good.1, good.2.trans_eq heq, ?_, ?_, ?_⟩
  · exact (preserve_cherries d hh hz.valid (heq.trans_lt hc) hz.single hp hext good).trans hch
  · exact ⟨zs, ys, hsib, hp, rfl, hext, he, fun b h => (hb b h).2⟩
  · intro z hz' hu'
    obtain ⟨n, hn, hcut⟩ := anchor_prefix hbr (xs := ys) (fun a h => hz.classifies a (hp.subset h))
      (fun a h => hz.single a (hp.subset h)) good.1.2.1 hz' hu'
    rw [he]
    exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), hcut.symm⟩

/-- Full-plan formulation. The strict cap is essential for treating heavy
vertices as singleton jobs. The outside tree and its interleavings are unrestricted. -/
theorem per_anchor_rank_prefix (d : Factors p) (hg : (queryGraph p).IsAcyclic)
    (hf : d.floor ≤ (d.twoPass hg).pMin u) (hbr : Branch p u T) {B : Rat}
    (hh : ∀ x ∈ T, ∀ y, CrossAdj p x y → B ≤ p.card {x,y})
    {t : JoinTree Rel} (ht : IsValidPlan p t) (hc : COut p t < p.card Finset.univ + B) :
    ∃ blocks t', RankChain d T blocks ∧ IsValidPlan p t' ∧ COut p t' ≤ COut p t ∧
      Normalized u T blocks t t' := by
  have hon := on_univ_iff_valid.mpr ht
  obtain ⟨blocks, hr, hall⟩ := uniform_anchor_prefix hg hf hbr (Finset.mem_univ _) (Finset.subset_univ _)
    hh ⟨t, hon, hc⟩
  obtain ⟨t', h', hcost, hn⟩ := hall t hon hc
  exact ⟨blocks, t', hr, on_univ_iff_valid.mp h', hcost, hn⟩

/-- Full-plan lift of the two placement alternatives. The hypotheses on a cut
are only structural independence and the division-free rank comparison. The
witness selects *all* siblings of u, not just a favorable suffix. -/
theorem bushy_asi (d : Factors p) (hg : (queryGraph p).IsAcyclic)
    (hf : d.floor ≤ (d.twoPass hg).pMin u) {t : JoinTree Rel} (ht : IsValidPlan p t) :
    ∃ xs : List (Frame p), xs.map tree = Frame.siblings u t ∧
      IsValidPlan p (assemble (.leaf u) xs) ∧ COut p (assemble (.leaf u) xs) = COut p t ∧
      SpineFactors p {u} (xs.map (payload d)) ∧
      ∀ pre a gap b post, xs = pre ++ (b ++ gap ++ a) ++ post → a ≠ [] → b ≠ [] →
        Before gap b → Before a gap → rank d a b →
        let good := fun ys => IsValidPlan p (assemble (.leaf u) ys) ∧ COut p (assemble (.leaf u) ys) ≤ COut p t
        (good (pre ++ (gap ++ b ++ a) ++ post) ∨ good (pre ++ (b ++ a ++ gap) ++ post)) ∧
        (Before a b → good (pre ++ (gap ++ a ++ b) ++ post) ∨ good (pre ++ (a ++ b ++ gap) ++ post)) := by
  obtain ⟨xs, ho, hp, hv, hc, _, hs⟩ := decompose (on_univ_iff_valid.mpr ht) (Finset.mem_univ u)
  have hseed : On p (leaf u).leafSet (.leaf u) := ⟨rfl, by simp, trivial⟩
  have hu : u ∈ (leaf u).leafSet := by simp
  have hfact := (realize hg hf hseed hu ho hv.2.1 (by rw [hv.1]; exact hp)).2
  refine ⟨xs, hs, on_univ_iff_valid.mp hv, hc, by simpa only [leafSet_leaf] using hfact, ?_⟩
  intro pre a gap b post he ha hb hgb hag hr
  subst xs
  have lift {ys : List (Frame p)} (h : Improves p Finset.univ (.leaf u)
      (pre ++ (b ++ gap ++ a) ++ post) ys) := And.intro (on_univ_iff_valid.mp h.1) (h.2.trans_eq hc)
  refine ⟨(interleaved_merge hg hf hseed hu pre b gap a post hb ha hv hp ho hgb hag hr).imp lift lift, ?_⟩
  intro hab
  exact (bushy_asi_exchange hg hf hseed hu pre a gap b post ha hb hv hp ho hab hgb hag hr).imp lift lift

end JoinOrder.AlgebraComplete
