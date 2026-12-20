import JoinOrderNext.H2Shape
import JoinOrderNext.H2Native
import JoinOrderNext.H2Stream

/-!
# One cherry: one uniform IK stream per ordered seed

The jobs are all vertices outside the seed. A parent already in the seed
imposes no order among these jobs. Otherwise the parent must precede its
child. The same incoming operator works at every occurrence of a job; the
initial cardinality multiplies the resulting coefficient, with no division.
-/

namespace JoinOrder.H2

open AlgebraComplete QueryGraph JoinTree Spine Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {p : Problem V} {d : Factors p}
  {X : Finset V} {xs : List V} {root : V → V} {a b : V} {bs : List (List V)}

/-- Reading a ready word gives every job a parent. Uniqueness prevents a
job from also requiring a vertex that appears later in the word. -/
theorem Ready.order (hg : (queryGraph p).IsAcyclic) (h : Ready p root X xs) :
    (∀ v ∈ xs, v ∉ X) ∧ (∀ v ∈ xs, ∃ u, Incoming p root v u) ∧
      xs.Pairwise (fun v u => ¬ Incoming p root v u) := by
  induction xs generalizing X with
  | nil => simp
  | cons v xs ih =>
    obtain ⟨hv, ⟨u, hu, hi⟩, hr⟩ := h
    obtain ⟨hf, hp, ho⟩ := ih hr
    refine ⟨?_, ?_, List.pairwise_cons.mpr ⟨?_, ho⟩⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hv
      · exact fun h => hf w hw (mem_insert_of_mem h)
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨u, hi⟩
      · exact hp w hw
    · intro w hw he
      apply hf w hw
      rw [he.unique hg hi]
      exact mem_insert_of_mem hu

/-- A complete topological word is ready once each job has a parent. -/
theorem ready_of_order (hm : xs.Perm (univ \ X).toList)
    (hp : ∀ v ∈ xs, ∃ u, Incoming p root v u)
    (ho : xs.Pairwise (fun v u => ¬ Incoming p root v u)) : Ready p root X xs := by
  induction xs generalizing X with
  | nil => trivial
  | cons v xs ih =>
    have mem (w : V) : w ∈ v :: xs ↔ w ∉ X := by simp [hm.mem_iff]
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp (hm.symm.nodup (nodup_toList _))
    obtain ⟨u, hi⟩ := hp v List.mem_cons_self
    obtain ⟨hfirst, htail⟩ := List.pairwise_cons.mp ho
    have hu : u ∈ X := by
      by_contra h
      exact hfirst u ((List.mem_cons.mp ((mem u).mpr h)).resolve_left hi.1.ne) hi
    refine ⟨(mem v).mp List.mem_cons_self, ⟨u, hu, hi⟩,
      ih ?_ (fun w hw => hp w (List.mem_cons_of_mem _ hw)) htail⟩
    refine (List.perm_ext_iff_of_nodup hd (nodup_toList _)).mpr ?_
    intro w
    by_cases hw : w = v
    · subst w; simp [hn]
    · simpa [hw] using mem w

namespace One

/-- The normalization contract uses this list only up to permutation. -/
def jobs (a b : V) : List V := (univ \ (Cut.seed a b).leafSet).toList

def replay (a b : V) (bs : List (List V)) : JoinTree V :=
  (Cut.seed a b).caterpillar bs.flatten

/-- The first entrance into `S` along a walk from `a` gives a parent outside
`S`. Up to the entrance the walk survives deletion of any edge touching `S`. -/
private theorem entry {S : Finset V} (ha : a ∉ S) {v : V} (hv : v ∈ S)
    (hr : (queryGraph p).Reachable a v) :
    ∃ x ∈ S, ∃ y ∉ S, Incoming p (fun _ => a) x y := by
  by_contra h
  have outside {x z : V} (w : (queryGraph p).Walk x z) (hz : z = a) :
      x ∉ S ∧ ∀ t ∈ S, ∀ u, ((queryGraph p).deleteEdges {s(u,t)}).Reachable a x := by
    induction w with
    | nil => subst_vars; exact ⟨ha, fun _ _ _ => .rfl⟩
    | @cons x y z e w ih =>
      obtain ⟨hy, hpath⟩ := ih hz
      have hx : x ∉ S := fun hs => h ⟨x, hs, y, hy, e.symm, hpath x hs⟩
      refine ⟨hx, ?_⟩
      intro t ht u
      have edge : ((queryGraph p).deleteEdges {s(u,t)}).Adj y x := by
        refine deleteEdges_adj.mpr ⟨e.symm, ?_⟩
        intro eq
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp eq) with he | he
        · exact hx (by rwa [he.2])
        · exact hy (by rwa [he.1])
      exact (hpath t ht u).trans edge.reachable
  obtain ⟨w⟩ := hr.symm
  exact (outside w rfl).1 hv

/-- A topological test word exists even for a disconnected input or an
invalid seed. In particular the IK guarantee on block lengths is not vacuous. -/
private theorem topological (hg : (queryGraph p).IsAcyclic) (S : Finset V) (ha : a ∉ S) :
    ∃ zs, List.Perm zs S.toList ∧ zs.Pairwise (fun v u => ¬ Incoming p (fun _ => a) v u) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | hn
    · subst S; exact ⟨[], by simp, .nil⟩
    have first : ∃ v ∈ S, ∀ u ∈ S, ¬ Incoming p (fun _ => a) v u := by
      by_contra! h
      obtain ⟨v, hv⟩ := hn
      obtain ⟨u, _, hi⟩ := h v hv
      have hr : (queryGraph p).Reachable a u := Reachable.mono (deleteEdges_le _) (hi.2 u)
      obtain ⟨x, hx, y, hy, hxy⟩ := entry ha hv (hr.trans hi.1.reachable)
      obtain ⟨z, hz, hxz⟩ := h x hx
      exact hy (by rwa [hxy.unique hg hxz])
    obtain ⟨v, hv, hfirst⟩ := first
    obtain ⟨zs, he, ho⟩ := ih (S.erase v) (erase_ssubset hv) (fun h => ha (mem_erase.mp h).2)
    have mem (u : V) : u ∈ zs ↔ u ≠ v ∧ u ∈ S := by rw [he.mem_iff, mem_toList, mem_erase]
    have hd : (v :: zs).Nodup := List.nodup_cons.mpr
      ⟨by simp [mem], he.symm.nodup (nodup_toList _)⟩
    refine ⟨v :: zs, (List.perm_ext_iff_of_nodup hd (nodup_toList _)).mpr ?_,
      List.pairwise_cons.mpr ⟨fun u hu => hfirst u ((mem u).mp hu).2, ho⟩⟩
    intro u
    by_cases hu : u = v <;> simp [mem, hu, hv]

/-- The literal output contract of `IK.normalizeUniform`, specialized to the
fixed job set. There are no foreign jobs and no reference to a native plan. -/
def IKOutput (d : Factors p) (a b : V) (bs : List (List V)) : Prop :=
  let op := incomingOp d (fun _ => a)
  let R := Incoming p (fun _ => a)
  let keep := fun _ : V => true
  ∀ zs : List V, (zs.filter keep).Perm ((jobs a b).filter keep) →
    zs.Pairwise (fun v u => ¬ R v u) →
    (∀ v ∈ zs, ∀ u ∈ zs, R v u → keep v = keep u) →
    ∃ ys, List.Perm ys zs ∧ ys.Pairwise (fun v u => ¬ R v u) ∧
      ys.filter (fun v => !keep v) = zs.filter (fun v => !keep v) ∧
      coefficient op ys ≤ coefficient op zs ∧ bs.flatten = ys.filter keep ∧
      (∀ B ∈ bs, B ≠ []) ∧ bs.Pairwise (IK.Before op) ∧
      ∀ B ∈ bs, IK.Block op R B ∧ ∃ l r, ys = l ++ B ++ r

theorem exists_output (d : Factors p) (hg : (queryGraph p).IsAcyclic) (a b : V) :
    ∃ bs, IKOutput d a b bs :=
  IK.normalizeUniform (incomingOp d (fun _ => a)) (fun _ => true) (Incoming p (fun _ => a))
    (jobs a b) (nodup_toList _) (fun _ _ _ _ _ _ h g => h.unique hg g)

/-- With every job selected, every input is sent to the *same* flattened word. -/
theorem IKOutput.apply (h : IKOutput d a b bs) (hm : xs.Perm (jobs a b))
    (ho : xs.Pairwise (fun v u => ¬ Incoming p (fun _ => a) v u)) :
    bs.flatten.Perm xs ∧ bs.flatten.Pairwise (fun v u => ¬ Incoming p (fun _ => a) v u) ∧
    coefficient (incomingOp d (fun _ => a)) bs.flatten ≤
      coefficient (incomingOp d (fun _ => a)) xs ∧
    bs.Pairwise (IK.Before (incomingOp d (fun _ => a))) ∧
    ∀ B ∈ bs, IK.Block (incomingOp d (fun _ => a)) (Incoming p (fun _ => a)) B := by
  obtain ⟨ys, hp, hy, _, hc, he, _, hs, hb⟩ :=
    h xs (by simpa only [List.filter_true] using hm) ho (fun _ _ _ _ _ => rfl)
  rw [List.filter_true] at he
  rw [he]
  exact ⟨hp, hy, hc, hs, fun B hB => (hb B hB).1⟩

/-- The selected stream and its flattened schedule are both linearly bounded. -/
structure StreamSpec (d : Factors p) (a b : V) (bs : List (List V)) : Prop where
  perm : bs.flatten.Perm (jobs a b)
  order : bs.flatten.Pairwise (fun v u => ¬ Incoming p (fun _ => a) v u)
  count : bs.length ≤ bs.flatten.length
  size : bs.flatten.length ≤ Fintype.card V
  sorted : bs.Pairwise (IK.Before (incomingOp d (fun _ => a)))
  compound : ∀ B ∈ bs, IK.Block (incomingOp d (fun _ => a)) (Incoming p (fun _ => a)) B

theorem IKOutput.stream (h : IKOutput d a b bs) (hg : (queryGraph p).IsAcyclic) :
    StreamSpec d a b bs := by
  obtain ⟨zs, hp, ho⟩ := topological (a := a) hg (univ \ (Cut.seed a b).leafSet)
    (by simp [Cut.seed])
  obtain ⟨he, horder, _, hs, hb⟩ := h.apply hp ho
  have hm := he.trans hp
  exact ⟨hm, horder, flatten_bound fun B hB => (hb B hB).ne,
    (hm.symm.nodup (nodup_toList _)).length_le_card, hs, hb⟩

theorem full_jobs {t : JoinTree V} (h : IsFullPlan (t.caterpillar xs)) :
    xs.Perm (univ \ t.leafSet).toList := by
  obtain ⟨hn, hs⟩ := h
  rw [caterpillar_leaves, List.nodup_append] at hn
  rw [caterpillar_leafSet] at hs
  refine (List.perm_ext_iff_of_nodup hn.2.1 (nodup_toList _)).mpr ?_
  intro v
  simp only [mem_toList, mem_sdiff, mem_univ, true_and]
  constructor
  · exact fun hv ht => hn.2.2 v (List.mem_toFinset.mp ht) v hv rfl
  · intro ht
    have hv : v ∈ t.leafSet ∪ xs.toFinset := by rw [hs]; exact mem_univ _
    exact List.mem_toFinset.mp ((mem_union.mp hv).resolve_left ht)

theorem valid_of_ready {t : JoinTree V} (ht : On p t.leafSet t)
    (h : Ready p root t.leafSet xs) (hm : xs.Perm (univ \ t.leafSet).toList) :
    IsValidPlan p (t.caterpillar xs) := by
  have hc := h.on_cat ht
  refine ⟨⟨hc.2.1, ?_⟩, hc.2.2⟩
  rw [caterpillar_leafSet]
  ext v
  simp [hm.mem_iff]
  exact em _

/-- In a tree every seed edge gives a feasible normalized plan. -/
theorem IKOutput.valid (h : IKOutput d a b bs) (hg : (queryGraph p).IsTree)
    (he : (queryGraph p).Adj a b) : IsValidPlan p (replay a b bs) := by
  have base : On p (Cut.seed a b).leafSet (Cut.seed a b) :=
    ⟨rfl, by simp [Cut.seed, he.ne], ⟨a, by simp, b, by simp, he.2⟩, trivial, trivial⟩
  have st := h.stream hg.isAcyclic
  refine valid_of_ready base (ready_of_order st.perm ?_ st.order) st.perm
  intro v hv
  have hv' : v ∉ (Cut.seed a b).leafSet := (mem_sdiff.mp (mem_toList.mp (st.perm.subset hv))).2
  have ha : a ∉ ({v} : Finset V) := by
    intro ha
    apply hv'
    rw [← mem_singleton.mp ha]
    simp [Cut.seed]
  obtain ⟨x, hx, y, _, hi⟩ := entry ha (mem_singleton_self v) (hg.connected a v)
  rw [mem_singleton] at hx
  subst x
  exact ⟨y, hi⟩

/-- Every IK output dominates every feasible caterpillar with this seed.
Zero seed charges and zero multipliers require no exception. -/
theorem IKOutput.optimal (h : IKOutput d a b bs) (hg : (queryGraph p).IsAcyclic)
    (hf : d.floor = 0) (ht : IsValidPlan p ((Cut.seed a b).caterpillar xs)) :
    IsValidPlan p (replay a b bs) ∧
      COut p (replay a b bs) ≤ COut p ((Cut.seed a b).caterpillar xs) := by
  have hv := on_univ_iff_valid.mpr ht
  have base := on_caterpillar_base hv
  have hx : Ready p (fun _ => a) (Cut.seed a b).leafSet xs :=
    ready_of_cat hv (by simp [Cut.seed])
  obtain ⟨_, hp, ho⟩ := hx.order hg
  have hm := full_jobs ht.1
  obtain ⟨he, horder, hc, _⟩ := h.apply hm ho
  have hy := ready_of_order (he.trans hm) (fun v hv => hp v (he.subset hv)) horder
  refine ⟨valid_of_ready base hy (he.trans hm), ?_⟩
  rw [replay, (hy.eval d hg hf base).2, (hx.eval d hg hf base).2]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hc (d.card_nn _)) _

/-- Choose only the IK witness, before considering a plan or a threshold. -/
def blocks (d : Factors p) (hg : (queryGraph p).IsAcyclic) (a b : V) : List (List V) :=
  (exists_output d hg a b).choose

theorem blocks_spec (d : Factors p) (hg : (queryGraph p).IsAcyclic) (a b : V) :
    IKOutput d a b (blocks d hg a b) := (exists_output d hg a b).choose_spec

theorem blocks_bound (d : Factors p) (hg : (queryGraph p).IsAcyclic) (a b : V) :
    (blocks d hg a b).length ≤ Fintype.card V ∧
    (blocks d hg a b).flatten.length ≤ Fintype.card V := by
  have st := (blocks_spec d hg a b).stream hg
  exact ⟨st.count.trans st.size, st.size⟩

/-- Invalid ordered pairs can be discarded by the native validity test. -/
def candidates (d : Factors p) (hg : (queryGraph p).IsAcyclic) : List (JoinTree V) :=
  (univ : Finset (V × V)).toList.map fun e => replay e.1 e.2 (blocks d hg e.1 e.2)

theorem candidates_length (d : Factors p) (hg : (queryGraph p).IsAcyclic) :
    (candidates d hg).length = Fintype.card V ^ 2 := by
  simp [candidates, Fintype.card_prod, pow_two]

variable {t : JoinTree V}

theorem mem_candidates (d : Factors p) (hg : (queryGraph p).IsAcyclic) :
    t ∈ candidates d hg ↔ ∃ a b, t = replay a b (blocks d hg a b) := by
  rw [candidates, List.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, _, rfl⟩
    exact ⟨a, b, rfl⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨(a, b), by simp, rfl⟩

theorem dominate (d : Factors p) (hg : (queryGraph p).IsAcyclic) (hf : d.floor = 0)
    (ht : IsValidPlan p t) (h : One t) :
    ∃ s ∈ candidates d hg, IsValidPlan p s ∧ COut p s ≤ COut p t := by
  obtain ⟨a, b, xs, rfl⟩ := h
  exact ⟨_, (mem_candidates d hg).mpr ⟨a, b, rfl⟩, (blocks_spec d hg a b).optimal hg hf ht⟩

private theorem threshold (d : Factors p) (hg : (queryGraph p).IsAcyclic) (hf : d.floor = 0)
    (P : ℚ → Prop) (lower : ∀ {x y}, x ≤ y → P y → P x) :
    (∃ t, IsValidPlan p t ∧ One t ∧ P (COut p t)) ↔
    ∃ t ∈ candidates d hg, IsValidPlan p t ∧ P (COut p t) := by
  constructor
  · rintro ⟨t, ht, h, hP⟩
    obtain ⟨s, hs, hv, hc⟩ := dominate d hg hf ht h
    exact ⟨s, hs, hv, lower hc hP⟩
  · rintro ⟨t, ht, hv, hP⟩
    obtain ⟨a, b, rfl⟩ := (mem_candidates d hg).mp ht
    exact ⟨_, hv, ⟨a, b, _, rfl⟩, hP⟩

theorem lt_iff (d : Factors p) (hg : (queryGraph p).IsAcyclic) (hf : d.floor = 0) (U : ℚ) :
    (∃ t, IsValidPlan p t ∧ One t ∧ COut p t < U) ↔
    ∃ t ∈ candidates d hg, IsValidPlan p t ∧ COut p t < U :=
  threshold d hg hf (· < U) fun h => lt_of_le_of_lt h

theorem le_iff (d : Factors p) (hg : (queryGraph p).IsAcyclic) (hf : d.floor = 0) (U : ℚ) :
    (∃ t, IsValidPlan p t ∧ One t ∧ COut p t ≤ U) ↔
    ∃ t ∈ candidates d hg, IsValidPlan p t ∧ COut p t ≤ U :=
  threshold d hg hf (· ≤ U) fun h => le_trans h

end One

/-- The small universes excluded by the affordable-matching argument need
no sign condition on the support prices. -/
theorem small_shape {t : JoinTree V} (hn : Fintype.card V ≤ 2) (ht : IsValidPlan p t) :
    (∃ v, t = .leaf v) ∨ ∃ a b, t = Cut.seed a b := by
  cases t with
  | leaf v => exact .inl ⟨v, rfl⟩
  | join l r =>
    obtain ⟨hl, hr, hc⟩ := joinChildren (on_univ_iff_valid.mpr ht)
    have hs := legalCard hc
    rw [card_univ] at hs
    obtain ⟨a, rfl⟩ := (leafSet_card_eq_one_iff_leaf hl.2.1).mp (by omega)
    obtain ⟨b, rfl⟩ := (leafSet_card_eq_one_iff_leaf hr.2.1).mp (by omega)
    exact .inr ⟨a, b, rfl⟩

theorem small_strict_iff (p : Problem V) (hn : Fintype.card V ≤ 2) (U : ℚ) :
    (∃ t, IsValidPlan p t ∧ COut p t < U) ↔
    (∃ v, IsValidPlan p (.leaf v) ∧ 0 < U) ∨
    ∃ a b, IsValidPlan p (Cut.seed a b) ∧ p.card univ < U := by
  have cost {a b : V} (h : IsValidPlan p (Cut.seed a b)) :
      COut p (Cut.seed a b) = p.card univ := by
    change p.card (Cut.seed a b).leafSet + 0 + 0 = _
    rw [h.1.2, add_zero, add_zero]
  constructor
  · rintro ⟨t, ht, hu⟩
    rcases small_shape hn ht with ⟨v, rfl⟩ | ⟨a, b, rfl⟩
    · exact .inl ⟨v, ht, hu⟩
    · exact .inr ⟨a, b, ht, (cost ht).symm.trans_lt hu⟩
  · rintro (⟨v, ht, hu⟩ | ⟨a, b, ht, hu⟩)
    · exact ⟨_, ht, hu⟩
    · exact ⟨_, ht, (cost ht).trans_lt hu⟩

end

end JoinOrder.H2
