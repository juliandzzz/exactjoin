import JoinOrderNext.TreeCuts
import JoinOrderNext.Wave13.Cascade
import JoinOrderNext.Wave13.P7
import JoinOrderNext.Wave13.Perturbation

/-!
# Connected equijoins on reduced trees

Rows have private identities, not necessarily distinct keys. Reduction says only that
each individual row occurs in a full answer. We prove that connected partial answers
extend, and count pairs of extensions over the overlap of two connected supports.
`P7` and `Cascade` specialize the table semantics to closed intervals and
finite occurrence lists, respectively.
`Perturbation` gives the separate algebra for compact independent stars.
-/

namespace JoinOrder.Wave13.SIP

open Finset SimpleGraph QueryGraph

variable {V : Type*} {G : SimpleGraph V} {Row : V → Type*} {Key : Type*}

/-- One finite table per vertex and one key per row per incident edge. -/
structure Database (G : SimpleGraph V) (Row : V → Type*) (Key : Type*) where
  table : (v : V) → Finset (Row v)
  key : ∀ ⦃u v : V⦄, G.Adj u v → ↥(table u) → Key

/-- Nonempty, with paths contained in the support. -/
abbrev Connected (G : SimpleGraph V) (S : Finset V) := (G.induce (S : Set V)).Connected

namespace Database

variable (D : Database G Row Key) {A B : Finset V}

/-- Choose exactly one row ID on each vertex of `S`, matching all internal edges. -/
abbrev Answer (S : Finset V) :=
  {f : (v : V) → v ∈ S → ↥(D.table v) //
    ∀ ⦃u v : V⦄ (hu : u ∈ S) (hv : v ∈ S) (e : G.Adj u v),
      D.key e (f u hu) = D.key e.symm (f v hv)}

/-- Projection keeps row identities. A matching tuple restricts on any subset. -/
def restrict (sub : A ⊆ B) (x : D.Answer B) : D.Answer A :=
  ⟨fun v hv => x.val v (sub hv), fun _ _ hu hv e => x.property (sub hu) (sub hv) e⟩

variable [Fintype V]

/-- Every stored row occurs in some full answer. No nonemptiness promise. -/
def NoDangling : Prop :=
  ∀ (v : V) (r : ↥(D.table v)), ∃ x : D.Answer univ, x.val v (mem_univ _) = r

/-- The actual number of assignments, with no factorization or independence model. -/
noncomputable def card (S : Finset V) : ℕ := Nat.card (D.Answer S)

variable [DecidableEq V]

/-- Exact cardinalities in the canonical join-order interface. -/
noncomputable def problem : Problem V := ⟨G.Adj, fun S => D.card S⟩

theorem queryGraph_problem : queryGraph D.problem = G := by
  ext u v
  exact ⟨fun h => h.2.elim id Adj.symm, fun h => ⟨h.ne, Or.inl h⟩⟩

/-! ## Tree geometry -/

include D in
private theorem grow {P : Finset V → Prop} (ha : Connected G A) (hb : Connected G B)
    (sub : A ⊆ B) (base : P A)
    (step : ∀ (X : Finset V) (u v : V), A ⊆ X → Connected G X →
      u ∈ X → v ∉ X → G.Adj u v → P X → P (insert v X)) : P B := by
  have conn (X) : AlgebraComplete.Connected D.problem X ↔ Connected G X := by
    rw [AlgebraComplete.Connected, D.queryGraph_problem]
  refine TreeCuts.grow (P := P) ((conn _).mpr ha) ((conn _).mpr hb) sub base ?_
  intro X u v hAX _ hX hu hv e ih
  rw [D.queryGraph_problem] at e
  exact step X u v hAX ((conn _).mp hX) hu hv e ih

omit [Fintype V] in
/-- An edge between the exclusive parts would survive deletion as a path via the
overlap, contradicting the bridge property. -/
private theorem no_crossing (ht : G.IsTree) (ha : Connected G A) (hb : Connected G B)
    (meet : (A ∩ B).Nonempty) {u v : V} (hu : u ∈ A) (hv : v ∈ B) (e : G.Adj u v) :
    u ∈ B ∨ v ∈ A := by
  obtain ⟨w, hw⟩ := meet
  obtain ⟨hwA, hwB⟩ := mem_inter.mp hw
  by_contra! h
  have left := reachable_delete_of_induce_connected (x := u) (y := v) ha
    (fun p => h.2 p.2) hu hwA
  have right := reachable_delete_of_induce_connected (x := u) (y := v) hb
    (fun p => h.1 p.1) hwB hv
  exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic e) (left.trans right)

omit [Fintype V] [DecidableEq V] in
private theorem one_connected (G : SimpleGraph V) (w : V) : Connected G {w} := by
  rw [Connected, coe_singleton]
  exact SimpleGraph.Connected.of_subsingleton

include D in
private theorem inter_connected (ht : G.IsTree) (ha : Connected G A) (hb : Connected G B)
    (meet : (A ∩ B).Nonempty) : Connected G (A ∩ B) := by
  obtain ⟨w, hw⟩ := meet
  obtain ⟨hwA, hwB⟩ := mem_inter.mp hw
  refine D.grow (P := fun X => Connected G (X ∩ B)) (one_connected G w) ha
    (singleton_subset_iff.mpr hwA) ?_ ?_
  · rw [singleton_inter_of_mem hwB]
    exact one_connected G w
  intro X u v sub hX hu hv e ih
  by_cases hvB : v ∈ B
  · have hwX := singleton_subset_iff.mp sub
    have huB := (no_crossing ht hX hb ⟨w, mem_inter.mpr ⟨hwX, hwB⟩⟩ hu hvB e).resolve_right hv
    rw [insert_inter_of_mem hvB, ← union_singleton, Connected, coe_union]
    exact connected_induce_union ih.preconnected (one_connected G v).preconnected
      (mem_inter.mpr ⟨hu, huB⟩) (by simp) e
  · rw [insert_inter_of_notMem hvB]
    exact ih

/-! ## Gluing and extension -/

omit [Fintype V] in
/-- A consistent pair determines a join on the union: there is no further edge to test. -/
private theorem glue (ht : G.IsTree) (ha : Connected G A) (hb : Connected G B)
    (meet : (A ∩ B).Nonempty) (x : D.Answer A) (y : D.Answer B)
    (agree : ∀ v (hvA : v ∈ A) (hvB : v ∈ B), x.val v hvA = y.val v hvB) :
    ∃ z : D.Answer (A ∪ B), D.restrict subset_union_left z = x ∧
      D.restrict subset_union_right z = y := by
  let f : (v : V) → v ∈ A ∪ B → ↥(D.table v) := fun v hv =>
    if h : v ∈ A then x.val v h else y.val v ((mem_union.mp hv).resolve_left h)
  have left (v) (hv) (h : v ∈ A) : f v hv = x.val v h := dite_eq_left h
  have right (v) (hv) (h : v ∈ B) : f v hv = y.val v h := by
    by_cases h' : v ∈ A
    · exact (left v hv h').trans (agree v h' h)
    · exact dite_eq_right h'
  refine ⟨⟨f, ?_⟩,
    Subtype.ext (funext fun v => funext fun hv => left v (mem_union_left _ hv) hv),
    Subtype.ext (funext fun v => funext fun hv => right v (mem_union_right _ hv) hv)⟩
  intro u v hu hv e
  have cover : (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) := by
    rcases mem_union.mp hu with a | b <;> rcases mem_union.mp hv with c | d
    · exact .inl ⟨a, c⟩
    · exact (no_crossing ht ha hb meet a d e).elim (fun h => .inr ⟨h, d⟩) (fun h => .inl ⟨a, h⟩)
    · exact (no_crossing ht ha hb meet c b e.symm).elim (fun h => .inr ⟨b, h⟩) (fun h => .inl ⟨h, c⟩)
    · exact .inr ⟨b, d⟩
  rcases cover with ⟨a, c⟩ | ⟨b, d⟩
  · rw [left u hu a, left v hv c]
    exact x.property a c e
  · rw [right u hu b, right v hv d]
    exact y.property b d e

/-- Grow from the connected seed to the whole tree. At each step take just the
two endpoint rows of a full answer witnessing the old endpoint's row. -/
theorem restrict_surjective (ht : G.IsTree) (hd : D.NoDangling) (ha : Connected G A)
    (sub : A ⊆ B) : Function.Surjective (D.restrict sub) := by
  have whole : Connected G univ := by
    rw [Connected, coe_univ]
    exact (induceUnivIso _).connected_iff.mpr ht.connected
  have full : ∀ h : A ⊆ univ, Function.Surjective (D.restrict h) := by
    refine D.grow (P := fun X => ∀ h : A ⊆ X, Function.Surjective (D.restrict h))
      ha whole (subset_univ A) (fun _ x => ⟨x, rfl⟩) ?_
    intro X u v subX hX hu hv e ih
    have eq : X ∪ {v, u} = insert v X := by rw [union_insert, union_singleton, insert_eq_of_mem hu]
    rw [← eq]
    intro _ a
    obtain ⟨x, hx⟩ := ih subX a
    obtain ⟨t, htrow⟩ := hd u (x.val u hu)
    have pair : Connected G {v, u} := by
      rw [Connected, coe_insert, coe_singleton]
      exact induce_pair_connected_of_adj e.symm
    have meet : (X ∩ {v, u}).Nonempty := ⟨u, mem_inter.mpr ⟨hu, by simp⟩⟩
    have agree : ∀ w (h : w ∈ X) (_ : w ∈ ({v, u} : Finset V)),
        x.val w h = t.val w (mem_univ _) := by
      intro w h k
      have hwu : w = u := mem_singleton.mp ((mem_insert.mp k).resolve_left (fun hw => hv (hw ▸ h)))
      subst w
      exact htrow.symm
    obtain ⟨z, hz, _⟩ := D.glue ht hX pair meet x (D.restrict (subset_univ _) t) agree
    exact ⟨z, (congrArg (D.restrict subX) hz).trans hx⟩
  intro x
  obtain ⟨z, hz⟩ := full (subset_univ _) x
  exact ⟨D.restrict (subset_univ _) z, hz⟩

/-- A connected nonempty subjoin has at most as many answers as any larger join. -/
theorem card_mono (ht : G.IsTree) (hd : D.NoDangling) (ha : Connected G A) (sub : A ⊆ B) :
    D.card A ≤ D.card B :=
  Nat.card_le_card_of_surjective _ (D.restrict_surjective ht hd ha sub)

/-! ## Counting over the intersection -/

private theorem sum_fibers {X I : Type*} [Finite X] [Fintype I] (f : X → I) :
    Nat.card X = ∑ i, Nat.card {x // f x = i} := by
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]

private theorem fiber_pos {X I : Type*} [Finite X] {f : X → I} (hf : Function.Surjective f) (i : I) :
    0 < Nat.card {x // f x = i} := by
  obtain ⟨x, hx⟩ := hf i
  exact Nat.card_pos_iff.mpr ⟨⟨⟨x, hx⟩⟩, inferInstance⟩

private theorem add_le_mul_add_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    a + b ≤ a * b + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  simp only [Nat.succ_mul, Nat.mul_succ]
  omega

/-- Over each `i`, the `U`-fiber covers the product of the two nonempty fibers.
The index type itself can be empty. -/
private theorem count_overlap {X Y U I : Type*} [Finite X] [Finite Y] [Finite U] [Finite I]
    (f : X → I) (g : Y → I) (l : U → X) (r : U → Y)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (comm : ∀ z, f (l z) = g (r z))
    (liftPair : ∀ x y, f x = g y → ∃ z, l z = x ∧ r z = y) :
    Nat.card X + Nat.card Y ≤ Nat.card U + Nat.card I := by
  let _ := Fintype.ofFinite I
  rw [sum_fibers f, sum_fibers g, sum_fibers (fun z => f (l z)),
    show Nat.card I = ∑ _ : I, 1 by simp [Nat.card_eq_fintype_card],
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => (add_le_mul_add_one (fiber_pos hf i) (fiber_pos hg i)).trans ?_
  let split : {z // f (l z) = i} → {x // f x = i} × {y // g y = i} := fun z =>
    (⟨l z.val, z.property⟩, ⟨r z.val, (comm z.val).symm.trans z.property⟩)
  have onto : Function.Surjective split := by
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    obtain ⟨z, hl, hr⟩ := liftPair x y (hx.trans hy.symm)
    exact ⟨⟨z, (congrArg f hl).trans hx⟩, Prod.ext (Subtype.ext hl) (Subtype.ext hr)⟩
  rw [← Nat.card_prod]
  exact Nat.add_le_add_right (Nat.card_le_card_of_surjective split onto) 1

/-- Supermodularity on intersecting connected supports of any reduced tree. -/
theorem card_overlap_supermodular (ht : G.IsTree) (hd : D.NoDangling)
    (ha : Connected G A) (hb : Connected G B) (meet : (A ∩ B).Nonempty) :
    D.card A + D.card B ≤ D.card (A ∪ B) + D.card (A ∩ B) := by
  have hi := D.inter_connected ht ha hb meet
  refine count_overlap (D.restrict (show A ∩ B ⊆ A from inter_subset_left))
    (D.restrict (show A ∩ B ⊆ B from inter_subset_right))
    (D.restrict subset_union_left) (D.restrict subset_union_right)
    (D.restrict_surjective ht hd hi _) (D.restrict_surjective ht hd hi _) (fun _ => rfl) ?_
  intro x y heq
  apply D.glue ht ha hb meet x y
  intro v hvA hvB
  exact congrArg (fun t : D.Answer (A ∩ B) => t.val v (mem_inter.mpr ⟨hvA, hvB⟩)) heq

end Database

end JoinOrder.Wave13.SIP
