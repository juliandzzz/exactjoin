module

public import JoinOrderNext.TreeClsGraphDefs

/-!
# Topological comb models from nonbacktracking lines

Each column owns a tooth and the interior of its incoming spine walk. Disjoint ownership
handles skipped vertices, including those on the approach to the first port. Only the
tooth vertices are branch vertices; the approach is discarded after the induction.
-/

namespace JoinOrder.TreeClsGraph

open SimpleGraph
open scoped Classical

namespace CombLine

variable {V : Type} {G : SimpleGraph V} {x y z a v : V} {n k : ℕ}

/-- The component beyond `x → y`, witnessed by a path avoiding `x`. -/
@[expose] public def cone (G : SimpleGraph V) (x y : V) : Set V :=
  {v | ∃ p : G.Path y v, x ∉ p.val.support}

public lemma tip (h : G.Adj x y) : y ∈ cone G x y :=
  ⟨⟨.nil, by simp⟩, by simp [h.ne]⟩

public lemma fresh (hv : v ∈ cone G x y) : v ≠ x := by
  obtain ⟨p, hp⟩ := hv
  rintro rfl
  exact hp p.val.end_mem_support

public lemma nest (ht : G.IsTree) (h : G.Adj x y) (hz : G.Adj y z) (hne : x ≠ z) :
    cone G y z ⊆ cone G x y := by
  rintro v ⟨p, hp⟩
  have hq : (Walk.cons hz p.val).IsPath := p.property.cons hp
  refine ⟨⟨_, hq⟩, fun hx => hne ?_⟩
  simpa using ht.isAcyclic.eq_snd_of_adj_start hq h.symm hx

private lemma apart (ht : G.IsTree) (ha : G.Adj y a) (hz : G.Adj y z) (hne : a ≠ z)
    (hv : v ∈ cone G y a) (hw : v ∈ cone G y z) : False := by
  obtain ⟨p, hp⟩ := hv
  obtain ⟨q, hq⟩ := hw
  have he := (ht.isAcyclic.subsingleton_path y v).elim
    ⟨.cons ha p.val, p.property.cons hp⟩ ⟨.cons hz q.val, q.property.cons hq⟩
  apply hne
  simpa using congrArg (fun r : G.Path y v => r.val.snd) he

private structure Column (G : SimpleGraph V) (k : ℕ) where
  tooth : Fin (k + 1) → V
  inj : Function.Injective tooth
  adj : ∀ i j, (pathGraph (k + 1)).Adj i j → G.Adj (tooth i) (tooth j)
  region : Set V
  mem : ∀ i, tooth i ∈ region

private def Column.interior (c : Column G k) (v : V) : Prop :=
  v ∈ c.region ∧ ∀ l, v ≠ c.tooth l

private def Column.link (c : Column G k) (x : V) : Prop :=
  ∃ p : G.Walk x (c.tooth 0), ∀ v ∈ p.support, v = x ∨ v = c.tooth 0 ∨ c.interior v

private structure Layout (G : SimpleGraph V) (k n : ℕ) (x y : V) where
  col : Fin n → Column G k
  down : ∀ i, (col i).region ⊆ cone G x y
  unique : ∀ i j v, v ∈ (col i).region → v ∈ (col j).region → i = j
  first : ∀ i, i.val = 0 → (col i).link x
  next : ∀ i j, i.val + 1 = j.val → (col j).link ((col i).tooth 0)

private lemma toothColumn [Fintype V] {deep : Bool} (ht : G.IsTree) (ha : G.Adj y a)
    (ext : deep = true → 2 ≤ G.degree a) :
    ∃ c : Column G (if deep then 2 else 1), c.tooth 0 = y ∧ c.region = insert y (cone G y a) := by
  cases deep with
  | false =>
    let f : Fin 2 → V := fun i => if i.val = 0 then y else a
    refine ⟨⟨f, ?_, ?_, insert y (cone G y a), ?_⟩, rfl, rfl⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [f, ha.ne, ha.ne']
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [f, pathGraph_adj, ha, ha.symm]
    · intro i
      fin_cases i <;> simp [f, tip ha]
  | true =>
    obtain ⟨b, hb, hby⟩ : ∃ b, G.Adj a b ∧ b ≠ y := by
      by_contra! h
      have h₁ := degree_eq_one_iff_existsUnique_adj.mpr ⟨y, ha.symm, h⟩
      have := ext rfl
      omega
    let f : Fin 3 → V := fun i => if i.val = 0 then y else if i.val = 1 then a else b
    refine ⟨⟨f, ?_, ?_, insert y (cone G y a), ?_⟩, rfl, rfl⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [f, ha.ne, ha.ne', hb.ne, hb.ne', hby, hby.symm]
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [f, pathGraph_adj, ha, ha.symm, hb, hb.symm]
    · have hmem := nest ht ha hb hby.symm (tip hb)
      intro i
      fin_cases i <;> simp [f, tip ha, hmem]

private lemma skipLayout (ht : G.IsTree) (h : G.Adj x y) (hz : G.Adj y z) (hx : x ≠ z)
    (L : Layout G k n y z) : Nonempty (Layout G k n x y) := by
  let c (i : Fin n) : Column G k := { L.col i with
    region := {v | v ∈ (L.col i).region ∨ v = y ∧ i.val = 0}
    mem := fun l => .inl ((L.col i).mem l) }
  refine ⟨⟨c, ?_, ?_, ?_, ?_⟩⟩
  · rintro i v (hv | ⟨rfl, _⟩)
    · exact nest ht h hz hx (L.down i hv)
    · exact tip h
  · rintro i j v (hi | ⟨hi, h₁⟩) (hj | ⟨hj, h₂⟩)
    · exact L.unique i j v hi hj
    · exact (fresh (L.down i hi) hj).elim
    · exact (fresh (L.down j hj) hi).elim
    · exact Fin.ext (h₁.trans h₂.symm)
  · intro i hi
    obtain ⟨p, hp⟩ := L.first i hi
    refine ⟨.cons h p, ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with e | e
    · exact .inl e
    rcases hp v e with rfl | e' | ⟨hm, hn⟩
    · exact .inr (.inr ⟨.inr ⟨rfl, hi⟩, fun l => (fresh (L.down i ((L.col i).mem l))).symm⟩)
    · exact .inr (.inl e')
    · exact .inr (.inr ⟨.inl hm, hn⟩)
  · intro i j hij
    obtain ⟨p, hp⟩ := L.next i j hij
    exact ⟨p, fun v hv => (hp v hv).imp_right fun h' => h'.imp_right fun h'' =>
      ⟨.inl h''.1, h''.2⟩⟩

private lemma portLayout (ht : G.IsTree) (h : G.Adj x y) (hz : G.Adj y z) (hx : x ≠ z)
    (ha : G.Adj y a) (hax : a ≠ x) (haz : a ≠ z) (L : Layout G k n y z)
    (c : Column G k) (hc : c.tooth 0 = y) (hr : c.region = insert y (cone G y a)) :
    Nonempty (Layout G k (n + 1) x y) := by
  have sep (i : Fin n) (v : V) (hv : v ∈ c.region) (hw : v ∈ (L.col i).region) : False := by
    rw [hr] at hv
    rcases hv with rfl | hv
    · exact fresh (L.down i hw) rfl
    · exact apart ht ha hz haz hv (L.down i hw)
  refine ⟨⟨Fin.cons c L.col, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, hr]
      exact Set.insert_subset (tip h) (nest ht h ha hax.symm)
    | succ i => exact (L.down i).trans (nest ht h hz hx)
  · intro i j v hv hw
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · exact (sep _ v hv hw).elim
    · exact (sep _ v hw hv).elim
    · exact congrArg Fin.succ (L.unique _ _ v hv hw)
  · intro i hi
    have hi' : i = 0 := Fin.ext hi
    subst i
    change c.link x
    unfold Column.link
    rw [hc]
    exact ⟨.cons h .nil, by simp⟩
  · intro i j hij
    cases j using Fin.cases with
    | zero => simp at hij
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cons_succ, Fin.cons_zero, hc]
        exact L.first j (by simpa using hij.symm)
      | succ i => exact L.next i j (by simpa using hij)

namespace Layout

variable (L : Layout G k n x y)

private def vertex (u : Fin n × Fin (k + 1)) : V := (L.col u.1).tooth u.2

private lemma vertex_injective : Function.Injective L.vertex := by
  rintro ⟨i, l⟩ ⟨j, r⟩ h
  change (L.col i).tooth l = (L.col j).tooth r at h
  have hij := L.unique i j _ ((L.col i).mem l) (h.symm ▸ (L.col j).mem r)
  subst j
  rw [(L.col i).inj h]

/-- Only spine edges can have internal vertices, all owned by their later column. -/
private def owns (u v : Fin n × Fin (k + 1)) (w : V) : Prop :=
  ∃ i j : Fin n, i.val + 1 = j.val ∧ s(u, v) = s((i, 0), (j, 0)) ∧ (L.col j).interior w

variable {L} {u v u' v' : Fin n × Fin (k + 1)} {w : V}

private lemma owns.not_vertex (hw : L.owns u v w) (t : Fin n × Fin (k + 1)) : w ≠ L.vertex t := by
  obtain ⟨i, j, _, _, hm, hn⟩ := hw
  rintro rfl
  have he := L.unique j t.1 _ hm ((L.col t.1).mem t.2)
  subst j
  exact hn t.2 rfl

private lemma owns.eq_edge (h : L.owns u v w) (h' : L.owns u' v' w) : s(u, v) = s(u', v') := by
  obtain ⟨i, j, hij, he, hm, _⟩ := h
  obtain ⟨i', j', hij', he', hm', _⟩ := h'
  have hj := L.unique j j' _ hm hm'
  subst j'
  have hi : i = i' := Fin.ext (by omega)
  subst i'
  exact he.trans he'.symm

variable (L)

private lemma edgeWalk (u v : Fin n × Fin (k + 1)) (h : (comb n k).Adj u v) :
    ∃ p : G.Walk (L.vertex u) (L.vertex v),
      ∀ w ∈ p.support, w = L.vertex u ∨ w = L.vertex v ∨ L.owns u v w := by
  obtain ⟨i, l⟩ := u
  obtain ⟨j, r⟩ := v
  rcases h with ⟨hl, hr, hij⟩ | ⟨he, h⟩
  · change l = 0 at hl
    change r = 0 at hr
    subst l r
    rcases pathGraph_adj.mp hij with h | h
    · obtain ⟨p, hp⟩ := L.next i j h
      refine ⟨p, fun w hw => ?_⟩
      rcases hp w hw with h₁ | h₂ | h₃
      · exact .inl h₁
      · exact .inr (.inl h₂)
      · exact .inr (.inr ⟨i, j, h, rfl, h₃⟩)
    · obtain ⟨p, hp⟩ := L.next j i h
      refine ⟨p.reverse, fun w hw => ?_⟩
      have hw' : w ∈ p.support := by
        rw [← List.mem_reverse, ← Walk.support_reverse]
        exact hw
      rcases hp w hw' with h₁ | h₂ | h₃
      · exact .inr (.inl h₁)
      · exact .inl h₂
      · exact .inr (.inr ⟨j, i, h, Sym2.eq_swap, h₃⟩)
  · change i = j at he
    subst j
    exact ⟨.cons ((L.col i).adj l r h) .nil, by simp [vertex]⟩

include L in
private lemma toMinor : HasTopMinor (comb n k) G := by
  let p {u v} (h : (comb n k).Adj u v) := (L.edgeWalk u v h).choose.toPath
  have rule {u v} (h : (comb n k).Adj u v) (w : V) (hw : w ∈ (p h).val.support) :
      w = L.vertex u ∨ w = L.vertex v ∨ L.owns u v w :=
    (L.edgeWalk u v h).choose_spec w (Walk.support_toPath_subset_support _ hw)
  refine ⟨⟨L.vertex, L.vertex_injective⟩, @p, ?_, ?_⟩
  · intro u v h t ht
    rcases rule h _ ht with e | e | ho
    · exact .inl (L.vertex_injective e)
    · exact .inr (L.vertex_injective e)
    · exact (ho.not_vertex t rfl).elim
  · intro u v u' v' h h' w hw hw'
    rcases rule h w hw with e | e | ho
    · exact .inl e
    · exact .inr (.inl e)
    rcases rule h' w hw' with e | e | ho'
    · exact (ho.not_vertex u' e).elim
    · exact (ho.not_vertex v' e).elim
    · exact .inr (.inr (ho.eq_edge ho'))

end Layout

variable [Fintype V] {deep : Bool}

private lemma headAdj (line : CombLine G deep n x y) : G.Adj x y := by
  cases line <;> assumption

private lemma layout (line : CombLine G deep n x y) (ht : G.IsTree) :
    Nonempty (Layout G (if deep then 2 else 1) n x y) := by
  induction line with
  | nil => exact ⟨⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩⟩
  | skip h hx tail ih =>
    obtain ⟨L⟩ := ih
    exact skipLayout ht h tail.headAdj hx L
  | port h hx ha hax haz ext tail ih =>
    obtain ⟨L⟩ := ih
    obtain ⟨c, hc, hr⟩ := toothColumn ht ha ext
    exact portLayout ht h tail.headAdj hx ha hax haz L c hc hr

/-- Selecting ports along a nonbacktracking line in a tree gives a topological comb.
The extra degree condition for deep ports supplies the second edge of each tooth. -/
public theorem hasTopMinor {V : Type} [Fintype V] {G : SimpleGraph V} {deep : Bool} {m : ℕ} {x y : V}
    (line : CombLine G deep m x y) (ht : G.IsTree) :
    HasTopMinor (comb m (if deep then 2 else 1)) G := by
  obtain ⟨L⟩ := line.layout ht
  exact L.toMinor

end CombLine

end JoinOrder.TreeClsGraph
