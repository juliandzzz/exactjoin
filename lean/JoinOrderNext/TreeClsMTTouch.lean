import JoinOrderNext.TreeClsMTSpine
import JoinOrderNext.TreeClsMTGraft
import JoinOrderNext.TreeClsMTRuns

namespace JoinOrder.TreeClsMT

open Finset JoinTree

variable {V : Type*} [DecidableEq V] {G : Rooted V} {s : State V} {i : V}

variable {d : Data V} {t a r : JoinTree V} {U L : List (JoinTree V)}

/-- We compare nonempty suffixes at the ends of preparation spines. The first
atom of a sole terminal chain is not a touch. We can omit even more: the only
suffixes needed at a singleton seed start with a pendant. -/
def Touch (G : Rooted V) (t a : JoinTree V) (U : List (JoinTree V)) : Prop :=
  EndAt t (appendSpine a U) ∧ U ≠ [] ∧
    (1 < a.leafSet.card ∨ ∀ r R, U = r :: R → apex r ∈ G.pend)

theorem singleton_rank_lt (hd : d.Positive) {j : V} (h : d.q i < d.q j) :
    d.rank [.leaf i] < d.rank [.leaf j] := by
  cases hm : d.mul with
  | false => simpa [Data.rank, Data.weight, Data.agg, hm] using h
  | true =>
    have hp := (hd hm).2
    simp [Data.rank, Data.weight, Data.agg, Data.prefixSum, hm]
    rw [div_lt_div_iff₀ (hp _) (hp _)]
    linarith

/-- Each active pendant enters a spine as a singleton. The entire suffix beginning
there has rank at least its singleton rank by adjacent exchange. -/
theorem start_touch (hd : d.Positive) (hb : Best G d t) (hi : i ∈ t.leafSet)
    (hp : i ∈ G.pend) (hn : i ≠ apex t) :
    ∃ a U, Touch G t a U ∧ d.rank [.leaf i] ≤ d.rank U := by
  obtain ⟨x,hx,he⟩ := hb.1.exists_endAt hi hn
  have hex : x = .leaf i := (hx.pendant hb.1 (he.symm ▸ hp)).trans (by rw [he])
  subst x
  rcases hx with rfl | ⟨a,hs⟩
  · exact (hn rfl).elim
  obtain ⟨L,hL⟩ := start_spine hs
  change EndAt t (appendSpine a (.leaf i :: L)) at hL
  refine ⟨a, .leaf i :: L, ⟨hL, List.cons_ne_nil _ _, .inr ?_⟩, ?_⟩
  · intro r R he; cases he; exact hp
  have h := hb.subtree hL.subtree
  have hside : Side G i true (.leaf i) := by simp [Side, G.self]
  obtain ⟨U, R, he, hu, hs, _, hr, _⟩ := runs hd h (List.cons_ne_nil _ _) (.inl rfl) hside
  have hU : U = [.leaf i] := by
    cases U with
    | nil => contradiction
    | cons x X =>
      simp only [List.cons_append, List.cons.injEq] at he
      rcases he with ⟨rfl,rfl⟩
      cases X with
      | nil => rfl
      | cons y Y =>
        have hy : y.leafSet ⊆ G.cone i := hs y (by simp)
        rw [G.leaf _ hp] at hy
        have hi : i ∈ y.leafSet := (mem_singleton.mp (hy (apex_mem y))) ▸ apex_mem y
        have ho := h.1.of_subtree (seed_subtree (.join (.join a (.leaf i)) y) (Y ++ R))
        obtain _ | ⟨_,_,hd,_⟩ := ho
        exact False.elim (disjoint_left.mp hd (by simp) hi)
  exact hU ▸ hr

/-- Repeatedly discard a complete initial run when it is followed by an exterior
task. The surviving suffix has at least the threshold rank and consists of one
whole cone. This is the last-maximum choice, made without comparing equal keys. -/
theorem last_run {a : JoinTree V} {U : List (JoinTree V)} (hd : d.Positive) (hb : Best G d t)
    (e : t = appendSpine a U) (hne : U ≠ [])
    (elig : 1 < a.leafSet.card ∨ ∀ r R, U = r :: R → apex r ∈ G.pend) :
    ∃ z r R, t = appendSpine z (r :: R) ∧ (∀ x ∈ r :: R, Side G (apex r) true x) ∧
      d.rank U ≤ d.rank (r :: R) ∧ (1 < z.leafSet.card ∨ apex r ∈ G.pend) := by
  have b : Best G d (appendSpine a U) := e ▸ hb
  have hst := seed_subtree (.join a (U.head hne)) U.tail
  rw [← appendSpine_cons, List.cons_head_tail] at hst
  have ho := b.1.of_subtree hst
  have hi : Side G (apex (U.head hne)) true (U.head hne) := by
    cases ho with | join _ hr _ _ => exact hr.cone
  obtain ⟨P,Q,he,hp,hs,_,_,hr⟩ := runs hd b hne (.inl rfl) hi
  by_cases hq : Q = []
  · subst Q
    simp only [List.append_nil] at he
    subst P
    cases U with
    | nil => contradiction
    | cons r R => exact ⟨a,r,R,e,hs,le_rfl,elig.imp_right fun h => h r R rfl⟩
  have eq : t = appendSpine (appendSpine a P) Q := by rw [← appendSpine_append, ← he, ← e]
  have ho := (eq ▸ hb.1 : Oriented G (appendSpine (appendSpine a P) Q)).of_subtree
    (seed_subtree _ _)
  obtain ⟨z,r,R,e₁,hs₁,hr₁,he₁⟩ := last_run hd hb eq hq (.inl (card_spine ho hp))
  exact ⟨z,r,R,e₁,hs₁,(hr hq).2.trans hr₁,he₁⟩
termination_by U.length
decreasing_by
  rw [he, List.length_append]
  exact Nat.lt_add_of_pos_left (List.length_pos_iff.mpr hp)

end JoinOrder.TreeClsMT
