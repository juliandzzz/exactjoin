import JoinOrderNext.TreeClsMTApprox
import JoinOrderNext.TreeClsMTExterior
import JoinOrderNext.TreeClsMTMaskCount

namespace JoinOrder.TreeClsMT

open Finset JoinTree

variable {V : Type*} [DecidableEq V] {G : Rooted V} {s : State V} {i : V}

open FPTAS

variable [Fintype V] {ord : V → ℕ} {d : Data V} {u : V → ℚ} {t : JoinTree V}

/-- Exact calls reachable by following the grammar from its initial input. Both
binary subcalls may use the same parent port, but never twice in one input map.
`Generates` on the children records that the candidate has an actual completion. -/
inductive Query (G : Rooted V) (ord : V → ℕ) (d : Data V) : State V → (V → ℚ) → Prop where
  | root : Query G ord d (State.initial G) (Function.update d.q G.root (d.b G.root))
  | tail {s u i x} (prev : Query G ord d s u) (hi : i ∈ s.L G)
      (hp : G.par i ∈ s.S.erase i) (ho : ∀ j ∈ s.L G, ord j ≤ ord i)
      (hx : Generates G ord (s.tail i) x) : Query G ord d (s.tail i) u
  | cx {s u i x z} (prev : Query G ord d s u) (hi : s.Entrance G i) (hr : i ∉ s.J)
      (hx : Generates G ord (s.cx G i) x) (hz : Generates G ord (s.cz G i) z) :
      Query G ord d (s.cx G i) (evalMap (replace i (d.b i) ∅) u)
  | cz {s u i x z} (prev : Query G ord d s u) (hi : s.Entrance G i) (hr : i ∉ s.J)
      (hx : Generates G ord (s.cx G i) x) (hz : Generates G ord (s.cz G i) z) :
      Query G ord d (s.cz G i)
        (evalMap (replace i (d.q i * factor d (s.cx G i)) (s.cx G i).J) u)
  | pz {s u i x z} (prev : Query G ord d s u) (hi : s.Entrance G i) (ho : s.Other G i)
      (hx : Generates G ord (s.px G i) x) (hz : Generates G ord (s.pz G i) z) :
      Query G ord d (s.pz G i) u
  | px {s u i x z} (prev : Query G ord d s u) (hi : s.Entrance G i) (ho : s.Other G i)
      (hx : Generates G ord (s.px G i) x) (hz : Generates G ord (s.pz G i) z) :
      Query G ord d (s.px G i)
        (evalMap (replace (G.par i) (factor d (s.pz G i)) (ports (s.pz G i))) u)

namespace Query

theorem proper (h : Query G ord d s u) : s.Proper G := by
  cases h with
  | root => exact State.proper_initial G
  | tail _ _ _ _ hx | cx _ _ _ hx _ | px _ _ _ hx _ => exact hx.proper
  | cz _ _ _ _ hz | pz _ _ _ _ hz => exact hz.proper

theorem compact (h : Query G ord d s u) (hinj : Set.InjOn ord ↑G.pend) : s.Compact G ord := by
  induction h with
  | root => exact State.compact_initial _ _
  | tail prev hi _ ho _ ih => exact ih.tail prev.proper hi ho hinj
  | cx prev hi hr _ _ ih => exact ih.cx prev.proper hi hr
  | cz prev hi _ _ _ ih => exact ih.cz prev.proper hi
  | pz prev hi _ _ _ ih => exact ih.pz prev.proper hi
  | px prev hi _ _ _ ih => exact ih.px prev.proper hi

theorem feasible (h : Query G ord d s u) : ∃ t, Oriented G t ∧ apex t = s.t ∧ t.leafSet = s.S := by
  cases h with
  | root => exact exists_oriented G
  | tail _ _ _ _ hx | cx _ _ _ hx _ | px _ _ _ hx _ => exact ⟨_,hx.sound⟩
  | cz _ _ _ _ hz | pz _ _ _ _ hz => exact ⟨_,hz.sound⟩

theorem count_states {c : ℕ} (hc : CoreBound G c) (hinj : Set.InjOn ord ↑G.pend)
    (T : Finset (State V)) (h : ∀ s ∈ T, ∃ u, Query G ord d s u) :
    T.card ≤ Fintype.card V ^ c * 2 ^ c * Fintype.card V * (Fintype.card V + 1) * 2 := by
  refine hc.card_states ord T ?_
  intro s hs
  obtain ⟨u,hu⟩ := h s hs
  exact ⟨hu.compact hinj,hu.proper,hu.feasible⟩

theorem ports_le {c : ℕ} (hc : CoreBound G c) (h : Query G ord d s u) : (ports s).card ≤ c + 1 := by
  obtain ⟨_,ho,ha,hl⟩ := h.feasible
  exact (card_insert_le _ _).trans (Nat.succ_le_succ (hc.card_J h.proper ho ha hl))

end Query

end JoinOrder.TreeClsMT
