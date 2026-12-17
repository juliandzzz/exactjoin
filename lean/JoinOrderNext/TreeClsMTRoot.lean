import JoinOrderNext.TreeClsMTBasic
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Rooting a finite simple tree

The parent is the second vertex on the unique path to the root (the root
itself for the empty path). The cone of `i` consists of starts whose path
visits `i`. Uniqueness makes the remaining path at each visit independent
of the starting vertex.
-/

namespace JoinOrder.TreeClsMT

open SimpleGraph SimpleGraph.Walk Finset

variable {V : Type*} {K : SimpleGraph V} {u v r : V}

/-- An edge leads toward the root from exactly one endpoint. -/
private theorem adj_iff_snd (hK : K.IsTree) {p : K.Walk u r} {q : K.Walk v r}
    (hp : p.IsPath) (hq : q.IsPath) :
    K.Adj u v ↔ u ≠ v ∧ (p.snd = v ∨ q.snd = u) := by
  constructor
  · intro huv
    refine ⟨huv.ne, ?_⟩
    by_cases h : v ∈ p.support
    · exact .inl (hK.isAcyclic.eq_snd_of_adj_start hp huv h).symm
    · have he : q = cons huv.symm p := (hK.existsUnique_path v r).unique hq (hp.cons h)
      exact .inr (by rw [he, snd_cons])
  · have step {x y : V} {w : K.Walk x r} (hne : x ≠ y) (h : w.snd = y) : K.Adj x y := by
      subst y
      cases w with
      | nil => exact (hne rfl).elim
      | cons ha _ => rw [snd_cons]; exact ha
    rintro ⟨hne, h | h⟩
    · exact step hne h
    · exact (step hne.symm h).symm

/-- A degree-one vertex on a path cannot be internal: the two incident steps
would visit its unique neighbor twice. -/
private theorem pendant_start [Fintype (K.neighborSet v)] (hd : K.degree v = 1)
    (hne : v ≠ r) {p : K.Walk u r} (hp : p.IsPath) (h : v ∈ p.support) : u = v := by
  by_contra huv
  obtain ⟨a, b, _, _, he⟩ := hp.mem_support_iff_exists_append.mp h
  subst p
  have ha := (a.adj_penultimate (not_nil_of_ne huv)).symm
  have hb := b.adj_snd (not_nil_of_ne hne)
  have heq := (degree_eq_one_iff_existsUnique_adj.mp hd).unique ha hb
  exact hp.ne_of_mem_support_of_append hb.ne' (a.getVert_mem_support (a.length - 1))
    (b.getVert_mem_support 1) heq

/-- Orient the original graph without contracting or relabeling any vertices.
The marked pendants may be any subset of the nonroot degree-one vertices. -/
theorem exists_rooted [Fintype V] [DecidableEq V] [K.LocallyFinite] (hK : K.IsTree)
    (r : V) (P : Finset V) (hr : r ∉ P) (hP : ∀ i ∈ P, K.degree i = 1) :
    ∃ G : Rooted V, G.root = r ∧ G.pend = P ∧ ∀ u v,
      K.Adj u v ↔ u ≠ v ∧ (G.par u = v ∨ G.par v = u) := by
  choose p hp using fun i => (hK.existsUnique_path i r).exists
  let par (i : V) := (p i).snd
  let cone (i : V) := univ.filter fun v => i ∈ (p v).support
  have mem {i j : V} : j ∈ cone i ↔ i ∈ (p j).support := by simp [cone]
  have hroot : par r = r := by
    unfold par
    rw [(hK.existsUnique_path r r).unique (hp r) .nil]
    rfl
  have split (v : V) (hv : v ≠ r) : (p v).support = v :: (p (par v)).support := by
    rw [(hK.existsUnique_path _ r).unique (hp (par v)) (hp v).tail]
    exact (cons_support_tail (not_nil_of_ne hv)).symm
  have ancestor {i j : V} (h : j ∈ cone i) :
      (p i).support ⊆ (p j).support ∧ (i ≠ j → (p i).length < (p j).length) := by
    rw [mem] at h
    rw [(hK.existsUnique_path i r).unique (hp i) ((hp j).dropUntil h)]
    exact ⟨(p j).support_dropUntil_subset_support h, length_dropUntil_lt_length h⟩
  refine ⟨{ root := r, par := par, cone := cone, pend := P
            par_root := hroot
            self := fun i => mem.mpr (p i).start_mem_support
            parent := ?_
            cut := ?_
            below := ?_
            anti := ?_
            all := fun v => mem.mpr (p v).end_mem_support
            leaf := ?_
            internal := hr }, rfl, rfl, fun u v => adj_iff_snd hK (hp u) (hp v)⟩
  · intro i hi
    have hn := (hp i).support_nodup
    rw [split i hi, List.nodup_cons] at hn
    exact fun h => hn.1 (mem.mp h)
  · intro i v hvi
    by_cases hv : v = r
    · rw [hv, hroot]
    · rw [mem, mem, split v hv, List.mem_cons, or_iff_right hvi.symm]
  · intro i j hij k hjk
    exact mem.mpr ((ancestor hjk).1 (mem.mp hij))
  · intro i j hij hji
    by_contra hne
    exact ((ancestor hij).2 hne).asymm ((ancestor hji).2 (Ne.symm hne))
  · intro i hi
    ext v
    rw [mem, mem_singleton]
    exact ⟨pendant_start (hP i hi) (ne_of_mem_of_not_mem hi hr) (hp v),
      by rintro rfl; exact (p v).start_mem_support⟩

end JoinOrder.TreeClsMT
