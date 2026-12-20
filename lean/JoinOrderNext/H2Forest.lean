import JoinOrderNext.H2ForestCost
import JoinOrderNext.H2Visit
import JoinOrderNext.H2ForestTopo

/-! # From a native two-seed cut to two polynomial-size flat tapes

Take the two pre-orders from the cost-independent feasibility pass. Normalize
off-path components before seeing the opposite schedule or the bound. A fixed
foreign chain on one side suffices for both successive projections. -/

namespace JoinOrder.H2.Forest
open Cutoff AlgebraComplete QueryGraph
noncomputable section
variable {V : Type*}

/-- A single side, certified uniformly in every possible opposite gate and chain. -/
structure SideTape (R : V → V → Prop) (x : V) (S : List V) (b : V → Block V) (a : Block V) where
  jobs : Tape V
  covers : (text (jobs.map Step.block)).Perm S
  expands : ∀ c ∈ jobs.map Step.block, affine c = eval (c.word.map b)
  unique : FreeUnique (.path a :: jobs)
  size : jobs.length ≤ S.length
  uniform : Matches (seeded R x S b a) (.path a :: jobs)

def SideTape.tape {R : V → V → Prop} {x : V} {S : List V} {b : V → Block V} {a : Block V}
    (A : SideTape R x S b a) : Tape V := .path a :: A.jobs

/-- Compute the forest tape before prefixing the mandatory seed. Neither
the seed cost nor any opposite gate enters the forest normalization. -/
def arm (R : V → V → Prop) (x : V) (S : List V) (b : V → Block V) (a : Block V)
    (hb : ∀ v, (b v).word = [v]) (hn : S.Nodup) (ho : S.Pairwise (fun v u => ¬ R v u))
    (hu : ∀ v u w, R v u → R v w → u = w) : SideTape R x S b a := by
  let h := tape_spec R x S b hb hn ho hu
  exact ⟨tape R x S b, h.2.2.1, h.2.2.2.1, h.1, h.2.1, matches_seeded a h.2.2.2.2⟩

variable [Fintype V] [DecidableEq V] {p : Problem V}

/-- The two arms have separate input job lists and separate certificates.
The only coupling is a topological shuffle law with no price information. -/
structure Layout (k : Cut V) (d : Factors p) (hf : d.floor = 0)
    (hb : ∀ v, 0 < d.base v) (he : ∀ e, 0 < d.edge e) where
  S : List V
  T : List V
  count : S.length + T.length + 2 ≤ Fintype.card V
  legal : ∀ l r w, k.Legal ⟨l, r, w⟩ p ↔
    ∃ U W, Side (Incoming p (k.origin p)) k.x S l U ∧ Side (Incoming p (k.origin p)) k.y T r W ∧
      Weave (U.map (attach k d hb he)) (W.map (attach k d hb he)) (w.map (attach k d hb he))
  left : SideTape (Incoming p (k.origin p)) k.x S (attach k d hb he) (first k d hf hb he k.a k.b)
  right : SideTape (Incoming p (k.origin p)) k.y T (attach k d hb he) (first k d hf hb he k.c k.d)

omit [Fintype V] [DecidableEq V] in
private theorem weave_nil {u v : List (Block V)} (h : Weave u v []) : u = [] ∧ v = [] := by
  cases h
  exact ⟨rfl, rfl⟩

omit [Fintype V] [DecidableEq V] in
private theorem side_perm {R : V → V → Prop} {x : V} {S T l r : List V} (h : S.Perm T) :
    Side R x S l r ↔ Side R x T l r := by
  have e : (l ++ r).Perm S ↔ (l ++ r).Perm T :=
    ⟨fun p => p.trans h, fun p => p.trans h.symm⟩
  rw [Side, Side, e, h.mem_iff]

/-- The trial has an empty tail. Hence its two pre-orders themselves are
complete topological enumerations. No search over orders is needed. -/
private theorem trial_sides (k : Cut V) (hg : (queryGraph p).IsAcyclic)
    (hk : ∃ w, k.Legal w p) (b : V → Block V) (inj : Function.Injective b) :
    let S := (k.trial p).l
    let T := (k.trial p).r
    (S.Nodup ∧ S.Pairwise (fun v u => ¬ Incoming p (k.origin p) v u)) ∧
      (T.Nodup ∧ T.Pairwise (fun v u => ¬ Incoming p (k.origin p) v u)) ∧
      S.length + T.length + 2 ≤ Fintype.card V ∧
      ∀ l r w, k.Legal ⟨l, r, w⟩ p ↔
        ∃ U W, Side (Incoming p (k.origin p)) k.x S l U ∧ Side (Incoming p (k.origin p)) k.y T r W ∧
          Weave (U.map b) (W.map b) (w.map b) := by
  obtain ⟨S, T, hs, ht, count, _, _, h⟩ := sides k hg hk
  obtain ⟨w, hw⟩ := hk
  have good := Cut.trial_of_legal hg hw
  obtain ⟨U, W, hl, hr, tail⟩ := (h b inj (k.trial p).l (k.trial p).r []).mp good
  obtain ⟨hu, hw⟩ := weave_nil tail
  obtain rfl := List.map_eq_nil_iff.mp hu
  obtain rfl := List.map_eq_nil_iff.mp hw
  simp only [Side, List.append_nil] at hl hr
  refine ⟨⟨hl.1.symm.nodup hs, hl.2.1⟩, ⟨hr.1.symm.nodup ht, hr.2.1⟩, ?_, ?_⟩
  · simpa only [hl.1.length_eq, hr.1.length_eq] using count
  · intro l r w
    simp only [side_perm hl.1, side_perm hr.1, h b inj l r w]

def layout (k : Cut V) (d : Factors p) (hg : (queryGraph p).IsAcyclic)
    (hf : d.floor = 0) (hb : ∀ v, 0 < d.base v) (he : ∀ e, 0 < d.edge e)
    (hk : ∃ w, k.Legal w p) : Layout k d hf hb he := by
  let spec := trial_sides k hg hk _ (attach_injective k d hb he)
  have unique : ∀ v u w, Incoming p (k.origin p) v u → Incoming p (k.origin p) v w → u = w :=
    fun _ _ _ a b => a.unique hg b
  exact ⟨(k.trial p).l, (k.trial p).r, spec.2.2.1, spec.2.2.2,
    arm _ _ _ _ _ (attach_word k d hb he) spec.1.1 spec.1.2 unique,
    arm _ _ _ _ _ (attach_word k d hb he) spec.2.1.1 spec.2.1.2 unique⟩

variable {k : Cut V} {d : Factors p} {hf : d.floor = 0}
  {hb : ∀ v, 0 < d.base v} {he : ∀ e, 0 < d.edge e}

theorem Layout.size (L : Layout k d hf hb he) :
    L.left.tape.length + L.right.tape.length ≤ Fintype.card V := by
  have count := L.count
  have left := L.left.size
  have right := L.right.size
  simp only [SideTape.tape, List.length_cons]
  omega

theorem Layout.exact (L : Layout k d hf hb he) (hg : (queryGraph p).IsAcyclic) (z : ℚ) :
    Flat L.left.tape L.right.tape unitPoint z ↔
      ∃ w, k.Legal w p ∧ d.edge {k.x,k.y} * k.price w d ≤ z :=
  (flat_iff L.left.uniform L.right.uniform).trans (native_iff k d hg hf hb he L.legal z)

/-- One pair of tapes suffices at every threshold. Both seed blocks absorb the
same crossing factor; the junction therefore has the required squared scale. -/
theorem transfer (k : Cut V) (d : Factors p) (hg : (queryGraph p).IsAcyclic)
    (hf : d.floor = 0) (hb : ∀ v, 0 < d.base v) (he : ∀ e, 0 < d.edge e)
    (hk : ∃ w, k.Legal w p) :
    ∃ s t : Tape V, FreeUnique s ∧ FreeUnique t ∧ s.length + t.length ≤ Fintype.card V ∧
      ∀ z, Flat s t unitPoint z ↔ ∃ w, k.Legal w p ∧ d.edge {k.x,k.y} * k.price w d ≤ z := by
  let L := layout k d hg hf hb he hk
  exact ⟨_, _, L.left.unique, L.right.unique, L.size, L.exact hg⟩

end
end JoinOrder.H2.Forest
