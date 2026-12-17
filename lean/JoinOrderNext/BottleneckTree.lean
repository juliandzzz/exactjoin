import JoinOrderNext.BottleneckClock

/-! Rooted trees represented by their parent map. Charge each induced edge to
its child. A connected component has a unique highest vertex; this gives a
constant boundary correction to the sum of outward increments. -/

namespace JoinOrder.Bottleneck

open Finset

structure TreeData (V : Type*) where
  hub : V
  parent : V → V
  depth : V → ℕ
  base : V → ℤ
  q : V → ℤ
  root : parent hub = hub
  desc : ∀ v, v ≠ hub → depth (parent v) < depth v
  atHub : base hub = q hub

namespace TreeData

variable {V : Type*} [Fintype V] [DecidableEq V] (d : TreeData V)

def net (S : Finset V) : ℤ := ∑ v ∈ S, d.q v

def weight (S : Finset V) : ℤ :=
  ∑ v ∈ S, if d.parent v ∈ S then d.q v else d.base v

def problem : Problem V where
  Adj x y := x ≠ d.hub ∧ d.parent x = y
  card S := (2:ℚ) ^ d.weight S

def Fits (S : Finset V) : Prop := Good d.problem d.weight 0 S

variable {d} {A S : Finset V} {u v : V}

theorem top_unique (hs : d.Fits S) {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (tx : x = d.hub ∨ d.parent x ∉ S) (ty : y = d.hub ∨ d.parent y ∉ S) : x = y := by
  obtain ⟨t,ht,-⟩ := hs
  induction t generalizing S x y with
  | leaf a => simp [← ht.1] at hx hy; exact hx.trans hy.symm
  | join l r il ir =>
    obtain ⟨hl,hr,hu,_,⟨a,ha,b,hb,e⟩,_⟩ := joinChildren ht
    rw [← hu] at hx hy tx ty
    have left {z} (h : z = d.hub ∨ d.parent z ∉ l.leafSet ∪ r.leafSet) :
        z = d.hub ∨ d.parent z ∉ l.leafSet :=
      h.imp_right fun h hz => h (mem_union_left _ hz)
    have right {z} (h : z = d.hub ∨ d.parent z ∉ l.leafSet ∪ r.leafSet) :
        z = d.hub ∨ d.parent z ∉ r.leafSet :=
      h.imp_right fun h hz => h (mem_union_right _ hz)
    have hd := children_leafSets_disjoint l r ht.2.1
    rcases e with ⟨ne,ab⟩|⟨ne,parentEq⟩
    · have ha₀ : a = d.hub ∨ d.parent a ∉ l.leafSet :=
        .inr (ab.symm ▸ disjoint_right.mp hd hb)
      have out {z} (hz : z ∈ l.leafSet ∪ r.leafSet)
          (tz : z = d.hub ∨ d.parent z ∉ l.leafSet ∪ r.leafSet) : z ∈ r.leafSet := by
        rcases mem_union.mp hz with h|h
        · have e := il h ha (left tz) ha₀ hl
          subst z; exact False.elim ((tz.resolve_left ne) (mem_union_right _ (ab.symm ▸ hb)))
        · exact h
      exact ir (out hx tx) (out hy ty) (right tx) (right ty) hr
    · have hb₀ : b = d.hub ∨ d.parent b ∉ r.leafSet :=
        .inr (parentEq.symm ▸ disjoint_left.mp hd ha)
      have out {z} (hz : z ∈ l.leafSet ∪ r.leafSet)
          (tz : z = d.hub ∨ d.parent z ∉ l.leafSet ∪ r.leafSet) : z ∈ l.leafSet := by
        rcases mem_union.mp hz with h|h
        · exact h
        · have e := ir h hb (right tz) hb₀ hr
          subst z; exact False.elim ((tz.resolve_left ne) (mem_union_left _ (parentEq.symm ▸ ha)))
      exact il (out hx tx) (out hy ty) (left tx) (left ty) hl

theorem Fits.closed (hs : d.Fits S) (hh : d.hub ∈ S) (hv : v ∈ S) : d.parent v ∈ S := by
  by_contra no
  have e := top_unique hs hv hh (.inr no) (.inl rfl)
  exact no (by rw [e,d.root]; exact hh)

theorem Fits.hub_weight (hs : d.Fits S) (hh : d.hub ∈ S) : d.weight S = d.net S := by
  exact sum_congr rfl fun v hv => ite_eq_left (hs.closed hh hv)

/-- A plan over a component rooted at `u`, storing only its outward net. -/
structure Block (d : TreeData V) (u : V) (A : Finset V) (b : ℤ) : Prop where
  fits : d.Fits A
  mem : u ∈ A
  top : u = d.hub ∨ d.parent u ∉ A
  value : d.net A = b

variable {a b : ℤ}

theorem Block.leaf (d : TreeData V) (u : V) : d.Block u {u} (d.q u) := by
  refine ⟨Good.single _,mem_singleton_self _,?_,by simp [net]⟩
  by_cases e : u = d.hub
  · exact .inl e
  · right; rw [mem_singleton]; exact fun h => (d.desc u e).ne (congrArg d.depth h)

theorem Block.merge (ha : d.Block u A a) (hb : d.Block v S b)
    (hd : Disjoint A S) (he : d.parent v ∈ A)
    (top : u = d.hub ∨ d.parent u ∉ A ∪ S)
    (cap : a + b + (d.base u - d.q u) ≤ 0) : d.Block u (A ∪ S) (a+b) := by
  have ne : v ≠ d.hub := by
    intro hv
    exact disjoint_left.mp hd (by rw [hv,d.root] at he; exact he) (hv ▸ hb.mem)
  have hn : d.net (A ∪ S) = a + b := (sum_union hd).trans (congrArg₂ (· + ·) ha.value hb.value)
  have hu := mem_union_left S ha.mem
  refine ⟨Good.merge ha.fits hb.fits hd ⟨_,he,v,hb.mem, .inr ⟨ne,rfl⟩⟩ ?_,hu,top,hn⟩
  have eq : d.weight (A ∪ S) = d.net (A ∪ S) + (d.base u - d.q u) := by
    have hub : ∀ z ∈ A ∪ S, z ≠ u → d.parent z ∈ A ∪ S := by
      intro z hz hne
      rcases mem_union.mp hz with hz|hz
      · apply mem_union_left
        by_contra h
        exact hne (top_unique ha.fits hz ha.mem (.inr h) ha.top)
      · by_cases hv : z = v
        · exact hv.symm ▸ mem_union_left _ he
        · apply mem_union_right
          by_contra h
          exact hv (top_unique hb.fits hz hb.mem (.inr h) hb.top)
    unfold weight net
    rw [← sum_ite_eq_of_mem (A ∪ S) u (fun _ => d.base u - d.q u) hu, ← sum_add_distrib]
    apply sum_congr rfl
    intro z hz
    by_cases h : z = u
    · subst z
      rcases top with rfl|ht
      · simp [d.root,hu,d.atHub]
      · simp [ht]
    · simp [hub z hz h,Ne.symm h]
  rw [eq,hn]; exact cap

end TreeData
end JoinOrder.Bottleneck
