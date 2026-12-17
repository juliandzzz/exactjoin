import JoinOrder.StrongHardnessComplete

/-! # Replacing the spider hub with an arbitrary finite rooted tree -/

namespace JoinOrder.CherryUniqueness

open Finset QueryGraph StrongHardnessComplete
noncomputable section
open scoped Classical

abbrev HubV (A : Type) (u : ThreePartitionInstance) := A ⊕ (Leg u.n × Bool)

variable {A : Type} [Fintype A] [DecidableEq A]
variable (u : ThreePartitionInstance) (W : SimpleGraph A) (o : A)

def M : ℕ := scale ((toNMTS u).bases 1) ((toNMTS u).steps 1)

def core (A : Type) [Fintype A] [DecidableEq A] (u : ThreePartitionInstance) :
    Finset (HubV A u) := univ.image Sum.inl

def embed (o : A) : SpiderV u.n → HubV A u
  | .inl _ => .inl o
  | .inr v => .inr v

def collapse : HubV A u → SpiderV u.n
  | .inl _ => .inl 0
  | .inr v => .inr v

def traceSet (S : Finset (HubV A u)) : Finset (SpiderV u.n) :=
  univ.filter fun v => embed u o v ∈ S

section Trace
variable {u o}

omit [Fintype A] [DecidableEq A] in
theorem collapse_embed (u : ThreePartitionInstance) (o : A) (v : SpiderV u.n) :
    collapse u (embed u o v) = v := by
  cases v <;> simp [embed, collapse, Fin.eq_zero]

omit [Fintype A] in
theorem mem_trace {S : Finset (HubV A u)} {v : SpiderV u.n} :
    v ∈ traceSet u o S ↔ embed u o v ∈ S := by simp [traceSet]

omit [Fintype A] in
theorem trace_union (o : A) (L R : Finset (HubV A u)) :
    traceSet u o (L ∪ R) = traceSet u o L ∪ traceSet u o R := by
  ext; simp only [mem_trace, mem_union]

theorem trace_nil {S : Finset (HubV A u)} (h : traceSet u o S = ∅) :
    S ⊆ core A u ∧ Sum.inl o ∉ S := by
  have hn (i : SpiderV u.n) : embed u o i ∉ S := by rw [← mem_trace, h]; simp
  refine ⟨?_, hn (.inl 0)⟩
  rintro (a | v) hv
  · simp [core]
  · exact (hn (.inr v) hv).elim

end Trace

def hubAdj : HubV A u → HubV A u → Prop
  | .inl a, .inl b => W.Adj a b
  | .inl a, .inr (_, b) => a = o ∧ b = false
  | .inr (e, b), .inr (d, c) => e = d ∧ b = false ∧ c = true
  | _, _ => False

def hubBase : HubV A u → ℕ
  | .inl _ => M u
  | .inr v => (spider_factors u).base (.inr v)

def hubFactor (e : Finset (HubV A u)) : ℚ :=
  if e ⊆ core A u then 1 / (M u : ℚ)
  else (spider_factors u).selectivity (e.image (collapse u))

/-- `queryEdges` only reads adjacency. Separating this shape from `expanded`
lets the price formula use the very same edge inventory as the model. -/
def hubShape : Problem (HubV A u) := ⟨hubAdj u W o, fun _ => 0⟩

def expanded : Problem (HubV A u) where
  Adj := hubAdj u W o
  card S := max 0 ((∏ v ∈ S, (hubBase u v : ℚ)) *
    ∏ e ∈ edgesIn (queryEdges (hubShape u W o)) S, hubFactor u e)

def HasSupport {V : Type} [DecidableEq V] (t : JoinTree V) (S : Finset V) : Prop :=
  ∃ s, Subtree s t ∧ s.leafSet = S

/-- Pricing interface for compressing a plan. -/
structure CardLaw : Prop where
  pure : ∀ {t}, On (expanded u W o) t.leafSet t → t.leafSet ⊆ core A u →
    (expanded u W o).card t.leafSet = (M u : ℚ)
  retained : ∀ {t}, On (expanded u W o) t.leafSet t → (traceSet u o t.leafSet).Nonempty →
    (expanded u W o).card t.leafSet = (spiderProblem u).card (traceSet u o t.leafSet)
  mixed : ∀ {t}, On (expanded u W o) t.leafSet t → Sum.inl o ∈ t.leafSet →
    ¬ t.leafSet ⊆ core A u → (M u : ℚ) + 1 ≤ (expanded u W o).card t.leafSet

end
end JoinOrder.CherryUniqueness
