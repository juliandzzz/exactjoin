import JoinOrderNext.H2Assembly
import JoinOrderNext.H2Forest

/-! # A compiler from native acyclic join instances

`build` visits every seed-and-bridge key. A linear number of vertex
extensions on each side suffices to decide key feasibility. Valid keys get
one stage per pair of input gaps, invalid keys get none. The coefficients
are assembled before seeing any objective bound or candidate solution. -/

namespace JoinOrder.H2
open AlgebraComplete QueryGraph Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {p : Problem V}

namespace Compiler

variable (d : Factors p) (hg : (queryGraph p).IsAcyclic) (hf : d.floor = 0)
  (hb : ∀ v, 0 < d.base v) (he : ∀ e, 0 < d.edge e)

def tapes (k : Cut V) : Tapes V :=
  if h : k.Legal (k.trial p) p then
    let l := Forest.layout k d hg hf hb he ⟨_,h⟩
    ⟨l.left.tape, l.right.tape, l.left.unique, l.right.unique, l.size⟩
  else Tapes.empty V

def build : Program V where
  sites k := if k.Legal (k.trial p) p then univ else ∅
  stage k := (tapes d hg hf hb he k).stage
  scale k := d.edge {k.x,k.y}
  positive _ := he _
  size k b _ := (tapes d hg hf hb he k).sized b

variable {d hg hf hb he}

theorem active (k : Cut V) (b : Stops V) :
    b ∈ (build d hg hf hb he).sites k ↔ k.Legal (k.trial p) p := by
  simp only [build]; split <;> simp [*]

private theorem native {k : Cut V} (h : k.Legal (k.trial p) p) (z : ℚ) :
    let t := tapes d hg hf hb he k
    Cutoff.Flat t.left t.right Cutoff.unitPoint z ↔
      ∃ s, k.Legal s p ∧ (build d hg hf hb he).scale k * k.price s d ≤ z := by
  rw [tapes, dite_eq_left h]
  exact (Forest.layout k d hg hf hb he ⟨_,h⟩).exact hg z

variable (hg hf hb he)

/-- Every schedule encodes to a retained word, not just to an unpruned
negative assignment. Nothing here assumes optimality of the input. -/
theorem encode (k : Cut V) (s : Schedule V) (hs : k.Legal s p) :
    let P := build d hg hf hb he
    ∃ b ∈ P.sites k, ∃ q ∈ (P.stage k b).kept, ∃ L R, (P.stage k b).admissible L R ∧
      (P.stage k b).price q L R ≤ P.scale k * k.price s d := by
  have h := Cut.trial_of_legal hg hs
  obtain ⟨b,keys⟩ := (tapes d hg hf hb he k).encode
    ((native h _).mpr ⟨s,hs,le_rfl⟩)
  exact ⟨b,(active ..).mpr h,keys⟩

/-- Even arbitrary outer masks decode. This is a domination statement:
the native schedule returned by repair need not use the same masks. -/
theorem decode (k : Cut V) (b : Stops V) (h : b ∈ (build d hg hf hb he).sites k)
    (q : Envelope.Plan) (hq : q ∈ ((build d hg hf hb he).stage k b).kept) (L R : Chain.Mask) :
    let P := build d hg hf hb he
    ∃ s, k.Legal s p ∧ P.scale k * k.price s d ≤ (P.stage k b).price q L R :=
  (native (hg := hg) (hf := hf) (hb := hb) (he := he) ((active ..).mp h) _).mp
    ((tapes d hg hf hb he k).decode b hq L R)

end Compiler

/-- Use a single positive construction for all inputs. On a positive
instance only irrelevant nonedge entries may change. -/
def compile (d : Factors p) (hg : (queryGraph p).IsAcyclic) : Program V :=
  Compiler.build (Zero.factors d) hg (Zero.floor_eq d) (Zero.base_pos d) (Zero.edge_pos d)

end
end JoinOrder.H2
