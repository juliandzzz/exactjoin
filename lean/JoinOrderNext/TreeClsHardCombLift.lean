import JoinOrderNext.TreeClsHardComb
import JoinOrderNext.TreeClsHardMask
import JoinOrderNext.TreeClsGraphDefs

/-!
# Global pointwise certificate on the actual 12-vertex regular comb

Vertices 0–5 form the spine, and vertex 6+i is the pendant at i. The three
adjacent pairs have large bases and the prescribed scaled outputs. Every allowed
spine cut, not only a cut respecting the pairs, is covered by the lower certificate.
-/

namespace JoinOrder.TreeClsHard.CombLift

open QueryGraph FinMask

abbrev V := Fin 12
def parent : V → V := fun i => [0,0,1,2,3,4,0,1,2,3,4,5][i.val]'i.isLt
def scale : ℕ := 10^5
def filler : ℕ := 10^4
def spineBase : ℕ := 10^48 * scale
def base (v : V) : ℕ := if v.val < 6 then spineBase else if v.val % 2 = 0 then 1 else filler

/-- Incoming edge numerator and denominator. The unused entry at 0 is 1/1. -/
def num (v : V) : ℕ :=
  [1,3*scale,2,35*scale,8,3*scale,1,1,1,1,1,1][v.val]'v.isLt
def den (v : V) : ℕ :=
  [1,spineBase^2,21*scale,8*spineBase^2,3*scale,10*spineBase^2,4,1,4,1,4,1][v.val]'v.isLt

def numerator (m : ℕ) : ℕ :=
  ((List.finRange 12).map fun v => if m.testBit v.val then
    base v * (if m.testBit (parent v).val then num v else 1) else 1).prod

def denominator (m : ℕ) : ℕ :=
  ((List.finRange 12).map fun v =>
    if m.testBit v.val && m.testBit (parent v).val then den v else 1).prod

def problem : Problem V where
  Adj x y := x ≠ 0 ∧ parent x = y
  card s := (numerator (mask s) : ℚ) / denominator (mask s)

instance : DecidableRel problem.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ 0 ∧ parent x = y))

theorem primitives : ∀ v, 1 ≤ base v ∧ 0 < num v ∧ num v ≤ den v := by decide +kernel

/-- The reduced tooth and skeleton outputs are measured in units of `scale`. -/
theorem calibration :
    problem.card {0, 1} = scale * combX 0 ∧ problem.card {2, 3} = scale * combX 1 ∧
    problem.card {4, 5} = scale * combX 2 ∧
    problem.card {0, 1, 2, 3} = scale * combPairCard false ∧
    problem.card {2, 3, 4, 5} = scale * combPairCard true ∧
    problem.card {0, 1, 2, 3, 4, 5} = scale * combD ∧
    ∀ v ∈ ([6, 8, 10] : List V), (base v : ℚ) * num v / den v = combQ := by
  decide +kernel

def iso : queryGraph problem ≃g TreeClsGraph.regularComb 6 := by
  let e : V ≃ Fin 6 × Fin 2 :=
    { toFun := fun v => (⟨v.val % 6, by omega⟩, ⟨v.val / 6, by omega⟩)
      invFun := fun (i, j) => ⟨i.val + 6 * j.val, by omega⟩
      left_inv := by intro v; apply Fin.ext; simp; omega
      right_inv := by rintro ⟨i, j⟩; ext <;> simp; omega }
  refine ⟨e, ?_⟩
  change ∀ {i j : V}, (TreeClsGraph.regularComb 6).Adj (e i) (e j) ↔
    i ≠ j ∧ (problem.Adj i j ∨ problem.Adj j i)
  simp only [TreeClsGraph.regularComb, TreeClsGraph.comb, SimpleGraph.pathGraph_adj, e]
  decide +kernel

/-- A marked pendant was private iff there was no spine vertex outside its pair
when it joined. The masks 60, 51 and 15 are the complementary spine vertices. -/
def mark (leaf support : ℕ) : Fin 8 :=
  if leaf = 64 ∧ support &&& 60 = 0 then 1 else
  if leaf = 256 ∧ support &&& 51 = 0 then 2 else
  if leaf = 1024 ∧ support &&& 15 = 0 then 4 else 0

def mergeBits (x y : Fin 8) (l r : ℕ) : Fin 8 :=
  x ||| y ||| mark l (l ||| r) ||| mark r (l ||| r)

def privateBits : JoinTree V → Fin 8
  | .leaf _ => 0
  | .join l r => mergeBits (privateBits l) (privateBits r) (mask l.leafSet) (mask r.leafSet)

/-- Normalize by the common scale and remove the three pair costs and the filler tail. -/
def common : ℚ := combX 0 + combX 1 + combX 2 + combD * combQ^3 *
  ((filler : ℚ) + (filler : ℚ)^2 + (filler : ℚ)^3)

def normalized (t : JoinTree V) : ℚ := COut problem t / scale - common

local instance (t : JoinTree V) : Decidable (IsValidPlan problem t) := validDecidable problem t

open JoinTree in
def witness (i : Fin 8) : JoinTree V :=
  let a := join (leaf 1) (leaf 0)
  let b := join (leaf 3) (leaf 2)
  let c := join (leaf 5) (leaf 4)
  let a := if i &&& 1 = 0 then a else join (leaf 6) a
  let b := if i &&& 2 = 0 then b else join (leaf 8) b
  let c := if i &&& 4 = 0 then c else join (leaf 10) c
  let tail₁ := fun t => if i &&& 1 = 0 then join t (leaf 6) else t
  let tail₂ := fun t => if i &&& 2 = 0 then join t (leaf 8) else t
  let t := if i &&& 4 = 0 then join (leaf 10) (join (tail₁ (tail₂ (join b a))) c)
    else if i &&& 1 = 0 then tail₁ (join (tail₂ (join c b)) a)
    else tail₂ (join c (join b a))
  join (join (join (leaf 11) t) (leaf 9)) (leaf 7)

set_option maxHeartbeats 3000000 in
theorem attains : ∀ i, IsValidPlan problem (witness i) ∧ (cherries (witness i)).length = 3 ∧
    privateBits (witness i) = i ∧ normalized (witness i) = combTable i := by
  decide +kernel


/-! Each row gives lower bounds (in units of `scale / 320`) by privacy mask.
Discarding a subplan at `cutoff` is safe because all future charges are
nonnegative and the threshold dominates all eight attained bounds. -/

private def cutoff : ℕ := 5000500053456

private def toll (m : ℕ) := 320 * numerator m / (scale * denominator m)

private theorem toll_le (s : Finset V) :
    (toll (mask s) : ℚ) ≤ 320 * problem.card s / scale := by
  by_cases hd : denominator (mask s) = 0
  · simp [toll, problem, hd]
  have hp : 0 < (scale : ℚ) := by decide
  have hp' : 0 < (denominator (mask s) : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  simp only [problem, ← mul_div_assoc, div_div, mul_comm (denominator (mask s) : ℚ)]
  rw [le_div_iff₀ (mul_pos hp hp')]
  exact_mod_cast Nat.div_mul_le_self (320 * numerator (mask s)) (scale * denominator (mask s))

private structure Row where
  m : ℕ
  neighbors : ℕ
  bounds : List (Fin 8 × ℕ)

private def rows : List Row := [
  ⟨1, 66, [(0, 0)]⟩,
  ⟨2, 133, [(0, 0)]⟩,
  ⟨3, 199, [(0, 960)]⟩,
  ⟨4, 266, [(0, 0)]⟩,
  ⟨8, 532, [(0, 0)]⟩,
  ⟨12, 798, [(0, 1400)]⟩,
  ⟨15, 991, [(0, 2760)]⟩,
  ⟨16, 1064, [(0, 0)]⟩,
  ⟨32, 2064, [(0, 0)]⟩,
  ⟨48, 3128, [(0, 96)]⟩,
  ⟨60, 3902, [(0, 2616)]⟩,
  ⟨63, 4095, [(0, 3176)]⟩,
  ⟨64, 1, [(0, 0)]⟩,
  ⟨67, 199, [(1, 1200)]⟩,
  ⟨79, 991, [(1, 2700), (0, 2860)]⟩,
  ⟨127, 4095, [(1, 2876), (0, 3036)]⟩,
  ⟨128, 2, [(0, 0)]⟩,
  ⟨131, 199, [(0, 9600960)]⟩,
  ⟨143, 991, [(0, 4002760)]⟩,
  ⟨191, 4095, [(0, 3203176)]⟩,
  ⟨195, 199, [(1, 2401200)]⟩,
  ⟨207, 991, [(1, 1002700), (0, 1002860)]⟩,
  ⟨255, 4095, [(1, 802876), (0, 803036)]⟩,
  ⟨256, 4, [(0, 0)]⟩,
  ⟨268, 798, [(2, 1750)]⟩,
  ⟨271, 991, [(2, 2810), (0, 2860)]⟩,
  ⟨316, 3902, [(2, 2126), (0, 2896)]⟩,
  ⟨319, 4095, [(2, 2986), (0, 3036)]⟩,
  ⟨335, 991, [(2, 2835), (0, 2885), (3, 2975), (1, 2725)]⟩,
  ⟨383, 4095, [(2, 2951), (0, 3001), (3, 3091), (1, 2841)]⟩,
  ⟨399, 991, [(2, 1002810), (0, 1002860)]⟩,
  ⟨447, 4095, [(2, 802986), (0, 803036)]⟩,
  ⟨463, 991, [(2, 252835), (0, 252885), (3, 252975), (1, 252725)]⟩,
  ⟨511, 4095, [(2, 202951), (0, 203001), (3, 203091), (1, 202841)]⟩,
  ⟨512, 8, [(0, 0)]⟩,
  ⟨524, 798, [(0, 14001400)]⟩,
  ⟨527, 991, [(0, 4002760)]⟩,
  ⟨572, 3902, [(0, 11202616)]⟩,
  ⟨575, 4095, [(0, 3203176)]⟩,
  ⟨591, 991, [(0, 1002860), (1, 1002700)]⟩,
  ⟨639, 4095, [(0, 803036), (1, 802876)]⟩,
  ⟨655, 991, [(0, 40004002760)]⟩,
  ⟨703, 4095, [(0, 32003203176)]⟩,
  ⟨719, 991, [(0, 10001002860), (1, 10001002700)]⟩,
  ⟨767, 4095, [(0, 8000803036), (1, 8000802876)]⟩,
  ⟨780, 798, [(2, 3501750)]⟩,
  ⟨783, 991, [(2, 1002810), (0, 1002860)]⟩,
  ⟨828, 3902, [(2, 2802126), (0, 2802896)]⟩,
  ⟨831, 4095, [(2, 802986), (0, 803036)]⟩,
  ⟨847, 991, [(2, 252835), (0, 252885), (3, 252975), (1, 252725)]⟩,
  ⟨895, 4095, [(2, 202951), (0, 203001), (3, 203091), (1, 202841)]⟩,
  ⟨911, 991, [(2, 10001002810), (0, 10001002860)]⟩,
  ⟨959, 4095, [(2, 8000802986), (0, 8000803036)]⟩,
  ⟨975, 991, [(2, 2500252835), (0, 2500252885), (3, 2500252975), (1, 2500252725)]⟩,
  ⟨1023, 4095, [(2, 2000202951), (0, 2000203001), (3, 2000203091), (1, 2000202841)]⟩,
  ⟨1024, 16, [(0, 0)]⟩,
  ⟨1072, 3128, [(4, 120)]⟩,
  ⟨1084, 3902, [(4, 1800), (0, 2896)]⟩,
  ⟨1087, 4095, [(4, 2840), (0, 3256)]⟩,
  ⟨1151, 4095, [(4, 2860), (0, 3056), (5, 2840), (1, 2896)]⟩,
  ⟨1215, 4095, [(4, 802840), (0, 803256)]⟩,
  ⟨1279, 4095, [(4, 202860), (0, 203056), (5, 202840), (1, 202896)]⟩,
  ⟨1340, 3902, [(4, 1870), (0, 2966), (6, 1940), (2, 2196)]⟩,
  ⟨1343, 4095, [(4, 2850), (0, 3056), (6, 2920), (2, 3006)]⟩,
  ⟨1407, 4095, [(4, 2855), (0, 3006), (6, 2925), (2, 2956), (5, 2845), (1, 2846), (7, 3100), (3, 3096)]⟩,
  ⟨1471, 4095, [(4, 202850), (0, 203056), (6, 202920), (2, 203006)]⟩,
  ⟨1535, 4095, [(4, 52855), (0, 53006), (6, 52925), (2, 52956), (5, 52845), (1, 52846), (7, 53100), (3, 53096)]⟩,
  ⟨1596, 3902, [(4, 2801800), (0, 2802896)]⟩,
  ⟨1599, 4095, [(4, 802840), (0, 803256)]⟩,
  ⟨1663, 4095, [(4, 202860), (0, 203056), (5, 202840), (1, 202896)]⟩,
  ⟨1727, 4095, [(4, 8000802840), (0, 8000803256)]⟩,
  ⟨1791, 4095, [(4, 2000202860), (0, 2000203056), (5, 2000202840), (1, 2000202896)]⟩,
  ⟨1852, 3902, [(4, 701870), (0, 702966), (6, 701940), (2, 702196)]⟩,
  ⟨1855, 4095, [(4, 202850), (0, 203056), (6, 202920), (2, 203006)]⟩,
  ⟨1919, 4095, [(4, 52855), (0, 53006), (6, 52925), (2, 52956), (5, 52845), (1, 52846), (7, 53100), (3, 53096)]⟩,
  ⟨1983, 4095, [(4, 2000202850), (0, 2000203056), (6, 2000202920), (2, 2000203006)]⟩,
  ⟨2047, 4095, [(4, 500052855), (0, 500053006), (6, 500052925), (2, 500052956), (5, 500052845), (1, 500052846), (7, 500053100), (3, 500053096)]⟩,
  ⟨2048, 32, [(0, 0)]⟩,
  ⟨2096, 3128, [(0, 960096)]⟩,
  ⟨2108, 3902, [(0, 11202616)]⟩,
  ⟨2111, 4095, [(0, 3203176)]⟩,
  ⟨2175, 4095, [(0, 803036), (1, 802876)]⟩,
  ⟨2239, 4095, [(0, 32003203176)]⟩,
  ⟨2303, 4095, [(0, 8000803036), (1, 8000802876)]⟩,
  ⟨2364, 3902, [(0, 2802896), (2, 2802126)]⟩,
  ⟨2367, 4095, [(0, 803036), (2, 802986)]⟩,
  ⟨2431, 4095, [(0, 203001), (2, 202951), (1, 202841), (3, 203091)]⟩,
  ⟨2495, 4095, [(0, 8000803036), (2, 8000802986)]⟩,
  ⟨2559, 4095, [(0, 2000203001), (2, 2000202951), (1, 2000202841), (3, 2000203091)]⟩,
  ⟨2620, 3902, [(0, 112011202616)]⟩,
  ⟨2623, 4095, [(0, 32003203176)]⟩,
  ⟨2687, 4095, [(0, 8000803036), (1, 8000802876)]⟩,
  ⟨2876, 3902, [(0, 28002802896), (2, 28002802126)]⟩,
  ⟨2879, 4095, [(0, 8000803036), (2, 8000802986)]⟩,
  ⟨2943, 4095, [(0, 2000203001), (2, 2000202951), (1, 2000202841), (3, 2000203091)]⟩,
  ⟨3120, 3128, [(4, 240120)]⟩,
  ⟨3132, 3902, [(4, 2801800), (0, 2802896)]⟩,
  ⟨3135, 4095, [(4, 802840), (0, 803256)]⟩,
  ⟨3199, 4095, [(4, 202860), (0, 203056), (5, 202840), (1, 202896)]⟩,
  ⟨3263, 4095, [(4, 8000802840), (0, 8000803256)]⟩,
  ⟨3327, 4095, [(4, 2000202860), (0, 2000203056), (5, 2000202840), (1, 2000202896)]⟩,
  ⟨3388, 3902, [(4, 701870), (0, 702966), (6, 701940), (2, 702196)]⟩,
  ⟨3391, 4095, [(4, 202850), (0, 203056), (6, 202920), (2, 203006)]⟩,
  ⟨3455, 4095, [(4, 52855), (0, 53006), (6, 52925), (2, 52956), (5, 52845), (1, 52846), (7, 53100), (3, 53096)]⟩,
  ⟨3519, 4095, [(4, 2000202850), (0, 2000203056), (6, 2000202920), (2, 2000203006)]⟩,
  ⟨3583, 4095, [(4, 500052855), (0, 500053006), (6, 500052925), (2, 500052956), (5, 500052845), (1, 500052846), (7, 500053100), (3, 500053096)]⟩,
  ⟨3644, 3902, [(4, 28002801800), (0, 28002802896)]⟩,
  ⟨3647, 4095, [(4, 8000802840), (0, 8000803256)]⟩,
  ⟨3711, 4095, [(4, 2000202860), (0, 2000203056), (5, 2000202840), (1, 2000202896)]⟩,
  ⟨3900, 3902, [(4, 7000701870), (0, 7000702966), (6, 7000701940), (2, 7000702196)]⟩,
  ⟨3903, 4095, [(4, 2000202850), (0, 2000203056), (6, 2000202920), (2, 2000203006)]⟩,
  ⟨3967, 4095, [(4, 500052855), (0, 500053006), (6, 500052925), (2, 500052956), (5, 500052845), (1, 500052846), (7, 500053100), (3, 500053096)]⟩,
  ⟨4095, 4095, [(4, 5000500052855), (0, 5000500053006), (6, 5000500052925), (2, 5000500052956), (5, 5000500052845), (1, 5000500052846), (7, 5000500053100), (3, 5000500053096)]⟩
]

private instance (x y : V) : Decidable (CrossAdj problem x y) := by
  unfold CrossAdj; infer_instance

private def seed (v : V) (r : Row) : Bool :=
  r.m == bit v && r.bounds.contains (0, 0) &&
    (List.finRange 12).all fun w => decide (CrossAdj problem v w → r.neighbors.testBit w.val = true)

private def closed (l r : Row) : Bool :=
  if l.m &&& r.m = 0 ∧ l.neighbors &&& r.m ≠ 0 then
    l.bounds.all fun x => r.bounds.all fun y =>
      let c := x.2 + y.2 + toll (l.m ||| r.m)
      decide (cutoff ≤ c) || rows.any fun t =>
        t.m == (l.m ||| r.m) && t.neighbors == (l.neighbors ||| r.neighbors) &&
          t.bounds.any fun z => z.1 == mergeBits x.1 y.1 l.m r.m && decide (z.2 ≤ c)
  else true

private theorem seeded : ∀ v, rows.any (seed v) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
private theorem closure : (rows.all fun l => rows.all (closed l)) = true := by
  decide +kernel

private theorem rootCheck : (rows.all fun r =>
    if r.m = 4095 then r.bounds.all fun z =>
      decide (320 * (combTable z.1 + common) ≤ (z.2 : ℚ)) else true) = true := by
  decide +kernel

private theorem cutoff_ok : ∀ i, 320 * (combTable i + common) ≤ (cutoff : ℚ) := by
  decide +kernel

private def price (t : JoinTree V) : ℚ := 320 * COut problem t / scale

private theorem price_join (l r : JoinTree V) :
    price l + price r + toll (mask (l.leafSet ∪ r.leafSet)) ≤ price (.join l r) := by
  simp only [price, COut_join, mul_add, add_div]
  linarith only [toll_le (l.leafSet ∪ r.leafSet)]

private theorem price_pos (t : JoinTree V) : 0 ≤ price t := by
  induction t with
  | leaf => simp [price]
  | join l r ihl ihr => exact le_trans (by positivity) (price_join l r)

private def tracks (r : Row) (t : JoinTree V) : Prop :=
  r.m = mask t.leafSet ∧
  (∀ v ∈ t.leafSet, ∀ w, CrossAdj problem v w → r.neighbors.testBit w.val = true) ∧
  ∃ x ∈ r.bounds, x.1 = privateBits t ∧ (x.2 : ℚ) ≤ price t

private theorem crossing {l r : Row} {s t : JoinTree V} (hs : tracks l s) (ht : tracks r t)
    (he : HasCrossingEdge problem s.leafSet t.leafSet) : l.neighbors &&& r.m ≠ 0 := by
  obtain ⟨v,hv,w,hw,hvw⟩ := he
  intro h
  have hb := congrArg (fun m => m.testBit w.val) h
  simp [Nat.testBit_and, hs.2.1 v hv w hvw, ht.1, (at_mask t.leafSet w).mpr hw] at hb

private theorem planBound (t : JoinTree V) (hn : t.leaves.Nodup) (hc : NoCrossProducts problem t)
    (hcut : price t < cutoff) : ∃ r ∈ rows, tracks r t := by
  induction t with
  | leaf v =>
    obtain ⟨r, hr, h⟩ := List.any_eq_true.mp (seeded v)
    simp only [seed, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, List.all_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨⟨hm,hz⟩,hw⟩ := h
    refine ⟨r, hr, by simpa [mask_singleton] using hm, ?_, (0,0), hz, rfl, by simp [price]⟩
    intro u hu w hwu
    simp only [JoinTree.leafSet_leaf, Finset.mem_singleton] at hu
    exact hw w (List.mem_finRange w) (hu ▸ hwu)
  | join s t ihS ihT =>
    have hd := children_leafSets_disjoint s t hn
    rw [JoinTree.leaves_join, List.nodup_append] at hn
    obtain ⟨he,hcs,hct⟩ := hc
    have hp := price_join s t
    have hnon : 0 ≤ (toll (mask (s.leafSet ∪ t.leafSet)) : ℚ) := by positivity
    obtain ⟨l,hl,hsl⟩ := ihS hn.1 hcs (by linarith only [hcut, hp, hnon, price_pos t])
    obtain ⟨r,hr,htr⟩ := ihT hn.2.1 hct (by linarith only [hcut, hp, hnon, price_pos s])
    obtain ⟨x,hx,hxh,hxc⟩ := hsl.2.2
    obtain ⟨y,hy,hyh,hyc⟩ := htr.2.2
    have ok := List.all_eq_true.mp (List.all_eq_true.mp closure l hl) r hr
    have hd' : l.m &&& r.m = 0 := by rw [hsl.1, htr.1]; exact mask_disjoint hd
    rw [closed, ite_eq_left ⟨hd', crossing hsl htr he⟩] at ok
    have h := List.all_eq_true.mp (List.all_eq_true.mp ok x hx) y hy
    have hsum : ((x.2 + y.2 + toll (l.m ||| r.m) : ℕ) : ℚ) ≤ price (.join s t) := by
      rw [hsl.1, htr.1, ← mask_union, Nat.cast_add, Nat.cast_add]
      linarith only [hp, hxc, hyc]
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h
    rcases h with h | ⟨u,hu,⟨hm,hb⟩,z,hz,hzh,hzc⟩
    · exact (hcut.not_ge ((Nat.cast_le.mpr h).trans hsum)).elim
    refine ⟨u, hu, ?_, ?_, z, hz, ?_, (Nat.cast_le.mpr hzc).trans hsum⟩
    · rw [JoinTree.leafSet_join, mask_union, hm, hsl.1, htr.1]
    · intro v hv w hvw
      rw [hb, Nat.testBit_or, Bool.or_eq_true]
      rcases Finset.mem_union.mp (JoinTree.leafSet_join s t ▸ hv) with hv | hv
      · exact .inl (hsl.2.1 v hv w hvw)
      · exact .inr (htr.2.1 v hv w hvw)
    · rw [hzh, hxh, hyh, hsl.1, htr.1, privateBits]

theorem lower (t : JoinTree V) (ht : IsValidPlan problem t) :
    combTable (privateBits t) ≤ normalized t := by
  have h : 320 * (combTable (privateBits t) + common) ≤ price t := by
    by_cases hcut : price t < cutoff
    · obtain ⟨r,hr,h⟩ := planBound t ht.1.1 ht.2 hcut
      have hm : r.m = 4095 := by rw [h.1, ht.1.2]; decide +kernel
      obtain ⟨x,hx,he,hc⟩ := h.2.2
      have hroot := List.all_eq_true.mp rootCheck r hr
      rw [ite_eq_left hm] at hroot
      rw [← he]
      exact (of_decide_eq_true (List.all_eq_true.mp hroot x hx)).trans hc
    exact (cutoff_ok _).trans (not_lt.mp hcut)
  rw [price, mul_div_assoc] at h
  exact le_sub_iff_add_le.mpr (le_of_mul_le_mul_left h (by norm_num))

/-- Even allowing all legal bushy plans on `B₆`, the eight pointwise values are
exactly those of the two-skeleton calculation, each attained with three cherries. -/
theorem global_pointwise (i : Fin 8) :
    (∃ t, IsValidPlan problem t ∧ (cherries t).length = 3 ∧ privateBits t = i ∧
      normalized t = combTable i) ∧
    ∀ t, IsValidPlan problem t → privateBits t = i → combTable i ≤ normalized t := by
  refine ⟨⟨witness i, attains i⟩, ?_⟩
  rintro t ht rfl
  exact lower _ ht

end JoinOrder.TreeClsHard.CombLift
