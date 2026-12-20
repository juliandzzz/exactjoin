import JoinOrderNext.TreeApprox.Greedy
import JoinOrderNext.Wave16.TwoColor

/-!
# Approximation after full reduction

The minimax rule uses the original lexicographic keys, but no multiplicative model.
A competitor cut is charged by the total drop in the greedy nodes’ reserves.
Only the greedy child containing its two endpoints can also pay. The resulting
telescoping bound is strict when the full answer is nonempty.

The left-deep bound needs monotonicity alone, even on a connected cyclic query.
-/

namespace JoinOrder.Wave16.ReducedApprox

open Finset QueryGraph JoinTree AlgebraComplete TreeCuts TreeApprox

variable {V : Type*} [Fintype V] [DecidableEq V] {p : Problem V}
  {A B S X Y L R K : Finset V} {x y u v : V} {s t : JoinTree V}

/-- No hypothesis on disconnected or empty sets, including their signs. -/
structure Increasing (p : Problem V) : Prop where
  nn : ∀ ⦃S⦄, Connected p S → 0 ≤ p.card S
  mono : ∀ ⦃A B⦄, Connected p A → Connected p B → A ⊆ B → p.card A ≤ p.card B

/-- Supermodularity only for overlapping connected supports. -/
structure Reduced (p : Problem V) : Prop extends Increasing p where
  overlap : ∀ ⦃A B⦄, Connected p A → Connected p B → (A ∩ B).Nonempty →
    p.card A + p.card B ≤ p.card (A ∪ B) + p.card (A ∩ B)

/-- The abstract hypotheses hold for the actual finite row-ID counts of Wave 13. -/
theorem reduced_of_noDangling {G : SimpleGraph V} {Row : V → Type*} {Key : Type*}
    (D : Wave13.SIP.Database G Row Key) (hg : G.IsTree) (hd : D.NoDangling) :
    Reduced D.problem := by
  have conn {T} (h : Connected D.problem T) : Wave13.SIP.Connected G T := by
    rwa [Connected, D.queryGraph_problem] at h
  refine ⟨⟨fun S _ => Nat.cast_nonneg _, ?_⟩, ?_⟩
  · intro A B ha _ sub
    exact Nat.cast_le.mpr (D.card_mono hg hd (conn ha) sub)
  · intro A B ha hb meet
    change (D.card A : ℚ) + D.card B ≤ D.card (A ∪ B) + D.card (A ∩ B)
    exact_mod_cast D.card_overlap_supermodular hg hd (conn ha) (conn hb) meet

/-! ## Geometry of two cuts -/

private theorem connectedInter (hg : (queryGraph p).IsAcyclic)
    (ha : Connected p A) (hb : Connected p B) (meet : (A ∩ B).Nonempty) :
    Connected p (A ∩ B) := by
  obtain ⟨w, hw⟩ := meet
  obtain ⟨haW, hbW⟩ := mem_inter.mp hw
  have one (a : V) : Connected p {a} := connectedOn ⟨.leaf a, rfl, by simp, trivial⟩
  refine grow (P := fun X => Connected p (X ∩ B)) (one w) ha
    (singleton_subset_iff.mpr haW) (by rw [singleton_inter_of_mem hbW]; exact one w) ?_
  intro X u v sub _ hc hu hv e ih
  by_cases hvB : v ∈ B
  · have huB : u ∈ B := by
      by_contra hn
      have left := reachable_delete_of_induce_connected (x := u) (y := v) hc
        (fun h => hv h.2) hu (singleton_subset_iff.mp sub)
      have right := reachable_delete_of_induce_connected (x := u) (y := v) hb
        (fun h => hn h.1) hbW hvB
      exact SimpleGraph.isBridge_iff.mp (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hg e)
        (left.trans right)
    rw [insert_inter_of_mem hvB, ← union_singleton, Connected, coe_union]
    exact SimpleGraph.connected_induce_union ih.preconnected (one v).preconnected
      (mem_inter.mpr ⟨hu, huB⟩) (by simp) e
  · rwa [insert_inter_of_notMem hvB]

/-- A connected support meeting both sides must contain the bridge itself. -/
private theorem spans (hg : (queryGraph p).IsAcyclic) (d : Cut p L R x y)
    (hs : Connected p S) (hl : (S ∩ L).Nonempty) (hr : (S ∩ R).Nonempty) : x ∈ S ∧ y ∈ S := by
  obtain ⟨a, ha⟩ := hl
  obtain ⟨b, hb⟩ := hr
  by_contra hn
  have l := reachable_delete_of_induce_connected (x := x) (y := y) (connectedOn d.left)
    (fun h => disjoint_left.mp d.dis h.2 d.snd) d.fst (mem_inter.mp ha).2
  have r := reachable_delete_of_induce_connected (x := x) (y := y) (connectedOn d.right)
    (fun h => disjoint_left.mp d.dis d.fst h.1) (mem_inter.mp hb).2 d.snd
  have m := reachable_delete_of_induce_connected (x := x) (y := y) hs hn
    (mem_inter.mp ha).1 (mem_inter.mp hb).1
  exact SimpleGraph.isBridge_iff.mp (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hg d.adj)
    (l.trans (m.trans r))

private theorem key_lt (h : Increasing p) (ha : Connected p A) (hb : Connected p B)
    (sub : A ⊂ B) : key p A < key p B := by
  rcases (h.mono ha hb sub.1).lt_or_eq with lt | eq
  · exact Prod.Lex.lt_iff.mpr (.inl lt)
  · exact Prod.Lex.lt_iff.mpr (.inr ⟨eq, card_lt_card sub⟩)

/-- Restrict the competitor cut to `S`, then extend it back over *all* of `S`.
If `X` contains the bridge and `Y` meets `L`, the far side is strictly inside `X`. -/
private theorem retain (h : Reduced p) (hg : (queryGraph p).IsAcyclic)
    (c : Cut p X Y u v) (d : Cut p L R x y) (hx : x ∈ X) (hy : y ∈ X)
    (meet : (Y ∩ L).Nonempty) (hk : key p X ≤ key p K)
    (best : ∀ U D, Legal p (X ∪ Y) U D → key p K ≤ max (key p U) (key p D)) :
    p.card ((X ∪ Y) ∩ (L ∪ R)) - p.card ((X ∪ Y) ∩ L) ≤ p.card (X ∪ Y) - p.card K := by
  let S := X ∪ Y
  have hs : Connected p S := connectedOn c.whole
  have xl : x ∈ S ∩ L := mem_inter.mpr ⟨mem_union_left _ hx, d.fst⟩
  have yr : y ∈ S ∩ R := mem_inter.mpr ⟨mem_union_left _ hy, d.snd⟩
  have g : Cut p (S ∩ L) (S ∩ R) x y :=
    ⟨hasPlan (connectedInter hg hs (connectedOn d.left) ⟨x, xl⟩),
     hasPlan (connectedInter hg hs (connectedOn d.right) ⟨y, yr⟩),
     d.dis.mono inter_subset_right inter_subset_right, xl, yr, d.link⟩
  obtain ⟨U, D, he, z, left, right⟩ := g.extend hs (union_subset inter_subset_left inter_subset_left)
  have far : D ⊂ X := by
    refine ⟨?_, fun bad => disjoint_left.mp z.dis z.fst (bad hx)⟩
    intro a ha
    have haS : a ∈ S := he ▸ mem_union_right U ha
    refine (mem_union.mp haS).resolve_right fun haY => ?_
    obtain ⟨b, hb⟩ := meet
    have hbY := (mem_inter.mp hb).1
    have hbU := left (mem_inter.mpr ⟨mem_union_right X hbY, (mem_inter.mp hb).2⟩)
    have xy := spans hg z (connectedOn c.right) ⟨b, mem_inter.mpr ⟨hbY, hbU⟩⟩
      ⟨a, mem_inter.mpr ⟨haY, ha⟩⟩
    exact disjoint_left.mp c.dis hx xy.1
  have small := (key_lt h.toIncreasing (connectedOn z.right) (connectedOn c.left) far).trans_le hk
  have legal : Legal p S U D := he ▸ z.legal
  have big := card_le_of_key ((le_max_iff.mp (best _ _ legal)).resolve_right small.not_ge)
  let P := S ∩ (L ∪ R)
  have hp : Connected p P := connectedInter hg hs (connectedOn d.whole)
    ⟨x, mem_inter.mpr ⟨mem_union_left _ hx, mem_union_left _ d.fst⟩⟩
  have meetU : (P ∩ U).Nonempty := ⟨x, mem_inter.mpr
    ⟨mem_inter.mpr ⟨mem_union_left _ hx, mem_union_left _ d.fst⟩, z.fst⟩⟩
  have hu := connectedOn z.left
  have hpu : Connected p (P ∪ U) := by
    rw [Connected, coe_union]
    exact SimpleGraph.induce_union_connected hp.preconnected hu.preconnected
      (by simpa only [← coe_inter, coe_nonempty] using meetU)
  have pu : P ∩ U = S ∩ L := by
    ext a
    simp only [P, mem_inter, mem_union]
    refine ⟨fun h => ⟨h.1.1, h.1.2.resolve_right fun ar =>
      disjoint_left.mp z.dis h.2 (right (mem_inter.mpr ⟨h.1.1, ar⟩))⟩,
      fun h => ⟨⟨h.1, .inl h.2⟩, left (mem_inter.mpr h)⟩⟩
  have super := h.overlap hp hu meetU
  rw [pu] at super
  have up := h.mono hpu hs (union_subset inter_subset_left (he ▸ subset_union_left))
  change p.card P - p.card (S ∩ L) ≤ p.card S - p.card K
  linarith

/-! ## Payment at one competitor cut -/

/-- Keep a reserve only as long as the greedy edge survives in the competitor. -/
private def reserve (p : Problem V) (A B Q : Finset V) : ℚ :=
  if (A ∩ Q).Nonempty ∧ (B ∩ Q).Nonempty then
    max 0 (p.card ((A ∪ B) ∩ Q) - p.card (A ∪ B) / 2)
  else 0

private def dropAt (f : Finset V → ℚ) (L R : Finset V) := f (L ∪ R) - f L - f R

private theorem reserve_nn (p : Problem V) (A B S : Finset V) : 0 ≤ reserve p A B S := by
  unfold reserve
  split
  · exact le_max_left ..
  · exact le_rfl

private theorem active {Q : Finset V} (pos : 0 < reserve p A B Q) :
    (A ∩ Q).Nonempty ∧ (B ∩ Q).Nonempty ∧
      reserve p A B Q = p.card ((A ∪ B) ∩ Q) - p.card (A ∪ B) / 2 := by
  unfold reserve at *
  split at pos
  · next act =>
      rw [ite_eq_left act]
      exact ⟨act.1, act.2, max_eq_right (lt_of_not_ge fun bad =>
        (not_lt_of_ge (max_le le_rfl bad)) pos).le⟩
  · exact (lt_irrefl _ pos).elim

private theorem active_of_drop (pos : 0 < dropAt (reserve p A B) L R) :
    0 < reserve p A B (L ∪ R) := by
  unfold dropAt at pos
  linarith [reserve_nn p A B L, reserve_nn p A B R]

private theorem drop_swap (p : Problem V) (A B L R : Finset V) :
    dropAt (reserve p A B) L R = dropAt (reserve p B A) L R := by
  have eq : reserve p A B = reserve p B A := by
    funext Q
    simp only [reserve, and_comm, union_comm A B]
  rw [eq]

private theorem drop_meets (pos : 0 < dropAt (reserve p A B) L R) :
    ((A ∪ B) ∩ R).Nonempty := by
  by_contra miss
  have emp := not_nonempty_iff_eq_empty.mp miss
  obtain ⟨ea, eb⟩ := union_eq_empty.mp ((union_inter_distrib_right A B R).symm.trans emp)
  have eq : reserve p A B (L ∪ R) = reserve p A B L := by
    simp only [reserve, inter_union_distrib_left, ea, eb, emp, union_empty]
  unfold dropAt at pos
  linarith [reserve_nn p A B R]

omit [Fintype V] in
private theorem flip (f : Finset V → ℚ) (L R : Finset V) :
    dropAt f L R = dropAt f R L := by
  rw [dropAt, dropAt, union_comm L R]
  ring

/-- An active payment starts below the competitor’s doubled charge. -/
private theorem first (h : Reduced p) (hg : (queryGraph p).IsAcyclic)
    (c : Cut p A B u v) (d : Cut p L R x y) (pos : 0 < dropAt (reserve p A B) L R) :
    x ∈ A ∪ B ∧ y ∈ A ∪ B ∧ dropAt (reserve p A B) L R ≤ p.card (A ∪ B) ∧
      p.card (A ∪ B) < 2 * p.card (L ∪ R) := by
  have hs := connectedOn c.whole
  have hq := connectedOn d.whole
  have both : 0 < dropAt (reserve p A B) R L := by rwa [flip]
  have ends := spans hg d hs (drop_meets both) (drop_meets pos)
  have hp := connectedInter hg hs hq ⟨x, mem_inter.mpr ⟨ends.1, mem_union_left _ d.fst⟩⟩
  have eq := (active (active_of_drop pos)).2.2
  unfold dropAt at pos ⊢
  refine ⟨ends.1, ends.2, ?_, ?_⟩
  · linarith [h.mono hp hs inter_subset_left, h.nn hs, reserve_nn p A B L, reserve_nn p A B R]
  · linarith [h.mono hp hq inter_subset_right, reserve_nn p A B L, reserve_nn p A B R]

/-- A nonterminal payment costs at most the slack of the minimax cut. -/
private theorem step (h : Reduced p) (hg : (queryGraph p).IsAcyclic)
    (c : Cut p X Y u v) (d : Cut p L R x y) (hx : x ∈ X) (hy : y ∈ X)
    (hk : key p X ≤ key p K)
    (best : ∀ U D, Legal p (X ∪ Y) U D → key p K ≤ max (key p U) (key p D))
    (pos : 0 < dropAt (reserve p X Y) L R) :
    dropAt (reserve p X Y) L R ≤ p.card (X ∪ Y) - p.card K := by
  have pay {L R x y} (d : Cut p L R x y) (hx : x ∈ X) (hy : y ∈ X)
      (meet : (Y ∩ L).Nonempty) (pos : 0 < dropAt (reserve p X Y) L R) :
      dropAt (reserve p X Y) L R ≤ p.card (X ∪ Y) - p.card K := by
    have eq := (active (active_of_drop pos)).2.2
    have lower : p.card ((X ∪ Y) ∩ L) - p.card (X ∪ Y) / 2 ≤ reserve p X Y L := by
      rw [reserve, ite_eq_left ⟨⟨x, mem_inter.mpr ⟨hx, d.fst⟩⟩, meet⟩]
      exact le_max_right ..
    unfold dropAt
    linarith [retain h hg c d hx hy meet hk best, reserve_nn p X Y R]
  obtain ⟨a, ha⟩ := (active (active_of_drop pos)).2.1
  obtain ⟨ay, ar⟩ := mem_inter.mp ha
  rcases mem_union.mp ar with al | ar
  · exact pay d hx hy ⟨a, mem_inter.mpr ⟨ay, al⟩⟩ pos
  · rw [flip] at pos ⊢
    exact pay d.symm hy hx ⟨a, mem_inter.mpr ⟨ay, ar⟩⟩ pos

private def stock (p : Problem V) : JoinTree V → Finset V → ℚ
  | .leaf _, _ => 0
  | .join l r, Q => reserve p l.leafSet r.leafSet Q + stock p l Q + stock p r Q

/-- Reverse accounting: positive payments occur only on the ancestor chain of
the competitor edge. They telescope to at most the first payer’s cardinality. -/
private theorem payments (h : Reduced p) (hg : (queryGraph p).IsAcyclic)
    (g : Greedy p S s) (d : Cut p L R x y) (pos : 0 < dropAt (stock p s) L R) :
    x ∈ S ∧ y ∈ S ∧ dropAt (stock p s) L R ≤ p.card S ∧
      dropAt (stock p s) L R < 2 * p.card (L ∪ R) := by
  induction g with
  | leaf => simp [dropAt, stock] at pos
  | @join A B u v l r c best gl gr il ir =>
    have split : dropAt (stock p (.join l r)) L R =
        dropAt (reserve p A B) L R + dropAt (stock p l) L R + dropAt (stock p r) L R := by
      simp only [dropAt, stock, gl.on.1, gr.on.1]
      ring
    rw [split] at pos ⊢
    have cap := h.mono (connectedOn c.right) (connectedOn c.whole) subset_union_right
    by_cases left : 0 < dropAt (stock p l) L R
    · obtain ⟨ax, ay, ac, aq⟩ := il left
      have right : dropAt (stock p r) L R ≤ 0 := le_of_not_gt fun hr =>
        disjoint_left.mp c.dis ax (ir hr).1
      refine ⟨mem_union_left _ ax, mem_union_left _ ay, ?_⟩
      have ab := card_le_of_key best.1
      by_cases root : 0 < dropAt (reserve p A B) L R
      · have diff := step h hg c d ax ay best.1 best.2 root
        have top := (first h hg c d root).2.2.2
        constructor <;> linarith
      · constructor <;> linarith
    by_cases right : 0 < dropAt (stock p r) L R
    · obtain ⟨bx, byR, bc, bq⟩ := ir right
      refine ⟨mem_union_right _ bx, mem_union_right _ byR, ?_⟩
      by_cases root : 0 < dropAt (reserve p A B) L R
      · have top := (first h hg c d root).2.2.2
        have rev : ∀ U D, Legal p (B ∪ A) U D → key p B ≤ max (key p U) (key p D) := by
          rw [union_comm B A]; exact best.2
        rw [drop_swap] at root
        have diff := step h hg c.symm d bx byR le_rfl rev root
        rw [drop_swap, union_comm B A] at diff
        constructor <;> linarith
      · constructor <;> linarith
    have root : 0 < dropAt (reserve p A B) L R := by linarith
    obtain ⟨sx, sy, sc, sq⟩ := first h hg c d root
    exact ⟨sx, sy, by linarith, by linarith⟩

private theorem fullStock (h : Increasing p) (g : Greedy p S s) (sub : S ⊆ X) :
    stock p s X = COut p s / 2 := by
  induction g with
  | leaf => simp [stock]
  | @join A B u v l r c _ gl gr il ir =>
    have left := (union_subset_iff.mp sub).1
    have right := (union_subset_iff.mp sub).2
    have nn := h.nn (connectedOn c.whole)
    rw [stock, COut_join, gl.on.1, gr.on.1, il left, ir right, reserve,
      inter_eq_left.mpr left, inter_eq_left.mpr right, inter_eq_left.mpr sub,
      ite_eq_left ⟨⟨u, c.fst⟩, ⟨v, c.snd⟩⟩, max_eq_right (by linarith)]
    ring

private theorem emptyStock (g : Greedy p S s) (a : V) : stock p s {a} = 0 := by
  induction g with
  | leaf => rfl
  | @join A B _ _ _ _ c _ gl gr il ir =>
    have miss : ¬ ((A ∩ {a}).Nonempty ∧ (B ∩ {a}).Nonempty) := by
      simp only [Finset.Nonempty, mem_inter, mem_singleton, exists_eq_right]
      exact fun ha => disjoint_left.mp c.dis ha.1 ha.2
    simp only [stock, gl.on.1, gr.on.1, reserve, ite_eq_right miss, il, ir, add_zero]

/-- Sum the cut inequalities over the competitor. Its root alone is enough
for strictness; internal zero-cardinality joins need no positivity assumption. -/
private theorem stockBound (h : Reduced p) (hg : (queryGraph p).IsAcyclic)
    (g : Greedy p X s) (ht : On p S t) : stock p s S ≤ 2 * COut p t ∧
      (2 ≤ S.card → 0 < p.card S → stock p s S < 2 * COut p t) := by
  induction t generalizing S with
  | leaf a => simp [← ht.1, emptyStock g]
  | join l r il ir =>
    obtain ⟨hl, hr, rfl, dis, ⟨x, hx, y, hy, e⟩, ls, rs⟩ := joinChildren ht
    have d : Cut p l.leafSet r.leafSet x y := ⟨ls, rs, dis, hx, hy, e⟩
    have pay := payments h hg g d
    have ll := (il hl).1
    have rr := (ir hr).1
    rw [COut_join]
    by_cases paid : 0 < dropAt (stock p s) l.leafSet r.leafSet
    · have lt := (pay paid).2.2.2
      unfold dropAt at lt
      exact ⟨by linarith, fun _ _ => by linarith⟩
    · unfold dropAt at paid
      exact ⟨by linarith [h.nn (connectedOn d.whole)], fun _ hp => by linarith⟩

/-- The non-strict bound includes empty answers and single-leaf supports. -/
theorem minimax_bound (h : Reduced p) (hg : (queryGraph p).IsAcyclic)
    (g : Greedy p S s) (ht : On p S t) : COut p s ≤ 4 * COut p t := by
  have bound := (stockBound h hg g ht).1
  rw [fullStock h.toIncreasing g Subset.rfl] at bound
  linarith

/-- Every tie-breaking of recursive minimax beats four times *any* competitor
on the same connected nontrivial support with nonzero answer. -/
theorem minimax_lt_four (h : Reduced p) (hg : (queryGraph p).IsAcyclic)
    (hn : 2 ≤ S.card) (hp : 0 < p.card S) (g : Greedy p S s) (ht : On p S t) :
    COut p s < 4 * COut p t := by
  have strict := (stockBound h hg g ht).2 hn hp
  rw [fullStock h.toIncreasing g Subset.rfl] at strict
  linarith

/-- Full-query formulation, including existence of a legal minimax plan. -/
theorem minimax_tree (h : Reduced p) (hg : (queryGraph p).IsTree)
    (hn : 2 ≤ Fintype.card V) (hp : 0 < p.card univ) :
    ∃ s, Greedy p univ s ∧ IsValidPlan p s ∧ ∀ t, IsValidPlan p t → COut p s < 4 * COut p t := by
  obtain ⟨s, g⟩ := greedy_exists (fullPlan hg.connected)
  exact ⟨s, g, on_univ_iff_valid.mp g.on, fun _ ht =>
    minimax_lt_four h hg.isAcyclic (by simpa) hp g (on_univ_iff_valid.mpr ht)⟩

/-! ## Monotone costs: a left-deep plan within ⌊n/2⌋ -/

/-- Extend a caterpillar by exactly `k` adjacent vertices inside `S`. -/
private theorem growLD (h : Increasing p) (hs : Connected p S) (sub : A ⊆ S)
    {a : V} {xs : List V} (ha : On p A (caterpillar (.leaf a) xs))
    (k : ℕ) (fits : A.card + k ≤ S.card) :
    ∃ B ys, B ⊆ S ∧ B.card = A.card + k ∧ On p B (caterpillar (.leaf a) ys) ∧
      COut p (caterpillar (.leaf a) ys) ≤ COut p (caterpillar (.leaf a) xs) + k * p.card S := by
  induction k with
  | zero => exact ⟨A, xs, sub, rfl, ha, by simp⟩
  | succ k ih =>
    obtain ⟨X, ys, inside, size, hy, cost⟩ := ih (by omega)
    have hc := connectedOn ⟨_, hy⟩
    obtain ⟨⟨b, hb⟩⟩ := hc.nonempty
    have lt : X ⊂ S := ⟨inside, fun e => by have := card_le_card e; omega⟩
    obtain ⟨z, hz, hzX⟩ := exists_of_ssubset lt
    obtain ⟨w⟩ := hs.preconnected ⟨b, inside hb⟩ ⟨z, hz⟩
    obtain ⟨d, _, hin, hout⟩ := w.exists_boundary_dart {v | v.val ∈ X} hb hzX
    have nextSub := insert_subset d.snd.property inside
    have leaf : On p {d.snd.val} (.leaf d.snd.val) := ⟨rfl, by simp, trivial⟩
    have nextPlan : On p (insert d.snd.val X) (.join (caterpillar (.leaf a) ys) (.leaf d.snd.val)) :=
      glue ⟨union_singleton _ _, disjoint_singleton_right.mpr hout,
        ⟨_, hin, _, mem_singleton_self _, d.adj.2⟩, ⟨_, hy⟩, ⟨_, leaf⟩⟩ hy leaf
    refine ⟨_, ys ++ [d.snd.val], nextSub, by rw [card_insert_of_notMem hout, size]; omega, ?_⟩
    rw [caterpillar_append, caterpillar_cons, caterpillar_nil]
    refine ⟨nextPlan, ?_⟩
    rw [COut_join, hy.1, leaf.1, union_singleton, COut_leaf, Nat.cast_succ]
    linarith [h.mono (connectedOn ⟨_, nextPlan⟩) hs nextSub]

private theorem charges (h : Increasing p) (ht : On p S t) :
    0 ≤ COut p t ∧ (2 ≤ S.card → p.card S ≤ COut p t) := by
  induction t generalizing S with
  | leaf => simp [← ht.1]
  | join l r il ir =>
    obtain ⟨hl, hr, cut⟩ := joinChildren ht
    have left := (il hl).1
    have right := (ir hr).1
    rw [COut_join, cut.1]
    exact ⟨by linarith [h.nn (connectedOn ⟨_, ht⟩)], fun _ => by linarith⟩

/-- The first `⌈n/2⌉` vertices fit inside the larger-by-size root child. -/
private theorem fromLarge (h : Increasing p) (hs : Connected p S) (sub : A ⊆ S)
    (hn : 2 ≤ S.card) (large : S.card ≤ 2 * A.card) (ha : On p A t) :
    ∃ a xs, On p S (caterpillar (.leaf a) xs) ∧ COut p (caterpillar (.leaf a) xs) ≤
      ((S.card / 2 : ℕ) : ℚ) * (p.card S + COut p t) := by
  let k := (S.card - 1) / 2
  let r := S.card / 2
  have hk : 1 + k ≤ A.card := by unfold k; omega
  have total : 1 + k + r = S.card := by unfold k r; omega
  have ca := connectedOn ⟨_, ha⟩
  obtain ⟨⟨a, aa⟩⟩ := ca.nonempty
  have seed : On p {a} (caterpillar (.leaf a) []) := ⟨rfl, by simp, trivial⟩
  obtain ⟨B, ys, inside, sz, hy, pref⟩ := growLD h ca (singleton_subset_iff.mpr aa) seed k
    (by simpa only [card_singleton])
  rw [card_singleton] at sz
  obtain ⟨T, zs, ts, st, hz, tail⟩ := growLD h hs (inside.trans sub) hy r (by omega)
  have eq := eq_of_subset_of_card_le ts (by omega)
  subst T
  simp only [caterpillar_nil, COut_leaf, zero_add] at pref
  have prefixBound : (k : ℚ) * p.card A ≤ (r : ℚ) * COut p t := by
    obtain ⟨nn, root⟩ := charges h ha
    by_cases zero : k = 0
    · rw [zero, Nat.cast_zero, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) nn
    have le : k ≤ r := by unfold k r; omega
    exact mul_le_mul (Nat.cast_le.mpr le) (root (by omega)) (h.nn ca) (Nat.cast_nonneg _)
  refine ⟨a, zs, hz, ?_⟩
  change _ ≤ (r : ℚ) * _
  linarith

/-- Against an arbitrary valid competitor, not just an assumed optimum. -/
theorem leftDeep_floor (h : Increasing p) (ht : IsValidPlan p t) :
    ∃ a xs, IsValidPlan p (caterpillar (.leaf a) xs) ∧
      COut p (caterpillar (.leaf a) xs) ≤ ((Fintype.card V / 2 : ℕ) : ℚ) * COut p t := by
  have ht := on_univ_iff_valid.mpr ht
  have hs := connectedOn ⟨_, ht⟩
  simp only [← on_univ_iff_valid, ← card_univ]
  cases t with
  | leaf a => exact ⟨a, [], ht, by simp⟩
  | join l r =>
    obtain ⟨hl, hr, cut⟩ := joinChildren ht
    obtain ⟨sz, nl, nr⟩ := legalCard cut
    have nn : (0 : ℚ) ≤ (((univ : Finset V).card / 2 : ℕ) : ℚ) := Nat.cast_nonneg _
    rw [COut_join, cut.1]
    rcases le_total l.leafSet.card r.leafSet.card with le | le
    · obtain ⟨a, xs, hv, bound⟩ := fromLarge h hs (subset_univ _) (by omega) (by omega) hr
      exact ⟨a, xs, hv, bound.trans (mul_le_mul_of_nonneg_left
        (by linarith [(charges h hl).1]) nn)⟩
    · obtain ⟨a, xs, hv, bound⟩ := fromLarge h hs (subset_univ _) (by omega) (by omega) hl
      exact ⟨a, xs, hv, bound.trans (mul_le_mul_of_nonneg_left
        (by linarith [(charges h hr).1]) nn)⟩

/-- Z79: the exact universal left-deep factor for reduced finite row tables on
`n` vertices. The necessity direction uses the two-color path, not an abstract
monotone cost oracle. No finite member of the family need attain the supremum. -/
theorem leftDeep_factor_iff {n : ℕ} (hn : 2 ≤ n) (q : ℚ) :
    (∀ {G : SimpleGraph (Fin n)} {Row : Fin n → Type} {Key : Type}
      (D : Wave13.SIP.Database G Row Key), G.IsTree → D.NoDangling →
      ∀ s, IsOptimalPlan D.problem s → ∃ t, IsValidPlan D.problem t ∧ ¬ IsBushy t ∧
        COut D.problem t ≤ q * COut D.problem s) ↔ ((n / 2 : ℕ) : ℚ) ≤ q := by
  constructor
  · intro bound
    by_contra! hq
    obtain ⟨N, _, hd, s, hs, expensive⟩ := TwoColor.no_smaller_factor hn hq
    obtain ⟨t, ht, ld, cheap⟩ := bound (TwoColor.database hn N)
      (SimpleGraph.isTree_pathGraph.mpr (by omega)) hd s hs
    exact (expensive t ht ld).not_ge cheap
  · intro hq G Row Key D hg hd s hs
    have h := (reduced_of_noDangling D hg hd).toIncreasing
    obtain ⟨a, xs, ht, cheap⟩ := leftDeep_floor h hs.1
    rw [Fintype.card_fin] at cheap
    have nn := (charges h (on_univ_iff_valid.mpr hs.1)).1
    exact ⟨_, ht, TwoColor.caterpillar_not_bushy a xs,
      cheap.trans (mul_le_mul_of_nonneg_right hq nn)⟩

end JoinOrder.Wave16.ReducedApprox
