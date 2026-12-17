import JoinOrderNext.CherryBasic

/-! # Subtree packing and hitting in a query tree

Root the tree arbitrarily. A shallowest vertex of a connected set starts a suffix
of every root path into the set. Choosing the deepest such start hits all sets
intersecting the chosen one. -/

namespace JoinOrder.CherryUniqueness

open Finset QueryGraph SimpleGraph
noncomputable section
open scoped Classical

variable {A : Type} {G : SimpleGraph A}

private theorem rootPath_suffix [DecidableEq A] (hG : G.IsTree) {root a : A} {S : Finset A}
    (hS : (G.induce (↑S : Set A)).Connected) (ha : a ∈ S)
    (hmin : ∀ b ∈ S, G.dist root a ≤ G.dist root b) (x : (↑S : Set A))
    (p : G.Walk root x.val) (hp : p.IsPath) (hl : p.length = G.dist root x.val) :
    a ∈ p.support ∧ ∀ z ∈ p.support, G.dist root a ≤ G.dist root z → z ∈ S := by
  have hx := (reachable_iff_reflTransGen ..).mp (hS ⟨a, ha⟩ x)
  induction hx with
  | refl =>
    refine ⟨p.end_mem_support, ?_⟩
    intro z hz hdepth
    by_cases h : z = a
    · exact h.symm ▸ ha
    · have hlt := (dist_le (p.takeUntil z hz)).trans_lt (Walk.length_takeUntil_lt_length hz h)
      exact (hlt.not_ge (hl.le.trans hdepth)).elim
  | @tail y x _ hadj ih =>
    have he : G.Adj y.val x.val := hadj
    obtain ⟨q, hq, hlen⟩ := hG.connected.exists_path_of_dist root y.val
    obtain ⟨hay, hsuf⟩ := ih q hq hlen
    by_cases hy : y.val ∈ p.support
    · rw [hG.isAcyclic.path_concat hq hp he hy]
      refine ⟨q.support_subset_support_concat he hay, ?_⟩
      intro z hz hd
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      exact hz.elim (fun h => hsuf z h hd) (fun h => h.symm ▸ x.property)
    · have hxq := hG.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hq hp he hy
      have heq := hG.isAcyclic.path_concat hp hq he.symm hxq
      rw [heq, Walk.support_concat, List.mem_append, List.mem_singleton] at hay
      rw [heq, Walk.support_concat] at hsuf
      refine ⟨hay.resolve_right ?_, fun z hz => hsuf z (List.mem_append_left _ hz)⟩
      intro h
      rw [heq, Walk.length_concat, hl] at hlen
      have hle := hmin x.val x.property
      rw [h, ← hlen] at hle
      exact Nat.not_succ_le_self _ hle

private theorem deepest_top [DecidableEq A] (hG : G.IsTree) (root : A)
    {F : Finset (Finset A)} (hne : F.Nonempty)
    (hc : ∀ S ∈ F, (G.induce (↑S : Set A)).Connected) :
    ∃ S ∈ F, ∃ a ∈ S, ∀ T ∈ F, ¬Disjoint S T → a ∈ T := by
  have exists_top (S : ↥F) : ∃ a ∈ S.val, ∀ b ∈ S.val, G.dist root a ≤ G.dist root b := by
    obtain ⟨x⟩ := (hc S.val S.property).nonempty
    exact S.val.exists_min_image (G.dist root) ⟨x.val, x.property⟩
  choose top htop hmin using exists_top
  obtain ⟨S, _, hmax⟩ := F.attach.exists_max_image (fun S => G.dist root (top S))
    (attach_nonempty_iff.mpr hne)
  refine ⟨S.val, S.property, top S, htop S, ?_⟩
  intro T hT hmeet
  obtain ⟨x, hxS, hxT⟩ := Finset.not_disjoint_iff.mp hmeet
  obtain ⟨p, hp, hl⟩ := hG.connected.exists_path_of_dist root x
  have hs := rootPath_suffix hG (hc S.val S.property) (htop S) (hmin S) ⟨x, hxS⟩ p hp hl
  let T' : ↥F := ⟨T, hT⟩
  have ht := rootPath_suffix hG (hc T hT) (htop T') (hmin T') ⟨x, hxT⟩ p hp hl
  exact ht.2 (top S) hs.1 (hmax T' (mem_attach _ _))

private theorem greedy [DecidableEq A] (hG : G.IsTree) (root : A) (F : Finset (Finset A))
    (hc : ∀ S ∈ F, (G.induce (↑S : Set A)).Connected) :
    ∃ D X, Packs F D ∧ Hits F X ∧ X.card ≤ D.card := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    obtain hF | hF := F.eq_empty_or_nonempty
    · subst F
      exact ⟨∅, ∅, by simp [Packs, Hits]⟩
    obtain ⟨S, hS, a, ha, hit⟩ := deepest_top hG root hF hc
    let R := F.filter (Disjoint S)
    have hsub : R ⊆ F := filter_subset _ _
    have hss : R ⊂ F := by
      refine (ssubset_iff_of_subset hsub).mpr ⟨S, hS, fun h => ?_⟩
      exact Finset.disjoint_left.mp (mem_filter.mp h).2 ha ha
    obtain ⟨D, X, ⟨hD, hpw⟩, hX, hle⟩ := ih R hss (fun T hT => hc T (hsub hT))
    have hd (T) (hT : T ∈ D) : Disjoint S T := (mem_filter.mp (hD hT)).2
    refine ⟨insert S D, insert a X, ⟨insert_subset hS (hD.trans hsub), ?_⟩, ?_, ?_⟩
    · rw [coe_insert]
      exact hpw.insert fun T hT _ => ⟨hd T hT, (hd T hT).symm⟩
    · intro T hT
      by_cases h : Disjoint S T
      · exact fun hdis => hX T (mem_filter.mpr ⟨hT, h⟩) (hdis.mono_right (subset_insert _ _))
      · exact Finset.not_disjoint_iff.mpr ⟨a, hit T hT h, mem_insert_self _ _⟩
    · have hnot : S ∉ D := fun h => Finset.disjoint_left.mp (hd S h) ha ha
      rw [card_insert_of_notMem hnot]
      exact (card_insert_le a X).trans (Nat.succ_le_succ hle)

private theorem packing_le_hits {F D : Finset (Finset A)} {X : Finset A}
    (hD : Packs F D) (hX : Hits F X) : D.card ≤ X.card := by
  have exists_hit (S : ↥D) := Finset.not_disjoint_iff.mp (hX S.val (hD.1 S.property))
  choose hit hmem hhit using exists_hit
  refine card_le_card_of_injective (f := fun S : ↥D => (⟨hit S, hhit S⟩ : ↥X)) ?_
  intro S T heq
  apply Subtype.ext
  by_contra hne
  have hd := hD.2 S.property T.property hne
  have he : hit S = hit T := congrArg Subtype.val heq
  exact Finset.disjoint_left.mp hd (hmem S) (he.symm ▸ hmem T)

/-- In a query tree the maximum packing and minimum hitting set have equal size. -/
theorem nu_eq_tau [Fintype A] [DecidableEq A] {p : Problem A}
    (hG : (queryGraph p).IsTree) (P : TreeProperty) : nu p P = tau p P := by
  obtain ⟨root⟩ := hG.connected.nonempty
  obtain ⟨D, X, hD, hX, hle⟩ := greedy hG root (Family p P) fun _ h => (mem_filter.mp h).2.1
  apply le_antisymm
  · refine le_csInf ⟨X.card, X, hX, rfl⟩ ?_
    rintro _ ⟨Y, hY, rfl⟩
    exact Finset.sup_le fun _ h => packing_le_hits (mem_filter.mp h).2 hY
  · have hτ : tau p P ≤ X.card := Nat.sInf_le ⟨X, hX, rfl⟩
    exact hτ.trans (hle.trans (Finset.le_sup (f := Finset.card)
      (mem_filter.mpr ⟨mem_univ _, hD⟩)))

end
end JoinOrder.CherryUniqueness
