/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.Cactus
public import DV19.ForMathlib.Graph.DeleteVertex
public import TauCeti.Combinatorics.Graph.Union

/-!
# Splitting a cactus

An induction over a cactus cuts a finite connected subgraph `K` of a cactus into smaller pieces, all
subgraphs of `K` with its vertex and edge labels. This file provides the cuts.

* A subgraph of a cactus is a cactus (`Graph.IsCactus.anti`), so every piece is one.
* **Leaf removal.** If `ρ` has valency `1`, its edge `e` goes to some `s ≠ ρ`, and `K` is
  `K - ρ` with `e` attached at `s` (`Graph.union_deleteVerts_leaf`); connectedness, genus and
  valencies of `K - ρ` are in DV19's `DeleteVertex.lean`.
* **Bridge split.** At a bridge `h` from `c` to `b`, `K = A ∪ B` with `A` the component of `c` in
  `K - h` and `B` the component of `b` plus `h`; the pieces meet only at `c` and the genera add
  (`Graph.IsBridge.exists_split`).
* **Which edges are bridges.** Both edges at a vertex of valency `2` on no cycle
  (`Graph.exists_isBridge_pair_of_degree_eq_two`); the third edge at a vertex of valency `3` on a
  cycle (`Graph.IsCactus.exists_isBridge_of_mem_support`), because a cycle through it would meet
  the first cycle in two vertices.
* **Pendants.** For a cycle `C` of `K`, the components of `K` minus the edges of `C` are
  pendants `P c`, one at each vertex `c` of `C`, and `g(K) = 1 + Σ g(P c)`
  (`Graph.IsCactus.exists_cycle_pendants`). The cactus property enters through
  `Graph.IsCactus.not_reachable_deleteEdges`: two vertices of `C` are not joined off `C`.
* **Rotation.** A cycle through an edge `e` and a set `R` of marks on it can be read from the
  first mark `z₀` after `e`, so that every other mark comes before `e`
  (`Graph.Walk.IsCycle.exists_rotate`, and `Graph.Walk.IsCycle.exists_rotate_idxOf` in the
  index form the cycle map uses).

None of the statements needs the valency bound `≤ 3`; where a valency matters, it is a hypothesis
of the statement. The case names R1–R3 in the docstrings are those of the induction: a root of
valency `1`, of valency `2` on no cycle, on a cycle.

* grep in `Mathlib/Combinatorics/Graph`, `TauCeti/Combinatorics/Graph` and `DV19/ForMathlib/Graph`
  for `cactus`, `IsCactus`, `pendant`, `rotate`, `walkGraph` with `degree`/`ncard`/`genus`,
  `banana` with `≤`, `IsClosedSubgraph` with `incidenceSet`/`degree`, `genus` with `union`: no
  hits beyond the API used below. Tau Ceti has bridges (`Graph.IsBridge`,
  `Graph.isBridge_iff_forall_cycle_notMem`, `Graph.IsBridge.not_reachable_deleteEdges`),
  components (`Graph.connectedComponentOf`), compatible unions (`Graph.Compatible.union`), walk
  splitting (`Graph.Walk.takeUntil`, `dropUntil`, `mem_edges_iff_exists_append`,
  `IsPath.exists_initialSegment_to_set`, `IsPath.isCycle_append`) and
  `Graph.Walk.walkGraph_mapLe`; Tau Ceti's incidence counts of unions
  (`Graph.Compatible.incidenceCount_union`) are in a module outside our build, so valencies of
  pieces are counted with `Graph.degree_eq_degree_add_degree_deleteEdges`. DV19 has the cactus
  (`Graph.IsCactus`, `Graph.Walk.IsCycle.exists_decomp`), genus, valency and leaf lemmas.
* Loogle: `Graph.banana, Graph.IsSubgraph`, `Graph.IsClosedSubgraph, Graph.incidenceSet` (no
  hits). LeanSearch: "subgraph of a cactus graph is a cactus", "rotate a cycle walk to start at a
  given vertex": only `SimpleGraph.Walk.rotate` and `SimpleGraph.IsAcyclic.anti`, for simple
  graphs.

## Main statements

* `Graph.IsCactus.anti`, `Graph.IsCactus.not_reachable_deleteEdges`.
* `Graph.union_deleteVerts_leaf`, `Graph.IsBridge.exists_split`.
* `Graph.exists_isBridge_pair_of_degree_eq_two`, `Graph.IsCactus.exists_isBridge_of_mem_support`,
  `Graph.IsCactus.exists_isBridge_of_degree_eq_three`.
* `Graph.IsCactus.exists_cycle_pendants`.
* `Graph.Walk.IsCycle.exists_rotate`, `Graph.Walk.IsCycle.exists_rotate_idxOf`.
* Tools: `Graph.degree_eq_degree_add_degree_deleteEdges`, `Graph.IsClosedSubgraph.degree_eq`,
  `Graph.Compatible.genus_union`, `Graph.Walk.IsCycle.degree_walkGraph`,
  `Graph.Walk.IsCycle.genus_walkGraph`.
-/

@[expose] public section

namespace Graph

variable {α β : Type*} {G K H A B : Graph α β} {x y ρ c b s : α} {e h : β}

/-! ### Subgraphs of a cactus -/

/-- [CD18], §4. A subgraph of a cactus is a cactus: its cycles are cycles of the cactus, with the
same traced subgraphs (`Graph.Walk.walkGraph_mapLe`). -/
theorem IsCactus.anti (hKG : K ≤ G) (hG : G.IsCactus) : K.IsCactus := by
  intro x y p q hp hq hpq
  have := hG (p.mapLe hKG) (q.mapLe hKG) (hp.mapLe hKG) (hq.mapLe hKG)
  simp only [Walk.walkGraph_mapLe] at this
  exact this hpq

/-! ### Valencies in pieces -/

/-- A vertex that meets no edge has valency `0`. -/
theorem degree_eq_zero_of_forall_not_inc (hx : ∀ e, ¬ G.Inc e x) : G.degree x = 0 := by
  have hinc : G.incidenceSet x = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦ hx e he
  have hloop : G.loopSet x = ∅ :=
    Set.eq_empty_of_forall_notMem fun e he ↦ hx e (IsLoopAt.inc he)
  rw [degree_def, incidenceCount_def, hinc, hloop, Set.ncard_empty]

/-- A vertex that meets an edge has positive valency. -/
theorem Inc.degree_pos [Finite E(G)] (he : G.Inc e x) : 0 < G.degree x := by
  have : 0 < (G.incidenceSet x).ncard :=
    (Set.ncard_pos (G.finite_incidenceSet x)).mpr ⟨e, he⟩
  rw [degree_def, incidenceCount_def]
  omega

/-- The valency at `x` splits between a subgraph `H` of `K` and the edges of `K` outside `H`. -/
theorem degree_eq_degree_add_degree_deleteEdges [Finite E(K)] (hHK : H ≤ K) (x : α) :
    K.degree x = H.degree x + (K.deleteEdges E(H)).degree x := by
  have hinc : H.incidenceSet x = K.incidenceSet x ∩ E(H) := by
    ext f
    simp only [mem_incidenceSet, Set.mem_inter_iff]
    exact ⟨fun hf ↦ ⟨hf.mono hHK, hf.edge_mem⟩, fun hf ↦ (hHK.inc_congr hf.2).mpr hf.1⟩
  have hloop : H.loopSet x = K.loopSet x ∩ E(H) := by
    ext f
    simp only [mem_loopSet, Set.mem_inter_iff]
    exact ⟨fun hf ↦ ⟨hf.mono hHK, hf.edge_mem⟩, fun hf ↦ (hHK.isLoopAt_congr hf.2).mpr hf.1⟩
  have h1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (K.incidenceSet x) E(H)
    (K.finite_incidenceSet x)
  have h2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (K.loopSet x) E(H) (K.finite_loopSet x)
  rw [degree_def, degree_def, degree_def, incidenceCount_deleteEdges, loopSet_deleteEdges,
    incidenceCount_def, incidenceCount_def, hinc, hloop]
  omega

/-- A closed subgraph has the valencies of the ambient graph at its vertices. -/
theorem IsClosedSubgraph.degree_eq (hHK : H ≤c K) (hx : x ∈ V(H)) :
    H.degree x = K.degree x := by
  have hinc : H.incidenceSet x = K.incidenceSet x := Set.ext fun _ ↦ hHK.inc_congr hx
  have hloop : H.loopSet x = K.loopSet x := Set.ext fun _ ↦ hHK.isLink_congr hx
  rw [degree_def, degree_def, incidenceCount_def, incidenceCount_def, hinc, hloop]

/-- One edge between distinct vertices: valency `1` at its ends. -/
theorem degree_banana_singleton (hxy : x ≠ y) (e : β) : (banana x y {e}).degree x = 1 := by
  rw [degree_def, incidenceCount_banana_left, loopSet_banana_left _ _ _ hxy]
  simp

/-- The edge `e` from `x` to `y`, as a subgraph. -/
theorem IsLink.banana_le (hl : G.IsLink e x y) : banana x y {e} ≤ G where
  vertexSet_mono := by
    rintro z (rfl | rfl)
    exacts [hl.left_mem, hl.right_mem]
  isLink_mono := by
    rintro f u v ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [hl, hl.symm]

/-! ### Genus of a wedge -/

/-- Two edge-disjoint graphs that share one vertex: the genera add. -/
theorem Compatible.genus_union (hAB : A.Compatible B) [Finite V(A)] [Finite V(B)] [Finite E(A)]
    [Finite E(B)] (hV : V(A) ∩ V(B) = {c}) (hE : Disjoint E(A) E(B)) :
    hAB.union.genus = A.genus + B.genus := by
  have hEu := Set.ncard_union_eq hE (Set.toFinite E(A)) (Set.toFinite E(B))
  have hVu := Set.ncard_union_add_ncard_inter V(A) V(B) (Set.toFinite _) (Set.toFinite _)
  rw [hV, Set.ncard_singleton] at hVu
  rw [genus_def, genus_def, genus_def, Compatible.vertexSet_union, Compatible.edgeSet_union, hEu]
  omega

/-! ### Cycles -/

namespace Walk

/-- Every vertex of a cycle has valency `2` in the graph the cycle traces (a loop counts
twice). -/
theorem IsCycle.degree_walkGraph {p : G.Walk x x} (hp : p.IsCycle) {a : α}
    (ha : a ∈ p.support) : (G.walkGraph p).degree a = 2 := by
  by_cases hb : ∃ b ∈ p.support, b ≠ a
  · obtain ⟨b, hb, hba⟩ := hb
    obtain ⟨v, z, e₁, e₂, s, h₁, h₂, h12, has, -, hedges⟩ := hp.exists_decomp ha hb hba
    have hva : v ≠ a := fun h ↦ has (h ▸ s.end_mem_support)
    have hza : z ≠ a := fun h ↦ has (h ▸ s.start_mem_support)
    have hinc : (G.walkGraph p).incidenceSet a = {e₁, e₂} := by
      ext f
      simp only [mem_incidenceSet, Inc, walkGraph_isLink, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, hfy, hf⟩
        rcases (hedges f).mp hf with h | h | h
        · exact .inl h
        · exact .inr h
        · exact (has (s.mem_support_of_isLink_of_mem_edges hfy h)).elim
      · rintro (rfl | rfl)
        · exact ⟨v, h₁, (hedges _).mpr (.inl rfl)⟩
        · exact ⟨z, h₂, (hedges _).mpr (.inr (.inl rfl))⟩
    have hloop : (G.walkGraph p).loopSet a = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun f hf ↦ ?_
      have hf' : (G.walkGraph p).IsLink f a a := hf
      rw [walkGraph_isLink] at hf'
      rcases (hedges f).mp hf'.2 with rfl | rfl | h
      · exact hva (h₁.right_unique hf'.1)
      · exact hza (h₂.right_unique hf'.1)
      · exact has (s.mem_support_of_isLink_of_mem_edges hf'.1 h)
    rw [degree_def, incidenceCount_def, hinc, hloop, Set.ncard_pair h12, Set.ncard_empty]
  · push Not at hb
    have hxa : x = a := hb x p.start_mem_support
    subst hxa
    cases p with
    | nil => exact absurd hp not_isCycle_nil
    | @cons _ y _ f hf r =>
      have hy : y = x := hb y (by simp)
      subst hy
      cases r with
      | nil =>
        have hinc : (G.walkGraph (cons f hf nil)).incidenceSet y = {f} := by
          ext g
          simp only [mem_incidenceSet, Inc, walkGraph_isLink, edges_cons, edges_nil,
            List.mem_singleton, Set.mem_singleton_iff]
          exact ⟨fun ⟨_, _, hg⟩ ↦ hg, fun hg ↦ ⟨y, hg ▸ hf, hg⟩⟩
        have hloop : (G.walkGraph (cons f hf nil)).loopSet y = {f} := by
          ext g
          simp only [mem_loopSet, IsLoopAt, walkGraph_isLink, edges_cons, edges_nil,
            List.mem_singleton, Set.mem_singleton_iff]
          exact ⟨fun ⟨_, hg⟩ ↦ hg, fun hg ↦ ⟨hg ▸ hf, hg⟩⟩
        rw [degree_def, incidenceCount_def, hinc, hloop, Set.ncard_singleton]
      | @cons _ w _ g hg r' =>
        exfalso
        have hnd := hp.support_tail_nodup
        simp only [support_cons, List.tail_cons, List.nodup_cons] at hnd
        exact hnd.1 (by simp)

/-- A closed walk with a step visits each of its vertices after its first one. -/
theorem mem_support_tail_iff {p : G.Walk x x} (hp : 0 < p.length) {a : α} :
    a ∈ p.support.tail ↔ a ∈ p.support := by
  cases p with
  | nil => simp at hp
  | cons f hf q =>
    simp only [support_cons, List.tail_cons, List.mem_cons]
    exact ⟨.inr, fun h ↦ h.elim (fun h ↦ h ▸ q.end_mem_support) id⟩

/-- A cycle traces as many edges as it has steps. -/
theorem IsCycle.ncard_edgeSet_walkGraph {p : G.Walk x x} (hp : p.IsCycle) :
    E(G.walkGraph p).ncard = p.length := by
  classical
  have : E(G.walkGraph p) = ↑p.edges.toFinset := by ext; simp
  rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup ((isCycle_def p).mp hp).2.1,
    length_edges]

/-- A cycle traces as many vertices as it has steps. -/
theorem IsCycle.ncard_vertexSet_walkGraph {p : G.Walk x x} (hp : p.IsCycle) :
    V(G.walkGraph p).ncard = p.length := by
  classical
  have : V(G.walkGraph p) = ↑p.support.tail.toFinset := by
    ext a
    simp [mem_support_tail_iff hp.length_pos]
  rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.support_tail_nodup,
    List.length_tail, length_support, Nat.add_sub_cancel]

/-- A cycle traces a graph of genus `1`. -/
theorem IsCycle.genus_walkGraph {p : G.Walk x x} (hp : p.IsCycle) :
    (G.walkGraph p).genus = 1 := by
  rw [genus_def, hp.ncard_edgeSet_walkGraph, hp.ncard_vertexSet_walkGraph]
  omega

end Walk

/-! ### Cycles of a cactus -/

open Walk

/-- In a cactus, two distinct vertices of a cycle `p` are not joined by a walk avoiding the
edges of `p`: a first such path from `x` back to `p`, closed up by an arc of `p`, would be a
second cycle through two vertices of `p`. -/
theorem IsCactus.not_reachable_deleteEdges (hc : K.IsCactus) {p : K.Walk ρ ρ} (hp : p.IsCycle)
    (hx : x ∈ p.support) (hy : y ∈ p.support) (hxy : x ≠ y) :
    ¬ (K.deleteEdges E(K.walkGraph p)).Reachable x y := by
  classical
  intro hr
  have hDK : K.deleteEdges E(K.walkGraph p) ≤ K := deleteEdges_le
  obtain ⟨r, hr⟩ := hr.exists_isPath
  obtain ⟨z, r', hr', ⟨hzp, hzx⟩, hint, -, -⟩ :=
    hr.exists_initialSegment_to_set (S := {a | a ∈ p.support ∧ a ≠ x}) ⟨hy, hxy.symm⟩
  obtain ⟨s, hs⟩ := (p.reachable_walkGraph_of_mem_support hzp hx).exists_isPath
  have hmem : ∀ a, a ∈ V(K.walkGraph p) ↔ a ∈ p.support := fun a ↦ by simp
  have hzV : z ∈ V(K.walkGraph p) := (hmem z).mpr hzp
  have hpos : 0 < r'.length := by
    by_contra h0
    exact hzx (eq_of_length_eq_zero (Nat.eq_zero_of_not_pos h0)).symm
  have hcyc : ((r'.mapLe hDK).append (s.mapLe hp.walkGraph_le)).IsCycle := by
    refine IsPath.isCycle_append ((isPath_mapLe _ _).mpr hr') ((isPath_mapLe _ _).mpr hs)
      (fun a ha₁ ha₂ ↦ ?_) (fun f hf₁ hf₂ ↦ ?_) (.inl (by rwa [length_mapLe]))
    · rw [support_mapLe_eq_support] at ha₁ ha₂
      have hax : a ≠ x := by
        rintro rfl
        have := (isPath_def r').mp hr'
        rw [← r'.cons_tail_support, List.nodup_cons] at this
        exact this.1 ha₁
      have haz : a ≠ z := by
        rintro rfl
        have := (isPath_def s).mp hs
        rw [← s.cons_tail_support, List.nodup_cons] at this
        exact this.1 ha₂
      have hap : a ∈ p.support :=
        (hmem a).mp (s.support_subset_vertexSet hzV a (List.mem_of_mem_tail ha₂))
      exact hint a (List.mem_of_mem_tail ha₁) hax haz ⟨hap, hax⟩
    · rw [edges_mapLe_eq_edges] at hf₁ hf₂
      have h₁ := r'.edges_subset_edgeSet hf₁
      have h₂ := s.edges_subset_edgeSet hf₂
      simp only [edgeSet_deleteEdges, Set.mem_sdiff] at h₁
      exact h₁.2 h₂
  have hne : K.walkGraph ((r'.mapLe hDK).append (s.mapLe hp.walkGraph_le)) ≠ K.walkGraph p := by
    intro heq
    obtain ⟨f, hf⟩ := List.exists_mem_of_length_pos (by rwa [length_edges])
    have hfD := r'.edges_subset_edgeSet hf
    simp only [edgeSet_deleteEdges, Set.mem_sdiff] at hfD
    apply hfD.2
    rw [← heq, mem_edgeSet_walkGraph, edges_append, edges_mapLe_eq_edges]
    exact List.mem_append_left _ hf
  have hsub := hc _ _ hcyc hp hne
  refine hzx (hsub ⟨?_, (hmem z).mpr hzp⟩ ⟨?_, (hmem x).mpr hx⟩)
  · simp only [vertexSet_walkGraph, Set.mem_ofPred_eq, mem_support_append_iff,
      support_mapLe_eq_support]
    exact .inl r'.end_mem_support
  · simp only [vertexSet_walkGraph, Set.mem_ofPred_eq, mem_support_append_iff,
      support_mapLe_eq_support]
    exact .inl r'.start_mem_support

/-! ### Which edges are bridges -/

/-- An edge at a vertex that lies on no cycle is a bridge. -/
theorem isBridge_of_inc_of_forall_isCycle
    (hρ : ∀ ⦃x⦄ (p : K.Walk x x), p.IsCycle → ρ ∉ p.support) (he : K.Inc e ρ) :
    K.IsBridge e := by
  obtain ⟨y, hl⟩ := he
  rw [isBridge_iff_forall_cycle_notMem hl.edge_mem]
  intro u p hp hep
  exact hρ p hp (p.mem_support_of_isLink_of_mem_edges hl hep)

/-- At a vertex `ρ` of valency `2` that lies on no cycle, the two edges are bridges, not loops, and
end at two distinct other vertices. -/
theorem exists_isBridge_pair_of_degree_eq_two
    (hρ : ∀ ⦃x⦄ (p : K.Walk x x), p.IsCycle → ρ ∉ p.support) (h2 : K.degree ρ = 2) :
    ∃ h₁ h₂ b₁ b₂, h₁ ≠ h₂ ∧ b₁ ≠ b₂ ∧ b₁ ≠ ρ ∧ b₂ ≠ ρ ∧ K.IsLink h₁ ρ b₁ ∧
      K.IsLink h₂ ρ b₂ ∧ K.IsBridge h₁ ∧ K.IsBridge h₂ ∧ K.incidenceSet ρ = {h₁, h₂} := by
  have hloop : ∀ f, ¬ K.IsLoopAt f ρ := fun f hf ↦
    hρ _ (IsLink.isCycle_toWalk hf) (by simp)
  have hls : K.loopSet ρ = ∅ := Set.eq_empty_of_forall_notMem hloop
  rw [degree_def, hls, Set.ncard_empty, add_zero, incidenceCount_def] at h2
  obtain ⟨h₁, h₂, h12, hinc⟩ := Set.ncard_eq_two.mp h2
  have hi₁ : K.Inc h₁ ρ := by
    have : h₁ ∈ K.incidenceSet ρ := by simp [hinc]
    exact this
  have hi₂ : K.Inc h₂ ρ := by
    have : h₂ ∈ K.incidenceSet ρ := by simp [hinc]
    exact this
  obtain ⟨b₁, hl₁⟩ := hi₁
  obtain ⟨b₂, hl₂⟩ := hi₂
  have hb₁ : b₁ ≠ ρ := fun h ↦ hloop h₁ (h ▸ hl₁)
  have hb₂ : b₂ ≠ ρ := fun h ↦ hloop h₂ (h ▸ hl₂)
  have hbr₁ := isBridge_of_inc_of_forall_isCycle hρ hl₁.inc_left
  have hbr₂ := isBridge_of_inc_of_forall_isCycle hρ hl₂.inc_left
  refine ⟨h₁, h₂, b₁, b₂, h12, fun hb ↦ ?_, hb₁, hb₂, hl₁, hl₂, hbr₁, hbr₂, hinc⟩
  subst hb
  exact hl₁.not_isBridge_of_isLink_of_ne hl₂ (Ne.symm h12) hbr₁

/-- In a cactus, a vertex `c` of valency `3` on a cycle `p` has one edge `h` off `p`, and it is a
bridge: a path from its other end back to `c` that avoids `h` leaves `c` along an edge of `p`
(valency 3), and with `h` it closes up to a cycle meeting `p` in two vertices. -/
theorem IsCactus.exists_isBridge_of_mem_support [Finite E(K)] (hc : K.IsCactus)
    {p : K.Walk ρ ρ} (hp : p.IsCycle) (hcp : c ∈ p.support) (h3 : K.degree c = 3) :
    ∃ h b, K.IsLink h c b ∧ b ≠ c ∧ h ∉ p.edges ∧ K.IsBridge h ∧
      (K.deleteEdges E(K.walkGraph p)).incidenceSet c = {h} := by
  classical
  have hdeg := degree_eq_degree_add_degree_deleteEdges hp.walkGraph_le c
  rw [hp.degree_walkGraph hcp, h3] at hdeg
  have hD1 : (K.deleteEdges E(K.walkGraph p)).degree c = 1 := by omega
  have : Finite E(K.deleteEdges E(K.walkGraph p)) :=
    ((Set.toFinite E(K)).subset deleteEdges_le.edgeSet_mono).to_subtype
  obtain ⟨f, b, hinc, hfl, hbc⟩ := exists_incidenceSet_eq_singleton_of_degree_eq_one hD1
  have hfK : K.IsLink f c b := hfl.mono deleteEdges_le
  have hfp : f ∉ p.edges := by
    have := hfl.edge_mem
    simp only [edgeSet_deleteEdges, Set.mem_sdiff, edgeSet_walkGraph, Set.mem_ofPred_eq] at this
    exact this.2
  refine ⟨f, b, hfK, hbc, hfp, ?_, hinc⟩
  rw [hfK.isBridge_iff_not_reachable_deleteEdges]
  intro hr
  obtain ⟨r, hr⟩ := hr.exists_isPath
  cases r with
  | nil => exact hbc rfl
  | @cons _ w _ g hg r'' =>
    rw [isPath_cons] at hr
    have hgf : g ≠ f := by
      rw [deleteEdges_isLink] at hg
      simpa using hg.2
    have hgK : K.IsLink g c w := hg.mono deleteEdges_le
    by_cases hgp : g ∈ p.edges
    · have hwp : w ∈ p.support := p.mem_support_of_isLink_of_mem_edges hgK.symm hgp
      have hwc : w ≠ c := fun h ↦ hr.2 (h ▸ r''.start_mem_support)
      have hle : K.deleteEdges {f} ≤ K := deleteEdges_le
      have hq : (cons f hfK.symm ((cons g hg r'').mapLe hle)).IsCycle := by
        rw [cons_isCycle_iff, isPath_mapLe, isPath_cons, edges_mapLe_eq_edges]
        refine ⟨hr, fun hf ↦ ?_⟩
        have := (cons g hg r'').edges_subset_edgeSet hf
        simp at this
      have hne : K.walkGraph (cons f hfK.symm ((cons g hg r'').mapLe hle)) ≠ K.walkGraph p := by
        intro heq
        apply hfp
        rw [← mem_edgeSet_walkGraph, ← heq, mem_edgeSet_walkGraph]
        simp
      have hsub := hc _ _ hq hp hne
      refine hwc (hsub ⟨?_, by simpa using hwp⟩ ⟨?_, by simpa using hcp⟩)
      · simp [support_mapLe_eq_support]
      · simp [support_mapLe_eq_support]
    · have hgD : g ∈ (K.deleteEdges E(K.walkGraph p)).incidenceSet c :=
        ⟨w, (deleteEdges_isLink _ _ _ _ _).mpr ⟨hgK, by simpa using hgp⟩⟩
      rw [hinc] at hgD
      exact hgf hgD

/-- In a cactus, a vertex of valency `3` carries a bridge: one off its cycle if it lies on one, any
of its edges otherwise. -/
theorem IsCactus.exists_isBridge_of_degree_eq_three [Finite E(K)] (hc : K.IsCactus)
    (h3 : K.degree x = 3) : ∃ h b, K.IsLink h x b ∧ b ≠ x ∧ K.IsBridge h := by
  by_cases hx : ∃ y, ∃ p : K.Walk y y, p.IsCycle ∧ x ∈ p.support
  · obtain ⟨y, p, hp, hxp⟩ := hx
    obtain ⟨h, b, hl, hb, -, hbr, -⟩ := hc.exists_isBridge_of_mem_support hp hxp h3
    exact ⟨h, b, hl, hb, hbr⟩
  · push Not at hx
    obtain ⟨e, b, hl, hxb⟩ := K.exists_isLink_ne_of_odd_degree (x := x) (by rw [h3]; decide)
    exact ⟨e, b, hl, Ne.symm hxb, isBridge_of_inc_of_forall_isCycle (fun y p hp ↦ hx y p hp)
      hl.inc_left⟩

/-! ### Removing a leaf -/

/-- Deleting a vertex `ρ` whose only edge `e` goes to `s ≠ ρ`: `K` is `K - ρ` with the edge `e`
attached at `s`, the two pieces meeting only at `s`. With
`Graph.exists_incidenceSet_eq_singleton_of_degree_eq_one`, `Graph.Connected.deleteVerts_leaf`,
`Graph.genus_deleteVerts_leaf` and `Graph.degree_deleteVerts_leaf_add` this is leaf removal. -/
theorem union_deleteVerts_leaf (hinc : K.incidenceSet ρ = {e}) (hl : K.IsLink e ρ s)
    (hs : s ≠ ρ) :
    (Compatible.of_le_le (deleteVerts_le : K.deleteVerts {ρ} ≤ K) hl.banana_le).union = K ∧
      V(K.deleteVerts {ρ}) ∩ V(banana ρ s {e}) = {s} ∧
      Disjoint E(K.deleteVerts {ρ}) E(banana ρ s {e}) := by
  refine ⟨Graph.ext ?_ fun f u v ↦ ?_, ?_, ?_⟩
  · ext u
    simp only [Compatible.vertexSet_union, vertexSet_deleteVerts, vertexSet_banana,
      Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro (⟨hu, -⟩ | rfl | rfl)
      exacts [hu, hl.left_mem, hl.right_mem]
    · intro hu
      by_cases huρ : u = ρ
      · exact .inr (.inl huρ)
      · exact .inl ⟨hu, huρ⟩
  · simp only [Compatible.union_isLink, deleteVerts_isLink, Set.mem_singleton_iff,
      banana_isLink]
    constructor
    · rintro (⟨hf, -, -⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      exacts [hf, hl, hl.symm]
    · intro hf
      by_cases hfe : f = e
      · subst hfe
        exact .inr ⟨rfl, hf.eq_and_eq_or_eq_and_eq hl⟩
      · have hn : ∀ w, ¬ K.IsLink f ρ w := fun w hw ↦ by
          have : f ∈ K.incidenceSet ρ := hw.inc_left
          rw [hinc] at this
          exact hfe this
        exact .inl ⟨hf, fun hu ↦ hn v (hu ▸ hf), fun hv ↦ hn u (hv ▸ hf.symm)⟩
  · ext u
    simp only [vertexSet_deleteVerts, vertexSet_banana, Set.mem_inter_iff, Set.mem_sdiff,
      Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨⟨-, huρ⟩, rfl | rfl⟩
      exacts [(huρ rfl).elim, rfl]
    · rintro rfl
      exact ⟨⟨hl.right_mem, hs⟩, .inr rfl⟩
  · rw [edgeSet_deleteVerts_singleton, edgeSet_banana, Set.disjoint_singleton_right, hinc]
    simp

/-! ### Splitting at a bridge -/

/-- Splitting a connected graph `K` at a bridge `h` from `c` to `b`: `K = A ∪ B`, where `A` is the
component of `c` in `K - h` and `B` the component of `b` with `h` added. The pieces are connected,
meet only at `c`, have disjoint edges, the genera add, and at `c` the piece `B` has the single edge
`h` and `A` the others. -/
theorem IsBridge.exists_split [Finite V(K)] [Finite E(K)] (hK : K.Connected) (hh : K.IsBridge h)
    (hl : K.IsLink h c b) :
    ∃ (A B : Graph α β) (hA : A ≤ K) (hB : B ≤ K),
      A.Connected ∧ B.Connected ∧ c ∈ V(A) ∧ c ∈ V(B) ∧ b ∈ V(B) ∧ h ∈ E(B) ∧
      V(A) ∩ V(B) = {c} ∧ Disjoint E(A) E(B) ∧ (Compatible.of_le_le hA hB).union = K ∧
      K.genus = A.genus + B.genus ∧ A.incidenceSet c = K.incidenceSet c \ {h} ∧
      B.incidenceSet c = {h} ∧ A.degree c + 1 = K.degree c ∧ B.degree c = 1 := by
  classical
  have hcD : c ∈ V(K.deleteEdges {h}) := hl.left_mem
  have hbD : b ∈ V(K.deleteEdges {h}) := hl.right_mem
  set Ac := (K.deleteEdges {h}).connectedComponentOf c hcD with hAc_def
  set Bc := (K.deleteEdges {h}).connectedComponentOf b hbD with hBc_def
  have hVA : ∀ y, y ∈ V(Ac.val) ↔ (K.deleteEdges {h}).Reachable c y := fun y ↦
    mem_vertexSet_connectedComponentOf_iff hcD
  have hVB : ∀ y, y ∈ V(Bc.val) ↔ (K.deleteEdges {h}).Reachable b y := fun y ↦
    mem_vertexSet_connectedComponentOf_iff hbD
  have hnr : ¬ (K.deleteEdges {h}).Reachable c b := hh.not_reachable_deleteEdges hl
  have hbc : b ≠ c := fun hbc ↦ hnr (hbc ▸ Reachable.refl hbD)
  have hAK : Ac.val ≤ K := Ac.property.le.trans deleteEdges_le
  have hB₀K : Bc.val ≤ K := Bc.property.le.trans deleteEdges_le
  have hBK : (Compatible.of_le_le hB₀K hl.banana_le).union ≤ K :=
    IsSubgraph.union_le hB₀K hl.banana_le
  have hAB : ∀ y, y ∈ V(Ac.val) → y ∉ V(Bc.val) := fun y hyA hyB ↦
    hnr (((hVA y).mp hyA).trans ((hVB y).mp hyB).symm)
  have hcB : c ∉ V(Bc.val) := fun hcB ↦ hAB c ((hVA c).mpr (Reachable.refl hcD)) hcB
  have hbA : b ∉ V(Ac.val) := fun hbA ↦ hnr ((hVA b).mp hbA)
  have hhA : h ∉ E(Ac.val) := fun hhA ↦ by
    have := Ac.property.le.edgeSet_mono hhA
    simp at this
  have hEAB : Disjoint E(Ac.val) E((Compatible.of_le_le hB₀K hl.banana_le).union) := by
    rw [Set.disjoint_left]
    intro f hfA hfB
    simp only [Compatible.edgeSet_union, edgeSet_banana, Set.mem_union,
      Set.mem_singleton_iff] at hfB
    rcases hfB with hfB | rfl
    · obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet hfA
      have huD : (K.deleteEdges {h}).Inc f u := (huv.mono Ac.property.le).inc_left
      have huB : Bc.val.Inc f u := (Bc.property.le.inc_congr hfB).mpr huD
      exact hAB u huv.left_mem huB.vertex_mem
    · exact hhA hfA
  have hVAB : V(Ac.val) ∩ V((Compatible.of_le_le hB₀K hl.banana_le).union) = {c} := by
    ext y
    simp only [Set.mem_inter_iff, Compatible.vertexSet_union, vertexSet_banana,
      Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hyA, hyB | rfl | rfl⟩
      exacts [(hAB y hyA hyB).elim, rfl, (hbA hyA).elim]
    · intro hy
      rw [hy]
      exact ⟨(hVA c).mpr (Reachable.refl hcD), .inr (.inl rfl)⟩
  have hunion : (Compatible.of_le_le hAK hBK).union = K := by
    refine Graph.ext ?_ fun f u v ↦ ?_
    · rw [Compatible.vertexSet_union]
      refine (Set.union_subset hAK.vertexSet_mono hBK.vertexSet_mono).antisymm fun y hy ↦ ?_
      simp only [Compatible.vertexSet_union, Set.mem_union]
      rcases hl.reachable_iff_reachable_deleteEdges_or.mp (hK.reachable hl.left_mem hy) with
        hy' | hy'
      · exact .inl ((hVA y).mpr hy')
      · exact .inr (.inl ((hVB y).mpr hy'))
    · simp only [Compatible.union_isLink, banana_isLink, Set.mem_singleton_iff]
      constructor
      · rintro (hf | hf | ⟨rfl, hf⟩)
        · exact hf.mono hAK
        · exact hf.mono hB₀K
        · rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [hl, hl.symm]
      · intro hf
        by_cases hfh : f = h
        · subst hfh
          exact .inr (.inr ⟨rfl, hf.eq_and_eq_or_eq_and_eq hl⟩)
        · have hfD : (K.deleteEdges {h}).IsLink f u v :=
            (deleteEdges_isLink _ _ _ _ _).mpr ⟨hf, hfh⟩
          rcases hl.reachable_iff_reachable_deleteEdges_or.mp
            (hK.reachable hl.left_mem hf.left_mem) with hu | hu
          · exact .inl ((Ac.property.isClosedSubgraph.isLink_congr ((hVA u).mpr hu)).mpr hfD)
          · exact .inr (.inl
              ((Bc.property.isClosedSubgraph.isLink_congr ((hVB u).mpr hu)).mpr hfD))
  have : Finite V(Ac.val) := ((Set.toFinite V(K)).subset hAK.vertexSet_mono).to_subtype
  have : Finite E(Ac.val) := ((Set.toFinite E(K)).subset hAK.edgeSet_mono).to_subtype
  have : Finite V((Compatible.of_le_le hB₀K hl.banana_le).union) :=
    ((Set.toFinite V(K)).subset hBK.vertexSet_mono).to_subtype
  have : Finite E((Compatible.of_le_le hB₀K hl.banana_le).union) :=
    ((Set.toFinite E(K)).subset hBK.edgeSet_mono).to_subtype
  have hcA : c ∈ V(Ac.val) := (hVA c).mpr (Reachable.refl hcD)
  refine ⟨Ac.val, _, hAK, hBK, Ac.property.connected, ?_, hcA, ?_, ?_, ?_, hVAB, hEAB,
    hunion, ?_, ?_, ?_, ?_, ?_⟩
  · refine Compatible.connected_union _ Bc.property.connected
      (componentCount_eq_one_iff.mp (componentCount_banana (by simp))) ⟨b, ?_, by simp⟩
    exact (hVB b).mpr (Reachable.refl hbD)
  · simp
  · simp
  · simp
  · conv_lhs => rw [← hunion]
    exact (Compatible.of_le_le hAK hBK).genus_union hVAB hEAB
  · ext f
    simp only [mem_incidenceSet, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨fun hf ↦ ⟨hf.mono hAK, fun hfh ↦ hhA (hfh ▸ hf.edge_mem)⟩, fun ⟨hf, hfh⟩ ↦ ?_⟩
    exact (Ac.property.isClosedSubgraph.inc_congr hcA).mpr ((deleteEdges_inc).mpr ⟨hf, hfh⟩)
  · ext f
    simp only [mem_incidenceSet, Set.mem_singleton_iff, Compatible.union_inc_iff, banana_inc]
    refine ⟨fun hf ↦ ?_, fun hf ↦ .inr ⟨hf, by simp⟩⟩
    rcases hf with hf | ⟨hf, -⟩
    · exact (hcB hf.vertex_mem).elim
    · exact hf
  · have h1 := degree_eq_degree_add_degree_deleteEdges hl.banana_le c
    rw [degree_banana_singleton hbc.symm, edgeSet_banana,
      ← Ac.property.isClosedSubgraph.degree_eq hcA] at h1
    omega
  · have hle : banana c b {h} ≤ (Compatible.of_le_le hB₀K hl.banana_le).union :=
      Compatible.right_le_union _
    have h0 : (((Compatible.of_le_le hB₀K hl.banana_le).union).deleteEdges
        E(banana c b {h})).degree c = 0 := by
      refine degree_eq_zero_of_forall_not_inc fun f hf ↦ ?_
      rw [deleteEdges_inc, Compatible.union_inc_iff, banana_inc, edgeSet_banana] at hf
      rcases hf with ⟨hf | ⟨hfh, -⟩, hfh'⟩
      · exact hcB hf.vertex_mem
      · exact hfh' hfh
    have h1 := degree_eq_degree_add_degree_deleteEdges hle c
    rw [degree_banana_singleton hbc.symm, h0] at h1
    exact h1


/-! ### The pendants of a cycle -/

/-- Let `p` be a cycle `C` of a finite connected cactus `K`. The components `P c` of `K` minus the
edges of `C`, one for each vertex `c` of `C`, are its *pendants*: each is connected, meets `C` only
in `c` and shares no edge with it, they are pairwise disjoint, `C` and the pendants cover `K`, and
`g(K) = 1 + Σ_c g(P c)`. At `c` the pendant has the valency of `c` minus `2`, so `P c` is the single
vertex `c` when `c` has valency `2`. Two vertices of `C` lie in different pendants by
`Graph.IsCactus.not_reachable_deleteEdges`. -/
theorem IsCactus.exists_cycle_pendants [DecidableEq α] [Finite V(K)] [Finite E(K)]
    (hK : K.Connected) (hcac : K.IsCactus) {p : K.Walk ρ ρ} (hp : p.IsCycle) :
    ∃ P : α → Graph α β,
      (∀ c ∈ p.support, P c ≤ K ∧ (P c).Connected ∧ c ∈ V(P c) ∧
        V(P c) ∩ V(K.walkGraph p) = {c} ∧ Disjoint E(P c) E(K.walkGraph p) ∧
        (P c).degree c + 2 = K.degree c ∧ (K.degree c = 2 → V(P c) = {c} ∧ E(P c) = ∅)) ∧
      (∀ c ∈ p.support, ∀ c' ∈ p.support, c ≠ c' →
        Disjoint V(P c) V(P c') ∧ Disjoint E(P c) E(P c')) ∧
      (∀ x ∈ V(K), x ∈ V(K.walkGraph p) ∨ ∃ c ∈ p.support, x ∈ V(P c)) ∧
      (∀ e ∈ E(K), e ∈ E(K.walkGraph p) ∨ ∃ c ∈ p.support, e ∈ E(P c)) ∧
      K.genus = 1 + ∑ c ∈ p.support.toFinset, (P c).genus := by
  set C := K.walkGraph p with hC
  set D := K.deleteEdges E(C) with hD
  have hCK : C ≤ K := hp.walkGraph_le
  have hDK : D ≤ K := deleteEdges_le
  have hmemC : ∀ a, a ∈ V(C) ↔ a ∈ p.support := fun a ↦ by simp [C]
  have hED : ∀ f, f ∈ E(D) → f ∉ E(C) := fun f hf ↦ by
    simp only [D, edgeSet_deleteEdges, Set.mem_sdiff] at hf
    exact hf.2
  obtain ⟨P, hPc, hPK⟩ : ∃ P : α → Graph α β,
      (∀ c (hc : c ∈ V(D)), P c = (D.connectedComponentOf c hc).val) ∧ ∀ c, P c ≤ K := by
    classical
    refine ⟨fun c ↦ if hc : c ∈ V(D) then (D.connectedComponentOf c hc).val else ⊥,
      fun c hc ↦ by simp [hc], fun c ↦ ?_⟩
    dsimp only
    split_ifs with hc
    · exact (D.connectedComponentOf c hc).property.le.trans hDK
    · exact bot_le
  have hpD : ∀ c ∈ p.support, c ∈ V(D) := fun c hc ↦ by
    simpa [D] using p.support_subset_vertexSet hp.start_mem c hc
  have hcomp : ∀ c (hc : c ∈ V(D)), (P c).IsConnectedComponentOf D := fun c hc ↦ by
    rw [hPc c hc]
    exact (D.connectedComponentOf c hc).property
  have hVP : ∀ c (hc : c ∈ V(D)) y, y ∈ V(P c) ↔ D.Reachable c y := fun c hc y ↦ by
    rw [hPc c hc]
    exact mem_vertexSet_connectedComponentOf_iff hc
  have hself : ∀ c (hc : c ∈ V(D)), c ∈ V(P c) := fun c hc ↦
    (hVP c hc c).mpr (Reachable.refl hc)
  have hnr : ∀ c ∈ p.support, ∀ c' ∈ p.support, c ≠ c' → ¬ D.Reachable c c' :=
    fun c hc c' hc' hne ↦ hcac.not_reachable_deleteEdges hp hc hc' hne
  -- the pendants meet `C` only at their vertex
  have hinter : ∀ c ∈ p.support, V(P c) ∩ V(C) = {c} := by
    intro c hc
    ext y
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hyP, hyC⟩
      by_contra hne
      exact hnr c hc y ((hmemC y).mp hyC) (Ne.symm hne) ((hVP c (hpD c hc) y).mp hyP)
    · intro hy
      rw [hy]
      exact ⟨hself c (hpD c hc), (hmemC c).mpr hc⟩
  have hEC : ∀ c (hc : c ∈ V(D)), Disjoint E(P c) E(C) := fun c hc ↦
    Set.disjoint_left.mpr fun f hfP hfC ↦ hED f ((hcomp c hc).le.edgeSet_mono hfP) hfC
  -- valencies at the vertices of `C`
  have hdeg : ∀ c ∈ p.support, (P c).degree c + 2 = K.degree c := by
    intro c hc
    have h1 := degree_eq_degree_add_degree_deleteEdges hCK c
    rw [hp.degree_walkGraph hc, ← (hcomp c (hpD c hc)).isClosedSubgraph.degree_eq
      (hself c (hpD c hc))] at h1
    omega
  have htriv : ∀ c ∈ p.support, K.degree c = 2 → V(P c) = {c} ∧ E(P c) = ∅ := by
    intro c hc h2
    have h0 : (P c).degree c = 0 := by
      have := hdeg c hc
      omega
    have : Finite E(P c) := ((Set.toFinite E(K)).subset (hPK c).edgeSet_mono).to_subtype
    have hni : ∀ f, ¬ (P c).Inc f c := fun f hf ↦ by
      have := hf.degree_pos
      omega
    have hV : V(P c) = {c} := by
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨hself c (hpD c hc), fun y hy ↦ ?_⟩
      by_contra hyc
      obtain ⟨f, w, hfw, -⟩ := ((hcomp c (hpD c hc)).connected.reachable
        (hself c (hpD c hc)) hy).exists_isLink_ne (Ne.symm hyc)
      exact hni f hfw.inc_left
    refine ⟨hV, Set.eq_empty_of_forall_notMem fun f hf ↦ ?_⟩
    obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet hf
    have hu : u = c := by simpa [hV] using huv.left_mem
    exact hni f (hu ▸ huv.inc_left)
  -- pendants at distinct vertices of `C` are disjoint
  have hdisj : ∀ c ∈ p.support, ∀ c' ∈ p.support, c ≠ c' →
      Disjoint V(P c) V(P c') ∧ Disjoint E(P c) E(P c') := by
    intro c hc c' hc' hne
    have hV : Disjoint V(P c) V(P c') := Set.disjoint_left.mpr fun y hy hy' ↦
      hnr c hc c' hc' hne (((hVP c (hpD c hc) y).mp hy).trans
        ((hVP c' (hpD c' hc') y).mp hy').symm)
    refine ⟨hV, Set.disjoint_left.mpr fun f hf hf' ↦ ?_⟩
    obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet hf
    have huD : D.Inc f u := (huv.mono (hcomp c (hpD c hc)).le).inc_left
    have hu' : (P c').Inc f u := ((hcomp c' (hpD c' hc')).le.inc_congr hf').mpr huD
    exact Set.disjoint_left.mp hV huv.left_mem hu'.vertex_mem
  -- `C` and the pendants cover the vertices
  have hcoverV : ∀ x ∈ V(K), x ∈ V(C) ∨ ∃ c ∈ p.support, x ∈ V(P c) := by
    intro x hx
    by_cases hxp : x ∈ p.support
    · exact .inl ((hmemC x).mpr hxp)
    right
    obtain ⟨r, hr⟩ := (hK.reachable hx hp.start_mem).exists_isPath
    obtain ⟨z, r', hr', hzp, hint, -, -⟩ :=
      hr.exists_initialSegment_to_set (S := {a | a ∈ p.support}) p.start_mem_support
    have hzp' : z ∈ p.support := hzp
    have hr'E : ∀ f, f ∈ r'.edges → f ∈ E(D) := by
      intro f hf
      have hfK := r'.edges_subset_edgeSet hf
      simp only [D, edgeSet_deleteEdges, Set.mem_sdiff]
      refine ⟨hfK, fun hfC ↦ ?_⟩
      have hfp : f ∈ p.edges := by simpa [C] using hfC
      obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet hfK
      have hend : ∀ w, K.IsLink f w u ∨ K.IsLink f w v → w = z := by
        rintro w hw
        have hwr : w ∈ r'.support := hw.elim (r'.mem_support_of_isLink_of_mem_edges · hf)
          (r'.mem_support_of_isLink_of_mem_edges · hf)
        have hwp : w ∈ p.support := hw.elim (p.mem_support_of_isLink_of_mem_edges · hfp)
          (p.mem_support_of_isLink_of_mem_edges · hfp)
        by_contra hwz
        refine hint w hwr ?_ hwz hwp
        rintro rfl
        exact hxp hwp
      have hu := hend u (.inr huv)
      have hv := hend v (.inl huv.symm)
      subst hu hv
      exact hr'.not_isLoopAt_of_mem_edges hf _ huv
    have hreach : D.Reachable x z :=
      (r'.transfer hDK hr'E).reachable (by simpa [D] using hx)
    exact ⟨z, hzp', (hVP z (hpD z hzp') x).mpr hreach.symm⟩
  -- and the edges
  have hcoverE : ∀ f ∈ E(K), f ∈ E(C) ∨ ∃ c ∈ p.support, f ∈ E(P c) := by
    intro f hf
    by_cases hfC : f ∈ E(C)
    · exact .inl hfC
    right
    obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet hf
    have hfD : D.IsLink f u v := by
      simp only [D, deleteEdges_isLink]
      exact ⟨huv, hfC⟩
    obtain ⟨c, hc, huc⟩ : ∃ c ∈ p.support, u ∈ V(P c) := by
      rcases hcoverV u huv.left_mem with hu | hu
      · exact ⟨u, (hmemC u).mp hu, hself u (hpD u ((hmemC u).mp hu))⟩
      · exact hu
    exact ⟨c, hc, (((hcomp c (hpD c hc)).isClosedSubgraph.isLink_congr huc).mpr
      hfD).edge_mem⟩
  -- the genus, adding one pendant at a time
  have hfinV : ∀ X ⊆ V(K), X.Finite := fun X hX ↦ (Set.toFinite V(K)).subset hX
  have hfinE : ∀ X ⊆ E(K), X.Finite := fun X hX ↦ (Set.toFinite E(K)).subset hX
  have hVsub : ∀ T : Finset α, V(C) ∪ ⋃ c ∈ T, V(P c) ⊆ V(K) := fun T ↦
    Set.union_subset hCK.vertexSet_mono (Set.iUnion₂_subset fun c _ ↦ (hPK c).vertexSet_mono)
  have hEsub : ∀ T : Finset α, E(C) ∪ ⋃ c ∈ T, E(P c) ⊆ E(K) := fun T ↦
    Set.union_subset hCK.edgeSet_mono (Set.iUnion₂_subset fun c _ ↦ (hPK c).edgeSet_mono)
  have key : ∀ T : Finset α, T ⊆ p.support.toFinset →
      ((E(C) ∪ ⋃ c ∈ T, E(P c)).ncard : ℤ) - (V(C) ∪ ⋃ c ∈ T, V(P c)).ncard + 1 =
        1 + ∑ c ∈ T, (P c).genus := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Set.union_empty,
        Finset.sum_empty]
      rw [hp.ncard_edgeSet_walkGraph, hp.ncard_vertexSet_walkGraph]
      omega
    | insert c T hcT ih =>
      intro hsub
      have hcS : c ∈ p.support := List.mem_toFinset.mp (hsub (Finset.mem_insert_self c T))
      have hTS : T ⊆ p.support.toFinset := (Finset.subset_insert c T).trans hsub
      have hne : ∀ c' ∈ T, c' ≠ c := fun c' hc' h ↦ hcT (h ▸ hc')
      have hE : Disjoint (E(C) ∪ ⋃ c' ∈ T, E(P c')) E(P c) := by
        rw [Set.disjoint_union_left, Set.disjoint_iUnion₂_left]
        exact ⟨(hEC c (hpD c hcS)).symm, fun c' hc' ↦
          (hdisj c' (List.mem_toFinset.mp (hTS hc')) c hcS (hne c' hc')).2⟩
      have hV : (V(C) ∪ ⋃ c' ∈ T, V(P c')) ∩ V(P c) = {c} := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff,
          exists_prop]
        constructor
        · rintro ⟨hyC | ⟨c', hc', hyc'⟩, hyc⟩
          · have : y ∈ V(P c) ∩ V(C) := ⟨hyc, hyC⟩
            rwa [hinter c hcS] at this
          · exact (Set.disjoint_left.mp (hdisj c' (List.mem_toFinset.mp (hTS hc')) c hcS
              (hne c' hc')).1 hyc' hyc).elim
        · intro hy
          rw [hy]
          exact ⟨.inl ((hmemC c).mpr hcS), hself c (hpD c hcS)⟩
      have ih' := ih hTS
      rw [Finset.sum_insert hcT, Finset.set_biUnion_insert, Finset.set_biUnion_insert,
        Set.union_left_comm, Set.union_comm (E(P c)), Set.union_left_comm,
        Set.union_comm (V(P c))]
      have h1 := Set.ncard_union_eq hE (hfinE _ (hEsub T)) (hfinE _ (hPK c).edgeSet_mono)
      have h2 := Set.ncard_union_add_ncard_inter (V(C) ∪ ⋃ c' ∈ T, V(P c')) V(P c)
        (hfinV _ (hVsub T)) (hfinV _ (hPK c).vertexSet_mono)
      rw [hV, Set.ncard_singleton] at h2
      rw [genus_def]
      omega
  have hS := key p.support.toFinset subset_rfl
  have hEall : E(C) ∪ ⋃ c ∈ p.support.toFinset, E(P c) = E(K) := by
    refine (hEsub _).antisymm fun f hf ↦ ?_
    rcases hcoverE f hf with h | ⟨c, hc, hfc⟩
    · exact .inl h
    · exact .inr (Set.mem_iUnion₂.mpr ⟨c, List.mem_toFinset.mpr hc, hfc⟩)
  have hVall : V(C) ∪ ⋃ c ∈ p.support.toFinset, V(P c) = V(K) := by
    refine (hVsub _).antisymm fun y hy ↦ ?_
    rcases hcoverV y hy with h | ⟨c, hc, hyc⟩
    · exact .inl h
    · exact .inr (Set.mem_iUnion₂.mpr ⟨c, List.mem_toFinset.mpr hc, hyc⟩)
  rw [hEall, hVall] at hS
  refine ⟨P, fun c hc ↦ ⟨hPK c, (hcomp c (hpD c hc)).connected, hself c (hpD c hc),
    hinter c hc, hEC c (hpD c hc), hdeg c hc, htriv c hc⟩, hdisj, hcoverV, hcoverE, ?_⟩
  rw [genus_def]
  exact hS


/-! ### Rotating a cycle -/

namespace Walk

/-- A walk that meets a set `R` meets it first at some `z`: no other vertex of `R` lies on the
walk up to `z`. -/
theorem exists_takeUntil_first_mem [DecidableEq α] (w : G.Walk x y) {R : Set α}
    (hR : ∃ z ∈ R, z ∈ w.support) :
    ∃ z, ∃ hz : z ∈ w.support, z ∈ R ∧ ∀ a ∈ R, a ∈ (w.takeUntil z hz).support → a = z := by
  induction w with
  | nil =>
    obtain ⟨z, hzR, hz⟩ := hR
    simp only [support_nil, List.mem_singleton] at hz
    subst hz
    refine ⟨z, by simp, hzR, fun a _ ha ↦ ?_⟩
    rw [takeUntil_first] at ha
    simpa using ha
  | @cons u v t f hf w ih =>
    by_cases hu : u ∈ R
    · refine ⟨u, start_mem_support _, hu, fun a _ ha ↦ ?_⟩
      rw [takeUntil_first] at ha
      simpa using ha
    · obtain ⟨z, hzR, hz⟩ := hR
      have hz' : z ∈ w.support := by
        simp only [support_cons, List.mem_cons] at hz
        exact hz.resolve_left fun h ↦ hu (h ▸ hzR)
      obtain ⟨z', hz'w, hz'R, hfirst⟩ := ih ⟨z, hzR, hz'⟩
      have huz : u ≠ z' := fun h ↦ hu (h ▸ hz'R)
      have hmem : z' ∈ (cons f hf w).support := by simp [hz'w]
      refine ⟨z', hmem, hz'R, fun a haR ha ↦ ?_⟩
      rw [takeUntil_cons_of_ne f hf w huz hmem, support_cons, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact (hu haR).elim
      · exact hfirst a haR ha

/-- The rotation lemma. A cycle `q` through an edge `e`, and a set `R` of marks that meets it. Read
from the first mark `z₀` after `e`, the cycle is a walk `p₁` from `z₀` to the tail `u` of `e`, then
`e`, then a walk `p₂` from its head `v` back to `z₀`; it has the edges of `q` and the vertices of
`q`, and every mark other than `z₀` lies on `p₁`, before `e`. -/
theorem IsCycle.exists_rotate {q : G.Walk ρ ρ} (hq : q.IsCycle) (he : e ∈ q.edges) {R : Set α}
    (hR : ∃ x ∈ R, x ∈ q.support) :
    ∃ (z₀ u v : α) (hl : G.IsLink e u v) (p₁ : G.Walk z₀ u) (p₂ : G.Walk v z₀),
      z₀ ∈ R ∧ (p₁.append (cons e hl p₂)).IsCycle ∧
      (p₁.append (cons e hl p₂)).edges.Perm q.edges ∧
      (∀ x, x ∈ (p₁.append (cons e hl p₂)).support ↔ x ∈ q.support) ∧
      (∀ x ∈ R, x ∈ p₂.support → x = z₀) ∧
      ∀ x ∈ R, x ∈ q.support → x ≠ z₀ → x ∈ p₁.support := by
  classical
  obtain ⟨u, v, hl, q₁, q₂, rfl⟩ := mem_edges_iff_exists_append.mp he
  have hlen : ∀ {a b : α} (r₁ : G.Walk a u) (r₂ : G.Walk v b),
      0 < (r₁.append (cons e hl r₂)).length := fun r₁ r₂ ↦ by
    rw [length_append, length_cons]
    omega
  have hsupp : ∀ {a b : α} (r₁ : G.Walk a u) (r₂ : G.Walk v b),
      (r₁.append (cons e hl r₂)).support.tail = r₁.support.tail ++ r₂.support := fun r₁ r₂ ↦ by
    rw [support_append, support_cons, List.tail_cons,
      List.tail_append_of_ne_nil (support_ne_nil _)]
  have hedges : ∀ {a : α} (r₁ : G.Walk a u) (r₂ : G.Walk v a),
      (r₁.append (cons e hl r₂)).edges.Perm (e :: (r₂.append r₁).edges) := fun r₁ r₂ ↦ by
    rw [edges_append, edges_cons, edges_append]
    exact List.perm_middle.trans (List.perm_append_comm.cons e)
  have hwperm : ∀ {a : α} (r₁ : G.Walk a u) (r₂ : G.Walk v a),
      (r₂.append r₁).support.Perm (r₁.append (cons e hl r₂)).support.tail := fun r₁ r₂ ↦ by
    rw [hsupp, support_append]
    exact List.perm_append_comm
  -- `w`: the cycle without `e`, a path from `v` to `u`
  have hwpath : (q₂.append q₁).IsPath :=
    (isPath_def _).mpr ((hwperm q₁ q₂).nodup_iff.mpr hq.support_tail_nodup)
  have hwmem : ∀ x, x ∈ (q₂.append q₁).support ↔ x ∈ (q₁.append (cons e hl q₂)).support :=
    fun x ↦ (hwperm q₁ q₂).mem_iff.trans (mem_support_tail_iff (hlen q₁ q₂))
  obtain ⟨z₀, hz, hzR, hfirst⟩ := (q₂.append q₁).exists_takeUntil_first_mem (R := R)
    (by
      obtain ⟨x, hxR, hx⟩ := hR
      exact ⟨x, hxR, (hwmem x).mpr hx⟩)
  have hsplit := takeUntil_append_dropUntil (q₂.append q₁) hz
  set p₂ := (q₂.append q₁).takeUntil z₀ hz
  set p₁ := (q₂.append q₁).dropUntil z₀ hz
  have hpw : ∀ x, x ∈ (p₁.append (cons e hl p₂)).support ↔ x ∈ (q₂.append q₁).support :=
    fun x ↦ by
      rw [← mem_support_tail_iff (hlen p₁ p₂), ← hsplit]
      exact (hwperm p₁ p₂).symm.mem_iff
  refine ⟨z₀, u, v, hl, p₁, p₂, hzR, ?_, ?_, fun x ↦ (hpw x).trans (hwmem x), hfirst, ?_⟩
  · refine (isCycle_def _).mpr ⟨fun h ↦ ?_, ?_, ?_⟩
    · have := hlen p₁ p₂
      rw [h, length_nil] at this
      exact Nat.lt_irrefl 0 this
    · refine ((hedges p₁ p₂).trans ?_).nodup_iff.mpr ((isCycle_def _).mp hq).2.1
      rw [hsplit]
      exact (hedges q₁ q₂).symm
    · refine ((hwperm p₁ p₂).symm.trans ?_).nodup_iff.mpr hq.support_tail_nodup
      rw [hsplit]
      exact hwperm q₁ q₂
  · refine (hedges p₁ p₂).trans ?_
    rw [hsplit]
    exact (hedges q₁ q₂).symm
  · intro x hxR hxq hxz
    have hxw := (hwmem x).mpr hxq
    rw [← hsplit, support_append, List.mem_append] at hxw
    rcases hxw with hx | hx
    · exact (hxz (hfirst x hxR hx)).elim
    · exact List.mem_of_mem_tail hx

/-- The rotation lemma in the index form of the cycle map T2a: the
rotated cycle `p` from the mark `z₀` has `e` as its edge number `j`, and every other mark of `R`
on `q` comes at a position `≤ j` of `p.support`, before `e`. -/
theorem IsCycle.exists_rotate_idxOf [DecidableEq α] {q : G.Walk ρ ρ} (hq : q.IsCycle)
    (he : e ∈ q.edges) {R : Set α} (hR : ∃ x ∈ R, x ∈ q.support) :
    ∃ (z₀ : α) (p : G.Walk z₀ z₀) (j : ℕ) (hj : j < p.length), z₀ ∈ R ∧ p.IsCycle ∧
      p.edges.Perm q.edges ∧ (∀ x, x ∈ p.support ↔ x ∈ q.support) ∧
      p.edges[j]'(by rwa [length_edges]) = e ∧
      ∀ x ∈ R, x ∈ q.support → x ≠ z₀ → p.support.idxOf x ≤ j := by
  obtain ⟨z₀, u, v, hl, p₁, p₂, hzR, hcyc, hperm, hmem, -, hbefore⟩ := hq.exists_rotate he hR
  refine ⟨z₀, p₁.append (cons e hl p₂), p₁.length, by simp [length_append], hzR, hcyc, hperm,
    hmem, ?_, fun x hxR hxq hxz ↦ ?_⟩
  · simp [edges_append, List.getElem_append_right, length_edges]
  · have hx := hbefore x hxR hxq hxz
    rw [support_append, List.idxOf_append_of_mem hx]
    have := List.idxOf_lt_length_of_mem hx
    rw [length_support] at this
    omega

end Walk

end Graph

/-! ### Sanity examples -/

section Examples

open Graph

/-- A loop is a cycle, and its vertex has valency `2` in it. -/
example : ((bouquet (0 : ℕ) ({0} : Set ℕ)).walkGraph
    (IsLink.toWalk (show (bouquet (0 : ℕ) ({0} : Set ℕ)).IsLink 0 0 0 by simp))).degree 0 = 2 :=
  (IsLink.isCycle_toWalk _).degree_walkGraph (by simp)

/-- Two parallel edges form a cycle of genus `1`. -/
example : ((banana (0 : ℕ) 1 ({0, 1} : Set ℕ)).walkGraph
    (Walk.cons 0 (show (banana (0 : ℕ) 1 ({0, 1} : Set ℕ)).IsLink 0 0 1 by simp)
      (Walk.cons 1 (show (banana (0 : ℕ) 1 ({0, 1} : Set ℕ)).IsLink 1 1 0 by simp)
        Walk.nil))).genus = 1 :=
  Walk.IsCycle.genus_walkGraph (by simp [Walk.isPath_def])

/-- Splitting a single edge at itself: the piece `A` is the vertex `0` alone. -/
example : ∃ (A B : Graph ℕ ℕ) (_ : A ≤ banana 0 1 {0}) (_ : B ≤ banana 0 1 {0}),
    V(A) ∩ V(B) = {0} ∧ B.degree 0 = 1 ∧ A.degree 0 = 0 := by
  have : Finite V(banana (0 : ℕ) 1 ({0} : Set ℕ)) := Set.Finite.to_subtype (by simp)
  have : Finite E(banana (0 : ℕ) 1 ({0} : Set ℕ)) := Set.Finite.to_subtype (by simp)
  obtain ⟨A, B, hA, hB, -, -, -, -, -, -, hV, -, -, -, -, -, hAd, hBd⟩ :=
    (isBridge_banana_singleton (by decide : (0 : ℕ) ≠ 1) 0).exists_split
      (componentCount_eq_one_iff.mp (componentCount_banana (by simp)))
      (show (banana (0 : ℕ) 1 {0}).IsLink 0 0 1 by simp)
  refine ⟨A, B, hA, hB, hV, hBd, ?_⟩
  have := degree_banana_singleton (by decide : (0 : ℕ) ≠ 1) 0
  omega

end Examples
