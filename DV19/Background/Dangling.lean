/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.Degree
public import DV19.ForMathlib.Graph.Genus
public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic

/-!
# Dangling edges and vertices

DV19, §1.3, Def. 4: "An edge `e` of `G` is *dangling* if deleting `e` produces two connected
components and one of those is a tree. A vertex `A` of `G` is dangling if all `e` in `E(A)` are
dangling." Then "Let `G̃` be the graph obtained by deleting all the dangling elements of `G`."

The definition follows the paper's words, with Tau Ceti's `Graph.componentCount` and
`Graph.ConnectedComponent` for the components of `G.deleteEdges {e}`. For a connected graph
an edge whose deletion gives two components is a bridge (Mathlib's `Graph.IsBridge`), so a
dangling edge is a bridge with a tree on one side.

A vertex with no incident edge is dangling (vacuously); in a connected graph with at least one
edge there is none.

## Main definitions

* `Graph.IsDanglingEdge G e`, `Graph.IsDanglingVertex G x` (DV19, Def. 4).
* `Graph.deleteDangling G`: the graph `G̃` (DV19, §1.3).
* `Graph.ndDegree G x`: the non-dangling valency `nd(x)`, the number of edges of `G̃` at `x`
  (DV19, §3.1).

## Tree sides (for DV19, Lemma 53)

* `Graph.IsDanglingEdge.exists_isTree`: a dangling edge `e = cz` has a tree side `K ∋ c`.
* `Graph.isDanglingEdge_of_mem_edgeSet_isTree`, `Graph.isDanglingVertex_of_mem_vertexSet_isTree`:
  the edges and vertices of a tree side are dangling.
* `Graph.exists_isTree_of_isLink_of_isTree`: another edge `f = cy` at `c` has a tree side inside
  `K - c`, the step of the induction in Lemma 53.
-/

@[expose] public section

namespace Graph

variable {α β : Type*} (G : Graph α β)

/-- DV19, Def. 4. An edge `e` of `G` is *dangling* if deleting `e` produces two connected
components and one of those is a tree.

The paper's graphs are connected. For connected `G` this says that `e` is a bridge with a tree on
one side. On a disconnected `G` an edge on a cycle can satisfy the definition (two components after
deletion, one of them a tree from the start), so statements assume `G.Connected`. -/
def IsDanglingEdge (e : β) : Prop :=
  e ∈ E(G) ∧ (G.deleteEdges {e}).componentCount = 2 ∧
    ∃ C : (G.deleteEdges {e}).ConnectedComponent, C.val.IsTree

/-- DV19, Def. 4. A vertex `x` of `G` is *dangling* if all edges incident to `x` are dangling. -/
def IsDanglingVertex (x : α) : Prop :=
  x ∈ V(G) ∧ ∀ e, G.Inc e x → G.IsDanglingEdge e

/-- DV19, §1.3. The graph `G̃` obtained from `G` by deleting all the dangling edges and all the
dangling vertices. Every edge at a dangling vertex is dangling, so deleting the dangling edges
first and then the dangling vertices (with `Graph.deleteVerts`) deletes no other edge. -/
def deleteDangling : Graph α β :=
  (G.deleteEdges {e | G.IsDanglingEdge e}).deleteVerts {x | G.IsDanglingVertex x}

/-- DV19, §3.1 (L818): "We denote by `nd-E(A)` the set of non-dangling edges of `G` incident to
a vertex `A` and define the *non-dangling valency* `nd(A)` as `|nd-E(A)|`." This is the number of
edges of `G̃` at `x` (Tau Ceti's `Graph.incidenceCount`, a loop counted once). It differs from
`G.deleteDangling.degree x` only at loops, and it is `0` at a dangling vertex, which is not in
`G̃`. -/
noncomputable def ndDegree (x : α) : ℕ :=
  G.deleteDangling.incidenceCount x

variable {G}

/-- `G̃ ≤ G`: deleting the dangling edges and vertices leaves a subgraph. -/
theorem deleteDangling_le : G.deleteDangling ≤ G :=
  deleteVerts_le.trans deleteEdges_le

theorem IsDanglingEdge.mem (h : G.IsDanglingEdge e) : e ∈ E(G) := h.1

theorem IsDanglingVertex.mem (h : G.IsDanglingVertex x) : x ∈ V(G) := h.1

@[simp]
theorem vertexSet_deleteDangling :
    V(G.deleteDangling) = V(G) \ {x | G.IsDanglingVertex x} := by
  simp [deleteDangling]

theorem deleteDangling_isLink {e : β} {x y : α} :
    G.deleteDangling.IsLink e x y ↔ G.IsLink e x y ∧ ¬ G.IsDanglingEdge e ∧
      ¬ G.IsDanglingVertex x ∧ ¬ G.IsDanglingVertex y := by
  simp [deleteDangling, and_assoc]

/-- In a connected graph a dangling edge is a bridge: deleting it disconnects the graph. -/
theorem IsDanglingEdge.isBridge [Finite V(G)] (hG : G.Connected) (h : G.IsDanglingEdge e) :
    G.IsBridge e := by
  by_contra hb
  have h2 := h.2.1
  rw [componentCount_deleteEdges_of_not_isBridge hb, componentCount_eq_one_iff.mpr hG] at h2
  omega

/-- If every other edge at `x` is a bridge, so is the edge `e₀ = xz`: a cycle through `e₀` would
leave `x` along a second edge. -/
theorem isBridge_of_forall_inc_isBridge {e₀ : β} {x z : α} (h : G.IsLink e₀ x z) (hxz : x ≠ z)
    (hf : ∀ f, G.Inc f x → f ≠ e₀ → G.IsBridge f) : G.IsBridge e₀ := by
  classical
  rw [h.isBridge_iff_not_reachable_deleteEdges]
  intro hr
  obtain ⟨-, p, hp⟩ := reachable_deleteEdges_iff_exists_walk.mp hr
  have hq : ∀ e ∈ p.bypass.edges, e ∉ ({e₀} : Set β) :=
    fun e he ↦ hp e (p.edges_bypass_subset_edges he)
  have hpath := p.bypass_isPath
  generalize p.bypass = q at hq hpath
  cases q with
  | nil => exact hxz rfl
  | cons f hl q =>
    have htr := hpath.isTrail
    rw [Walk.isTrail_cons] at htr
    have hfe : f ≠ e₀ := by simpa using hq f (by simp)
    have hw := (hl.symm.isBridge_iff_forall_walk_mem_edges).mp (hf f hl.inc_left hfe)
      (q.append (Walk.cons e₀ h.symm Walk.nil))
    rw [Walk.edges_append, Walk.edges_cons, Walk.edges_nil, List.mem_append,
      List.mem_singleton] at hw
    exact hw.elim htr.2 hfe

/-- A walk that starts in a closed subgraph stays in it: all its edges are edges of `H`. -/
theorem IsClosedSubgraph.mem_edgeSet_of_mem_edges {H : Graph α β} (hHG : H ≤c G) {x y : α}
    (p : G.Walk x y) : x ∈ V(H) → ∀ e ∈ p.edges, e ∈ E(H) := by
  induction p with
  | nil => simp
  | cons e h q ih =>
    intro hx f hf
    rw [Walk.edges_cons, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact hHG.closed h.inc_left hx
    · exact ih ((hHG.mem_iff_of_isLink h).mp hx) f hf

/-- In a connected graph, if every edge at `x` other than `e₀ = xz` is dangling, then `e₀` is
dangling too. If neither side of `G - e₀` were a tree, there would be a cycle on the `x`-side, in
the far side of a dangling edge `f₁` at `x`, and a cycle on the `z`-side, in the near side of `f₁`;
then neither side of `G - f₁` is a tree. -/
theorem isDanglingEdge_of_forall_inc_isDanglingEdge [Finite V(G)] (hG : G.Connected) {e₀ : β}
    {x z : α} (h : G.IsLink e₀ x z) (hxz : x ≠ z)
    (hd : ∀ f, G.Inc f x → f ≠ e₀ → G.IsDanglingEdge f) : G.IsDanglingEdge e₀ := by
  classical
  have hbr : ∀ f, G.Inc f x → f ≠ e₀ → G.IsBridge f := fun f hf hne ↦ (hd f hf hne).isBridge hG
  have hb := isBridge_of_forall_inc_isBridge h hxz hbr
  refine ⟨h.edge_mem, by rw [hb.componentCount_deleteEdges, componentCount_eq_one_iff.mpr hG],
    ?_⟩
  have hx0 : x ∈ V(G.deleteEdges {e₀}) := h.left_mem
  have hz0 : z ∈ V(G.deleteEdges {e₀}) := h.right_mem
  by_contra hno
  push Not at hno
  -- Every component of `G - e₀` carries a cycle of `G`.
  have hcyc : ∀ C : (G.deleteEdges {e₀}).ConnectedComponent, ∃ (u : α) (c : G.Walk u u),
      c.IsCycle ∧ u ∈ V(C.val) ∧ ∀ e ∈ c.edges, e ∈ E(C.val) := by
    intro C
    have hnf : ¬ C.val.IsForest := fun hf ↦ hno C ⟨C.prop.connected, hf⟩
    simp only [isForest_def, not_forall, not_not] at hnf
    obtain ⟨u, c, hc⟩ := hnf
    have hle : C.val ≤ G := C.prop.le.trans deleteEdges_le
    refine ⟨u, c.mapLe hle, hc.mapLe hle, ?_, fun e he ↦ ?_⟩
    · cases c with
      | nil => exact absurd (Walk.Nil.nil) hc.not_nil
      | cons e h' _ => exact h'.left_mem
    · rw [Walk.edges_mapLe_eq_edges] at he
      exact c.edges_subset_edgeSet he
  obtain ⟨u, cR, hcR, huR, hcRE⟩ := hcyc ((G.deleteEdges {e₀}).connectedComponentOf x hx0)
  obtain ⟨w, cZ, hcZ, hwZ, hcZE⟩ := hcyc ((G.deleteEdges {e₀}).connectedComponentOf z hz0)
  set R := (G.deleteEdges {e₀}).connectedComponentOf x hx0
  set Z := (G.deleteEdges {e₀}).connectedComponentOf z hz0
  have hne₀ : ∀ C : (G.deleteEdges {e₀}).ConnectedComponent, ∀ e ∈ E(C.val), e ≠ e₀ :=
    fun C e he ↦ by
      have := IsSubgraph.edgeSet_mono C.prop.le he
      simp only [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at this
      exact this.2
  -- The cycle `cR` meets no edge at `x`.
  have hxR : ∀ e ∈ cR.edges, ¬ G.Inc e x := fun e he hi ↦
    (hbr e hi (hne₀ R e (hcRE e he))).notMem_edges_of_isCycle hcR he
  have hux : u ≠ x := by
    rintro rfl
    cases cR with
    | nil => exact hcR.not_nil Walk.Nil.nil
    | cons e h' _ => exact hxR e (by simp) h'.inc_left
  -- A path from `x` to `u` avoiding `e₀` starts with a dangling edge `f₁ = x y₁`.
  have hxu := (mem_vertexSet_connectedComponentOf_iff hx0).mp huR
  obtain ⟨-, p, hp⟩ := reachable_deleteEdges_iff_exists_walk.mp hxu
  have hq : ∀ e ∈ p.bypass.edges, e ∉ ({e₀} : Set β) :=
    fun e he ↦ hp e (p.edges_bypass_subset_edges he)
  have hpath := p.bypass_isPath
  generalize p.bypass = q at hq hpath
  cases q with
  | nil => exact hux rfl
  | cons f₁ hl q =>
  have htr := hpath.isTrail
  rw [Walk.isTrail_cons] at htr
  have hf₁ : f₁ ≠ e₀ := by simpa using hq f₁ (by simp)
  obtain ⟨K, hK⟩ := (hd f₁ hl.inc_left hf₁).2.2
  -- A cycle of `G` avoiding `f₁` and starting in `K` contradicts `K` being a tree.
  have key : ∀ (a : α) (c : G.Walk a a), c.IsCycle → a ∈ V(K.val) → (∀ e ∈ c.edges, e ≠ f₁) →
      False := by
    intro a c hc ha hcf
    have hE : ∀ e, e ∈ c.edges → e ∈ E(G.deleteEdges {f₁}) := fun e he ↦ by
      simp [c.edges_subset_edgeSet he, hcf e he]
    have hc₁ := (Walk.isCycle_transfer deleteEdges_le c hE).mpr hc
    have hK₁ : ∀ e, e ∈ (c.transfer deleteEdges_le hE).edges → e ∈ E(K.val) :=
      fun e he ↦ K.prop.isClosedSubgraph.mem_edgeSet_of_mem_edges _ ha e he
    exact isForest_def.mp hK.2 _ ((Walk.isCycle_transfer K.prop.le _ hK₁).mpr hc₁)
  obtain ⟨k, hk⟩ := K.prop.connected.nonempty
  have hk' : k ∈ V(G) := IsSubgraph.vertexSet_mono (K.prop.le.trans deleteEdges_le) hk
  -- `f₁` is not an edge of the `z`-side `Z`, whose vertices avoid `x`.
  have fz : f₁ ∉ E(Z.val) := fun hfZ ↦ by
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet hfZ
    have habG : G.IsLink f₁ a b := IsLink.mono (Z.prop.le.trans deleteEdges_le) hab
    have hxZ : x ∈ V(Z.val) := by
      rcases hl.inc_left.eq_or_eq_of_isLink habG with h1 | h1
      · exact h1 ▸ hab.left_mem
      · exact h1 ▸ hab.right_mem
    exact hb.not_reachable_deleteEdges h ((mem_vertexSet_connectedComponentOf_iff hz0).mp hxZ).symm
  -- The `z`-side cycle starts at a vertex reachable from `x` without `f₁`.
  have hw1 : (G.deleteEdges {f₁}).Reachable x w := by
    obtain ⟨-, ⟨pz⟩⟩ := reachable_def.mp ((mem_vertexSet_connectedComponentOf_iff hz0).mp hwZ)
    have hpzE := Z.prop.isClosedSubgraph.mem_edgeSet_of_mem_edges pz
      (mem_vertexSet_connectedComponentOf_self hz0)
    have hzw : (G.deleteEdges {f₁}).Reachable z w :=
      reachable_deleteEdges_iff_exists_walk.mpr ⟨h.right_mem, pz.mapLe deleteEdges_le,
        fun e he hef ↦ fz (by
          rw [Walk.edges_mapLe_eq_edges] at he
          rw [Set.mem_singleton_iff] at hef
          exact hef ▸ hpzE e he)⟩
    have hxz : (G.deleteEdges {f₁}).IsLink e₀ x z := by
      simp only [deleteEdges_isLink, Set.mem_singleton_iff]
      exact ⟨h, Ne.symm hf₁⟩
    exact Reachable.trans hxz.reachable hzw
  -- The `x`-side cycle starts at a vertex reachable from `y₁` without `f₁`.
  have hu1 : (G.deleteEdges {f₁}).Reachable _ u :=
    reachable_deleteEdges_iff_exists_walk.mpr ⟨hl.right_mem, q, fun e he hef ↦ htr.2 (by
      rw [Set.mem_singleton_iff] at hef
      exact hef ▸ he)⟩
  rcases hl.reachable_deleteEdges_or_reachable_deleteEdges_or (hG.reachable hk' hl.left_mem) with
    hkx | hkx | hky
  · -- Case: `K` is the `x`-side of `G - f₁`; it contains the cycle `cZ`.
    exact key w cZ hcZ (K.prop.isClosedSubgraph.mem_vertexSet_of_reachable hk
      (Reachable.trans hkx hw1)) fun e he hef ↦ fz (hef ▸ hcZE e he)
  · exact key w cZ hcZ (K.prop.isClosedSubgraph.mem_vertexSet_of_reachable hk
      (Reachable.trans hkx hw1)) fun e he hef ↦ fz (hef ▸ hcZE e he)
  · -- Case: `K` is the `y₁`-side of `G - f₁`; it contains the cycle `cR`.
    exact key u cR hcR (K.prop.isClosedSubgraph.mem_vertexSet_of_reachable hk
      (Reachable.trans hky hu1)) fun e he hef ↦ hxR e he (hef ▸ hl.inc_left)

/-- In a connected graph a vertex that is not dangling has non-dangling valency at least 2: a
vertex with exactly one non-dangling edge would make that edge dangling
(`isDanglingEdge_of_forall_inc_isDanglingEdge`). So `G̃` has no vertex of valency 1. -/
theorem two_le_ndDegree_of_not_isDanglingVertex [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hG : G.Connected) {x : α} (hx : x ∈ V(G)) (hnd : ¬ G.IsDanglingVertex x) :
    2 ≤ G.ndDegree x := by
  obtain ⟨e₀, he₀, hnd₀⟩ : ∃ e₀, G.Inc e₀ x ∧ ¬ G.IsDanglingEdge e₀ := by
    by_contra hc
    push Not at hc
    exact hnd ⟨hx, hc⟩
  have hmem : ∀ f, G.Inc f x → ¬ G.IsDanglingEdge f → f ∈ G.deleteDangling.incidenceSet x :=
    fun f ⟨y, hl⟩ hnf ↦ ⟨y, deleteDangling_isLink.mpr ⟨hl, hnf, fun hxd ↦ hnf (hxd.2 f hl.inc_left),
      fun hyd ↦ hnf (hyd.2 f hl.inc_right)⟩⟩
  by_contra hlt
  have hle : (G.deleteDangling.incidenceSet x).ncard ≤ 1 := by
    rw [← incidenceCount_def]
    exact Nat.le_of_lt_succ (Nat.lt_of_not_le hlt)
  have hfin : (G.deleteDangling.incidenceSet x).Finite :=
    (Set.toFinite E(G)).subset fun e (he : G.deleteDangling.Inc e x) ↦ by
      obtain ⟨_, hy⟩ := he
      exact (deleteDangling_isLink.mp hy).1.edge_mem
  rw [Set.ncard_le_one hfin] at hle
  obtain ⟨z, hz⟩ := he₀
  refine hnd₀ (isDanglingEdge_of_forall_inc_isDanglingEdge hG hz hz.ne fun f hf hne ↦ ?_)
  by_contra hnf
  exact hne (hle f (hmem f hf hnf) e₀ (hmem e₀ hz.inc_left hnd₀))

instance [G.Loopless] : G.deleteDangling.Loopless :=
  ⟨fun e x hl ↦ Loopless.not_isLoopAt e x (deleteDangling_isLink.mp hl).1⟩

/-- `G̃` has at most the incidences of `G`. -/
theorem incidenceSet_deleteDangling_subset (x : α) :
    G.deleteDangling.incidenceSet x ⊆ G.incidenceSet x := fun _ ⟨y, hy⟩ ↦
  ⟨y, (deleteDangling_isLink.mp hy).1⟩

/-- An end of an edge of `G̃` is not dangling. -/
theorem not_isDanglingVertex_of_inc {e : β} {x : α} (he : e ∈ E(G.deleteDangling))
    (hi : G.Inc e x) : ¬ G.IsDanglingVertex x := by
  obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet he
  exact fun hx ↦ (deleteDangling_isLink.mp hab).2.1 (hx.2 e hi)

/-- A non-dangling edge of `G` at `x` is an edge of `G̃` at `x`. -/
theorem Inc.deleteDangling {e : β} {x : α} (h : G.Inc e x) (he : ¬ G.IsDanglingEdge e) :
    G.deleteDangling.Inc e x := by
  obtain ⟨y, hy⟩ := h
  exact ⟨y, deleteDangling_isLink.mpr ⟨hy, he, fun hx ↦ he (hx.2 e hy.inc_left),
    fun hy' ↦ he (hy'.2 e hy.inc_right)⟩⟩

/-- An edge of `G̃` is not dangling. -/
theorem not_isDanglingEdge_of_mem {e : β} (he : e ∈ E(G.deleteDangling)) :
    ¬ G.IsDanglingEdge e := by
  obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet he
  exact (deleteDangling_isLink.mp hab).2.1

/-- In a connected graph, a non-dangling divalent vertex has both its edges in `G̃`, so it is
divalent in `G̃`. -/
theorem deleteDangling_incidenceSet_eq_of_degree_eq_two [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hG : G.Connected) {x : α} (hx : x ∈ V(G)) (hnd : ¬ G.IsDanglingVertex x)
    (hdeg : G.degree x = 2) :
    G.deleteDangling.incidenceSet x = G.incidenceSet x ∧ G.deleteDangling.degree x = 2 := by
  have hfin : (G.incidenceSet x).Finite :=
    (Set.toFinite E(G)).subset fun _ he ↦ Inc.edge_mem he
  have h2 : (G.incidenceSet x).ncard = 2 := by
    rw [← incidenceCount_def, ← degree_eq_incidenceCount, hdeg]
  have hEq : G.deleteDangling.incidenceSet x = G.incidenceSet x := by
    refine Set.eq_of_subset_of_ncard_le (G.incidenceSet_deleteDangling_subset x) ?_ hfin
    have h3 := two_le_ndDegree_of_not_isDanglingVertex hG hx hnd
    rw [ndDegree, incidenceCount_def] at h3
    omega
  exact ⟨hEq, by rw [degree_eq_incidenceCount, incidenceCount_def, hEq, h2]⟩

/-- The tree side of a dangling edge `e` of a connected graph: `e` joins `c` and `z`, the
component `K` of `G - e` containing `c` is a tree, and `z` is not in `K`. -/
theorem IsDanglingEdge.exists_isTree [Finite V(G)] (hG : G.Connected) {e : β}
    (he : G.IsDanglingEdge e) :
    ∃ (c z : α) (K : (G.deleteEdges {e}).ConnectedComponent), G.IsLink e c z ∧ K.val.IsTree ∧
      c ∈ V(K.val) ∧ z ∉ V(K.val) := by
  obtain ⟨x, z, h⟩ := exists_isLink_of_mem_edgeSet he.1
  have hb := he.isBridge hG
  obtain ⟨K, hK⟩ := he.2.2
  obtain ⟨k, hk⟩ := K.prop.connected.nonempty
  have hk' : k ∈ V(G) := IsSubgraph.vertexSet_mono (K.prop.le.trans deleteEdges_le) hk
  have hcl := K.prop.isClosedSubgraph
  have hnot : ¬ (x ∈ V(K.val) ∧ z ∈ V(K.val)) := fun ⟨hx, hz⟩ ↦ by
    obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (K.prop.connected.reachable hx hz)
    exact hb.not_reachable_deleteEdges h
      (reachable_def.mpr ⟨IsSubgraph.vertexSet_mono K.prop.le hx, ⟨p.mapLe K.prop.le⟩⟩)
  rcases h.reachable_deleteEdges_or_reachable_deleteEdges_or (hG.reachable hk' h.left_mem) with
    h1 | h1 | h1
  · have hx := hcl.mem_vertexSet_of_reachable hk h1
    exact ⟨x, z, K, h, hK, hx, fun hz ↦ hnot ⟨hx, hz⟩⟩
  · have hx := hcl.mem_vertexSet_of_reachable hk h1
    exact ⟨x, z, K, h, hK, hx, fun hz ↦ hnot ⟨hx, hz⟩⟩
  · have hz := hcl.mem_vertexSet_of_reachable hk h1
    exact ⟨z, x, K, h.symm, hK, hz, fun hx ↦ hnot ⟨hx, hz⟩⟩

/-- A cycle of `G` that avoids `e` and starts in a component `K` of `G - e` is a cycle of `K`; so
if `K` is a tree there is none. -/
theorem not_isCycle_of_mem_isTree {e : β} {K : (G.deleteEdges {e}).ConnectedComponent}
    (hK : K.val.IsTree) {u : α} {q : G.Walk u u} (hq : q.IsCycle) (hu : u ∈ V(K.val))
    (hqe : ∀ g ∈ q.edges, g ≠ e) : False := by
  have hE : ∀ g, g ∈ q.edges → g ∈ E(G.deleteEdges {e}) := fun g hg ↦ by
    simp [q.edges_subset_edgeSet hg, hqe g hg]
  have hq' := (Walk.isCycle_transfer deleteEdges_le q hE).mpr hq
  have hK' : ∀ g, g ∈ (q.transfer deleteEdges_le hE).edges → g ∈ E(K.val) :=
    fun g hg ↦ K.prop.isClosedSubgraph.mem_edgeSet_of_mem_edges _ hu g hg
  exact isForest_def.mp hK.2 _ ((Walk.isCycle_transfer K.prop.le _ hK').mpr hq')

/-- Let `e = cz` and let `K` be a component of `G - e` that is a tree. If `w ∈ K` and the component
`D` of `w` in `G - f` does not contain `c`, then `D` is a tree inside `K`. -/
theorem isTree_connectedComponentOf_deleteEdges {e f : β} {c z : α}
    {K : (G.deleteEdges {e}).ConnectedComponent} (h : G.IsLink e c z) (hK : K.val.IsTree)
    {w : α} (hwK : w ∈ V(K.val)) (hw : w ∈ V(G.deleteEdges {f}))
    (hcD : c ∉ V(((G.deleteEdges {f}).connectedComponentOf w hw).val)) :
    ((G.deleteEdges {f}).connectedComponentOf w hw).val.IsTree ∧
      V(((G.deleteEdges {f}).connectedComponentOf w hw).val) ⊆ V(K.val) := by
  set D := (G.deleteEdges {f}).connectedComponentOf w hw
  have hDle : D.val ≤ G := D.prop.le.trans deleteEdges_le
  have heD : e ∉ E(D.val) := fun heD ↦ by
    obtain ⟨a', b', hl⟩ := exists_isLink_of_mem_edgeSet heD
    have hlG : G.IsLink e a' b' := IsLink.mono hDle hl
    rcases h.inc_left.eq_or_eq_of_isLink hlG with h1 | h1
    · exact hcD (h1 ▸ hl.left_mem)
    · exact hcD (h1 ▸ hl.right_mem)
  -- A vertex `u` of `D` is joined to `w` inside `D`, avoiding `e`, so `u` is in `K`.
  have hsub : V(D.val) ⊆ V(K.val) := fun u huD ↦ by
    obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp
      (D.prop.connected.reachable (mem_vertexSet_connectedComponentOf_self hw) huD)
    have hpE : ∀ g, g ∈ (p.mapLe hDle).edges → g ∈ E(G.deleteEdges {e}) := fun g hg ↦ by
      rw [Walk.edges_mapLe_eq_edges] at hg
      have hgD := p.edges_subset_edgeSet hg
      simp only [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨IsSubgraph.edgeSet_mono hDle hgD, fun hge ↦ heD (hge ▸ hgD)⟩
    exact K.prop.isClosedSubgraph.mem_vertexSet_of_reachable hwK (reachable_def.mpr
      ⟨IsSubgraph.vertexSet_mono K.prop.le hwK, ⟨(p.mapLe hDle).transfer deleteEdges_le hpE⟩⟩)
  refine ⟨⟨D.prop.connected, isForest_def.mpr fun u q hq ↦ ?_⟩, hsub⟩
  have huD : u ∈ V(D.val) := by
    cases q with
    | nil => exact absurd Walk.Nil.nil hq.not_nil
    | cons g h' _ => exact h'.left_mem
  exact not_isCycle_of_mem_isTree hK (hq.mapLe hDle) (hsub huD) fun g hg hge ↦ by
    rw [Walk.edges_mapLe_eq_edges] at hg
    exact heD (hge ▸ q.edges_subset_edgeSet hg)

/-- If `e = cz` is a bridge and `K` is a component of `G - e` that is a tree, every edge of `K` is
dangling: it is a bridge of `G`, and its side away from `c` is a tree. -/
theorem isDanglingEdge_of_mem_edgeSet_isTree [Finite V(G)] (hG : G.Connected) {e : β} {c z : α}
    {K : (G.deleteEdges {e}).ConnectedComponent} (hb : G.IsBridge e) (h : G.IsLink e c z)
    (hK : K.val.IsTree) {f : β} (hf : f ∈ E(K.val)) :
    G.IsDanglingEdge f := by
  classical
  have hcl := K.prop.isClosedSubgraph
  have hleK : K.val ≤ G.deleteEdges {e} := K.prop.le
  have hle : K.val ≤ G := hleK.trans deleteEdges_le
  have hfG : f ∈ E(G) := IsSubgraph.edgeSet_mono hle hf
  obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet hf
  have habG : G.IsLink f a b := IsLink.mono hle hab
  -- `f` is a bridge of `G`: a cycle through `f` avoids the bridge `e` and starts in `K`.
  have hbf : G.IsBridge f := by
    rw [isBridge_iff_forall_cycle_notMem hfG]
    intro u q hq hfq
    have hqe : ∀ g ∈ q.edges, g ≠ e := fun g hg hge ↦ hb.notMem_edges_of_isCycle hq (hge ▸ hg)
    have hE : ∀ g, g ∈ q.edges → g ∈ E(G.deleteEdges {e}) := fun g hg ↦ by
      simp [q.edges_subset_edgeSet hg, hqe g hg]
    have ha : a ∈ (q.transfer deleteEdges_le hE).support := by
      rw [Walk.support_transfer]
      exact q.mem_support_of_isLink_of_mem_edges habG hfq
    have hua : (G.deleteEdges {e}).Reachable u a := by
      refine reachable_def.mpr ⟨?_, ⟨(q.transfer deleteEdges_le hE).takeUntil a ha⟩⟩
      cases hq' : q.transfer deleteEdges_le hE with
      | nil => exact absurd ((Walk.isCycle_transfer deleteEdges_le q hE).mpr hq) (hq' ▸ fun h ↦
          h.not_nil Walk.Nil.nil)
      | cons g h' _ => exact h'.left_mem
    exact not_isCycle_of_mem_isTree hK hq (hcl.mem_vertexSet_of_reachable hab.left_mem hua.symm)
      hqe
  refine ⟨hfG, by rw [hbf.componentCount_deleteEdges, componentCount_eq_one_iff.mpr hG], ?_⟩
  -- The side of `G - f` without `c` is a tree.
  have haf : a ∈ V(G.deleteEdges {f}) := habG.left_mem
  have hbf' : b ∈ V(G.deleteEdges {f}) := habG.right_mem
  have hnab : ¬ (c ∈ V(((G.deleteEdges {f}).connectedComponentOf a haf).val) ∧
      c ∈ V(((G.deleteEdges {f}).connectedComponentOf b hbf').val)) := fun ⟨h1, h2⟩ ↦
    hbf.not_reachable_deleteEdges habG (((mem_vertexSet_connectedComponentOf_iff haf).mp h1).trans
      ((mem_vertexSet_connectedComponentOf_iff hbf').mp h2).symm)
  by_cases hcb : c ∈ V(((G.deleteEdges {f}).connectedComponentOf b hbf').val)
  · exact ⟨_, (isTree_connectedComponentOf_deleteEdges h hK hab.left_mem haf
      fun h1 ↦ hnab ⟨h1, hcb⟩).1⟩
  · exact ⟨_, (isTree_connectedComponentOf_deleteEdges h hK hab.right_mem hbf' hcb).1⟩

/-- Let `e = cz` be a bridge, and let the component `K` of `G - e` at `c` be a tree. Every other
edge `f = cy` at `c` is dangling, and the component of `y` in `G - f` is a tree inside `K - c`.
This is the step of the induction in DV19, Lemma 53. -/
theorem exists_isTree_of_isLink_of_isTree [Finite V(G)] (hG : G.Connected) {e f : β} {c z y : α}
    {K : (G.deleteEdges {e}).ConnectedComponent} (hb : G.IsBridge e) (h : G.IsLink e c z)
    (hK : K.val.IsTree) (hc : c ∈ V(K.val)) (hf : G.IsLink f c y) (hfe : f ≠ e) :
    G.IsDanglingEdge f ∧ ∃ D : (G.deleteEdges {f}).ConnectedComponent,
      D.val.IsTree ∧ y ∈ V(D.val) ∧ V(D.val) ⊆ V(K.val) \ {c} := by
  have hf' : (G.deleteEdges {e}).IsLink f c y := by
    simp only [deleteEdges_isLink, Set.mem_singleton_iff]
    exact ⟨hf, hfe⟩
  have hfK : f ∈ E(K.val) := K.prop.isClosedSubgraph.closed hf'.inc_left hc
  have hd := isDanglingEdge_of_mem_edgeSet_isTree hG hb h hK hfK
  have hyK : y ∈ V(K.val) := (K.prop.isClosedSubgraph.mem_iff_of_isLink hf').mp hc
  have hy : y ∈ V(G.deleteEdges {f}) := hf.right_mem
  have hcD : c ∉ V(((G.deleteEdges {f}).connectedComponentOf y hy).val) := fun hcD ↦
    (hd.isBridge hG).not_reachable_deleteEdges hf
      ((mem_vertexSet_connectedComponentOf_iff hy).mp hcD).symm
  obtain ⟨hD, hDK⟩ := isTree_connectedComponentOf_deleteEdges h hK hyK hy hcD
  exact ⟨hd, _, hD, mem_vertexSet_connectedComponentOf_self hy,
    fun u hu ↦ ⟨hDK hu, fun huc ↦ hcD (Set.mem_singleton_iff.mp huc ▸ hu)⟩⟩

/-- If `e` is dangling and `K` is a component of `G - e` that is a tree, every vertex of `K` is
dangling. -/
theorem isDanglingVertex_of_mem_vertexSet_isTree [Finite V(G)] (hG : G.Connected) {e : β}
    {c z : α} {K : (G.deleteEdges {e}).ConnectedComponent} (he : G.IsDanglingEdge e)
    (h : G.IsLink e c z) (hK : K.val.IsTree) {x : α} (hx : x ∈ V(K.val)) :
    G.IsDanglingVertex x := by
  refine ⟨IsSubgraph.vertexSet_mono (K.prop.le.trans deleteEdges_le) hx, fun g hg ↦ ?_⟩
  by_cases hge : g = e
  · exact hge ▸ he
  · obtain ⟨y, hy⟩ := hg
    have hi : (G.deleteEdges {e}).Inc g x :=
      ⟨y, by simp only [deleteEdges_isLink, Set.mem_singleton_iff]; exact ⟨hy, hge⟩⟩
    exact isDanglingEdge_of_mem_edgeSet_isTree hG (he.isBridge hG) h hK
      (K.prop.isClosedSubgraph.closed hi hx)


/-- An edge `e` whose end `x` meets no other edge is dangling, in a connected graph: deleting `e`
leaves `x` alone, as a component that is a tree. -/
theorem isDanglingEdge_of_forall_inc_eq [Finite V(G)] (hG : G.Connected) {e : β} {x y : α}
    (h : G.IsLink e x y) (hxy : x ≠ y) (hx : ∀ f, G.Inc f x → f = e) : G.IsDanglingEdge e := by
  have hc : noEdge {x} β ≤c G.deleteEdges {e} := by
    refine ⟨⟨noEdge_le_iff.mpr (by simpa using h.left_mem), fun f u w hl hu _ ↦ ?_⟩,
      fun f u hi hu ↦ ?_⟩
    · have hu : u = x := hu
      subst hu
      exact absurd (hx f hl.1.inc_left) (by simpa using hl.2)
    · have hu : u = x := hu
      subst hu
      rw [deleteEdges_inc] at hi
      exact absurd (hx f hi.1) (by simpa using hi.2)
  have hcomp : (noEdge {x} β).IsConnectedComponentOf (G.deleteEdges {e}) := by
    refine isConnectedComponentOf_iff.mpr ⟨hc, ⟨x, rfl⟩, fun K _ hne hle ↦ ?_⟩
    refine Graph.ext ((hne.subset_singleton_iff).mp (by simpa using hle.vertexSet_mono))
      fun f u w ↦ ⟨fun hl ↦ IsLink.mono hle hl, fun hl ↦ by simp at hl⟩
  have hb : G.IsBridge e := isBridge_iff_exists_not_reachable_deleteEdges.mpr
    ⟨x, y, h, fun hr ↦ hxy (hc.mem_vertexSet_of_reachable (x := x) rfl hr).symm⟩
  refine ⟨h.edge_mem, ?_, ⟨_, hcomp⟩, hcomp.connected, isForest_noEdge _⟩
  rw [hb.componentCount_deleteEdges, componentCount_eq_one_iff.mpr hG]

/-- In a connected loopless graph, a vertex that is not dangling has valency at least 2: a vertex
of valency 1 is the end of a dangling edge, and one of valency 0 is dangling vacuously. -/
theorem two_le_degree_of_not_isDanglingVertex [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hG : G.Connected) {x : α} (hx : x ∈ V(G)) (hnd : ¬ G.IsDanglingVertex x) :
    2 ≤ G.degree x := by
  by_contra hlt
  have hle : (G.incidenceSet x).ncard ≤ 1 := by
    rw [← incidenceCount_def, ← degree_eq_incidenceCount]
    omega
  rw [Set.ncard_le_one ((Set.toFinite E(G)).subset fun _ he ↦ Inc.edge_mem he)] at hle
  refine hnd ⟨hx, fun f hf ↦ ?_⟩
  obtain ⟨y, hl⟩ := hf
  exact isDanglingEdge_of_forall_inc_eq hG hl hl.ne fun g hg ↦ hle g hg f hl.inc_left

/-- A dangling vertex has no non-dangling edges. -/
theorem ndDegree_eq_zero_of_isDanglingVertex {x : α} (hx : G.IsDanglingVertex x) :
    G.ndDegree x = 0 := by
  have hinc : G.deleteDangling.incidenceSet x = ∅ :=
    Set.eq_empty_of_forall_notMem fun e he ↦ by
      have hmem := he.vertex_mem
      rw [vertexSet_deleteDangling] at hmem
      exact hmem.2 hx
  rw [ndDegree, incidenceCount_def, hinc, Set.ncard_empty]

/-- A connected finite graph has genus at least `0`. -/
theorem Connected.genus_nonneg [Finite V(G)] [Finite E(G)] (hG : G.Connected) : 0 ≤ G.genus := by
  have h := G.ncard_vertexSet_le_componentCount_add
  rw [componentCount_eq_one_iff.mpr hG] at h
  rw [genus_def]
  omega

/-- Every edge of a finite tree is dangling: it is a bridge, and each component of `G - e` is
connected and a forest. -/
theorem IsTree.isDanglingEdge [Finite V(G)] (hG : G.IsTree) {e : β} (he : e ∈ E(G)) :
    G.IsDanglingEdge e := by
  obtain ⟨hc, hf⟩ := (isTree_iff G).mp hG
  refine ⟨he, ?_, ?_⟩
  · rw [(hf.isBridge he).componentCount_deleteEdges, componentCount_eq_one_iff.mpr hc]
  · obtain ⟨x, hx⟩ := hc.nonempty
    let C := (G.deleteEdges {e}).connectedComponentOf x (by simpa using hx)
    exact ⟨C, (isTree_iff _).mpr ⟨C.prop.connected,
      hf.anti ((isConnectedComponentOf_iff.mp C.prop).1.le.trans deleteEdges_le)⟩⟩

/-- Every vertex of a finite tree is dangling. -/
theorem IsTree.isDanglingVertex [Finite V(G)] (hG : G.IsTree) {x : α} (hx : x ∈ V(G)) :
    G.IsDanglingVertex x :=
  ⟨hx, fun _ he ↦ hG.isDanglingEdge he.edge_mem⟩

end Graph

/-! ### Sanity examples -/

section Examples

open Graph

/-- A single edge between two vertices is dangling: deleting it leaves two isolated vertices,
which are trees. -/
example : (banana (0 : ℕ) 1 ({0} : Set ℕ)).IsDanglingEdge 0 := by
  have : Finite V(banana (0 : ℕ) 1 ({0} : Set ℕ)) := by
    simp only [vertexSet_banana]
    infer_instance
  refine ⟨by simp, ?_, ?_⟩
  · rw [(isBridge_banana_singleton (by decide) 0).componentCount_deleteEdges,
      componentCount_banana (by simp)]
  · let C := ((banana (0 : ℕ) 1 ({0} : Set ℕ)).deleteEdges {0}).connectedComponentOf 0 (by simp)
    exact ⟨C, C.prop.connected, IsForest.anti (C.prop.le.trans deleteEdges_le)
      (isForest_banana_singleton (by decide) 0)⟩

/-- An edge of the theta graph (three parallel edges) is not dangling: deleting it leaves a
connected graph. -/
example : ¬ (banana (0 : ℕ) 1 ({0, 1, 2} : Set ℕ)).IsDanglingEdge 0 := by
  rintro ⟨-, h, -⟩
  rw [componentCount_deleteEdges_of_not_isBridge (not_isBridge_banana (f := 1) (by simp)
    (by decide)), componentCount_banana (by simp)] at h
  exact absurd h (by decide)

/-- A loop is never dangling: deleting it does not disconnect. -/
example : ¬ (bouquet (0 : ℕ) ({0} : Set ℕ)).IsDanglingEdge 0 := by
  rintro ⟨-, h, -⟩
  have hl : (bouquet (0 : ℕ) ({0} : Set ℕ)).IsLoopAt 0 0 := by simp
  rw [componentCount_deleteEdges_of_not_isBridge hl.not_isBridge,
    componentCount_eq_one_of_vertexSet_eq_singleton (x := 0) (by simp)] at h
  exact absurd h (by decide)

end Examples
