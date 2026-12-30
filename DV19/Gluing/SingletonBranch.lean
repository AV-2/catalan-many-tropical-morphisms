/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Gluing.Relabel
public import DV19.Morphism.Local

/-!
# Dangling sheets are singletons beyond a dangling edge

DV19, §6.7, used for the uniqueness of the members of `P*(M₀)` (Lemma 83, the U rows). Let `M` be
a gluing datum whose DT-morphism satisfies dangling-no-glue (Def. 48), let `t = wy` be an edge of
the base tree and `k` a sheet such that the edge `[t, k]` of `W/∼` is dangling while the vertex
`[w, k]` is not. The tree side of `[t, k]` is then the side of `[y, k]`; every vertex of it is
dangling, so it has index 1, and the walk from `y` lifts along sheet `k`. Hence the class of `k`
is `{k}` at every vertex beyond `t` (`DV19.GluingDatum.setOf_vertexRel_eq_singleton`) and at every
edge with an end beyond `t`, `t` included (`DV19.GluingDatum.setOf_edgeRel_eq_singleton`).

So a permutation of the sheets that moves only such sheets keeps every relation beyond `t`
(`DV19.GluingDatum.comap_vertexRel_eq_of_beyond`, `DV19.GluingDatum.comap_edgeRel_eq_of_beyond`;
for one setoid, `DV19.Setoid.comap_eq_self_of_singleton`): beyond a dangling edge the sheets can
be matched freely. This is how two members with the same local data are matched in the U rows of
Lemma 83 (gluing-level architecture).

`DV19.GluingDatum.Iso.ofPerms` builds an isomorphism over the identity of the tree from such
sheet permutations, one per cell.

Not in Mathlib or Tau Ceti (gluing datums are DV19's, Gluing/Basic).
-/

@[expose] public section

open Graph

namespace DV19

/-- If every point that `π` moves is alone in its class, then `π` keeps the relation: `r` pulled
back along `π` is `r`. -/
theorem Setoid.comap_eq_self_of_singleton {d : ℕ} (r : Setoid (Fin d)) (π : Equiv.Perm (Fin d))
    (h : ∀ i, π i ≠ i → {j | r i j} = {i}) : r.comap π = r := by
  have hs : ∀ i j, π i ≠ i → (r i j ↔ i = j) := fun i j hi ↦ by
    have := Set.ext_iff.mp (h i hi) j
    simpa [eq_comm] using this
  have hπ : ∀ i, π i ≠ i → π (π i) ≠ π i := fun i hi h' ↦ hi (π.injective h')
  ext a b
  rw [Setoid.comap_rel]
  by_cases ha : π a = a
  · by_cases hb : π b = b
    · rw [ha, hb]
    · rw [r.comm', hs _ _ (hπ b hb), r.comm', hs _ _ hb, π.injective.eq_iff, eq_comm]
  · rw [hs _ _ (hπ a ha), hs _ _ ha, π.injective.eq_iff]

namespace GluingDatum

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] (M : GluingDatum T d)

omit [T.Loopless] in
/-- The tree side of a dangling edge `[t, k]`, `t = wy`, whose end `[w, k]` is not dangling,
contains `[x, k]` for every vertex `x` beyond `t`. -/
theorem exists_isTree_mem_of_isDanglingEdge {t : E(T)} {w y : V(T)}
    (hwy : T.IsLink t.val w.val y.val) {k : Fin d}
    (hd : M.graph.IsDanglingEdge ⟨t, Quotient.mk _ k⟩)
    (hw : ¬ M.graph.IsDanglingVertex ⟨w, Quotient.mk _ k⟩) :
    ∃ K : (M.graph.deleteEdges {⟨t, Quotient.mk _ k⟩}).ConnectedComponent, K.val.IsTree ∧
      ∀ x : V(T), Beyond T t.val y.val x.val → ⟨x, Quotient.mk _ k⟩ ∈ V(K.val) := by
  obtain ⟨c, z, K, hl, hK, hc, -⟩ := hd.exists_isTree M.connected_graph
  have hy : ⟨y, Quotient.mk _ k⟩ ∈ V(K.val) := by
    -- `c` is `[w, k]` or `[y, k]`; the first is not dangling.
    rcases (M.isLink_mk hwy k).eq_and_eq_or_eq_and_eq hl with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact absurd (h1 ▸ isDanglingVertex_of_mem_vertexSet_isTree M.connected_graph hd hl hK hc)
        hw
    · exact h2 ▸ hc
  refine ⟨K, hK, fun x hx ↦ ?_⟩
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hx
  have key : ∀ (a b : α) (p : (T.deleteEdges {t.val}).Walk a b) (ha : a ∈ V(T)) (hb : b ∈ V(T)),
      (⟨⟨a, ha⟩, Quotient.mk _ k⟩ : Σ v : V(T), Quotient (M.vertexRel v)) ∈ V(K.val) →
      (⟨⟨b, hb⟩, Quotient.mk _ k⟩ : Σ v : V(T), Quotient (M.vertexRel v)) ∈ V(K.val) := by
    intro a b p
    induction p with
    | nil => exact fun _ _ h ↦ h
    | cons e h q ih =>
      intro ha hb hmem
      rw [deleteEdges_isLink, Set.mem_singleton_iff] at h
      obtain ⟨hT, het⟩ := h
      refine ih hT.right_mem hb ?_
      have hl' : (M.graph.deleteEdges {⟨t, Quotient.mk _ k⟩}).IsLink
          ⟨⟨e, hT.edge_mem⟩, Quotient.mk _ k⟩ ⟨⟨_, ha⟩, Quotient.mk _ k⟩
          ⟨⟨_, hT.right_mem⟩, Quotient.mk _ k⟩ := by
        rw [deleteEdges_isLink, Set.mem_singleton_iff]
        refine ⟨M.isLink_mk (t := ⟨e, hT.edge_mem⟩) hT k, fun h' ↦ het ?_⟩
        exact congrArg Subtype.val (congrArg Sigma.fst h')
      exact (K.prop.isClosedSubgraph.mem_iff_of_isLink hl').mp hmem
  exact key _ _ p y.prop x.prop hy

/-- DV19, §6.7 (dangling sheets beyond a dangling edge). Let `M` satisfy dangling-no-glue, `t = wy`
an edge of `T` and `k` a sheet with `[t, k]` dangling and `[w, k]` not dangling. Then the class of
`k` is `{k}` at every vertex `x` beyond `t`. -/
theorem setOf_vertexRel_eq_singleton (hdng : M.toDTMorphism.DanglingNoGlue) {t : E(T)}
    {w y : V(T)} (hwy : T.IsLink t.val w.val y.val) {k : Fin d}
    (hd : M.graph.IsDanglingEdge ⟨t, Quotient.mk _ k⟩)
    (hw : ¬ M.graph.IsDanglingVertex ⟨w, Quotient.mk _ k⟩) {x : V(T)}
    (hx : Beyond T t.val y.val x.val) : {j | M.vertexRel x k j} = {k} := by
  obtain ⟨K, hK, hmem⟩ := M.exists_isTree_mem_of_isDanglingEdge hwy hd hw
  obtain ⟨c, z, hl⟩ : ∃ c z, M.graph.IsLink ⟨t, Quotient.mk _ k⟩ c z :=
    ⟨_, _, M.isLink_mk hwy k⟩
  have hdx := isDanglingVertex_of_mem_vertexSet_isTree M.connected_graph hd hl hK (hmem x hx)
  have h1 := hdng.1 ⟨_, M.mem_vertexSet_graph _⟩ hdx
  change M.vertexIndex ⟨_, M.mem_vertexSet_graph _⟩ = 1 at h1
  rw [vertexIndex_mk] at h1
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h1
  have hk : k ∈ {j | M.vertexRel x k j} := (M.vertexRel x).iseqv.refl k
  rw [ha, Set.mem_singleton_iff] at hk
  rw [ha, hk]

/-- As `setOf_vertexRel_eq_singleton`, at every edge `e` with an end `x` beyond `t` (`t`
included): the class of `k` under `∼_e` is `{k}`. -/
theorem setOf_edgeRel_eq_singleton (hdng : M.toDTMorphism.DanglingNoGlue) {t : E(T)}
    {w y : V(T)} (hwy : T.IsLink t.val w.val y.val) {k : Fin d}
    (hd : M.graph.IsDanglingEdge ⟨t, Quotient.mk _ k⟩)
    (hw : ¬ M.graph.IsDanglingVertex ⟨w, Quotient.mk _ k⟩) {e : E(T)} {x : V(T)}
    (he : T.Inc e.val x.val) (hx : Beyond T t.val y.val x.val) :
    {j | M.edgeRel e k j} = {k} := by
  have hv := M.setOf_vertexRel_eq_singleton hdng hwy hd hw hx
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨(M.edgeRel e).iseqv.refl k, fun j hj ↦ ?_⟩
  have : j ∈ {j | M.vertexRel x k j} := M.refinement x e he hj
  rwa [hv] at this

/-- A permutation of the sheets that moves only sheets `i` with `[t, i]` dangling and `[w, i]`
not dangling keeps the relation at every vertex beyond `t = wy`. -/
theorem comap_vertexRel_eq_of_beyond (hdng : M.toDTMorphism.DanglingNoGlue) {t : E(T)}
    {w y : V(T)} (hwy : T.IsLink t.val w.val y.val) {σ : Equiv.Perm (Fin d)}
    (hσ : ∀ i, σ i ≠ i → M.graph.IsDanglingEdge ⟨t, Quotient.mk _ i⟩ ∧
      ¬ M.graph.IsDanglingVertex ⟨w, Quotient.mk _ i⟩) {x : V(T)}
    (hx : Beyond T t.val y.val x.val) : (M.vertexRel x).comap σ = M.vertexRel x :=
  Setoid.comap_eq_self_of_singleton _ σ fun i hi ↦
    M.setOf_vertexRel_eq_singleton hdng hwy (hσ i hi).1 (hσ i hi).2 hx

/-- As `comap_vertexRel_eq_of_beyond`, at every edge with an end beyond `t` (`t` included). -/
theorem comap_edgeRel_eq_of_beyond (hdng : M.toDTMorphism.DanglingNoGlue) {t : E(T)}
    {w y : V(T)} (hwy : T.IsLink t.val w.val y.val) {σ : Equiv.Perm (Fin d)}
    (hσ : ∀ i, σ i ≠ i → M.graph.IsDanglingEdge ⟨t, Quotient.mk _ i⟩ ∧
      ¬ M.graph.IsDanglingVertex ⟨w, Quotient.mk _ i⟩) {e : E(T)} {x : V(T)}
    (he : T.Inc e.val x.val) (hx : Beyond T t.val y.val x.val) :
    (M.edgeRel e).comap σ = M.edgeRel e :=
  Setoid.comap_eq_self_of_singleton _ σ fun i hi ↦
    M.setOf_edgeRel_eq_singleton hdng hwy (hσ i hi).1 (hσ i hi).2 he hx

omit [T.Loopless] in
/-- At an incidence, the class of `j` under `∼_t` lies in the class of `i` under `∼_v` exactly
when `i ∼_v j` (refinement). -/
theorem setOf_edgeRel_subset_iff {v : V(T)} {t : E(T)} (h : T.Inc t.val v.val) (i j : Fin d) :
    {k | M.edgeRel t j k} ⊆ {k | M.vertexRel v i k} ↔ M.vertexRel v i j :=
  ⟨fun hs ↦ hs ((M.edgeRel t).iseqv.refl j), fun hij _ hk ↦
    (M.vertexRel v).iseqv.trans hij (M.refinement v t h hk)⟩

omit [T.Loopless] in
/-- An isomorphism `M ≅ M'` of gluing datums on the same tree, over its identity, from
permutations `π_v` and `π_t` of the sheets that carry the relations of `M` to those of `M'` and,
at each incidence of `t` and `v`, put `π_t(j)` in the class of `π_v(j)`. -/
def Iso.ofPerms (M' : GluingDatum T d) (πv : V(T) → Equiv.Perm (Fin d))
    (πe : E(T) → Equiv.Perm (Fin d))
    (hv : ∀ v i j, M.vertexRel v i j ↔ M'.vertexRel v (πv v i) (πv v j))
    (he : ∀ t i j, M.edgeRel t i j ↔ M'.edgeRel t (πe t i) (πe t j))
    (hinc : ∀ v t, T.Inc t.val v.val → ∀ j, M'.vertexRel v (πv v j) (πe t j)) : M.Iso M' where
  tree := Graph.Iso.refl T
  vertexPerm := πv
  edgePerm := πe
  vertexRel_iff v i j := by
    rw [Graph.Iso.refl_vertexEquiv, Equiv.refl_apply]
    exact hv v i j
  edgeRel_iff t i j := by
    rw [Graph.Iso.refl_edgeEquiv, Equiv.refl_apply]
    exact he t i j
  subset_iff v t h i j := by
    rw [Graph.Iso.refl_vertexEquiv, Graph.Iso.refl_edgeEquiv, Equiv.refl_apply,
      Equiv.refl_apply, M.setOf_edgeRel_subset_iff h, M'.setOf_edgeRel_subset_iff h, hv v i j]
    exact ⟨fun h' ↦ (M'.vertexRel v).iseqv.trans h' (hinc v t h j),
      fun h' ↦ (M'.vertexRel v).iseqv.trans h' ((M'.vertexRel v).iseqv.symm (hinc v t h j))⟩

end GluingDatum

end DV19
