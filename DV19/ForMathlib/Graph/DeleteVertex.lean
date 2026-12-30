/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.Degree
public import DV19.ForMathlib.Graph.Genus
public import TauCeti.Combinatorics.Graph.Connectivity.CutVertex

/-!
# Deleting a vertex

[CD18], proof of Thm 2: removing a vertex `y` of a trivalent graph `G` of genus `g`, with its
three edges, leaves a graph `G'` of genus `g - 2`, connected when `y` is not a cut vertex. That
needs `y` without loops. Also: valencies can only drop in a subgraph, and a vertex from which
another is reachable is joined to a vertex other than itself.

## Main statements

* `Graph.Connected.deleteVerts_singleton`, `Graph.genus_deleteVerts_singleton`.
* `Graph.degree_deleteVerts_singleton_add`: valencies drop by the number of edges to the deleted
  vertex.
* Deleting a leaf, a vertex with one edge
  (`Graph.exists_incidenceSet_eq_singleton_of_degree_eq_one`): `Graph.degree_deleteVerts_leaf_add`,
  `Graph.genus_deleteVerts_leaf`,
  `Graph.Connected.deleteVerts_leaf`.
* `Graph.degree_le_of_le`: `G ≤ H ⇒ val_G x ≤ val_H x`.
* `Graph.Reachable.exists_isLink_ne`.
-/

@[expose] public section

namespace Graph

variable {α β : Type*} {G : Graph α β}

/-- Deleting a vertex that is not a cut vertex keeps a connected graph connected, if another
vertex remains. -/
theorem Connected.deleteVerts_singleton (hG : G.Connected) {y : α} (hcut : ¬ G.IsCutVertex y)
    (hne : (V(G) \ {y}).Nonempty) : (G.deleteVerts {y}).Connected := by
  rw [connected_iff_forall_reachable]
  refine ⟨by rwa [vertexSet_deleteVerts], fun u w hu hw ↦ ?_⟩
  rw [vertexSet_deleteVerts, Set.mem_sdiff, Set.mem_singleton_iff] at hu hw
  by_contra h
  exact hcut (isCutVertex_def.mpr ⟨u, w, hu.2, hw.2, hG.reachable hu.1 hw.1, h⟩)

/-- The edges of `G - y` are the edges of `G` not at `y`. -/
theorem edgeSet_deleteVerts_singleton (y : α) :
    E(G.deleteVerts {y}) = E(G) \ G.incidenceSet y := by
  ext e
  simp only [edgeSet_deleteVerts, Set.mem_singleton_iff, Set.mem_sdiff, mem_incidenceSet]
  constructor
  · rintro ⟨x, z, h, hx, hz⟩
    refine ⟨h.edge_mem, fun hi ↦ ?_⟩
    rcases hi.eq_or_eq_of_isLink h with rfl | rfl
    exacts [hx rfl, hz rfl]
  · rintro ⟨he, hi⟩
    obtain ⟨x, z, h⟩ := exists_isLink_of_mem_edgeSet he
    exact ⟨x, z, h, fun hx ↦ hi (hx ▸ h.inc_left), fun hz ↦ hi (hz ▸ h.inc_right)⟩

/-- [CD18], L921–L925. Deleting a vertex of valency 3 without loops lowers the genus by 2. -/
theorem genus_deleteVerts_singleton [Finite V(G)] [Finite E(G)] {y : α} (hy : y ∈ V(G))
    (hyl : ∀ e, ¬ G.IsLoopAt e y) (h3 : G.degree y = 3) :
    (G.deleteVerts {y}).genus = G.genus - 2 := by
  have hl : G.loopSet y = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦ hyl e he
  have hinc : (G.incidenceSet y).ncard = 3 := by
    rw [degree_def, incidenceCount_def, hl, Set.ncard_empty] at h3
    omega
  have hE := Set.ncard_sdiff_add_ncard_of_subset (G.incidenceSet_subset_edgeSet y)
  have hV := Set.ncard_sdiff_singleton_add_one hy
  rw [genus_def, genus_def, edgeSet_deleteVerts_singleton, vertexSet_deleteVerts]
  omega

/-- Deleting a vertex `y` drops the valency of another vertex `v` by the number of edges joining
them. -/
theorem degree_deleteVerts_singleton_add [Finite E(G)] {y v : α} (hv : v ≠ y) :
    (G.deleteVerts {y}).degree v + (G.incidenceSet v ∩ G.incidenceSet y).ncard = G.degree v := by
  have hinc : (G.deleteVerts {y}).incidenceSet v = G.incidenceSet v \ G.incidenceSet y := by
    ext e
    simp only [mem_incidenceSet, Set.mem_sdiff]
    constructor
    · rintro ⟨w, hw⟩
      rw [deleteVerts_isLink] at hw
      refine ⟨hw.1.inc_left, fun hy ↦ ?_⟩
      rcases hy.eq_or_eq_of_isLink hw.1 with h | h
      · exact hw.2.1 (Set.mem_singleton_iff.mpr h.symm)
      · exact hw.2.2 (Set.mem_singleton_iff.mpr h.symm)
    · rintro ⟨⟨w, hw⟩, hy⟩
      refine ⟨w, (deleteVerts_isLink _ _).mpr ⟨hw, fun h ↦ hv h, fun h ↦ ?_⟩⟩
      exact hy (Set.mem_singleton_iff.mp h ▸ hw.inc_right)
  have hloop : (G.deleteVerts {y}).loopSet v = G.loopSet v := by
    ext e
    simp only [mem_loopSet, IsLoopAt, deleteVerts_isLink, Set.mem_singleton_iff, hv,
      not_false_eq_true, and_self, and_true]
  have hfin : (G.incidenceSet v).Finite :=
    (Set.toFinite E(G)).subset (G.incidenceSet_subset_edgeSet v)
  rw [degree_def, degree_def, incidenceCount_def, incidenceCount_def, hinc, hloop]
  have := Set.ncard_inter_add_ncard_sdiff_eq_ncard (G.incidenceSet v) (G.incidenceSet y) hfin
  omega

/-- A vertex of valency 1 has exactly one edge, and it is not a loop. -/
theorem exists_incidenceSet_eq_singleton_of_degree_eq_one [Finite E(G)] {u : α}
    (h : G.degree u = 1) : ∃ f z, G.incidenceSet u = {f} ∧ G.IsLink f u z ∧ z ≠ u := by
  have hsub : G.loopSet u ⊆ G.incidenceSet u := fun e he ↦ IsLink.inc_left he
  have hle := Set.ncard_le_ncard hsub
    ((Set.toFinite E(G)).subset (G.incidenceSet_subset_edgeSet u))
  rw [degree_def, incidenceCount_def] at h
  have h1 : (G.incidenceSet u).ncard = 1 := by omega
  have h0 : (G.loopSet u).ncard = 0 := by omega
  obtain ⟨f, hf⟩ := Set.ncard_eq_one.mp h1
  obtain ⟨z, hz⟩ : G.Inc f u := by
    have : f ∈ G.incidenceSet u := hf ▸ Set.mem_singleton f
    exact this
  refine ⟨f, z, hf, hz, fun hzu ↦ ?_⟩
  subst hzu
  rw [Set.ncard_eq_zero (G.finite_loopSet z)] at h0
  exact (Set.eq_empty_iff_forall_notMem.mp h0) f hz

open scoped Classical in
/-- Deleting a vertex `u` with one edge, to `z`, drops the valency of `z` by one and keeps the
other valencies. -/
theorem degree_deleteVerts_leaf_add [Finite E(G)] {u z v : α} {f : β}
    (hinc : G.incidenceSet u = {f}) (hf : G.IsLink f u z) (hv : v ≠ u) :
    (G.deleteVerts {u}).degree v + (if v = z then 1 else 0) = G.degree v := by
  rw [← G.degree_deleteVerts_singleton_add hv, hinc]
  congr 1
  split_ifs with hvz
  · subst hvz
    rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hf.inc_right), Set.ncard_singleton]
  · symm
    rw [Set.ncard_eq_zero]
    refine Set.eq_empty_of_forall_notMem fun e ⟨hev, hef⟩ ↦ hvz ?_
    rw [Set.mem_singleton_iff] at hef
    subst hef
    rcases (hev : G.Inc e v).eq_or_eq_of_isLink hf with h | h
    · exact absurd h hv
    · exact h

/-- Deleting a vertex with one edge keeps the genus. -/
theorem genus_deleteVerts_leaf [Finite V(G)] [Finite E(G)] {u : α} {f : β} (hu : u ∈ V(G))
    (hinc : G.incidenceSet u = {f}) : (G.deleteVerts {u}).genus = G.genus := by
  have hE := Set.ncard_sdiff_add_ncard_of_subset (G.incidenceSet_subset_edgeSet u)
  have hV := Set.ncard_sdiff_singleton_add_one hu
  rw [hinc, Set.ncard_singleton] at hE
  rw [genus_def, genus_def, edgeSet_deleteVerts_singleton, vertexSet_deleteVerts, hinc]
  omega

/-- Deleting a vertex with one edge, not a loop, keeps a connected graph connected. -/
theorem Connected.deleteVerts_leaf (hG : G.Connected) {u z : α} {f : β}
    (hinc : G.incidenceSet u = {f}) (hf : G.IsLink f u z) (hzu : z ≠ u) :
    (G.deleteVerts {u}).Connected := by
  classical
  have hmem : ∀ v, v ∈ V(G) → v ≠ u → v ∈ V(G.deleteVerts {u}) := fun v hv hvu ↦ by
    rw [vertexSet_deleteVerts]
    exact ⟨hv, hvu⟩
  have hfe : ∀ e x, G.Inc e u → G.IsLink e u x → e = f ∧ x = z := fun e x he hl ↦ by
    have : e ∈ G.incidenceSet u := he
    rw [hinc, Set.mem_singleton_iff] at this
    subst this
    exact ⟨rfl, hl.right_unique hf⟩
  have key : ∀ x v (p : G.Walk x v), v ∈ V(G) → v ≠ u →
      (G.deleteVerts {u}).Reachable (if x = u then z else x) v := by
    intro x v p hv hvu
    induction p with
    | nil => simp only [hvu, ite_false]; exact .refl (hmem _ hv hvu)
    | @cons x y v e h p ih =>
      have ih := ih hv hvu
      by_cases hx : x = u
      · subst hx
        obtain ⟨-, rfl⟩ := hfe e y h.inc_left h
        simpa using ih
      · by_cases hy : y = u
        · subst hy
          obtain ⟨-, rfl⟩ := hfe e x h.inc_right h.symm
          simpa [hx] using ih
        · simp only [hx, ite_false]
          simp only [hy, ite_false] at ih
          have hl : (G.deleteVerts {u}).IsLink e x y := by
            rw [deleteVerts_isLink]
            exact ⟨h, hx, hy⟩
          exact hl.reachable.trans ih
  have hz : z ∈ V(G) := hf.right_mem
  rw [connected_iff_forall_reachable]
  refine ⟨⟨z, hmem z hz hzu⟩, fun v w hv hw ↦ ?_⟩
  rw [vertexSet_deleteVerts, Set.mem_sdiff, Set.mem_singleton_iff] at hv hw
  obtain ⟨p⟩ := (reachable_def.mp (hG.reachable hz hv.1)).2
  obtain ⟨q⟩ := (reachable_def.mp (hG.reachable hz hw.1)).2
  have h1 := key z v p hv.1 hv.2
  have h2 := key z w q hw.1 hw.2
  simp only [hzu, ite_false] at h1 h2
  exact h1.symm.trans h2

/-- Valencies can only drop in a subgraph. -/
theorem degree_le_of_le {H : Graph α β} [Finite E(H)] (hle : G ≤ H) (x : α) :
    G.degree x ≤ H.degree x := by
  rw [degree_def, degree_def, incidenceCount_def, incidenceCount_def]
  have h1 : G.incidenceSet x ⊆ H.incidenceSet x := fun e he ↦ by
    rw [mem_incidenceSet] at he ⊢
    obtain ⟨z, hz⟩ := he
    exact ⟨z, hz.mono hle⟩
  have h2 : G.loopSet x ⊆ H.loopSet x := fun e he ↦ IsLink.mono hle he
  exact add_le_add (Set.ncard_le_ncard h1 (H.finite_incidenceSet x))
    (Set.ncard_le_ncard h2 (H.finite_loopSet x))

/-- A walk from `x` to another vertex leaves `x` along a link to a vertex other than `x`. -/
theorem Walk.exists_isLink_ne {x z : α} (p : G.Walk x z) (hxz : x ≠ z) :
    ∃ e w, G.IsLink e x w ∧ w ≠ x := by
  induction p with
  | nil => exact absurd rfl hxz
  | @cons x y z e h p ih =>
    by_cases hyx : y = x
    · subst hyx
      exact ih hxz
    · exact ⟨e, y, h, hyx⟩

/-- A vertex from which another vertex is reachable is joined to a vertex other than itself. -/
theorem Reachable.exists_isLink_ne {x z : α} (h : G.Reachable x z)
    (hxz : x ≠ z) : ∃ e w, G.IsLink e x w ∧ w ≠ x :=
  h.elim fun p ↦ p.exists_isLink_ne hxz

end Graph
