/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Background.DanglingContract
public import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism

/-!
# Dangling edges and vertices under graph isomorphisms

A Tau Ceti isomorphism `f : G.Iso H` of finite connected graphs carries dangling edges and
dangling vertices (DV19, Def. 4) to dangling ones (`Graph.Iso.isDanglingEdge_edgeEquiv_iff`,
`Graph.Iso.isDanglingVertex_vertexEquiv_iff`); the genus is kept by `Graph.Iso.genus_eq`
(ForMathlib/Graph/Genus). We use it in DV19, Lemmas 65–67, to pass between `G / F` and the limit
graph `G₀`, and in §6 to carry "non-dangling" along isomorphisms of gluing data.

The proof goes through the characterisation `Graph.isDanglingEdge_iff` (a bridge with a tree side),
whose parts Tau Ceti transports: bridges (`Graph.Iso.isBridge_edgeEquiv_iff`) and reachability
(`Graph.Iso.reachable_iff`), applied to `Graph.Iso.deleteEdges`, the isomorphism `G - F ≅ H - f(F)`.
-/

@[expose] public section

namespace Graph

namespace Iso

variable {α β α' β' : Type*} {G : Graph α β} {H : Graph α' β'}

/-- A graph isomorphic to a loopless graph is loopless. -/
theorem loopless [H.Loopless] (f : G.Iso H) : G.Loopless where
  not_isLoopAt e x hex := by
    have he : e ∈ E(G) := hex.edge_mem
    have hx : x ∈ V(G) := hex.left_mem
    exact H.not_isLoopAt _ _ ((f.map_isLink_iff ⟨e, he⟩ ⟨x, hx⟩ ⟨x, hx⟩).mpr hex)

/-- An isomorphism `G ≅ H` restricts to `G - F ≅ H - f(F)`. -/
def deleteEdges (f : G.Iso H) (F : Set β) : (G.deleteEdges F).Iso (H.deleteEdges (f.mapEdgeSet F))
    where
  vertexEquiv := f.vertexEquiv
  edgeEquiv :=
    { toFun e := ⟨f.edgeEquiv ⟨e.val, e.prop.1⟩, (f.edgeEquiv _).prop, fun h ↦ e.prop.2 (by
        simpa using (f.mem_mapEdgeSet_iff F (f.edgeEquiv ⟨e.val, e.prop.1⟩)).mp h)⟩
      invFun e := ⟨f.edgeEquiv.symm ⟨e.val, e.prop.1⟩, (f.edgeEquiv.symm _).prop, fun h ↦
        e.prop.2 ((f.mem_mapEdgeSet_iff F ⟨e.val, e.prop.1⟩).mpr h)⟩
      left_inv e := by simp
      right_inv e := by simp }
  map_isLink_iff e x y :=
    ⟨fun h ↦ ⟨(f.map_isLink_iff ⟨e.val, e.prop.1⟩ x y).mp h.1, e.prop.2⟩,
      fun h ↦ ⟨(f.map_isLink_iff ⟨e.val, e.prop.1⟩ x y).mpr h.1, fun h' ↦ e.prop.2 (by
        simpa using (f.mem_mapEdgeSet_iff F (f.edgeEquiv ⟨e.val, e.prop.1⟩)).mp h')⟩⟩

/-- An isomorphism preserves the condition "every edge at a vertex reachable from `x` is a
bridge", which says that the component of `x` is a tree (`isTree_connectedComponentOf_iff`). -/
theorem forall_isBridge_iff (f : G.Iso H) {x : V(G)} {x' : α'}
    (hx : (f.vertexEquiv x : α') = x') :
    (∀ g y, H.Inc g y → H.Reachable x' y → H.IsBridge g) ↔
      ∀ g y, G.Inc g y → G.Reachable x y → G.IsBridge g := by
  subst hx
  constructor
  · intro h g y hg hy
    have hgE : g ∈ E(G) := hg.edge_mem
    have hyV : y ∈ V(G) := hg.vertex_mem
    have := h (f.edgeEquiv ⟨g, hgE⟩) (f.vertexEquiv ⟨y, hyV⟩)
      ((f.map_inc_iff ⟨g, hgE⟩ ⟨y, hyV⟩).mpr hg) ((f.reachable_iff x ⟨y, hyV⟩).mpr hy)
    exact (f.isBridge_edgeEquiv_iff ⟨g, hgE⟩).mp this
  · intro h g' y' hg' hy'
    have hgE : g' ∈ E(H) := hg'.edge_mem
    have hyV : y' ∈ V(H) := hg'.vertex_mem
    set g := f.edgeEquiv.symm ⟨g', hgE⟩ with hg
    set y := f.vertexEquiv.symm ⟨y', hyV⟩ with hy
    have hfg : (f.edgeEquiv g : β') = g' := by simp [hg]
    have hfy : (f.vertexEquiv y : α') = y' := by simp [hy]
    have hinc : G.Inc g y := (f.map_inc_iff g y).mp (by rw [hfg, hfy]; exact hg')
    have hreach : G.Reachable x y := (f.reachable_iff x y).mp (by rw [hfy]; exact hy')
    rw [← hfg]
    exact (f.isBridge_edgeEquiv_iff g).mpr (h g y hinc hreach)

/-- An isomorphism of finite connected graphs preserves dangling edges. -/
theorem isDanglingEdge_edgeEquiv_iff [Finite V(G)] (f : G.Iso H) (hG : G.Connected) (e : E(G)) :
    H.IsDanglingEdge (f.edgeEquiv e) ↔ G.IsDanglingEdge e := by
  have : Finite V(H) := Finite.of_equiv _ f.vertexEquiv
  have hH : H.Connected := f.connected_iff.mpr hG
  rw [isDanglingEdge_iff hG, isDanglingEdge_iff hH, f.isBridge_edgeEquiv_iff]
  refine and_congr_right fun _ ↦ ?_
  have hF : f.mapEdgeSet {e.val} = {(f.edgeEquiv e).val} := f.mapEdgeSet_singleton e
  have key : ∀ c : V(G), (∀ g y, (H.deleteEdges {(f.edgeEquiv e).val}).Inc g y →
      (H.deleteEdges {(f.edgeEquiv e).val}).Reachable (f.vertexEquiv c) y →
        (H.deleteEdges {(f.edgeEquiv e).val}).IsBridge g) ↔
      ∀ g y, (G.deleteEdges {e.val}).Inc g y → (G.deleteEdges {e.val}).Reachable c y →
        (G.deleteEdges {e.val}).IsBridge g := fun c ↦ by
    rw [← hF]
    exact (f.deleteEdges {e.val}).forall_isBridge_iff (x := c) rfl
  constructor
  · rintro ⟨c', z', hl', hT'⟩
    have hc' : c' ∈ V(H) := hl'.left_mem
    have hz' : z' ∈ V(H) := hl'.right_mem
    set c := f.vertexEquiv.symm ⟨c', hc'⟩ with hc
    set z := f.vertexEquiv.symm ⟨z', hz'⟩ with hz
    have hfc : (f.vertexEquiv c : α') = c' := by simp [hc]
    have hfz : (f.vertexEquiv z : α') = z' := by simp [hz]
    refine ⟨c, z, (f.map_isLink_iff e c z).mp (by rw [hfc, hfz]; exact hl'), ?_⟩
    exact (key c).mp (by rw [hfc]; exact hT')
  · rintro ⟨c, z, hl, hT⟩
    have hcV : c ∈ V(G) := hl.left_mem
    have hzV : z ∈ V(G) := hl.right_mem
    exact ⟨f.vertexEquiv ⟨c, hcV⟩, f.vertexEquiv ⟨z, hzV⟩,
      (f.map_isLink_iff e ⟨c, hcV⟩ ⟨z, hzV⟩).mpr hl, (key ⟨c, hcV⟩).mpr hT⟩

/-- An isomorphism of finite connected graphs preserves dangling vertices. -/
theorem isDanglingVertex_vertexEquiv_iff [Finite V(G)] (f : G.Iso H) (hG : G.Connected)
    (x : V(G)) : H.IsDanglingVertex (f.vertexEquiv x) ↔ G.IsDanglingVertex x := by
  constructor
  · rintro ⟨-, h⟩
    refine ⟨x.prop, fun e he ↦ ?_⟩
    have heE : e ∈ E(G) := he.edge_mem
    exact (f.isDanglingEdge_edgeEquiv_iff hG ⟨e, heE⟩).mp
      (h _ ((f.map_inc_iff ⟨e, heE⟩ x).mpr he))
  · rintro ⟨-, h⟩
    refine ⟨(f.vertexEquiv x).prop, fun e' he' ↦ ?_⟩
    have heE : e' ∈ E(H) := he'.edge_mem
    set e := f.edgeEquiv.symm ⟨e', heE⟩ with he
    have hfe : (f.edgeEquiv e : β') = e' := by simp [he]
    rw [← hfe]
    exact (f.isDanglingEdge_edgeEquiv_iff hG e).mpr
      (h e ((f.map_inc_iff e x).mp (by rw [hfe]; exact he')))

end Iso

end Graph
