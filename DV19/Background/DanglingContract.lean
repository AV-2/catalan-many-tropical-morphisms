/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Background.Dangling
public import DV19.ForMathlib.Graph.Contract
public import DV19.ForMathlib.Graph.Leaf
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition

/-!
# Dangling edges and vertices under contraction

For DV19, Lemmas 65–67 (§5.3, "dangling in the limit"). Let `G` be a finite connected graph and
`S` a set of edges such that every cycle of `G` has an edge outside `S` (by
`Graph.exists_notMem_of_isCycle`, this holds when contracting `S` keeps the genus). Then:

* an edge outside `S` is dangling in `G / S` exactly when it is dangling in `G`
  (`Graph.isDanglingEdge_contract_iff`);
* a vertex of `G / S` is dangling exactly when every vertex of `G` over it is dangling
  (`Graph.isDanglingVertex_contract_iff`).

The proof of Lemma 65 goes through bridges and tree sides. An edge `e = cz` of a connected graph is
dangling iff it is a bridge and every edge reachable from `c` in `G - e` is a bridge
(`Graph.isDanglingEdge_iff`). Contraction keeps bridges outside `S`
(`Graph.isBridge_deleteEdges_contract_iff`). An edge of `S` on a cycle puts an edge outside `S` on
the same cycle. For vertices, the edges of `S` over a dangling vertex `X` are handled one at a time:
contract `S` without that edge `f`, and apply the local step of Lemma 53
(`Graph.isDanglingEdge_of_forall_inc_isDanglingEdge`) at an end of `f`.
-/

@[expose] public section

namespace Graph

variable {α β : Type*} {G : Graph α β} {S : Set β}

/-- The component of `x` is a tree iff every edge at a vertex reachable from `x` is a bridge. -/
theorem isTree_connectedComponentOf_iff {x : α} (hx : x ∈ V(G)) :
    (G.connectedComponentOf x hx).val.IsTree ↔
      ∀ f y, G.Inc f y → G.Reachable x y → G.IsBridge f := by
  have hcl : (G.connectedComponentOf x hx).val ≤c G :=
    (G.connectedComponentOf x hx).prop.isClosedSubgraph
  have hV : ∀ y, y ∈ V((G.connectedComponentOf x hx).val) ↔ G.Reachable x y :=
    fun y ↦ mem_vertexSet_connectedComponentOf_iff hx
  have hE : ∀ f y, G.Inc f y → G.Reachable x y → f ∈ E((G.connectedComponentOf x hx).val) :=
    fun f y hf hy ↦ hcl.closed hf ((hV y).mpr hy)
  rw [isTree_iff, isForest_iff_forall_isBridge]
  refine ⟨fun ⟨_, h⟩ f y hf hy ↦ (hcl.isBridge_iff (hE f y hf hy)).mpr (h (hE f y hf hy)),
    fun h ↦ ⟨(G.connectedComponentOf x hx).prop.connected, fun f hf ↦ ?_⟩⟩
  obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet hf
  exact (hcl.isBridge_iff hf).mp (h f a (hab.mono hcl.le).inc_left ((hV a).mp hab.left_mem))

/-- DV19, Def. 4, for a connected graph: `e` is dangling iff it is a bridge `cz` and the side of
`c` in `G - e` is a tree, that is, every edge reachable from `c` in `G - e` is a bridge of
`G - e`. -/
theorem isDanglingEdge_iff [Finite V(G)] (hG : G.Connected) {e : β} :
    G.IsDanglingEdge e ↔ G.IsBridge e ∧ ∃ c z, G.IsLink e c z ∧
      ∀ f y, (G.deleteEdges {e}).Inc f y → (G.deleteEdges {e}).Reachable c y →
        (G.deleteEdges {e}).IsBridge f := by
  constructor
  · intro he
    obtain ⟨c, z, K, hl, hK, hc, -⟩ := he.exists_isTree hG
    rw [ConnectedComponent.eq_connectedComponentOf hc, isTree_connectedComponentOf_iff] at hK
    exact ⟨he.isBridge hG, c, z, hl, hK⟩
  · rintro ⟨hb, c, z, hl, hT⟩
    have hc : c ∈ V(G.deleteEdges {e}) := hl.left_mem
    refine ⟨hl.edge_mem, by rw [hb.componentCount_deleteEdges, componentCount_eq_one_iff.mpr hG],
      G.deleteEdges {e} |>.connectedComponentOf c hc, ?_⟩
    exact (isTree_connectedComponentOf_iff hc).mpr hT

/-- If contracting `S` keeps the genus of a finite graph, every cycle leaves `S`. -/
theorem cyclesLeave_of_genus_contract_eq [Finite V(G)] [Finite E(G)]
    (hg : (G.contract S).genus = G.genus) : G.CyclesLeave S :=
  fun _ _ hC ↦ exists_notMem_of_isCycle hg hC hC.start_mem

theorem CyclesLeave.mono {S' : Set β} (h : G.CyclesLeave S) (hS' : S' ⊆ S) : G.CyclesLeave S' :=
  fun _ C hC ↦ let ⟨f, hf, hfS⟩ := h C hC; ⟨f, hf, fun h' ↦ hfS (hS' h')⟩

/-- An edge outside `S` is dangling in `G / S` iff it is dangling in `G`, when every cycle of the
finite connected graph `G` leaves `S`. -/
theorem isDanglingEdge_contract_iff [Finite V(G)] (hG : G.Connected) (hS : G.CyclesLeave S)
    {e : β} (heS : e ∉ S) : (G.contract S).IsDanglingEdge e ↔ G.IsDanglingEdge e := by
  have hD : Disjoint ({e} : Set β) S := Set.disjoint_singleton_left.mpr heS
  have hb : (G.contract S).IsBridge e ↔ G.IsBridge e := by
    simpa [deleteEdges_empty] using
      isBridge_deleteEdges_contract_iff (G := G) (D := ∅) (Set.empty_disjoint _) heS
  rw [isDanglingEdge_iff hG.contract, isDanglingEdge_iff hG, hb]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · -- from `G / S` to `G`
    rintro ⟨_, _, ⟨⟨c, z, hl, rfl, rfl⟩, -⟩, hT⟩
    have hc : c ∈ V(G) := hl.left_mem
    -- the edges outside `S` reachable from `c` are bridges of `G - e`
    have hns : ∀ f y, f ∉ S → (G.deleteEdges {e}).Inc f y →
        (G.deleteEdges {e}).Reachable c y → (G.deleteEdges {e}).IsBridge f := by
      rintro f y hfS ⟨w, hyw, hfe⟩ hy
      have h₀ : ((G.contract S).deleteEdges {e}).Inc f (Quot.mk _ y) :=
        ⟨Quot.mk _ w, ⟨⟨y, w, hyw, rfl, rfl⟩, hfS⟩, hfe⟩
      exact (isBridge_deleteEdges_contract_iff hD hfS).mp
        (hT f _ h₀ ((reachable_deleteEdges_contract_iff hD hc).mpr hy))
    refine ⟨c, z, hl, fun f y hf hy ↦ ?_⟩
    by_cases hfS : f ∉ S
    · exact hns f y hfS hf hy
    · -- an edge of `S` on a cycle puts an edge outside `S` on that cycle
      by_contra hnb
      have hfE : f ∈ E(G.deleteEdges {e}) := hf.edge_mem
      obtain ⟨u, p, hp, hfp⟩ :
          ∃ u, ∃ p : (G.deleteEdges {e}).Walk u u, p.IsCycle ∧ f ∈ p.edges := by
        by_contra! h
        exact hnb ((isBridge_iff_forall_cycle_notMem hfE).mpr fun _ p hp ↦ h _ p hp)
      obtain ⟨g, hgp, hgS⟩ := hS (p.mapLe deleteEdges_le)
        ((Walk.isCycle_mapLe deleteEdges_le p).mpr hp)
      rw [Walk.edges_mapLe_eq_edges] at hgp
      obtain ⟨w', hfw'⟩ := hf
      obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet (p.edges_subset_edgeSet hgp)
      have hyp : y ∈ p.support := p.mem_support_of_isLink_of_mem_edges hfw' hfp
      have hap : a ∈ p.support := p.mem_support_of_isLink_of_mem_edges hab hgp
      have hya : (G.deleteEdges {e}).Reachable y a := by
        classical
        exact ((p.takeUntil y hyp).reachable hp.start_mem).symm.trans
          ((p.takeUntil a hap).reachable hp.start_mem)
      exact (hns g a hgS hab.inc_left (hy.trans hya)).notMem_edges_of_isCycle hp hgp
  · -- from `G` to `G / S`
    rintro ⟨c, z, hl, hT⟩
    have hc : c ∈ V(G) := hl.left_mem
    refine ⟨Quot.mk _ c, Quot.mk _ z, ⟨⟨c, z, hl, rfl, rfl⟩, heS⟩, fun f Y hf hY ↦ ?_⟩
    obtain ⟨_, ⟨⟨a, b, hab, rfl, rfl⟩, hfS⟩, hfe⟩ := hf
    exact (isBridge_deleteEdges_contract_iff hD hfS).mpr
      (hT f a ⟨b, hab, hfe⟩ ((reachable_deleteEdges_contract_iff hD hc).mp hY))

/-- DV19, Lemma 65, the combinatorial core. A vertex `[x]` of `G / S` is dangling iff every vertex
of `G` over it is dangling, when every cycle of the finite connected graph `G` leaves `S`.

The edges outside `S` at the fibre are handled by `isDanglingEdge_contract_iff`. If an edge of `S`
in the fibre were not dangling, the edges of `S` in the fibre that are not dangling would form a
forest with an edge (its cycles would lie in `S`). A leaf `a` of that forest, with its edge `g`,
has every other edge at `a` dangling, so `g` is dangling by
`isDanglingEdge_of_forall_inc_isDanglingEdge`: a contradiction. -/
theorem isDanglingVertex_contract_iff [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    (hS : G.CyclesLeave S) {x : α} (hx : x ∈ V(G)) :
    (G.contract S).IsDanglingVertex (Quot.mk _ x) ↔
      ∀ y ∈ V(G), Quot.mk (G.ContractLink S) y = Quot.mk _ x → G.IsDanglingVertex y := by
  constructor
  · intro hX
    -- the edges outside `S` at the fibre are dangling
    have hns : ∀ a, Quot.mk (G.ContractLink S) a = Quot.mk _ x → ∀ g, G.Inc g a → g ∉ S →
        G.IsDanglingEdge g := by
      rintro a ha g ⟨b, hab⟩ hgS
      exact (isDanglingEdge_contract_iff hG hS hgS).mp
        (hX.2 g ⟨Quot.mk _ b, ⟨a, b, hab, ha, rfl⟩, hgS⟩)
    -- the edges of `S` over `[x]` that are not dangling
    set R : Set β := {g | g ∈ S ∧ ¬ G.IsDanglingEdge g ∧
      ∃ a, G.Inc g a ∧ Quot.mk (G.ContractLink S) a = Quot.mk _ x} with hR
    have hRS : R ⊆ S := fun g hg ↦ hg.1
    set H := G.restrict R with hH
    have hHle : H ≤ G := restrict_le
    have hHf : H.IsForest := isForest_def.mpr fun u p hp ↦ by
      obtain ⟨g, hg, hgS⟩ := hS (p.mapLe hHle) ((Walk.isCycle_mapLe hHle p).mpr hp)
      rw [Walk.edges_mapLe_eq_edges] at hg
      exact hgS (hRS (p.edges_subset_edgeSet hg).2)
    have : Finite V(H) := ‹Finite V(G)›
    have : Finite E(H) := ((Set.toFinite E(G)).subset (IsSubgraph.edgeSet_mono hHle)).to_subtype
    by_contra! hbad
    obtain ⟨y, hy, hyx, hny⟩ := hbad
    obtain ⟨f, hfy, hnf⟩ : ∃ f, G.Inc f y ∧ ¬ G.IsDanglingEdge f := by
      by_contra! h
      exact hny ⟨hy, h⟩
    have hfS : f ∈ S := by
      by_contra hfS
      exact hnf (hns y hyx f hfy hfS)
    have hfR : f ∈ R := ⟨hfS, hnf, y, hfy, hyx⟩
    obtain ⟨g, a, b, hab, hne, hleaf⟩ := hHf.exists_leaf
      ⟨f, hfy.edge_mem, hfR⟩
    obtain ⟨hgR, hab⟩ := hab
    have hax : Quot.mk (G.ContractLink S) a = Quot.mk _ x := by
      obtain ⟨-, -, c, ⟨d, hcd⟩, hc⟩ := id hgR
      rcases hab.left_eq_or_eq hcd with rfl | rfl
      · exact hc
      · exact (Quot.sound ⟨g, hgR.1, hcd.symm⟩).trans hc
    refine hgR.2.1 (isDanglingEdge_of_forall_inc_isDanglingEdge hG hab hne fun g' hg' hne' ↦ ?_)
    by_cases hg'S : g' ∈ S
    · by_contra hnd
      obtain ⟨b', hab'⟩ := hg'
      exact hne' (hleaf g' ⟨b', ⟨hg'S, hnd, a, ⟨b', hab'⟩, hax⟩, hab'⟩)
    · exact hns a hax g' hg' hg'S
  · intro h
    refine ⟨⟨x, hx, rfl⟩, fun e he ↦ ?_⟩
    obtain ⟨_, ⟨a, b, hab, ha, -⟩, heS⟩ := he
    exact (isDanglingEdge_contract_iff hG hS heS).mpr
      ((h a hab.left_mem ha).2 e hab.inc_left)

end Graph
