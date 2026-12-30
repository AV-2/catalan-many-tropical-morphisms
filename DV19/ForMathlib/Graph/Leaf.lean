/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.Genus
public import DV19.ForMathlib.Graph.Handshake
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting in finite forests, and leaves

* `Graph.IsForest.componentCount_add_ncard_edgeSet`: a finite forest has `|V| - |E|` components.
* `Graph.Walk.IsCycle.exists_mem_edges_inc_ne`: an edge of a cycle is not the only edge of the
  cycle at either of its ends (unless it is a loop); `Graph.exists_isCycle_of_forall_inc`: a set
  of edges with no such lonely end contains a cycle (a forest has a leaf).
* `Graph.IsForest.exists_leaf`: a finite forest with an edge has a leaf, a vertex at which exactly
  one edge is incident (and that edge is not a loop).

Mathlib has the second for `SimpleGraph` trees (`SimpleGraph.IsTree.exists_ne_and_degree_eq_one`);
Tau Ceti has neither for `Graph`. We use it in DV19, Lemma 65, to peel the edges of a fibre of a
contraction one leaf at a time.
-/

@[expose] public section

namespace Graph

variable {α β : Type*} {G : Graph α β}

/-- A finite forest has `|V| - |E|` components: deleting its edges, all bridges, adds one
component each. -/
theorem IsForest.componentCount_add_ncard_edgeSet [Finite V(G)] (hG : G.IsForest) :
    G.componentCount + E(G).ncard = V(G).ncard := by
  have hsub : E(G) ⊆ G.bridgeSet := fun e he ↦
    mem_bridgeSet.mpr (isForest_iff_forall_isBridge.mp hG he)
  have h₁ := G.componentCount_deleteEdges_of_subset_bridgeSet hsub
  have : Finite V(G.deleteEdges E(G)) := by simpa using ‹Finite V(G)›
  have h₂ := (G.deleteEdges E(G)).componentCount_le_ncard_vertexSet
  have h₃ := (G.deleteEdges E(G)).ncard_vertexSet_le_componentCount_of_edgeSet_eq_empty
    (by simp)
  simp only [vertexSet_deleteEdges] at h₂ h₃
  omega

/-- A finite forest with an edge has a leaf: a vertex `x` at which only one edge `f` is incident,
`f` joining `x` to a vertex `z ≠ x`. The proof counts: on the non-isolated vertices `V'`, every
valency would otherwise be at least `2`, so `|V'| ≤ |E|` by the handshake lemma, while a forest
on `V'` has fewer edges than vertices. -/
theorem IsForest.exists_leaf [Finite V(G)] [Finite E(G)] (hG : G.IsForest) (hE : E(G).Nonempty) :
    ∃ f x z, G.IsLink f x z ∧ x ≠ z ∧ ∀ g, G.Inc g x → g = f := by
  classical
  by_contra! hno
  have : G.Loopless := hG.loopless
  set V' : Set α := {x | ∃ e, G.Inc e x} with hV'
  have hV'V : V' ⊆ V(G) := fun x ⟨_, he⟩ ↦ he.vertex_mem
  set H := G.induce V' with hH
  have hHl : ∀ e x y, H.IsLink e x y ↔ G.IsLink e x y := fun e x y ↦
    ⟨fun h ↦ h.1, fun h ↦ ⟨h, ⟨e, h.inc_left⟩, ⟨e, h.inc_right⟩⟩⟩
  have hHE : E(H) = E(G) := by
    ext e
    simp only [edge_mem_iff_exists_isLink, hHl]
  have hHinc : ∀ e x, H.Inc e x ↔ G.Inc e x := fun e x ↦
    ⟨fun ⟨y, h⟩ ↦ ⟨y, (hHl e x y).mp h⟩, fun ⟨y, h⟩ ↦ ⟨y, (hHl e x y).mpr h⟩⟩
  have hHf : H.IsForest := hG.anti (induce_le hV'V)
  have : H.Loopless := hHf.loopless
  have : Finite V(H) := ((Set.toFinite V(G)).subset hV'V).to_subtype
  have : Finite E(H) := by rw [hHE]; infer_instance
  -- every vertex of `H` has valency at least `2`
  have hdeg : ∀ x : V(H), 2 ≤ H.degree x.val := by
    rintro ⟨x, hx⟩
    change 2 ≤ H.degree x
    obtain ⟨e, z, hz⟩ := hx
    rw [degree_eq_incidenceCount, incidenceCount_def]
    by_contra! hlt
    have hmem : e ∈ H.incidenceSet x := (mem_incidenceSet x e).mpr ((hHinc e x).mpr ⟨z, hz⟩)
    have h1 : (H.incidenceSet x).ncard = 1 := by
      have := (Set.ncard_pos (H.finite_incidenceSet x)).mpr ⟨e, hmem⟩
      omega
    obtain ⟨f, hf⟩ := Set.ncard_eq_one.mp h1
    have hall : ∀ g, G.Inc g x → g = f := fun g hg ↦ by
      have : g ∈ H.incidenceSet x := (mem_incidenceSet x g).mpr ((hHinc g x).mpr hg)
      rwa [hf] at this
    obtain rfl : e = f := hall e ⟨z, hz⟩
    obtain ⟨g, hg, hne⟩ := hno e x z hz hz.ne
    exact hne (hall g hg)
  have : Fintype V(H) := Fintype.ofFinite _
  have : Fintype E(H) := Fintype.ofFinite _
  have hs := H.sum_degree_eq_two_mul_card_edgeSet
  have hsum : 2 * Fintype.card V(H) ≤ ∑ x : V(H), H.degree x.val := by
    calc 2 * Fintype.card V(H) = ∑ _x : V(H), 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun x _ ↦ hdeg x
  have hc := hHf.componentCount_add_ncard_edgeSet
  obtain ⟨e, he⟩ := hE
  obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet he
  have hc0 : H.componentCount ≠ 0 := fun h0 ↦ by
    rw [componentCount_eq_zero_iff] at h0
    exact Set.ne_empty_iff_nonempty.mpr ⟨x, (show x ∈ V(H) from ⟨e, hxy.inc_left⟩)⟩ h0
  rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq] at hsum hs
  omega

/-- On a cycle, an edge `e` from `w` to `z ≠ w` is not the only edge of the cycle at `w`: in the
graph traced by the cycle it would be a bridge, and no edge of a cycle is one. -/
theorem Walk.IsCycle.exists_mem_edges_inc_ne {u : α} {p : G.Walk u u} (hp : p.IsCycle)
    {e : β} (he : e ∈ p.edges) {w z : α} (hl : G.IsLink e w z) (hwz : w ≠ z) :
    ∃ f ∈ p.edges, f ≠ e ∧ G.Inc f w := by
  by_contra! hno
  have hlW : (G.walkGraph p).IsLink e w z := (p.walkGraph_isLink e w z).mpr ⟨hl, he⟩
  refine hp.not_isBridge_walkGraph e ?_
  rw [hlW.isBridge_iff_not_reachable_deleteEdges]
  intro hr
  obtain ⟨-, q, hq⟩ := reachable_deleteEdges_iff_exists_walk.mp hr
  cases q with
  | nil => exact hwz rfl
  | cons f hf q =>
    have hfe : f ≠ e := by simpa using hq f (by simp)
    have hfp : f ∈ p.edges := (p.mem_edgeSet_walkGraph f).mp hf.edge_mem
    exact hno f hfp hfe (((p.walkGraph_isLink f _ _).mp hf).1.inc_left)

/-- A finite set `F` of edges such that at each end `w` of each of its edges `e`, either `e` is a
loop or another edge of `F` meets `w`, contains the edges of a cycle: otherwise `G` restricted to
`F` would be a forest, and a leaf of it would contradict the hypothesis. -/
theorem exists_isCycle_of_forall_inc [Finite V(G)] [Finite E(G)] {F : Set β}
    (hF : (E(G) ∩ F).Nonempty)
    (h : ∀ e ∈ F, ∀ w, G.Inc e w → G.IsLoopAt e w ∨ ∃ f ∈ F, f ≠ e ∧ G.Inc f w) :
    ∃ (u : α) (C : G.Walk u u), C.IsCycle ∧ ∀ f ∈ C.edges, f ∈ F := by
  by_contra! hno
  have hle : G.restrict F ≤ G := restrict_le
  have hfor : (G.restrict F).IsForest := isForest_def.mpr fun u p hp ↦ by
    obtain ⟨f, hf, hfF⟩ := hno u (p.mapLe hle) ((Walk.isCycle_mapLe hle p).mpr hp)
    rw [Walk.edges_mapLe_eq_edges] at hf
    have hfE : f ∈ E(G) ∩ F := p.edges_subset_edgeSet hf
    exact hfF hfE.2
  have : Finite V(G.restrict F) := by simpa using ‹Finite V(G)›
  have : Finite E(G.restrict F) :=
    ((Set.toFinite E(G)).subset restrict_le.edgeSet_mono).to_subtype
  obtain ⟨f, x, z, hfxz, hxz, huniq⟩ :=
    hfor.exists_leaf (hF : E(G.restrict F).Nonempty)
  have hf : f ∈ F ∧ G.IsLink f x z := hfxz
  rcases h f hf.1 x hf.2.inc_left with hloop | ⟨g, hgF, hgf, hgx⟩
  · exact hxz (hf.2.right_unique hloop).symm
  · exact hgf (huniq g (show (G.restrict F).IsLink g x _ from ⟨hgF, hgx.choose_spec⟩).inc_left)

end Graph
