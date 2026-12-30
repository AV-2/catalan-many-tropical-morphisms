/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic
public import TauCeti.Combinatorics.Graph.Isomorphism.Basic

/-!
# Genus and trees

DV19, §1.1: "Let `G` be a finite, connected graph. Set `g(G) = |E(G)| - |V(G)| + 1`. [...] we
call this number the *genus* of `G`. If `G` has genus 0, then we call `G` a *tree*."

* `Graph.genus G : ℤ` is `|E(G)| - |V(G)| + 1`, in `ℤ` so that no subtraction is truncated.
  It is the first Betti number of `G` when `G` is finite and connected; for infinite graphs it is
  a junk value (`Set.ncard`).
* `Graph.IsTree G` is "connected and without cycles", from Tau Ceti's `Graph.Connected` and
  `Graph.IsForest`, as Tau Ceti's `SerreGraph.IsTree` and Mathlib's `SimpleGraph.IsTree` are.
  It needs no finiteness. For finite graphs it is the paper's "connected of genus 0"
  (`Graph.isTree_iff_connected_and_genus_eq_zero`).

Tau Ceti and Mathlib have no genus or tree for `Graph α β` (`IsTree`, `cyclomatic`, `Betti` in
`Mathlib/Combinatorics/Graph` and `TauCeti/Combinatorics/Graph`); the nearest are
`SerreGraph.IsTree` and the cycle rank `SerreGraph.finrank_ker_incidenceBoundary_add_card`.
-/

@[expose] public section

namespace Graph

variable {α β : Type*} (G : Graph α β)

/-- DV19, §1.1. The *genus* `|E(G)| - |V(G)| + 1` of a graph, in `ℤ`. The paper defines it for
finite connected graphs; for infinite graphs the value is junk. -/
noncomputable def genus : ℤ :=
  (E(G).ncard : ℤ) - V(G).ncard + 1

theorem genus_def : G.genus = (E(G).ncard : ℤ) - V(G).ncard + 1 := rfl

/-- DV19, §1.1. A *tree*: a connected graph without cycles. The paper says "a finite connected
graph of genus 0"; for finite graphs the two agree
(`Graph.isTree_iff_connected_and_genus_eq_zero`). Loops and parallel edges form cycles, so a
tree has neither (`Graph.IsForest.loopless`). -/
def IsTree : Prop :=
  G.Connected ∧ G.IsForest

theorem isTree_iff : G.IsTree ↔ G.Connected ∧ G.IsForest := Iff.rfl

variable {G}

theorem IsTree.connected (h : G.IsTree) : G.Connected := h.1

theorem IsTree.isForest (h : G.IsTree) : G.IsForest := h.2

theorem IsTree.loopless (h : G.IsTree) : G.Loopless := h.2.loopless

variable (G)

/-- A graph without edges has at least as many components as vertices. -/
theorem ncard_vertexSet_le_componentCount_of_edgeSet_eq_empty [Finite V(G)] (h : E(G) = ∅) :
    V(G).ncard ≤ G.componentCount := by
  have hbot : G.toSimpleGraph = ⊥ := by
    ext u v
    simp only [toSimpleGraph, SimpleGraph.bot_adj, iff_false, not_and]
    rintro - ⟨e, he⟩
    simpa [h] using he.edge_mem
  rw [componentCount_eq_natCard_toSimpleGraph, ← Nat.card_coe_set_eq]
  refine Nat.card_le_card_of_injective G.toSimpleGraph.connectedComponentMk fun u v huv ↦ ?_
  rw [SimpleGraph.ConnectedComponent.eq, hbot, SimpleGraph.reachable_bot] at huv
  exact huv

/-- Deleting a finite set `F` of edges adds at most `|F|` components. -/
theorem componentCount_deleteEdges_le [Finite V(G)] {F : Set β} (hF : F.Finite) :
    (G.deleteEdges F).componentCount ≤ G.componentCount + F.ncard := by
  induction F, hF using Set.Finite.induction_on with
  | empty => simp
  | @insert e F heF hFfin ih =>
    have : Finite V(G.deleteEdges F) := by simpa using ‹Finite V(G)›
    rw [Set.ncard_insert_of_notMem heF hFfin, Set.insert_eq, Set.union_comm,
      ← deleteEdges_deleteEdges]
    by_cases hb : (G.deleteEdges F).IsBridge e
    · rw [hb.componentCount_deleteEdges]
      omega
    · rw [componentCount_deleteEdges_of_not_isBridge hb]
      omega

/-- A finite graph has at least `|V| - |E|` components. -/
theorem ncard_vertexSet_le_componentCount_add [Finite V(G)] [Finite E(G)] :
    V(G).ncard ≤ G.componentCount + E(G).ncard := by
  have : Finite V(G.deleteEdges E(G)) := by simpa using ‹Finite V(G)›
  have h₁ := (G.deleteEdges E(G)).ncard_vertexSet_le_componentCount_of_edgeSet_eq_empty
    (by simp)
  have h₂ := G.componentCount_deleteEdges_le (Set.toFinite E(G))
  simp only [vertexSet_deleteEdges] at h₁
  omega

/-- DV19, §1.1: for a finite graph, "tree" in the paper's sense (connected, genus 0) is
`Graph.IsTree`. -/
theorem isTree_iff_connected_and_genus_eq_zero [Finite V(G)] [Finite E(G)] :
    G.IsTree ↔ G.Connected ∧ G.genus = 0 := by
  have hle := G.ncard_vertexSet_le_componentCount_add
  refine ⟨fun ⟨hc, hf⟩ ↦ ⟨hc, ?_⟩, fun ⟨hc, hg⟩ ↦ ⟨hc, ?_⟩⟩
  · have hsub : E(G) ⊆ G.bridgeSet := fun e he ↦
      mem_bridgeSet.mpr (isForest_iff_forall_isBridge.mp hf he)
    have h₁ := G.componentCount_deleteEdges_of_subset_bridgeSet hsub
    have : Finite V(G.deleteEdges E(G)) := by simpa using ‹Finite V(G)›
    have h₂ := (G.deleteEdges E(G)).componentCount_le_ncard_vertexSet
    rw [componentCount_eq_one_iff.mpr hc] at h₁ hle
    simp only [vertexSet_deleteEdges] at h₂
    rw [genus_def]
    omega
  · refine isForest_iff_forall_isBridge.mpr fun e he ↦ by_contra fun hb ↦ ?_
    have h₁ := componentCount_deleteEdges_of_not_isBridge hb
    have : Finite V(G.deleteEdges {e}) := by simpa using ‹Finite V(G)›
    have : Finite E(G.deleteEdges {e}) :=
      (Set.toFinite E(G)).subset (by simp [Set.sdiff_subset]) |>.to_subtype
    have h₂ := (G.deleteEdges {e}).ncard_vertexSet_le_componentCount_add
    rw [h₁, componentCount_eq_one_iff.mpr hc] at h₂
    simp only [vertexSet_deleteEdges, edgeSet_deleteEdges] at h₂
    rw [Set.ncard_sdiff_singleton_of_mem he] at h₂
    have hpos : 0 < E(G).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨e, he⟩
    rw [genus_def] at hg
    omega

/-- A connected closed subgraph is a connected component. -/
theorem Connected.isConnectedComponentOf {α β : Type*} {G H : Graph α β}
    (hH : H.Connected) (hc : H ≤c G) : H.IsConnectedComponentOf G := by
  refine isConnectedComponentOf_iff.mpr ⟨hc, hH.nonempty, fun K hK hne hKH ↦ ?_⟩
  exact Connected.ext_of_isClosedSubgraph (hK.anti_right hKH hc.le) hne hH

/-- An isomorphism preserves the genus `|E| - |V| + 1`. -/
theorem Iso.genus_eq {α' β' : Type*} {G : Graph α β} {H : Graph α' β'} (f : G.Iso H) :
    H.genus = G.genus := by
  simp only [genus_def, ← Nat.card_coe_set_eq, Nat.card_congr f.edgeEquiv,
    Nat.card_congr f.vertexEquiv]

end Graph

/-! ### Sanity examples -/

section Examples

open Graph

/-- One vertex, one loop: genus 1. -/
example : (bouquet (0 : ℕ) ({0} : Set ℕ)).genus = 1 := by
  simp [genus_def]

/-- Three parallel edges: genus 2 (the theta graph). -/
example : (banana (0 : ℕ) 1 ({0, 1, 2} : Set ℕ)).genus = 2 := by
  simp [genus_def, Set.ncard_insert_of_notMem]

/-- A single vertex is a tree. -/
example : (noEdge ({0} : Set ℕ) ℕ).IsTree :=
  ⟨connected_of_vertexSet_eq_singleton rfl, isForest_noEdge _⟩

/-- A single edge between two vertices is a tree. -/
example : (banana (0 : ℕ) 1 ({0} : Set ℕ)).IsTree :=
  ⟨(componentCount_eq_one_iff).1 (by simp [componentCount_banana]),
    isForest_banana_singleton (by decide) 0⟩

/-- A loop is not a tree. -/
example : ¬ (bouquet (0 : ℕ) ({0} : Set ℕ)).IsTree := by
  intro h
  have hl : (bouquet (0 : ℕ) ({0} : Set ℕ)).IsLoopAt 0 0 := by simp
  exact (loopless_iff _).1 h.loopless 0 0 hl

/-- The empty graph is not a tree: it is not connected. -/
example : ¬ (⊥ : Graph ℕ ℕ).IsTree :=
  fun h ↦ not_connected_bot h.connected

end Examples
