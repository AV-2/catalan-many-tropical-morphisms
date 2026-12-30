/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Background.Dangling

/-!
# Edges that are not dangling

Two sufficient conditions for an edge of a finite connected graph not to be dangling (DV19,
Def. 4, Background/Dangling):
* its ends are joined without it (`Graph.not_isDanglingEdge_of_reachable_deleteEdges`): a dangling
  edge is a bridge (`Graph.IsDanglingEdge.isBridge`), and Tau Ceti's
  `Graph.IsLink.isBridge_iff_not_reachable_deleteEdges`. For instance an edge on a digon or a
  square;
* both its ends are non-dangling (`Graph.not_isDanglingEdge_of_isLink`): a dangling edge has an end
  on its tree side, and that end is dangling.

These are generic graph facts, but `IsDanglingEdge` is DV19's (Background/Dangling), so they sit
next to it rather than in ForMathlib.
-/

@[expose] public section

namespace Graph

variable {α β : Type*} {G : Graph α β}

/-- An edge whose ends are joined once it is deleted is not dangling. -/
theorem not_isDanglingEdge_of_reachable_deleteEdges [Finite V(G)] (hG : G.Connected) {e : β}
    {x y : α} (h : G.IsLink e x y) (hr : (G.deleteEdges {e}).Reachable x y) :
    ¬ G.IsDanglingEdge e := fun hd ↦
  h.isBridge_iff_not_reachable_deleteEdges.mp (hd.isBridge hG) hr

/-- An edge with two non-dangling ends is not dangling: a dangling edge has an end on its tree
side, and that end is dangling. -/
theorem not_isDanglingEdge_of_isLink [Finite V(G)] (hG : G.Connected) {e : β} {a b : α}
    (hl : G.IsLink e a b) (ha : ¬ G.IsDanglingVertex a) (hb : ¬ G.IsDanglingVertex b) :
    ¬ G.IsDanglingEdge e := by
  intro hd
  obtain ⟨c, z, K, hl', hK, hc, -⟩ := hd.exists_isTree hG
  have hcd := isDanglingVertex_of_mem_vertexSet_isTree hG hd hl' hK hc
  rcases hl.eq_and_eq_or_eq_and_eq hl' with ⟨rfl, -⟩ | ⟨-, rfl⟩
  · exact ha hcd
  · exact hb hcd

end Graph
