/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.Contract
public import DV19.ForMathlib.Graph.IncMult

/-!
# The subgraph formed by a set of edges

`Graph.edgeInduce G F`: the edges of `G` in `F` and their ends. Mathlib's `Graph.restrict` keeps
every vertex of `G`, and `Graph.induce` takes a set of vertices; DV19 (§2.3, §5.4) needs the
subgraph of a target tree formed by some of its edges, e.g. a tree with a leaf path removed.
-/

@[expose] public section

open Graph

namespace Graph

variable {α β : Type*} {G : Graph α β} {F : Set β}

/-- The subgraph of `G` formed by the edges of `F` and their ends. (Mathlib's `Graph.restrict`
keeps every vertex.) -/
def edgeInduce (G : Graph α β) (F : Set β) : Graph α β :=
  (G.restrict F).induce {v | ∃ e ∈ F, G.Inc e v}

/-- The links of `G.edgeInduce F` are the links of `G` along edges of `F`. -/
@[simp]
theorem edgeInduce_isLink {e : β} {x y : α} :
    (G.edgeInduce F).IsLink e x y ↔ e ∈ F ∧ G.IsLink e x y := by
  simp only [edgeInduce, induce_isLink, restrict_isLink, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h, _, _⟩ ↦ h, fun ⟨he, h⟩ ↦ ⟨⟨he, h⟩, ⟨e, he, h.inc_left⟩, ⟨e, he, h.inc_right⟩⟩⟩

/-- The vertices of `G.edgeInduce F` are the ends of the edges of `F`. -/
theorem mem_vertexSet_edgeInduce {x : α} : x ∈ V(G.edgeInduce F) ↔ ∃ e ∈ F, G.Inc e x :=
  Iff.rfl

/-- The edges of `G.edgeInduce F` are the edges of `G` in `F`. -/
theorem edgeSet_edgeInduce : E(G.edgeInduce F) = F ∩ E(G) := by
  ext e
  refine ⟨fun he ↦ ?_, fun ⟨heF, heG⟩ ↦ ?_⟩
  · obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet he
    exact ⟨(edgeInduce_isLink.mp h).1, (edgeInduce_isLink.mp h).2.edge_mem⟩
  · obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet heG
    exact (edgeInduce_isLink.mpr ⟨heF, h⟩).edge_mem

/-- An edge of `G.edgeInduce F` is in `F`. -/
theorem mem_of_mem_edgeSet_edgeInduce {e : β} (he : e ∈ E(G.edgeInduce F)) : e ∈ F :=
  ((Set.ext_iff.mp edgeSet_edgeInduce e).mp he).1

/-- `G.edgeInduce F` is a subgraph of `G`. -/
theorem edgeInduce_le : G.edgeInduce F ≤ G :=
  (induce_le (G := G.restrict F) (X := {v | ∃ e ∈ F, G.Inc e v})
    fun _ ⟨_, _, h⟩ ↦ h.vertex_mem).trans restrict_le

/-- A subgraph of a loopless graph is loopless. -/
instance [G.Loopless] : (G.edgeInduce F).Loopless := Loopless.anti edgeInduce_le

/-- `G.edgeInduce F` has finitely many edges when `G` has. -/
instance [Finite E(G)] : Finite E(G.edgeInduce F) :=
  Finite.Set.subset E(G) edgeInduce_le.edgeSet_mono

/-- `G.edgeInduce F` has finitely many vertices when `G` has. -/
instance [Finite V(G)] : Finite V(G.edgeInduce F) :=
  Finite.Set.subset V(G) edgeInduce_le.vertexSet_mono

/-- The subgraph formed by a set of edges depends only on which edges of the graph it contains. -/
theorem edgeInduce_congr {F F' : Set β} (h : ∀ e ∈ E(G), e ∈ F ↔ e ∈ F') :
    G.edgeInduce F = G.edgeInduce F' := by
  refine Graph.ext ?_ fun e x y ↦ ?_
  · ext x
    simp only [mem_vertexSet_edgeInduce]
    exact ⟨fun ⟨e, he, hi⟩ ↦ ⟨e, (h e hi.edge_mem).mp he, hi⟩,
      fun ⟨e, he, hi⟩ ↦ ⟨e, (h e hi.edge_mem).mpr he, hi⟩⟩
  · simp only [edgeInduce_isLink]
    exact ⟨fun ⟨he, hl⟩ ↦ ⟨(h e hl.edge_mem).mp he, hl⟩,
      fun ⟨he, hl⟩ ↦ ⟨(h e hl.edge_mem).mpr he, hl⟩⟩

/-- An edge of `F` meets the vertices of `K.edgeInduce F` as in `K`. -/
theorem incMult_edgeInduce_of_mem {e : β} (he : e ∈ F) (x : α) :
    (G.edgeInduce F).incMult e x = G.incMult e x := by
  classical
  have hinc : (G.edgeInduce F).Inc e x ↔ G.Inc e x :=
    ⟨fun ⟨y, h⟩ ↦ ⟨y, (edgeInduce_isLink.mp h).2⟩, fun ⟨y, h⟩ ↦ ⟨y, edgeInduce_isLink.mpr ⟨he, h⟩⟩⟩
  have hloop : (G.edgeInduce F).IsLoopAt e x ↔ G.IsLoopAt e x :=
    ⟨fun h ↦ (edgeInduce_isLink.mp h).2, fun h ↦ edgeInduce_isLink.mpr ⟨he, h⟩⟩
  rw [incMult_eq_add, incMult_eq_add]
  simp only [hinc, hloop]

/-- An edge outside `F` does not meet the vertices of `K.edgeInduce F`. -/
theorem incMult_edgeInduce_of_notMem {e : β} (he : e ∉ F) (x : α) :
    (G.edgeInduce F).incMult e x = 0 :=
  incMult_eq_zero _ fun ⟨_, h⟩ ↦ he (edgeInduce_isLink.mp h).1

end Graph
