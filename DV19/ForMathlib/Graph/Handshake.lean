/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.Degree

/-!
# The handshake lemma for finite loopless graphs

The valencies of a finite loopless graph add up to twice its number of edges.

Mathlib's `SimpleGraph.sum_degrees_eq_twice_card_edges` is the statement for simple graphs, and
Tau Ceti has the version for orientations (`Orientation.sum_indegree`); neither covers `Graph α
β` with parallel edges (`sum_degree`, `sum_incidenceCount`).

## Main statements

* `Graph.incidenceCount_eq_card_filter`: the incidence count as the size of a `Finset` of edges.
* `Graph.card_filter_inc_eq_two`: a non-loop edge has two ends.
* `Graph.sum_degree_eq_two_mul_card_edgeSet`: the handshake lemma.
-/

@[expose] public section

open Finset

namespace Graph

variable {α β : Type*} (G : Graph α β)

open scoped Classical in
/-- The incidence count at `x` is the number of edges of `G` incident to `x`. -/
theorem incidenceCount_eq_card_filter [Fintype E(G)] (x : α) :
    G.incidenceCount x = #{e : E(G) | G.Inc e.val x} := by
  have h : G.incidenceSet x = (({e : E(G) | G.Inc e.val x} : Finset E(G)).map
      (Function.Embedding.subtype _) : Set β) := by
    ext e
    simp only [coe_map, Function.Embedding.subtype_apply, Set.mem_image, mem_coe, mem_filter,
      mem_univ, true_and, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun h ↦ ⟨h.edge_mem, h⟩, fun ⟨_, h⟩ ↦ h⟩
  rw [incidenceCount_def, h, Set.ncard_coe_finset, card_map]

open scoped Classical in
/-- An edge of a loopless graph has exactly two ends. -/
theorem card_filter_inc_eq_two [G.Loopless] [Fintype V(G)] (e : E(G)) :
    #{x : V(G) | G.Inc e.val x.val} = 2 := by
  obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet e.prop
  rw [card_eq_two]
  refine ⟨⟨x, h.left_mem⟩, ⟨y, h.right_mem⟩, fun hxy ↦ h.ne (congrArg Subtype.val hxy), ?_⟩
  ext ⟨z, hz⟩
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Subtype.mk.injEq]
  exact ⟨fun hi ↦ hi.eq_or_eq_of_isLink h, fun hi ↦ hi.elim (· ▸ h.inc_left) (· ▸ h.inc_right)⟩

/-- The handshake lemma: in a finite loopless graph the valencies add up to twice the number of
edges. -/
theorem sum_degree_eq_two_mul_card_edgeSet [G.Loopless] [Fintype V(G)] [Fintype E(G)] :
    ∑ x : V(G), G.degree x.val = 2 * Fintype.card E(G) := by
  classical
  simp_rw [degree_eq_incidenceCount, incidenceCount_eq_card_filter, card_filter]
  rw [sum_comm]
  simp_rw [← card_filter, card_filter_inc_eq_two, sum_const, card_univ, smul_eq_mul, mul_comm]

end Graph
