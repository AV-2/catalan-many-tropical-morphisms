/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import TauCeti.Combinatorics.Graph.Incidence.Basic

/-!
# Valency of a vertex of a multigraph, loops counted twice

DV19, §1.1: "The *valency* `val A` of `A` is the number of edges in `E(A)`, with loops counting
twice."

Tau Ceti's `Graph.incidenceCount` counts a loop once and `Graph.nonloopIncidenceCount` not at all;
`SerreGraph.degree` on `Graph.toSerreGraph` counts a loop twice but takes values in `ℕ∞` on the
subtype of vertices. `Graph.degree` is the `ℕ`-valued count with the paper's convention, named as
in Nelson's `apnelson1/Matroid` and as `SimpleGraph.degree`.

## Main definitions

* `Graph.degree G x`: the valency of `x` in `G`, loops counted twice.
* `Graph.incMult G e x`: how often the edge `e` meets `x` (2 for a loop, as in Nelson's `incFun`).
-/

@[expose] public section

namespace Graph

variable {α β : Type*} (G : Graph α β)

/-- DV19, §1.1. The *valency* of `x` in `G`: the number of edges incident to `x`, with loops
counting twice. It is `0` when `x` is incident to infinitely many edges (`Set.ncard`). -/
noncomputable def degree (x : α) : ℕ :=
  G.incidenceCount x + (G.loopSet x).ncard

theorem degree_def (x : α) : G.degree x = G.incidenceCount x + (G.loopSet x).ncard := rfl

/-- In a loopless graph the valency is the incidence count. -/
theorem degree_eq_incidenceCount [G.Loopless] (x : α) : G.degree x = G.incidenceCount x := by
  simp [degree_def, loopSet_eq_empty]

/-- The valency counts non-loop edges once and loops twice. -/
theorem degree_eq_nonloopIncidenceCount_add (x : α) [Finite E(G)] :
    G.degree x = G.nonloopIncidenceCount x + 2 * (G.loopSet x).ncard := by
  have h := G.nonloopIncidenceCount_add_ncard_loopSet x (G.finite_incidenceSet x)
  rw [degree_def]
  omega

/-- A vertex of odd valency in a finite graph meets an edge that is not a loop. -/
theorem exists_isLink_ne_of_odd_degree [Finite E(G)] {x : α}
    (h : Odd (G.degree x)) : ∃ e y, G.IsLink e x y ∧ x ≠ y := by
  have hd := G.degree_eq_nonloopIncidenceCount_add x
  have hfin : (G.incidenceSet x \ G.loopSet x).Finite :=
    ((Set.toFinite E(G)).subset fun e he ↦ (he : G.Inc e x).edge_mem).subset Set.sdiff_subset
  have hpos : (G.incidenceSet x \ G.loopSet x).Nonempty := by
    rw [← Set.ncard_pos hfin, ← nonloopIncidenceCount_def]
    by_contra h0
    obtain ⟨k, hk⟩ := h
    omega
  obtain ⟨e, ⟨y, hy⟩, hnl⟩ := hpos
  refine ⟨e, y, hy, fun hxy ↦ hnl ?_⟩
  rw [← hxy] at hy
  exact hy

open scoped Classical in
/-- The number of times the edge `e` meets the vertex `x`: `2` if `e` is a loop at `x`, `1` if `e`
is another edge incident to `x`, `0` otherwise. Nelson's `Graph.incFun` is the same count as a
finitely supported function. -/
noncomputable def incMult (e : β) (x : α) : ℕ :=
  if G.IsLoopAt e x then 2 else if G.Inc e x then 1 else 0

end Graph

/-! ### Sanity examples -/

section Examples

open Graph

/-- One vertex with one loop: valency 2 (the loop counts twice). -/
example : (bouquet (0 : ℕ) ({0} : Set ℕ)).degree 0 = 2 := by
  simp [degree_def, loopSet_bouquet]

/-- Three parallel edges between two vertices: valency 3 at each end. -/
example : (banana (0 : ℕ) 1 ({0, 1, 2} : Set ℕ)).degree 0 = 3 := by
  rw [degree_def, incidenceCount_banana_left, loopSet_banana_left _ _ _ (by decide)]
  simp [Set.ncard_insert_of_notMem]

/-- An isolated vertex has valency 0. -/
example : (noEdge ({0} : Set ℕ) ℕ).degree 0 = 0 := by
  simp [degree_def, incidenceCount_noEdge]

end Examples
