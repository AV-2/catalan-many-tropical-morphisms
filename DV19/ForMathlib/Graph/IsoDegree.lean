/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.Degree
public import TauCeti.Combinatorics.Graph.Isomorphism.Basic

/-!
# Isomorphisms preserve valencies

A Tau Ceti graph isomorphism preserves `Graph.degree` (incidences, with loops counted twice). Tau
Ceti has the two counts separately (`Graph.Iso.ncard_incidenceSet_vertexEquiv`,
`Graph.Iso.ncard_loopSet_vertexEquiv`), not the valency of DV19's `Graph.degree`.
-/

@[expose] public section

namespace Graph

variable {α β α' β' : Type*} {G : Graph α β} {H : Graph α' β'}

/-- An isomorphism preserves the valency of each vertex. -/
@[simp]
theorem Iso.degree_vertexEquiv (f : G.Iso H) (x : V(G)) :
    H.degree (f.vertexEquiv x).val = G.degree x.val := by
  rw [degree_def, degree_def, incidenceCount_def, incidenceCount_def,
    f.ncard_incidenceSet_vertexEquiv, f.ncard_loopSet_vertexEquiv]

end Graph

/-! ### Sanity examples -/

section Examples

open Graph

/-- Degenerate: the identity of the one-vertex graph keeps its valency `0`. -/
example : (noEdge ({0} : Set ℕ) ℕ).degree
    ((Iso.refl (noEdge ({0} : Set ℕ) ℕ)).vertexEquiv ⟨0, Set.mem_singleton 0⟩).val =
    (noEdge ({0} : Set ℕ) ℕ).degree 0 :=
  Iso.degree_vertexEquiv _ _

/-- A digon `0 ⇉ 1` and its identity: valency `2` at `0` on both sides. -/
example : (banana (0 : ℕ) 1 ({0, 1} : Set ℕ)).degree
    ((Iso.refl (banana (0 : ℕ) 1 ({0, 1} : Set ℕ))).vertexEquiv ⟨0, by simp⟩).val =
    (banana (0 : ℕ) 1 ({0, 1} : Set ℕ)).degree 0 :=
  Iso.degree_vertexEquiv _ _

end Examples
