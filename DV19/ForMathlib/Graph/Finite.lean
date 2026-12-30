/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import TauCeti.Combinatorics.Graph.Isomorphism.Basic
public import Mathlib.Data.Fintype.Sets

/-!
# Finitely many graphs, finitely many isomorphisms

On finite vertex and edge types there are finitely many graphs (`Graph.instFinite`): a graph is
determined by its vertex set and its links (`Graph.ext`), and a family of propositions is finite
data (Mathlib's `Prop.fintype`). Between two graphs with finitely many vertices and edges there
are finitely many isomorphisms (`Graph.Iso.instFinite`, by `Graph.Iso.ext`). Used for the
finiteness of the marked classes of Theorem 1 (Var26, 4a).
-/

@[expose] public section

namespace Graph

variable {α β α' β' : Type*}

/-- There are finitely many graphs on finite vertex and edge types. -/
instance instFinite [Finite α] [Finite β] : Finite (Graph α β) :=
  Finite.of_injective (fun G : Graph α β ↦ (V(G), G.IsLink)) fun G H h ↦ by
    simp only [Prod.mk.injEq] at h
    exact Graph.ext h.1 fun e x y ↦ by rw [h.2]

/-- There are finitely many isomorphisms out of a graph with finitely many vertices and edges. -/
instance Iso.instFinite {G : Graph α β} {H : Graph α' β'} [Finite V(G)] [Finite E(G)] :
    Finite (G.Iso H) :=
  Finite.of_injective (fun f : G.Iso H ↦ (f.vertexEquiv, f.edgeEquiv)) fun f f' h ↦ by
    simp only [Prod.mk.injEq] at h
    exact Iso.ext h.1 h.2

/-- Sanity check: there are finitely many graphs with two vertex labels and one edge label. -/
example : Finite (Graph Bool Unit) := inferInstance

/-- Sanity check, degenerate: graphs on empty types (only the empty graph). -/
example : Finite (Graph Empty Empty) := inferInstance

end Graph
