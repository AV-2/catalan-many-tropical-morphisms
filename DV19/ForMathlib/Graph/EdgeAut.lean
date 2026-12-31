/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import TauCeti.Combinatorics.Graph.Isomorphism.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.GroupTheory.Perm.Basic

/-!
# The automorphisms of a graph acting on its edges

`Aut_E(G) ≤ Sym(E(G))`, the permutations of the edges induced by automorphisms of `G`
(`Graph.edgeAut`). It is the image of `Aut(G)` in `Sym(E(G))`: automorphisms that act trivially
on the edges, such as swapping the two vertices of a theta graph, are not seen. Var26, Lemma 6.1,
counts the labelled versions of a chamber with it (`n_c =
|Aut_E(H)| / |Aut_E(φ_c)|`).
-/

@[expose] public section

namespace Graph

variable {α β : Type*}

/-- `Aut_E(G)`: the permutations of `E(G)` induced by automorphisms of `G` (`CompletenessByVolume`,
§1). The nearest notion, Tau Ceti's `SerreGraph.Aut`, is for Serre graphs; on a `Graph α β` the
isomorphisms `G.Iso G` carry no group structure, so the image is defined directly. -/
def edgeAut (G : Graph α β) : Subgroup (Equiv.Perm E(G)) where
  carrier := {σ | ∃ f : G.Iso G, f.edgeEquiv = σ}
  mul_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨g.trans f, by rw [Iso.trans_edgeEquiv, Equiv.Perm.mul_def]⟩
  one_mem' := ⟨Iso.refl G, Iso.refl_edgeEquiv G⟩
  inv_mem' := by
    rintro _ ⟨f, rfl⟩
    exact ⟨f.symm, Iso.symm_edgeEquiv f⟩

/-- Sanity check: the edge map of an automorphism lies in `Aut_E(G)`. -/
example (G : Graph α β) (f : G.Iso G) : f.edgeEquiv ∈ G.edgeAut :=
  ⟨f, rfl⟩

/-- Sanity check, degenerate: a graph without edges has the trivial group `Aut_E = ⊤ = ⊥`. -/
example (G : Graph α β) [IsEmpty E(G)] : G.edgeAut = ⊤ :=
  eq_top_iff.mpr fun σ _ ↦ by
    rw [Subsingleton.elim σ 1]
    exact G.edgeAut.one_mem

/-- Membership in `Aut_E(G)`. -/
theorem mem_edgeAut {G : Graph α β} {σ : Equiv.Perm E(G)} :
    σ ∈ G.edgeAut ↔ ∃ f : G.Iso G, f.edgeEquiv = σ :=
  Iff.rfl

end Graph
