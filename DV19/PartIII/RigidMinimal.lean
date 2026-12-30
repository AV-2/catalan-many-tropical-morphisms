/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartIII.Loops

/-!
# Rigid change-minimal gluing data (step B)

`DV19.GluingDatum.IsRigidMinimal`: the morphism of the datum is change-minimal and of full rank,
and the graph has genus at least `2` and is trivalent after deleting the dangling parts. A
full-dimensional datum (`DV19.GluingDatum.IsFD`) has these properties, and so has a morphism that
is rigid relative to a set of edges (`DV19.RelRep`), for which `g = 2 d - 2` fails. The local
lemmas on chambers (its stem, its stem end) use only these properties.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)]

/-- The morphism of `M` is change-minimal and of full rank, and `M.graph` has genus at least `2` and
non-dangling valencies at most `3`. Weaker than `DV19.GluingDatum.IsFD`: the genus and the degree
are not related. -/
structure IsRigidMinimal (M : GluingDatum T d) : Prop where
  /-- The morphism is change-minimal. -/
  isChangeMinimal : M.toDTMorphism.IsChangeMinimal
  /-- The edge-length matrix is injective. -/
  hasFullRank : M.toDTMorphism.HasFullRank
  /-- The genus is at least `2`. -/
  two_le_genus : 2 ≤ M.graph.genus
  /-- The graph is trivalent without its dangling parts. -/
  ndDegree_le_three : ∀ x : Σ v : V(T), Quotient (M.vertexRel v), M.graph.ndDegree x ≤ 3

variable {M : GluingDatum T d}

theorem IsRigidMinimal.danglingNoGlue (hM : M.IsRigidMinimal) :
    M.toDTMorphism.DanglingNoGlue := by
  have := M.finite_vertexSet.to_subtype
  exact DTMorphism.IsChangeMinimal.danglingNoGlue _ M.connected_graph hM.isChangeMinimal
    hM.hasFullRank

/-- `H(M)` is trivalent. -/
theorem IsRigidMinimal.degree_combinatorialType_eq_three (hM : M.IsRigidMinimal)
    {x : Σ v : V(T), Quotient (M.vertexRel v)} (hx : x ∈ V(combinatorialType M.graph)) :
    (combinatorialType M.graph).degree x = 3 := by
  have hg := hM.two_le_genus
  have : M.graph.deleteDangling.Loopless :=
    ⟨fun e x h ↦ M.graph.not_isLoopAt e x (deleteDangling_isLink.mp h).1⟩
  have h3 := three_le_degree_combinatorialType M.connected_graph hg hx
  rw [degree_combinatorialType M.connected_graph hg hx] at h3 ⊢
  have hnd := hM.ndDegree_le_three x
  rw [degree_eq_incidenceCount]
  exact le_antisymm hnd (by rwa [degree_eq_incidenceCount] at h3)

/-- A full-dimensional datum is rigid and change-minimal. -/
theorem IsFD.isRigidMinimal {g : ℤ} (hM : M.IsFD g) : M.IsRigidMinimal :=
  ⟨hM.isChangeMinimal, hM.hasFullRank, hM.two_le_genus, hM.ndDegree_le_three⟩

end GluingDatum

end DV19
