/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Gluing.Quotient
public import DV19.Examples.CoreSanity

/-!
# Sanity examples for `W/∼` and `φ_M` (DV19, §3.1 and Lemma 38)

* `DV19.CoreSanity.thetaDatum` (DV19, Figure `fig-gluing`, left): above a leaf of the tripod
  the two sheets are glued, so there is one vertex, of index 2; above the centre there are two
  vertices, of index 1. Its `φ_M` has degree 2 and not 1.
* The degenerate datum `pointDatum`: degree 2 over the one-vertex tree, both sheets glued. Its
  graph `W/∼` has one vertex, of index 2, and no edges.
-/

@[expose] public section

open Graph

namespace DV19.QuotientSanity

open CoreSanity GluingDatum

/-! ### The theta datum -/

/-- The vertex of `W/∼` above the vertex `x` of the tripod on sheet `i`. -/
abbrev thetaVertex (x : Fin 4) (i : Fin 2) : V(thetaDatum.graph) :=
  ⟨⟨⟨x, Set.mem_univ _⟩, Quotient.mk _ i⟩, Set.mem_univ _⟩

/-- Above a leaf both sheets are glued: one vertex, of index 2. -/
example : thetaDatum.vertexIndex (thetaVertex 1 0) = 2 := by
  have : {i : Fin 2 | Quotient.mk (thetaDatum.vertexRel ⟨1, Set.mem_univ _⟩) i =
      Quotient.mk _ 0} = Set.univ := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact Quotient.sound (thetaV_apply.mpr (Or.inl (by decide)))
  simp only [vertexIndex, this, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

example : thetaVertex 1 0 = thetaVertex 1 1 :=
  Subtype.ext (Sigma.ext rfl (heq_of_eq (Quotient.sound (thetaV_apply.mpr (Or.inl (by decide))))))

/-- Above the centre nothing is glued: two vertices, each of index 1. -/
example : thetaDatum.vertexIndex (thetaVertex 0 0) = 1 := by
  have : {i : Fin 2 | Quotient.mk (thetaDatum.vertexRel ⟨0, Set.mem_univ _⟩) i =
      Quotient.mk _ 0} = {0} := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
    exact (thetaV_apply.mp (Quotient.exact h)).resolve_left (by simp)
  simp only [vertexIndex, this, Set.ncard_singleton]

example : thetaVertex 0 0 ≠ thetaVertex 0 1 := by
  intro h
  have := (thetaV_apply.mp (Quotient.exact (eq_of_heq (Sigma.ext_iff.mp
    (Subtype.ext_iff.mp h)).2))).resolve_left (by simp)
  exact absurd this (by decide)

example : thetaDatum.graph.Connected := thetaDatum.connected_graph

example : thetaDatum.toDTMorphism.HasDegree 2 := thetaDatum.hasDegree_toDTMorphism

example : ¬ thetaDatum.toDTMorphism.HasDegree 1 := fun h ↦ by
  have h2 := thetaDatum.hasDegree_toDTMorphism ⟨0, Set.mem_univ _⟩
  rw [h ⟨0, Set.mem_univ _⟩] at h2
  exact absurd h2 (by decide)

/-! ### A degenerate datum: degree 2 over the one-vertex tree -/

/-- The one-vertex tree. -/
abbrev point : Graph ℕ ℕ := noEdge {0} ℕ

theorem edgeSet_point : E(point) = ∅ := rfl

instance : IsEmpty E(point) := ⟨fun t ↦ t.prop⟩

theorem point_isTree : point.IsTree :=
  ⟨connected_of_vertexSet_eq_singleton rfl, isForest_noEdge _⟩

theorem point_degree (x : ℕ) : point.degree x = 0 := by
  have : point.incidenceSet x = ∅ := by
    ext e
    simp [incidenceSet, Inc]
  rw [degree_eq_incidenceCount, incidenceCount_def, this, Set.ncard_empty]

/-- Degree 2 over the one-vertex tree, with both sheets glued. -/
def pointDatum : GluingDatum point 2 where
  vertexRel _ := ⊤
  edgeRel _ := ⊤
  isTree := point_isTree
  finite_vertexSet := Set.finite_singleton 0
  finite_edgeSet := by simp
  pos := by decide
  refinement _ t _ := isEmptyElim t
  connectedness
    | (.inl v, i), (.inl w, j) =>
      .rel _ _ ⟨Subtype.ext (v.prop.trans w.prop.symm), trivial⟩
    | (.inr t, _), _ => isEmptyElim t
    | _, (.inr t, _) => isEmptyElim t
  rh v i := by
    rw [finsum_of_isEmpty, point_degree]
    have : {j : Fin 2 | (⊤ : Setoid (Fin 2)) i j} = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ trivial
    simp only [this, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide

/-- `W/∼` has a single vertex. -/
example (A B : V(pointDatum.graph)) : A = B := by
  obtain ⟨⟨v, a⟩, -⟩ := A
  obtain ⟨⟨w, b⟩, -⟩ := B
  obtain rfl : v = w := Subtype.ext (v.prop.trans w.prop.symm)
  obtain ⟨i, rfl⟩ := Quotient.exists_rep a
  obtain ⟨j, rfl⟩ := Quotient.exists_rep b
  exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Quotient.sound trivial)))

/-- ... and no edges. -/
example : IsEmpty E(pointDatum.graph) := ⟨fun e ↦ isEmptyElim e.val.1⟩

example : pointDatum.toDTMorphism.HasDegree 2 := pointDatum.hasDegree_toDTMorphism

end DV19.QuotientSanity
