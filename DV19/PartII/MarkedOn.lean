/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.MarkedMove
public import DV19.PartII.Theorem1

/-!
# The marked count of a family of classes

Var26, §4 (Prop. 4.9 and the proof of Theorem 1), for the classes in a set `C` only. If `C` is a
union of stars, that is, if related facet representatives (`DV19.FacetRep.Rel`,
`DV19.NFacetRep.Rel`) are both in `C` or both outside, then the classes of `C` balance at every
wall by themselves, and their count does not change along a segment or under a Whitehead move.
Theorem 1 is the case of all classes.

The definition `DV19.markedCountOn` and the theorems for `C` stand with their all-classes versions,
which are the case `C = univ`, in the files `MarkedWalk`, `MarkedTWall`, `MarkedNear` and
`MarkedMove`. This file has the invariance of the count of `C` under isomorphisms of graphs.
-/

@[expose] public section

open Graph Metric

namespace DV19

variable {α β : Type*} {n : ℕ}

/-- The count of the classes in `C` is carried along an isomorphism of graphs. -/
theorem markedCountOn_iso {α' β' : Type*} {H : Graph α β} {K : Graph α' β'} (φ : H.Iso K)
    (C : Set (MarkedClass K n)) (lam' : E(K) ≃ Fin (6 * n - 3)) (y : Fin (6 * n - 3) → ℝ) :
    markedCountOn C lam' y =
      markedCountOn (MarkedClass.isoEquiv φ ⁻¹' C) (φ.edgeEquiv.trans lam') y := by
  classical
  rw [markedCountOn, markedCountOn, finsum_mem_def, finsum_mem_def,
    ← finsum_comp_equiv (MarkedClass.isoEquiv φ)]
  refine finsum_congr fun c ↦ ?_
  have h : (MarkedClass.isoEquiv φ c).cone lam' = c.cone (φ.edgeEquiv.trans lam') ∧
      (MarkedClass.isoEquiv φ c).absMult lam' = c.absMult (φ.edgeEquiv.trans lam') := by
    induction c using Quotient.inductionOn with
    | h P =>
      constructor
      · change ((P.mapIso φ).labelling lam').cone = (P.labelling _).cone
        rw [MarkedRep.labelling_mapIso]
      · change |((P.mapIso φ).labelling lam').signedMult| = |(P.labelling _).signedMult|
        rw [MarkedRep.labelling_mapIso]
  rw [Set.indicator_apply, Set.indicator_apply]
  exact if_congr Iff.rfl (by rw [h.1, h.2]) rfl

end DV19
