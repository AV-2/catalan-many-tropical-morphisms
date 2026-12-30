# The paper and the Lean code, statement by statement

Paper: A. Vargas, *Catalan-many tropical morphisms to trees; Part II: A space and a count*
(arXiv:2609.09109). This table follows the revised version of December 2026 (to be submitted, and to
replace version 1 on arXiv); the statements of Sections 1 to 5 have the same numbers in version 1. "Part I" is J. Draisma and A. Vargas, arXiv:1909.12924.

The status of a statement is one of

* **same**: proved in Lean, with the argument of the paper (or of the paper it cites);
* **other**: proved in Lean, with a different argument;
* **definition**: the notion is defined in Lean;
* **statement only**: stated in Lean, not proved (none);
* **no**: not formalized.

The comparison of the arguments was made by the AI agents that wrote the code; no person has checked it.
Names are in the namespace `DV19` unless they start with `Graph.` or `Matrix.`.

## Introduction

| Paper | Lean | Status |
| :-- | :-- | :-- |
| Theorem 1, the count at general points | `sum_fibre_absMult_eq_catalan_of_one_le` (points in top-dimensional cells; lengths general and pairwise distinct), `sum_fullFibre_absMult_eq_catalan_of_one_le` (all morphisms of the degree; lengths also very general), `markedCount_eq_catalan_of_one_le` (marked form) | same strategy: caterpillars of loops, balancing, wall crossing, connectivity |
| Theorem 1, `Π` is surjective | `exists_isFD_mem_closedCone` | other: one datum over each trivalent type from the count, then Part I's walk along segments |
| Theorem 1, finite fibres | only the finiteness at general points, in the statements above | no (in general) |
| Theorem 1, connected through codimension 1; the space `G^trop` | – | no |
| Theorem 1, the multiplicities are positive integers | `GluingDatum.IsFD.exists_int_signedMult_eq` (integer), and the matrix is invertible | other: the columns of the leaf edges are even, without the toric reading of Lemma 4.3 |
| The dense open locus where the fibres capture all morphisms | `subset_closure_generalLocus`, `isOpen_generalLocus` | same |
| Corollary 2, tree gonality at most `⌈g/2⌉ + 1` | `Realization.treeGonality_le_genus` | other (as for surjectivity); odd genus by the bridge and loop of Part I |
| The indexed branched cover (sketch) | – | no |

## Sections 1 and 2: graphs, metric graphs, morphisms (mostly from Part I)

| Paper | Lean | Status |
| :-- | :-- | :-- |
| Lemma 1.1 (essential model; Part I, Lemma 3) | `Realization.exists_isEssential_isometric`, `Realization.IsEssential.refines` | same |
| Definition 1.2 (dangling) | `Graph.IsDanglingEdge`, `Graph.IsDanglingVertex`, `Graph.deleteDangling` | definition |
| Lemma 1.3 (Part I, Lemma 5) | `Realization.isLengthIso_combinatorialType` | same |
| Lemma 1.4 (Part I, Lemma 6) | `exists_trivalent_contract` | same |
| Definition 1.5, the space `M_g^trop` | `closedCone`, `Realization.ofClosedCone` (its cones; not the quotient space) | no (the space) |
| Lemma 1.6 | the isometries of the Lean code are defined combinatorially (`MorphismRealization.TropEquiv`) | no |
| Definitions 2.1, 2.5, Construction 2.6, Definition 2.7 | `DTMorphism`, `TropicalMorphism`, `MorphismRealization` | definition (Construction 2.6 from a continuous map: no) |
| Lemma 2.2 (degree) | `DTMorphism.degreeAt_eq_degreeAt` | same |
| Lemma 2.3 (Part I, Lemma 13) | `DTMorphism.r_eq` | same |
| Lemma 2.4 (Riemann–Hurwitz, Part I, Lemma 15) | `DTMorphism.riemann_hurwitz` | same |
| Definitions 2.9, 2.10 (Part I, Lemma 24) | `MorphismRealization.IsCombinatorialTypeOf`, `DTMorphism.IsCombinatorialType`, `MorphismRealization.isIso_of_isCombinatorialType` | same |
| Proposition 2.11 | `GluingDatum.rh_limit` | same |
| Construction 2.12 | `combinatorialType` | definition |
| Proposition 2.13 (dimension of the cone) | `DTMorphism.dimCone_le` (the upper bound) | same, the bound only |
| Lemma 2.14 | `DTMorphism.IsCombinatorialType.three_le_change_add_degree` | same |
| Definitions 2.15, 2.16, 2.18, 2.19 | `DTMorphism.IsChangeMinimal`, `DTMorphism.DanglingNoGlue`, `DTMorphism.NoReturn`, `DTMorphism.PassOnce`, `GluingDatum.IsPossiblyFullDim` | definition |
| Lemma 2.17 (Part I, Lemmas 53, 56, 60) | `DTMorphism.IsChangeMinimal.danglingNoGlue`, `DTMorphism.IsChangeMinimal.noReturn`, `DTMorphism.IsChangeMinimal.passOnce` | same |
| Lemma 2.20 (Part I, Lemma 54) | `DTMorphism.DanglingNoGlue.r_eq` | same |
| Proposition 2.21 (Part I, Proposition 57) | `DTMorphism.local_cases_of_isChangeMinimalAt` | same |
| Lemma 2.22 (Part I, Lemma 74) | `GluingDatum.IsLimit.limit_properties` | same |
| Definition 2.23, Lemma 2.24 (Part I, Lemma 69) | `GluingDatum.Labelling`, `GluingDatum.CompatibleAt.matrix_apply_of_ne` | same |
| Proposition 2.25 (at most two indices) and the forbidden local parts | `GluingDatum.IsFD.edgeIndex_eq_one_of_leaf`, `GluingDatum.IsFD.edgeIndex_two_values` | other: inside the morphism, by equal or dependent columns, without contracting and regrowing |

## Section 3: the space, caterpillars of loops

| Paper | Lean | Status |
| :-- | :-- | :-- |
| Definition 3.1 (the space) | – | no |
| Example 3.2 (genus 2) | `GluingDatum.IsFD.nonempty_iso_theta_or_dumbbell` | other |
| Lemmas 3.3, 3.4 (orbits) | only their use for pairwise distinct lengths | no |
| Definition 3.5 | `caterpillarOfLoops` | definition |
| Example 3.6 | examples in `PartII/CaterpillarTree` and `PartII/CaterpillarCount` | same |
| Remark 3.7 | – | no |
| Lemma 3.8 (Part I, Lemma 79) | `GluingDatum.IsFD.caterpillar_loop` | same |
| Lemma 3.9 | `GluingDatum.IsFD.caterpillar_passesOver_iff`, `GluingDatum.IsFD.caterpillar_core` | same |
| Proposition 3.10 | `GluingDatum.IsFD.caterpillar_slopes`, `IsSlopeSeq.exists_isFD_caterpillar`, `GluingDatum.IsFD.caterpillar_unique` | for marked morphisms; (1) and the existence in (2): same; the uniqueness in (2): other (the cores are matched, then the attachments of the dangling sheets) |
| Lemma 3.11 (ballot sequences) | `nat_card_slopeSeq` | same |
| Proposition 3.12 | `MarkedCaterpillar.nat_card_quotient` (marked count; the count at a fibre follows from Theorem 1); the connecting paths: no | same, in part |
| Remark 3.13 | – | no |

## Section 4: wall crossing

| Paper | Lean | Status |
| :-- | :-- | :-- |
| Proposition 4.1 (general paths) | `markedCount_eq_of_isGeneral` (the marked count takes one value at all general points); the statement about paths and fibres is not formalized | no, as stated |
| Definition 4.2 (multiplicity) | `GluingDatum.Labelling.signedMult` | definition |
| Lemma 4.3 (toric multiplicity) | – (integrality only: `GluingDatum.IsFD.exists_int_signedMult_eq`) | no |
| Remark 4.4 (the sign of the multiplicity) | signs are compared under compatible labellings (`GluingDatum.CompatibleAt`); the remark itself is not a statement in Lean | no |
| Lemma 4.5 (edge denominators) | `GluingDatum.IsFD.rowDen_cases` | same |
| Remark 4.6, Example 4.7 | `GluingDatum.IsStarList`, `GluingDatum.CompatibleMember.SameBranchVia` (the multiset of Remark 4.6) | definition; the example: no |
| Proposition 4.8 (balancing), (1) | `GluingDatum.star_trivalent` | same |
| Proposition 4.8, (2) | `GluingDatum.star_nontrivalent` | same |
| Proposition 4.9 (wall crossing) | `markedCount_eq_of_isGeneral` with the balancing above | other: in marked form, the balance at a point of one wall, then all general points at once instead of a path |
| Lemma 4.10 (cited from Caporaso) | `Graph.exists_reflTransGen_isWhiteheadMove_iso` | other: trivalent graphs of equal genus are joined by Whitehead moves; the route is N. Pflueger's |

## Section 5: constructions

| Paper | Lean | Status |
| :-- | :-- | :-- |
| Lemma 5.1 (rigidity above `w₀`) | `GluingDatum.IsLimit.nontrivalent_vertex` | same |
| Lemma 5.2 (determinants and multiplicities) | `GluingDatum.CompatibleMember.det_mul_eq_of_card_add_one`, `GluingDatum.CompatibleMember.signedMult_eq_of_card_add_one` | same; (1) is one identity of determinants that covers the leaf case |
| The case work of §5 | `PartII/V4`, `PartII/V3`, `PartII/V2` and their rows | same |

## Section 6: computation and formalization

Lemma 6.1, Table 1 and the programs: **no**. The programs are not formally verified, as the paper says.

## What the paper uses from Part I

| Part I | Lean | Status |
| :-- | :-- | :-- |
| Lemma 13 | `DTMorphism.r_eq` | same |
| Lemma 15 | `DTMorphism.riemann_hurwitz` | same |
| Lemma 24 | `MorphismRealization.isIso_of_isCombinatorialType` | same |
| Lemmas 53, 56, 60 | the three lemmas under 2.17 above | same |
| Lemma 54 | `DTMorphism.DanglingNoGlue.r_eq` | same |
| Proposition 57 | `DTMorphism.local_cases_of_isChangeMinimalAt` | same |
| Lemma 59 | `DTMorphism.existsUnique_passesOver_of_leaf` | same |
| Proposition 61, with Lemma 60 | `GluingDatum.IsFD.den_edgeLengthMatrixRat` | same |
| Lemma 69 | `GluingDatum.CompatibleAt.matrix_apply_of_ne` | same |
| Lemma 74 | `GluingDatum.IsLimit.limit_properties` | same |
| Lemma 79 | `DTMorphism.exists_passesOver_iff_of_loop_bridge` | same |
| Lemma 87 | `GluingDatum.vertexSet_ndFibre` | same |
| Sections 4 and 6.7 (local constructions at walls) | `Gluing/`, `Constructions/` (`W2`, `W3`, `W4` and their members) | same |
