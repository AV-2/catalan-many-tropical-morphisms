# The paper and the Lean code, statement by statement

Paper: A. Vargas, *Catalan-many tropical morphisms to trees; Part II: A space and a count*
(arXiv:2609.09109). This table follows the revised version of December 2026, which is to
replace version 1 on arXiv; the statements of Sections 1 to 5 have the same numbers in version 1. "Part I" is J. Draisma and A. Vargas, arXiv:1909.12924.

The status of a statement is one of

* **same**: proved in Lean, with the argument of the paper (or of the paper it cites);
* **other**: proved in Lean, with a different argument;
* **definition**: the notion is defined in Lean;
* **statement only**: stated in Lean, not proved (none);
* **no**: not formalized.

The comparison of the arguments was made by the AI agents that wrote the code; no person has checked it.
Names are in the namespace `DV19` unless they start with `Graph.` or `Matrix.`.

**Reviewed by the author: 0 of 90.** *Reviewed* means that the author has compared the formal
statement, with its definitions, with the paper; Lean checks the proofs, not this. The count is of the
distinct Lean names in the tables, definitions included, each counted once.

## Introduction

| Paper | Lean | Status | Reviewed by the author |
| :-- | :-- | :-- | :-- |
| Theorem 1, the count at general points | `sum_fibre_absMult_eq_catalan_of_one_le` (points in top-dimensional cells; lengths general and pairwise distinct), `sum_fullFibre_absMult_eq_catalan_of_one_le` (all morphisms of the degree; lengths also very general), `markedCount_eq_catalan_of_one_le` (marked form) | same strategy: caterpillars of loops, balancing, wall crossing, connectivity | not yet |
| Theorem 1, `Π` is surjective | `spaceFibre_nonempty` (every connected metric graph of genus `g`); a second proof at trivalent graphs: `exists_isFD_mem_closedCone` | same, over one type at a time (the second proof: other, by Part I's walk along segments) | not yet |
| Theorem 1, finite fibres | `finite_spaceFibre` (every metric graph) | same | not yet |
| Theorem 1, connected through codimension 1 | `FDRep.reflTransGen_adj` (any two full-dimensional cones are joined by a chain of them in which neighbours share a facet; the topological space is not built) | same, except for the exchange of two ballot entries (see Proposition 3.12) | not yet |
| Theorem 1, the multiplicities are positive integers | `GluingDatum.IsFD.exists_pos_abs_signedMult_eq` | same (through Lemma 4.3) | not yet |
| The dense open locus where the fibres capture all morphisms | `subset_closure_generalLocus`, `isOpen_generalLocus` | same | not yet |
| Corollary 2, tree gonality at most `⌈g/2⌉ + 1` | `Realization.treeGonality_le_genus` | other (it uses the second proof of surjectivity above); odd genus by the bridge and loop of Part I | not yet |
| The indexed branched cover (sketch) | – | no | – |

## Sections 1 and 2: graphs, metric graphs, morphisms (mostly from Part I)

| Paper | Lean | Status | Reviewed by the author |
| :-- | :-- | :-- | :-- |
| Lemma 1.1 (essential model; Part I, Lemma 3) | `Realization.exists_isEssential_isometric`, `Realization.IsEssential.refines` | same | not yet |
| Definition 1.2 (dangling) | `Graph.IsDanglingEdge`, `Graph.IsDanglingVertex`, `Graph.deleteDangling` | definition | not yet |
| Lemma 1.3 (Part I, Lemma 5) | `Realization.isLengthIso_combinatorialType` | same | not yet |
| Lemma 1.4 (Part I, Lemma 6) | `exists_trivalent_contract` | same | not yet |
| Definition 1.5, the space `M_g^trop` | `closedCone`, `Realization.ofClosedCone` (its cones; not the quotient space) | no (the space) | not yet |
| Lemma 1.6 | the isometries of the Lean code are defined combinatorially (`MorphismRealization.TropEquiv`) | no | not yet |
| Definitions 2.1, 2.5, Construction 2.6, Definition 2.7 | `DTMorphism`, `TropicalMorphism`, `MorphismRealization` | definition (Construction 2.6 from a continuous map: no) | not yet |
| Lemma 2.2 (degree) | `DTMorphism.degreeAt_eq_degreeAt` | same | not yet |
| Lemma 2.3 (Part I, Lemma 13) | `DTMorphism.r_eq` | same | not yet |
| Lemma 2.4 (Riemann–Hurwitz, Part I, Lemma 15) | `DTMorphism.riemann_hurwitz` | same | not yet |
| Definitions 2.9, 2.10 (Part I, Lemma 24) | `MorphismRealization.IsCombinatorialTypeOf`, `DTMorphism.IsCombinatorialType`, `MorphismRealization.isIso_of_isCombinatorialType` | same | not yet |
| Proposition 2.11 | `GluingDatum.rh_limit` | same | not yet |
| Construction 2.12 | `combinatorialType` | definition | not yet |
| Proposition 2.13 (dimension of the cone) | `DTMorphism.dimension_formula` | same | not yet |
| Lemma 2.14 | `DTMorphism.IsCombinatorialType.three_le_change_add_degree` | same | not yet |
| Definitions 2.15, 2.16, 2.18, 2.19 | `DTMorphism.IsChangeMinimal`, `DTMorphism.DanglingNoGlue`, `DTMorphism.NoReturn`, `DTMorphism.PassOnce`, `GluingDatum.IsPossiblyFullDim` | definition | not yet |
| Lemma 2.17 (Part I, Lemmas 53, 56, 60) | `DTMorphism.IsChangeMinimal.danglingNoGlue`, `DTMorphism.IsChangeMinimal.noReturn`, `DTMorphism.IsChangeMinimal.passOnce` | same | not yet |
| Lemma 2.20 (Part I, Lemma 54) | `DTMorphism.DanglingNoGlue.r_eq` | same | not yet |
| Proposition 2.21 (Part I, Proposition 57) | `DTMorphism.local_cases_of_isChangeMinimalAt` | same | not yet |
| Lemma 2.22 (Part I, Lemma 74) | `GluingDatum.IsLimit.limit_properties` | same | not yet |
| Definition 2.23, Lemma 2.24 (Part I, Lemma 69) | `GluingDatum.Labelling`, `GluingDatum.CompatibleAt.matrix_apply_of_ne` | same | not yet |
| Proposition 2.25 (at most two indices) and the forbidden local parts | `GluingDatum.IsFD.edgeIndex_eq_one_of_leaf`, `GluingDatum.IsFD.edgeIndex_two_values` | first item: other (the paper's column argument at every change of index, without the separate case of a divalent `u`); second item: same | not yet |

## Section 3: the space, caterpillars of loops

| Paper | Lean | Status | Reviewed by the author |
| :-- | :-- | :-- | :-- |
| Definition 3.1 (the space) | `MorphismRealization.IsSpacePointOf`, `spaceCells` (its points and its cells; not its topology) | definition | not yet |
| Remark after Definition 3.1 (contracted cycles) | `GluingDatum.IsFD.genus_contract_lt_iff`, `GluingDatum.IsFD.eq_of_subset_edgesAbove` | same, the first half; the second half needs vertex weights | not yet |
| Example 3.2 (genus 2) | `GluingDatum.IsFD.nonempty_iso_theta_or_dumbbell` | other | not yet |
| Lemmas 3.3, 3.4 and equation (S) (orbits) | `DTMorphism.realizes_tropEquiv_iff`, `DTMorphism.IsSpaceType.ncard_spaceFibreOf_inter_cell_mul`, `ncard_spaceFibreOf_eq_finsum` | same | not yet |
| Definition 3.5 | `caterpillarOfLoops` | definition | not yet |
| Example 3.6 | examples in `PartII/CaterpillarTree` and `PartII/CaterpillarCount` | same | – |
| Remark 3.7 | – | no | – |
| Lemma 3.8 (Part I, Lemma 79) | `GluingDatum.IsFD.caterpillar_loop` | same | not yet |
| Lemma 3.9 | `GluingDatum.IsFD.caterpillar_passesOver_iff`, `GluingDatum.IsFD.caterpillar_core` | same | not yet |
| Proposition 3.10 | `GluingDatum.IsFD.caterpillar_slopes`, `IsSlopeSeq.exists_isFD_caterpillar`, `GluingDatum.IsFD.caterpillar_unique` | for marked morphisms; (1): same; the existence in (2): other (the same morphism, built from copies of the whole tree glued along the ballot sequence, instead of attaching trees to the core); the uniqueness in (2): same; its dangling trees are those of the paper (`dangling_inc_w_iff`, `card_danglingSheets_bridge`, `card_danglingSheets_left`, `card_danglingSheets_right`, `danglingSheet_bridge_eq`, `danglingSheet_left_eq`, `danglingSheet_right_eq`) | not yet |
| Lemma 3.11 (ballot sequences) | `nat_card_slopeSeq` | same | not yet |
| Proposition 3.12 | `MarkedCaterpillar.nat_card_quotient` (marked count; the count at a fibre follows from Theorem 1), `MarkedCaterpillar.exists_shareFace_of_swap` (two caterpillar cones with a common facet) | the count: same, for marked morphisms; the connection through codimension 1: other (the second cone comes from the balancing at the wall of `h_i` and the uniqueness over the caterpillar, not from an isomorphism of the two limits) | not yet |
| Remark 3.13 | – | no | – |

## Section 4: wall crossing

| Paper | Lean | Status | Reviewed by the author |
| :-- | :-- | :-- | :-- |
| Proposition 4.1 (general paths) | `ncard_fibre_eq_of_path` (a path of trivalent graphs of one type, lifted to its cone); `markedCount_eq_of_isGeneral` (marked form, all general points) | same, for a path in one cone (the first paragraph of the proof); the rest: no | not yet |
| Definition 4.2 (multiplicity) | `GluingDatum.Labelling.signedMult` | definition | not yet |
| Lemma 4.3 (toric multiplicity) | `GluingDatum.IsFD.abs_signedMult_eq_relIndex` | same, except that primitivity is read from one entry of each row, without the case list of Lemma 4.5 | not yet |
| Remark 4.4 (the sign of the multiplicity) | signs are compared under compatible labellings (`GluingDatum.CompatibleAt`); the remark itself is not a statement in Lean | no | not yet |
| Lemma 4.5 (edge denominators) | `GluingDatum.IsFD.rowDen_cases` | same; but that the indices along an edge of `H` differ by at most 1 is proved directly, by a column argument (`DTMorphism.edgeIndex_le_add_one`), not taken from Proposition 2.25 | not yet |
| Remark 4.6, Example 4.7 | `GluingDatum.IsStarList`, `GluingDatum.CompatibleMember.SameBranchVia` (the multiset of Remark 4.6) | definition; the example: no | not yet |
| Proposition 4.8 (balancing), (1) | `GluingDatum.star_trivalent` | same | not yet |
| Proposition 4.8, (2) | `GluingDatum.star_nontrivalent` | same | not yet |
| Proposition 4.9 (wall crossing) | `sum_fibreAbsMult_eq_of_path_of_wall`, `sum_fibreAbsMult_eq_of_path_of_contract` | same, for paths in the cones of trivalent graphs | not yet |
| Lemma 4.10 (cited from Caporaso) | `Graph.exists_reflTransGen_isWhiteheadMove_iso` | other: trivalent graphs of equal genus are joined by Whitehead moves; the route is N. Pflueger's | not yet |

## Section 5: constructions

| Paper | Lean | Status | Reviewed by the author |
| :-- | :-- | :-- | :-- |
| Lemma 5.1 (rigidity above `w₀`) | `GluingDatum.IsLimit.nontrivalent_vertex` | same | not yet |
| Lemma 5.2 (determinants and multiplicities) | `GluingDatum.CompatibleMember.det_mul_eq_of_card_add_one`, `GluingDatum.CompatibleMember.signedMult_eq_of_card_add_one` | same; (1) is one identity of determinants that covers the leaf case | not yet |
| The case work of §5 | `PartII/V4`, `PartII/V3`, `PartII/V2` and the files that go with them | same | – |

## Section 6: computation and formalization

| Paper | Lean | Status | Reviewed by the author |
| :-- | :-- | :-- | :-- |
| Lemma 6.1 (the volume identity) | `sum_chamber_eq_catalan` | same, with the marked form of Theorem 1 | not yet |
| After Lemma 6.1: a list is complete exactly if its terms add up to `C_{g/2}` | `sum_chamber_le_catalan` | same | not yet |

Table 1 and the programs: **no**. The programs are not formally verified, as the paper says.

## What the paper uses from Part I

| Part I | Lean | Status | Reviewed by the author |
| :-- | :-- | :-- | :-- |
| Lemma 13 | `DTMorphism.r_eq` | same | not yet |
| Lemma 15 | `DTMorphism.riemann_hurwitz` | same | not yet |
| Lemma 24 | `MorphismRealization.isIso_of_isCombinatorialType` | same | not yet |
| Lemmas 53, 56, 60 | the three lemmas under 2.17 above | same | – |
| Lemma 54 | `DTMorphism.DanglingNoGlue.r_eq` | same | not yet |
| Proposition 57 | `DTMorphism.local_cases_of_isChangeMinimalAt` | same | not yet |
| Lemma 59 | `DTMorphism.existsUnique_passesOver_of_leaf` | same | not yet |
| Proposition 61, with Lemma 60 | `GluingDatum.IsFD.den_edgeLengthMatrixRat` | same | not yet |
| Lemma 69 | `GluingDatum.CompatibleAt.matrix_apply_of_ne` | same | not yet |
| Lemma 74 | `GluingDatum.IsLimit.limit_properties` | same | not yet |
| Lemma 79 | `DTMorphism.exists_passesOver_iff_of_loop_bridge` | same | not yet |
| Lemma 87 | `GluingDatum.vertexSet_ndFibre` | same | not yet |
| Sections 4 and 6.7 (local constructions at walls) | `Gluing/`, `Constructions/` (`W2`, `W3`, `W4` and their members) | same | – |
