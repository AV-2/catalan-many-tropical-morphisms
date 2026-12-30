/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Deformation.Walk
public import DV19.Deformation.Inherited
public import DV19.Morphism.FullRank

/-!
# Possibly full-dimensional gluing datums

DV19, §6.1 and the start of §6.2. Def. 82: "Let `g = 2g'` and `M` be a genus-`g` gluing datum. We
say that `M` is *possibly full-dimensional* if `M` is change-minimal, satisfies dangling-no-glue,
no-return, and `A_M` is a `(3g-3) × (3g-3)`-matrix." `P*(M₀)` is the set of isomorphism classes of
possibly full-dimensional gluing datums that contract to a limit isomorphic to `M₀`; it contains
`C*(M₀)` (L2729), and its members are full-dimensional exactly when `det A ≠ 0` (L2738). The genus
is that of the graph `G` of `M`, as in `DV19.GluingDatum.IsFD`.

## Main definitions

* `DV19.GluingDatum.IsPossiblyFullDim` (Def. 82), `DV19.GluingDatum.InPStar` (`P*(M₀)`).

## Main statements

* `DV19.GluingDatum.InCStar.inPStar` (`C*(M₀) ⊆ P*(M₀)`).
* `DV19.GluingDatum.IsPossiblyFullDim.isFD_iff_det_ne_zero` (§6.2).
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)]

/-- DV19, Def. 82. `M` is *possibly full-dimensional* of genus `g`: `g` is even, `g(G) = g`, `M`
is change-minimal and satisfies dangling-no-glue and no-return, and `A_M` is a
`(3g - 3) × (3g - 3)` matrix. -/
def IsPossiblyFullDim (g : ℤ) (M : GluingDatum T d) : Prop :=
  Even g ∧ M.graph.genus = g ∧ M.toDTMorphism.IsChangeMinimal ∧
    M.toDTMorphism.DanglingNoGlue ∧ M.toDTMorphism.NoReturn ∧
    (Fintype.card E(T) : ℤ) = 3 * g - 3 ∧ (Nat.card E(combinatorialType M.graph) : ℤ) = 3 * g - 3

/-- DV19, §6.1, L2729. `M ∈ P*(M₀)`: `M` is possibly full-dimensional of genus `g`, and its limit
at some edge is isomorphic to `M₀`. -/
def InPStar {α₀ β₀ : Type*} {T₀ : Graph α₀ β₀} (g : ℤ) (M : GluingDatum T d)
    (M₀ : GluingDatum T₀ d) : Prop :=
  M.IsPossiblyFullDim g ∧ ∃ (t : E(T)) (M' : GluingDatum (T.contract {t.val}) d), M'.IsLimit M ∧
    Nonempty (M'.Iso M₀)

/-- A full-dimensional `M` has genus at least `2`: `g(H) = 2d - 2` with `3g(H) - 3 = dim C_M ≥ 0`,
so `g(H) ≥ 2`, and `H` has the genus of `G` (for genus `0`, `G` is a tree and `H` is empty, of genus
`1`). -/
theorem IsFD.two_le_genus {g : ℤ} {M : GluingDatum T d} (hM : M.IsFD g) : 2 ≤ M.graph.genus := by
  classical
  obtain ⟨-, ⟨d', -, hdim, heq⟩, -⟩ := hM
  have hgH : 2 ≤ (combinatorialType M.graph).genus := by
    have : (0 : ℤ) ≤ M.toDTMorphism.dimCone := Nat.cast_nonneg _
    omega
  have hG := M.connected_graph
  by_contra hlt
  rw [not_le] at hlt
  by_cases h1 : 1 ≤ M.graph.genus
  · rw [genus_combinatorialType hG h1] at hgH
    omega
  -- Genus `0`: `G` is a tree, every vertex and edge of it is dangling, and `H` is empty.
  have h0 : M.graph.genus = 0 := by have := hG.genus_nonneg; omega
  have hT := (isTree_iff_connected_and_genus_eq_zero M.graph).mpr ⟨hG, h0⟩
  have hV : V(combinatorialType M.graph) = ∅ := by
    rw [vertexSet_combinatorialType]
    exact Set.eq_empty_of_forall_notMem fun x hx ↦ by
      have hx1 : x ∈ V(M.graph.deleteDangling) := hx.1
      rw [vertexSet_deleteDangling] at hx1
      exact hx1.2 (hT.isDanglingVertex hx1.1)
  have hE : E(combinatorialType M.graph) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun h hh ↦ ?_
    obtain ⟨e, he, -⟩ := edgeSet_combinatorialType_subset hh
    rw [edgeSet_deleteDangling] at he
    exact he.2 (hT.isDanglingEdge he.1)
  rw [genus_def, hV, hE] at hgH
  simp at hgH

/-- DV19, Def. 34 with the dimension formula: a full-dimensional `M ∈ 𝔽𝔻_g` has degree
`d = g/2 + 1`, since `3g - 3 = 2g + 2d - 5` is part of Def. 34 and `g(H) = g(G) = g`. -/
theorem IsFD.two_mul_degree_eq {g : ℤ} {M : GluingDatum T d} (hM : M.IsFD g) :
    2 * (d : ℤ) = g + 2 := by
  have hg2 := IsFD.two_le_genus hM
  obtain ⟨-, ⟨d', hd', -, heq⟩, hgen⟩ := hM
  have hgH := genus_combinatorialType M.connected_graph (by omega)
  obtain ⟨v, hv⟩ := M.isTree.connected.nonempty
  have hdd : d' = d := (hd' ⟨v, hv⟩).symm.trans (M.hasDegree_toDTMorphism ⟨v, hv⟩)
  subst hdd
  rw [hgH, hgen] at heq
  omega

/-- DV19, Lemma 35 and §2.5: a full-dimensional `M ∈ 𝔽𝔻_g` has full rank, since
`rk A_M = 3g - 3 = |E(T)|`. -/
theorem IsFD.hasFullRank {g : ℤ} {M : GluingDatum T d} (hM : M.IsFD g) :
    M.toDTMorphism.HasFullRank := by
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have hg2 := IsFD.two_le_genus hM
  obtain ⟨hφ, hFD, -⟩ := hM
  obtain ⟨d', hd, -, -⟩ := id hFD
  obtain ⟨-, -, hET, hrk⟩ :=
    (DTMorphism.isFullDimensional_iff M.toDTMorphism hd hφ M.connected_graph hg2 M.isTree).mp hFD
  unfold DTMorphism.HasFullRank
  omega

/-- DV19, §2.5 (after Def. 34): a full-dimensional `M ∈ 𝔽𝔻_g` is change-minimal. The dimension
formula with `g(T) = 0` and `|E(T)| = 3g - 3 = 2g + 2d - 5` makes `∑ (ch v + val v - 3) = 0`, and
each term is non-negative (Lemma 27). -/
theorem IsFD.isChangeMinimal {g : ℤ} {M : GluingDatum T d} (hM : M.IsFD g) :
    M.toDTMorphism.IsChangeMinimal := by
  classical
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have := Fintype.ofFinite V(T)
  have hg2 := IsFD.two_le_genus hM
  obtain ⟨hφ, hFD, hgen⟩ := hM
  set φ := M.toDTMorphism
  have hG := M.connected_graph
  have hgH := genus_combinatorialType hG (by omega)
  obtain ⟨d', hd, -, -⟩ := id hFD
  obtain ⟨h2d, -, hET, -⟩ := (DTMorphism.isFullDimensional_iff φ hd hφ hG hg2 M.isTree).mp hFD
  rw [hgH, hgen] at h2d hET
  have hdf := φ.dimension_formula hd
  have hT0 : T.genus = 0 := ((isTree_iff_connected_and_genus_eq_zero T).mp M.isTree).2
  rw [hT0, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, hgen, hET,
    finsum_eq_sum_of_fintype] at hdf
  have hnn : ∀ v ∈ Finset.univ, 0 ≤ φ.change v + T.degree v.val - 3 := fun v _ ↦ by
    have := DTMorphism.IsCombinatorialType.three_le_change_add_degree φ hG hφ v
    omega
  have hsum0 : ∑ v, (φ.change v + T.degree v.val - 3) = 0 := by omega
  intro v
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 v (Finset.mem_univ v)
  unfold DTMorphism.IsChangeMinimalAt
  omega

/-- DV19, §6.1, L2729: `C*(M₀) ⊆ P*(M₀)`. A full-dimensional combinatorial type has full rank and
is change-minimal (Lemma 35, Prop. 29 and Lemma 27), hence satisfies dangling-no-glue and no-return
(Lemmas 53 and 55); its matrix is square by Lemma 35. -/
theorem InCStar.inPStar {α₀ β₀ : Type*} {T₀ : Graph α₀ β₀} {g : ℤ} {M₀ : GluingDatum T₀ d}
    {M : GluingDatum T d} (h : M.InCStar g M₀) : M.InPStar g M₀ := by
  classical
  obtain ⟨⟨hφ, hFD, hgen⟩, hlim⟩ := h
  refine ⟨?_, hlim⟩
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have := Fintype.ofFinite V(T)
  set φ := M.toDTMorphism
  have hG := M.connected_graph
  have hg2 := IsFD.two_le_genus ⟨hφ, hFD, hgen⟩
  have hgH := genus_combinatorialType hG (by omega)
  have hFD' := hFD
  obtain ⟨d', hd, -, -⟩ := hFD'
  obtain ⟨h2d, hEH, hET, hrk⟩ :=
    (DTMorphism.isFullDimensional_iff φ hd hφ hG hg2 M.isTree).mp hFD
  rw [hgH, hgen] at h2d hEH hET hrk
  have hcm : φ.IsChangeMinimal := IsFD.isChangeMinimal ⟨hφ, hFD, hgen⟩
  have hfr : φ.HasFullRank := IsFD.hasFullRank ⟨hφ, hFD, hgen⟩
  have hdng := DTMorphism.IsChangeMinimal.danglingNoGlue φ hG hcm hfr
  exact ⟨⟨d' - 1, by omega⟩, hgen, hcm, hdng, DTMorphism.IsChangeMinimal.noReturn φ hG hcm hdng,
    hET, hEH⟩

/-- DV19, §6.2, L2738: "since `A^(q)` is a `(3g-3) × (3g-3)`-matrix we have that `M^(q)` in
`P*(M₀)` is full-dimensional if and only if `det A^(q) ≠ 0`". Full-dimensional also needs the
degree `d = g/2 + 1`, as everywhere in §5–§6. -/
theorem IsPossiblyFullDim.isFD_iff_det_ne_zero {g : ℤ} {M : GluingDatum T d}
    (hM : M.IsPossiblyFullDim g) (hd : 2 * (d : ℤ) = g + 2) {m : ℕ} (L : M.Labelling m m) :
    M.IsFD g ↔ L.matrix.det ≠ 0 := by
  -- `A_M` is square of size `3g - 3`, and full-dimensional means rank `3g - 3` (Lemma 35); a full
  -- rank `φ` with `G, T` connected is a combinatorial type (Lemma 26).
  classical
  obtain ⟨hev, hgen, -, -, -, hET, hEH⟩ := hM
  have hG := M.connected_graph
  have hTt := M.isTree
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have hg2 : 2 ≤ g := by
    obtain ⟨k, hk⟩ := hev
    omega
  have hgH := genus_combinatorialType hG (by omega)
  have hm : Fintype.card E(T) = m := by simpa using Fintype.card_congr L.tree
  have hrankL : L.matrix.rank = M.toDTMorphism.edgeLengthMatrix.rank := by
    rw [Labelling.matrix, Matrix.rank_reindex]
  have hdet : L.matrix.det ≠ 0 ↔ L.matrix.rank = m := by
    constructor
    · intro h
      simpa using Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr h.isUnit)
    · intro h
      have hu : IsUnit L.matrix := Matrix.mulVec_surjective_iff_isUnit.mp
        (Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using h))
      exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  rw [hdet, hrankL]
  constructor
  · rintro ⟨hφ, hFD, -⟩
    obtain ⟨-, -, -, hrk⟩ := (DTMorphism.isFullDimensional_iff M.toDTMorphism
      M.hasDegree_toDTMorphism hφ hG (by rw [hgen]; omega) hTt).mp hFD
    rw [hgH, hgen] at hrk
    omega
  · intro hr
    have hfr : M.toDTMorphism.HasFullRank := by
      unfold DTMorphism.HasFullRank
      omega
    have hE : E(T).Nonempty := by
      obtain ⟨e⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card E(T))
      exact ⟨e.val, e.prop⟩
    have hφ := DTMorphism.HasFullRank.isCombinatorialType M.toDTMorphism hG hTt.connected hE hfr
    refine ⟨hφ, (DTMorphism.isFullDimensional_iff M.toDTMorphism M.hasDegree_toDTMorphism hφ hG
      (by rw [hgen]; omega) hTt).mpr ?_, hgen⟩
    rw [hgH, hgen]
    exact ⟨hd, hEH, hET, by omega⟩

end GluingDatum

end DV19
