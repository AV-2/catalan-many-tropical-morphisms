/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Deformation.Labelling
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import DV19.Morphism.ConeEntries
public import DV19.Morphism.FullRank
public import DV19.ForMathlib.LinearAlgebra.InvMulVec

/-!
# Deformation I

DV19, §5.3. `𝔽𝔻_g` is the set of full-dimensional DT-morphisms whose sources have genus `g`;
`C*(M₀)` is the set of isomorphism classes of gluing datums in `𝔽𝔻_g` that contract to a limit
isomorphic to `M₀`. Prop. 75 (deformation I): near a point `y₀` of the cone `C_{M₀}` of a limit,
every point `ŷ` of `C_H` outside `C_{M₀}` lies in the cone of some member of `C*(M₀)`. Lemmas 76
and 77 reduce this to signs of determinants; Lemma 78, proved by the case work of §6, provides a
member with the opposite sign.

We state these in a labelling: the full-dimensional `M` has a labelling `L` with `m = 3g - 3`
labels on both sides, `C_H` is the open orthant of `ℝ^m`, the cone `C_{M₀}` of the limit at
`t` is `L.face (L.tree t)`, and a member `M̂` of `C*(M₀)` comes with a labelling compatible with `L`
at `t` (Remark 72). "`H(M₀)` is isomorphic to `H`" is `|E(H(M₀))| = m`: when the genus is kept, no
edge of `H` is contracted. The paper measures `|y₀ - ŷ|` with the Euclidean norm; we use the norm
of `Fin m → ℝ` (the supremum), which gives the same statements, since they only assert that some
`ε > 0` exists.

## Main definitions

* `DV19.GluingDatum.IsFD` (`M ∈ 𝔽𝔻_g`), `DV19.GluingDatum.InCStar` (`M̂ ∈ C*(M₀)`).

## Main statements

* Prop. 75 (`DV19.GluingDatum.deformation_one`) is in Deformation/NextCone.
* `DV19.GluingDatum.exists_mem_cone_iff` (Lemma 76), `.exists_mem_cone_iff_sign` (Lemma 77).
  Lemma 78 (`DV19.GluingDatum.exists_sign_det_ne`) is in Deformation/NextCone, which can import
  Constructions/Balancing.
-/

@[expose] public section

open Graph Filter Topology

open scoped Matrix

namespace DV19

namespace GluingDatum

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless]

/-- DV19, §5.3. `M ∈ 𝔽𝔻_g`: `φ_M` is a full-dimensional combinatorial type and its source has
genus `g`. The paper's `𝔽𝔻_g` is a finite set of combinatorial types; without minimality,
full-dimensional would imply neither full rank nor change-minimal, which `C*(M₀) ⊆ P*(M₀)` and
Lemma 74 need. -/
def IsFD [Fintype E(T)] (g : ℤ) (M : GluingDatum T d) : Prop :=
  M.toDTMorphism.IsCombinatorialType ∧ M.toDTMorphism.IsFullDimensional ∧ M.graph.genus = g

/-- DV19, §5.3. `M̂ ∈ C*(M₀)`: `M̂ ∈ 𝔽𝔻_g`, and its limit at some edge is isomorphic to `M₀`. -/
def InCStar {α₀ β₀ : Type*} {T₀ : Graph α₀ β₀} [Fintype E(T)] (g : ℤ) (M : GluingDatum T d)
    (M₀ : GluingDatum T₀ d) : Prop :=
  M.IsFD g ∧ ∃ (t : E(T)) (M' : GluingDatum (T.contract {t.val}) d), M'.IsLimit M ∧
    Nonempty (M'.Iso M₀)

namespace Labelling

variable {M : GluingDatum T d} {m n : ℕ}

/-- DV19, §2.4. The entries of `A_M`, in any labelling, lie in the finite set
`{∑_{j ≤ d} c_j / j : c_j ≤ d}`, which depends only on the number `d` of sheets. -/
theorem matrix_apply_mem_range (L : M.Labelling m n) (i : Fin m) (j : Fin n) :
    L.matrix i j ∈
      Set.range fun c : Fin (d + 1) → Fin (d + 1) ↦ ∑ j : Fin (d + 1), (c j : ℝ) / (j : ℕ) :=
  M.toDTMorphism.edgeLengthMatrix_mem_range M.hasDegree_toDTMorphism le_rfl _ _

/-- DV19, Lemma 35. A member `M` of `𝔽𝔻_g` with a square labelling has an invertible edge-length
matrix: its rank is `3g - 3 = |E(H(M))|`. -/
theorem det_matrix_ne_zero [Fintype E(T)] {g : ℤ} (L : M.Labelling m m) (hM : M.IsFD g) :
    L.matrix.det ≠ 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Matrix.det_isEmpty]
    exact one_ne_zero
  have hg2 : 2 ≤ M.graph.genus := two_le_genus_of_mem_edgeSet_combinatorialType
    M.connected_graph (L.source.symm ⟨0, hm⟩).prop
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  obtain ⟨-, hEH, -, hrk⟩ := (M.toDTMorphism.isFullDimensional_iff M.hasDegree_toDTMorphism hM.1
    M.connected_graph hg2 M.isTree).mp hM.2.1
  rw [Nat.card_congr L.source, Nat.card_fin] at hEH
  have hr : L.matrix.rank = Fintype.card (Fin m) := by
    rw [Labelling.matrix, Matrix.rank_reindex, Fintype.card_fin]
    omega
  have hu : IsUnit L.matrix := Matrix.mulVec_surjective_iff_isUnit.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hr)
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

/-- DV19, §2.4. If `A_M` is invertible, `y ∈ C_M` if and only if `A_M⁻¹ y` is positive. -/
theorem mem_cone_iff (L : M.Labelling m m) (hdet : L.matrix.det ≠ 0) (y : Fin m → ℝ) :
    y ∈ L.cone ↔ ∀ j, 0 < (L.matrix⁻¹ *ᵥ y) j := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet.isUnit, Matrix.one_mulVec]
  · intro hy
    refine ⟨_, hy, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet.isUnit, Matrix.one_mulVec]

/-- DV19, §5.3. If `A_M` is invertible, `y ∈ C_{M₀}` (the limit at `t_k`) if and only if
`A_M⁻¹ y` vanishes at `k` and is positive elsewhere. -/
theorem mem_face_iff (L : M.Labelling m m) (hdet : L.matrix.det ≠ 0) (k : Fin m)
    (y : Fin m → ℝ) :
    y ∈ L.face k ↔ (L.matrix⁻¹ *ᵥ y) k = 0 ∧ ∀ j, j ≠ k → 0 < (L.matrix⁻¹ *ᵥ y) j := by
  constructor
  · rintro ⟨z, hk, hz, rfl⟩
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet.isUnit, Matrix.one_mulVec]
    exact ⟨hk, hz⟩
  · rintro ⟨hk, hy⟩
    refine ⟨_, hk, hy, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet.isUnit, Matrix.one_mulVec]

/-- DV19, proof of Lemma 76. If `A_M` is invertible and the coordinates of `A_M⁻¹ y` other than
`k` are positive, then `y ∈ C_M` if and only if `(A_M⁻¹ y)_k > 0`. -/
theorem mem_cone_iff_of_forall_ne (L : M.Labelling m m) (hdet : L.matrix.det ≠ 0) {k : Fin m}
    {y : Fin m → ℝ} (hy : ∀ j, j ≠ k → 0 < (L.matrix⁻¹ *ᵥ y) j) :
    y ∈ L.cone ↔ 0 < (L.matrix⁻¹ *ᵥ y) k := by
  rw [L.mem_cone_iff hdet]
  refine ⟨fun h ↦ h k, fun h j ↦ ?_⟩
  by_cases hj : j = k
  · rwa [hj]
  · exact hy j hj

end Labelling

variable [Fintype E(T)] {g : ℤ} {m : ℕ} {M : GluingDatum T d} {t : E(T)}
  [(T.contract {t.val}).Loopless] {M₀ : GluingDatum (T.contract {t.val}) d}

omit [(T.contract {t.val}).Loopless] in
/-- DV19, Lemma 76. In the setting of Prop. 75 there is `ε > 0` (the paper's `ε(M₀, y₀)`, a
minimum over the finitely many members of `C*(M₀)`) such that for every member `M̂`, labelled
compatibly with `M` at `t`, and every `ŷ ∈ C_H` with `|y₀ - ŷ| < ε`: `ŷ ∈ C_{M̂}` if and only if
`ẑ(t) > 0`, where `ẑ = Â⁻¹ ŷ`. -/
theorem exists_mem_cone_iff (L : M.Labelling m m) (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus) {y₀ : Fin m → ℝ} (hy₀ : y₀ ∈ L.face (L.tree t)) :
    ∃ ε > 0, ∀ (α' β' : Type) (T' : Graph α' β') [T'.Loopless] [Fintype E(T')]
      (M' : GluingDatum T' d) (L' : M'.Labelling m m) (t' : E(T'))
      [(T'.contract {t'.val}).Loopless] (M'₀ : GluingDatum (T'.contract {t'.val}) d),
      M'.IsFD g → CompatibleAt L L' M₀ M'₀ → ∀ ŷ : Fin m → ℝ, (∀ i, 0 < ŷ i) →
        dist y₀ ŷ < ε → (ŷ ∈ L'.cone ↔ 0 < (L'.matrix⁻¹.mulVec ŷ) (L.tree t)) := by
  obtain ⟨z₀, hk, hz₀, rfl⟩ := hy₀
  obtain ⟨ε, hε, hU⟩ := Matrix.exists_forall_pos_inv_mulVec_of_finite
    (Set.finite_range fun c : Fin (d + 1) → Fin (d + 1) ↦ ∑ j : Fin (d + 1), (c j : ℝ) / (j : ℕ))
    L.matrix hk hz₀
  refine ⟨ε, hε, fun α' β' T' _ _ M' L' t' _ M'₀ hM' hc ŷ _ hŷ ↦ ?_⟩
  have hdet' := L'.det_matrix_ne_zero hM'
  -- the limit of `M̂` keeps the genus, so Lemma 69 applies
  obtain ⟨f, -⟩ := hc.2.2.2.2.2
  have hg' : M'₀.graph.genus = M'.graph.genus :=
    f.toGraphIso.genus_eq.trans (hg.trans (hM.2.2.trans hM'.2.2.symm))
  exact L'.mem_cone_iff_of_forall_ne hdet' (hU L'.matrix L'.matrix_apply_mem_range
    (fun i _ hj ↦ hc.matrix_apply_of_ne hg hg' i hj) hdet' ŷ hŷ)

omit [(T.contract {t.val}).Loopless] in
/-- DV19, Lemma 77 (opposite sign). In the setting of Lemma 76, for `ŷ ∈ C_H \ C_{M₀}` near `y₀`:
if `sgn ĉ = sgn c` then `ŷ ∈ C_{M̂}` if and only if `ŷ ∈ C_M`; if `sgn ĉ ≠ sgn c` then
`ŷ ∈ C_{M̂}` if and only if `ŷ ∉ C_M`. Here `c = det A_M` and `ĉ = det A_{M̂}`. -/
theorem exists_mem_cone_iff_sign (L : M.Labelling m m) (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus) {y₀ : Fin m → ℝ} (hy₀ : y₀ ∈ L.face (L.tree t)) :
    ∃ ε > 0, ∀ (α' β' : Type) (T' : Graph α' β') [T'.Loopless] [Fintype E(T')]
      (M' : GluingDatum T' d) (L' : M'.Labelling m m) (t' : E(T'))
      [(T'.contract {t'.val}).Loopless] (M'₀ : GluingDatum (T'.contract {t'.val}) d),
      M'.IsFD g → CompatibleAt L L' M₀ M'₀ → ∀ ŷ : Fin m → ℝ, (∀ i, 0 < ŷ i) →
        ŷ ∉ L.face (L.tree t) → dist y₀ ŷ < ε →
        (SignType.sign L'.matrix.det = SignType.sign L.matrix.det →
          (ŷ ∈ L'.cone ↔ ŷ ∈ L.cone)) ∧
        (SignType.sign L'.matrix.det ≠ SignType.sign L.matrix.det →
          (ŷ ∈ L'.cone ↔ ŷ ∉ L.cone)) := by
  obtain ⟨z₀, hk, hz₀, rfl⟩ := hy₀
  obtain ⟨ε, hε, hU⟩ := Matrix.exists_forall_pos_inv_mulVec_of_finite
    (Set.finite_range fun c : Fin (d + 1) → Fin (d + 1) ↦ ∑ j : Fin (d + 1), (c j : ℝ) / (j : ℕ))
    L.matrix hk hz₀
  refine ⟨ε, hε, fun α' β' T' _ _ M' L' t' _ M'₀ hM' hc ŷ _ hface hŷ ↦ ?_⟩
  have hdet := L.det_matrix_ne_zero hM
  have hdet' := L'.det_matrix_ne_zero hM'
  obtain ⟨f, -⟩ := hc.2.2.2.2.2
  have hg' : M'₀.graph.genus = M'.graph.genus :=
    f.toGraphIso.genus_eq.trans (hg.trans (hM.2.2.trans hM'.2.2.symm))
  have hagree : ∀ i j, j ≠ L.tree t → L.matrix i j = L'.matrix i j :=
    fun i _ hj ↦ hc.matrix_apply_of_ne hg hg' i hj
  -- `z = A⁻¹ ŷ` and `ẑ = Â⁻¹ ŷ` are positive outside `k` (Lemma 76 for `M` and for `M̂`)
  have hpos := hU L.matrix L.matrix_apply_mem_range (fun _ _ _ ↦ rfl) hdet ŷ hŷ
  have hpos' := hU L'.matrix L'.matrix_apply_mem_range hagree hdet' ŷ hŷ
  rw [L.mem_cone_iff_of_forall_ne hdet hpos, L'.mem_cone_iff_of_forall_ne hdet' hpos']
  -- Cramer's rule: `ẑ_k · ĉ = z_k · c`, since `A` and `Â` agree outside column `k`
  have hcr : (L'.matrix⁻¹ *ᵥ ŷ) (L.tree t) * L'.matrix.det =
      (L.matrix⁻¹ *ᵥ ŷ) (L.tree t) * L.matrix.det := by
    rw [mul_comm, Matrix.det_mul_inv_mulVec_apply _ hdet'.isUnit, mul_comm,
      Matrix.det_mul_inv_mulVec_apply _ hdet.isUnit,
      Matrix.updateCol_eq_updateCol_of_forall_ne hagree]
  -- `ŷ ∉ C_{M₀}` gives `z_k ≠ 0`
  have hz : (L.matrix⁻¹ *ᵥ ŷ) (L.tree t) ≠ 0 := fun h0 ↦
    hface ((L.mem_face_iff hdet _ ŷ).mpr ⟨h0, hpos⟩)
  exact ⟨pos_iff_pos_of_mul_eq_mul_of_sign_eq hcr hdet,
    pos_iff_not_pos_of_mul_eq_mul_of_sign_ne hcr hdet hdet' hz⟩

end GluingDatum

end DV19
