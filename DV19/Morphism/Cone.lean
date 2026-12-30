/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Morphism.CombinatorialType
public import DV19.Background.CombinatorialType
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The edge-length matrix and the cone of sources

DV19, §2.4. Let `φ : G → T` be a DT-morphism and `H = H(φ)` the combinatorial type of its
source. Sending a length function `ℓ_T` on `T` to the lengths `ℓ_H` of the combinatorial type of
the source of `(φ, ℓ_T)` extends to a linear map `A_φ : ℝ^{E(T)} → ℝ^{E(H)}`, the *edge-length
map*. An edge `h` of `H` is a chain of edges of `G`, and its length is
`∑_{e ∈ h} ℓ_T(φ(e)) / m_φ(e)`, so the matrix of `A_φ` has entries
`a_{h t} = ∑_{e ∈ h, φ(e) = t} 1 / m_φ(e)`.

The *cone of sources* is `C_φ = A_φ(ℝ_{>0}^{E(T)})`, and `dim C_φ = rk A_φ`; `φ` has *full rank*
if `rk A_φ = |E(T)|`. DV19, Def. 34: `φ` is *full-dimensional* if
`dim C_φ = 3g - 3 = 2g + 2d - 5`, with `g = g(H(φ))` and `d = deg φ`.

We define `dim C_φ` as the dimension of the linear span of `C_φ`; that it equals `rk A_φ` is
`DV19.DTMorphism.finrank_span_cone_eq_rank` (the open orthant spans `ℝ^{E(T)}`). Mathlib's
`ConvexCone` is not used for `C_φ`: the paper only uses `C_φ` as a set and its dimension.

## Main definitions

* `DV19.DTMorphism.edgeLengthMatrix φ`: the matrix of `A_φ`, indexed by `E(H) × E(T)`.
* `DV19.DTMorphism.cone φ`: the cone of sources `C_φ`.
* `DV19.DTMorphism.dimCone φ`, `DV19.DTMorphism.HasFullRank φ`,
  `DV19.DTMorphism.IsFullDimensional φ`.

## Main statements

* `DV19.DTMorphism.finrank_span_cone_eq_rank`: `dim C_φ = rk A_φ`.
* Lemma 25 (`DV19.DTMorphism.edgeLengthMatrix_apply_eq_of_change_eq_zero`) is in Morphism/Local,
  as a case of Lemma 50.
* Lemma 26 (`DV19.DTMorphism.HasFullRank.isCombinatorialType`) and Lemma 35
  (`DV19.DTMorphism.isFullDimensional_iff`, with the degree and combinatorial-type hypotheses)
  are in Morphism/FullRank: their proofs use Morphism/Local and Morphism/Dimension.
-/

@[expose] public section

open Graph

namespace DV19

namespace DTMorphism

variable {α β α' β' : Type*} {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless]
  (φ : DTMorphism G T)

/-- DV19, §2.4. The matrix of the edge-length map `A_φ`: the entry at an edge `h` of `H(φ)` (a
chain of edges of `G`) and an edge `t` of `T` is `∑_{e ∈ h, φ(e) = t} 1 / m_φ(e)`. -/
noncomputable def edgeLengthMatrix : Matrix E(combinatorialType G) E(T) ℝ :=
  fun h t ↦ ∑ᶠ (e : E(G)) (_ : e.val ∈ h.val ∧ φ.edgeMap e = t), (1 : ℝ) / φ.edgeIndex e

variable [Fintype E(T)]

/-- DV19, §2.4. The *cone of sources* `C_φ = A_φ(ℝ_{>0}^{E(T)})`. -/
def cone : Set (E(combinatorialType G) → ℝ) :=
  {ℓH | ∃ ℓT : E(T) → ℝ, (∀ t, 0 < ℓT t) ∧ ℓH = φ.edgeLengthMatrix.mulVec ℓT}

/-- DV19, §2.4. The dimension of the cone of sources: the dimension of its linear span. -/
noncomputable def dimCone : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ φ.cone)

/-- DV19, §2.4. `dim C_φ = rk A_φ`. -/
theorem finrank_span_cone_eq_rank : φ.dimCone = φ.edgeLengthMatrix.rank := by
  classical
  have hcone : φ.cone = φ.edgeLengthMatrix.mulVecLin '' {ℓ : E(T) → ℝ | ∀ t, 0 < ℓ t} := by
    ext ℓH
    constructor <;> rintro ⟨ℓT, hpos, h⟩ <;> exact ⟨ℓT, hpos, h.symm⟩
  -- The positive vectors span: `x = (x + c • 1) - c • 1` for `c` large.
  have htop : Submodule.span ℝ {ℓ : E(T) → ℝ | ∀ t, 0 < ℓ t} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    set c : ℝ := 1 + ∑ t, |x t|
    have hc : ∀ t, |x t| < c := fun t ↦ by
      have := Finset.single_le_sum (fun t _ ↦ abs_nonneg (x t)) (Finset.mem_univ t)
      linarith
    have h1 : x + c • (1 : E(T) → ℝ) ∈ Submodule.span ℝ {ℓ : E(T) → ℝ | ∀ t, 0 < ℓ t} :=
      Submodule.subset_span fun t ↦ by
        have := hc t
        have := neg_abs_le (x t)
        simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
        linarith
    have h2 : c • (1 : E(T) → ℝ) ∈ Submodule.span ℝ {ℓ : E(T) → ℝ | ∀ t, 0 < ℓ t} :=
      Submodule.subset_span fun t ↦ by
        have := hc t
        have := abs_nonneg (x t)
        simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
        linarith
    simpa using Submodule.sub_mem _ h1 h2
  rw [dimCone, hcone, Submodule.span_image, htop, Submodule.map_top,
    Matrix.finrank_range_mulVecLin]

/-- DV19, §2.4. `φ` has *full rank* if `rk A_φ = |E(T)|`. -/
def HasFullRank : Prop :=
  φ.edgeLengthMatrix.rank = Fintype.card E(T)

/-- DV19, Def. 34. `φ` is *full-dimensional*: `dim C_φ = 3g - 3 = 2g + 2d - 5`, where
`g = g(H(φ))` and `d = deg φ`. -/
def IsFullDimensional : Prop :=
  ∃ d : ℕ, φ.HasDegree d ∧
    (φ.dimCone : ℤ) = 3 * (combinatorialType G).genus - 3 ∧
    3 * (combinatorialType G).genus - 3 = 2 * (combinatorialType G).genus + 2 * d - 5

end DTMorphism

end DV19
