/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# A nonzero determinant has a supporting permutation

The easy half of the Frobenius–König theorem: if `det A ≠ 0`, some permutation `σ` has every
entry `A (σ i) i ≠ 0` (a nonzero term of `Matrix.det_apply`). Equivalently, the bipartite support
graph of `A` has a perfect matching.
-/

@[expose] public section

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The support of a matrix with nonzero determinant contains a permutation: some term
`sign σ • ∏ i, A (σ i) i` of `Matrix.det_apply` is nonzero (Frobenius–König, the easy half). -/
theorem exists_perm_ne_zero_of_det_ne_zero {A : Matrix n n R} (h : A.det ≠ 0) :
    ∃ σ : Equiv.Perm n, ∀ i, A (σ i) i ≠ 0 := by
  rw [det_apply] at h
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨σ, fun i hi ↦ hσ ?_⟩
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (f := fun j ↦ A (σ j) j) hi, smul_zero]

end Matrix

/-- Sanity check: the identity matrix over `ℚ` has the identity as a supporting permutation. -/
example : ∃ σ : Equiv.Perm (Fin 2), ∀ i, (1 : Matrix (Fin 2) (Fin 2) ℚ) (σ i) i ≠ 0 :=
  Matrix.exists_perm_ne_zero_of_det_ne_zero (by simp)

/-- Sanity check: an anti-diagonal matrix is supported by the swap. -/
example : ∃ σ : Equiv.Perm (Fin 2), ∀ i, !![(0 : ℚ), 1; 1, 0] (σ i) i ≠ 0 :=
  Matrix.exists_perm_ne_zero_of_det_ne_zero (by simp [Matrix.det_fin_two])
