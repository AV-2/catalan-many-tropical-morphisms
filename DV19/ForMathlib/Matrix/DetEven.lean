/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Group.Even

/-!
# Even columns divide the determinant

If the columns in a set `C` of an integer matrix have even entries, then `2 ^ |C|` divides its
determinant: the matrix is a matrix of integers times `diag(2 on C, 1 elsewhere)`. Used in
DV19.PartII.MultInt: the leaf columns of `diag(d) A_M` are even.
-/

@[expose] public section

namespace Matrix

/-- If the columns in `C` of an integer matrix have even entries, `2 ^ |C|` divides its
determinant. -/
theorem two_pow_dvd_det_of_even {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℤ)
    (C : Finset n) (hC : ∀ i, ∀ j ∈ C, Even (B i j)) : 2 ^ C.card ∣ B.det := by
  classical
  let B' : Matrix n n ℤ := of fun i j ↦ if j ∈ C then B i j / 2 else B i j
  have hB : B = B' * diagonal fun j ↦ if j ∈ C then (2 : ℤ) else 1 := by
    ext i j
    rw [mul_diagonal]
    by_cases hj : j ∈ C
    · simp only [B', of_apply, hj, ite_true]
      exact (Int.ediv_mul_cancel (even_iff_two_dvd.mp (hC i j hj))).symm
    · simp [B', hj]
  have hprod : (∏ j, if j ∈ C then (2 : ℤ) else 1) = 2 ^ C.card := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hB, det_mul, det_diagonal, hprod]
  exact Dvd.intro_left _ rfl

end Matrix
