/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic

/-!
# Determinants of monomial matrices

A *monomial matrix* (a generalized permutation matrix) has at most one non-zero entry in each row
`i`, in the column `σ i` for a permutation `σ`. Its determinant is `sign σ` times the product of
those entries (`Matrix.det_eq_sign_mul_prod_of_monomial`). Over `ℚ`, the least common denominator of
row `i` is the denominator of `A i (σ i)`, so the product of the row denominators times `|det A|` is
the product of the absolute values of the numerators
(`Matrix.prod_lcm_den_mul_abs_det_of_monomial`). This is why a diagonal edge-length matrix has
multiplicity `∏ |numerators| / 2^{l(T)}` (Var26, Def. 4.2).
-/

@[expose] public section

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n]

/-- The determinant of a monomial matrix: if every non-zero entry of `A` in row `i` lies in the
column `σ i`, then `det A = sign σ · ∏ i, A i (σ i)`. -/
theorem det_eq_sign_mul_prod_of_monomial [CommRing R] (A : Matrix n n R) (σ : Equiv.Perm n)
    (h : ∀ i j, A i j ≠ 0 → j = σ i) :
    A.det = Equiv.Perm.sign σ * ∏ i, A i (σ i) := by
  have hd : A.submatrix id σ = diagonal fun i ↦ A i (σ i) := by
    ext i j
    simp only [submatrix_apply, id_eq, diagonal_apply]
    split_ifs with hij
    · rw [hij]
    · by_contra hne
      exact hij (σ.injective (h i (σ j) hne).symm)
  have hp := det_permute' σ A
  rw [hd, det_diagonal] at hp
  have hs : ((Equiv.Perm.sign σ : ℤ) : R) * (Equiv.Perm.sign σ : ℤ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  rw [hp, ← mul_assoc, hs, one_mul]

/-- Over `ℚ`: if every non-zero entry of `A` in row `i` lies in the column `σ i`, the product of
the least common denominators of the rows times `|det A|` is the product of the absolute values of
the numerators of the entries `A i (σ i)`. -/
theorem prod_lcm_den_mul_abs_det_of_monomial (A : Matrix n n ℚ) (σ : Equiv.Perm n)
    (h : ∀ i j, A i j ≠ 0 → j = σ i) :
    (∏ i, ((Finset.univ.lcm fun j ↦ (A i j).den : ℕ) : ℚ)) * |A.det| =
      ∏ i, |((A i (σ i)).num : ℚ)| := by
  have hlcm : ∀ i, (Finset.univ.lcm fun j ↦ (A i j).den) = (A i (σ i)).den := fun i ↦
    Nat.dvd_antisymm
      (Finset.lcm_dvd_iff.mpr fun j _ ↦ by
        by_cases hj : A i j = 0
        · simp [hj]
        · rw [h i j hj])
      (Finset.dvd_lcm (Finset.mem_univ _))
  have hsign : |((Equiv.Perm.sign σ : ℤ) : ℚ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
  simp_rw [hlcm, det_eq_sign_mul_prod_of_monomial A σ h, abs_mul, hsign, one_mul,
    Finset.abs_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hden : (0 : ℚ) < (A i (σ i)).den := by exact_mod_cast (A i (σ i)).den_pos
  have hq : |A i (σ i)| = |((A i (σ i)).num : ℚ)| / (A i (σ i)).den := by
    conv_lhs => rw [← Rat.num_div_den (A i (σ i))]
    rw [abs_div, Nat.abs_cast]
  rw [hq, mul_div_cancel₀ _ hden.ne']

/-! ### Sanity examples -/

/-- A diagonal matrix: the determinant is the product of the diagonal. -/
example : (diagonal ![(2 : ℚ), 1 / 3]).det = 2 * (1 / 3) := by
  rw [det_eq_sign_mul_prod_of_monomial _ (Equiv.refl _) fun i j hij ↦ by
    by_contra hne
    exact hij (diagonal_apply_ne _ (Ne.symm hne))]
  simp [Fin.prod_univ_two]

/-- Degenerate, the zero matrix of size one: both sides are `0`. -/
example : (∏ i, ((Finset.univ.lcm fun j ↦ ((0 : Matrix (Fin 1) (Fin 1) ℚ) i j).den : ℕ) : ℚ)) *
    |(0 : Matrix (Fin 1) (Fin 1) ℚ).det| = 0 := by
  rw [prod_lcm_den_mul_abs_det_of_monomial _ (Equiv.refl _) fun i j _ ↦ Subsingleton.elim _ _]
  simp

/-! ### Non-negative matrices with a non-negative inverse -/

section NonnegInverse

variable {m k : Type*} [Fintype m] [Fintype k]

/-- A non-negative matrix `A` with a non-negative two-sided inverse `B` has exactly one non-zero
entry in each column (it is monomial): if `A i j` and `A i' j` were both positive, a `k` with
`B j k > 0` (from `(B A) j j = 1`) would make both `(A B) i k` and `(A B) i' k` positive, so
`i = k = i'`. -/
theorem existsUnique_ne_zero_of_nonneg_of_mul_eq_one [DecidableEq m] [DecidableEq k]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {A : Matrix m k R}
    {B : Matrix k m R} (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ j i, 0 ≤ B j i)
    (hAB : A * B = 1) (hBA : B * A = 1) (j : k) : ∃! i, A i j ≠ 0 := by
  -- some `i` with `B j i > 0` and `A i j > 0`
  have hjj : ∑ i, B j i * A i j = 1 := by
    have := congrFun (congrFun hBA j) j
    rwa [Matrix.mul_apply, one_apply_eq] at this
  obtain ⟨i₀, -, hi₀⟩ : ∃ i ∈ Finset.univ, 0 < B j i * A i j := by
    by_contra h
    simp only [Finset.mem_univ, true_and, not_exists, not_lt] at h
    have : ∑ i, B j i * A i j ≤ 0 := Finset.sum_nonpos fun i _ ↦ h i
    rw [hjj] at this
    exact absurd this (not_le.2 one_pos)
  have hBpos : 0 < B j i₀ := pos_of_mul_pos_left hi₀ (hA i₀ j)
  have hApos : 0 < A i₀ j := pos_of_mul_pos_right hi₀ (hB j i₀)
  refine ⟨i₀, hApos.ne', fun i hi ↦ ?_⟩
  -- `(A B) i i₀ ≥ A i j · B j i₀ > 0`, so `i = i₀`
  have hpos : 0 < (A * B) i i₀ := by
    rw [Matrix.mul_apply]
    refine lt_of_lt_of_le (mul_pos (lt_of_le_of_ne (hA i j) (Ne.symm hi)) hBpos) ?_
    exact Finset.single_le_sum (f := fun l ↦ A i l * B l i₀)
      (fun l _ ↦ mul_nonneg (hA i l) (hB l i₀)) (Finset.mem_univ j)
  by_contra hne
  rw [hAB, one_apply_ne hne] at hpos
  exact lt_irrefl _ hpos

/-- Sanity check: the identity has one non-zero entry per column. -/
example (j : Fin 2) : ∃! i, (1 : Matrix (Fin 2) (Fin 2) ℚ) i j ≠ 0 :=
  existsUnique_ne_zero_of_nonneg_of_mul_eq_one (B := 1)
    (fun i j ↦ by rw [Matrix.one_apply]; split_ifs; exacts [zero_le_one, le_rfl])
    (fun i j ↦ by rw [Matrix.one_apply]; split_ifs; exacts [zero_le_one, le_rfl])
    (by simp) (by simp) j

end NonnegInverse

end Matrix
