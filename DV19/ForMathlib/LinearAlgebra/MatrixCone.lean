/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.LinearAlgebra.ConeClosed
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The cone of a real matrix

For a real `m × n` matrix `A`, the cone `A(ℝ_{≥0}^n)` is closed (`Matrix.isClosed_setOf_mulVec`,
from `isClosed_cone`), and the image of the points with two zero coordinates `k ≠ l` lies in the
span of the other `n - 2` columns (`Matrix.mulVec_mem_span_of_eq_zero`,
`Matrix.finrank_span_add_two_le`). DV19, §5.4 uses both for the walk in the proof of Theorem 2.
-/

@[expose] public section

/-- The cone `A(ℝ_{≥0}^n)` of a real matrix is closed. -/
theorem Matrix.isClosed_setOf_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsClosed {Y : Fin m → ℝ | ∃ z : Fin n → ℝ, (∀ j, 0 ≤ z j) ∧ Y = A.mulVec z} := by
  have hmul : ∀ z : Fin n → ℝ, A.mulVec z = ∑ j, z j • fun i ↦ A i j := fun z ↦ by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have heq : {Y : Fin m → ℝ | ∃ z : Fin n → ℝ, (∀ j, 0 ≤ z j) ∧ Y = A.mulVec z} =
      {Y | ∃ z : Fin n → ℝ, (∀ j, 0 ≤ z j) ∧ Y = ∑ j, z j • fun i ↦ A i j} := by
    ext Y
    simp only [Set.mem_ofPred_eq, hmul]
  rw [heq]
  exact isClosed_cone _

/-- The image under `A` of the points of `ℝ^n` with two zero coordinates `k ≠ l` lies in the span
of the other columns, of dimension at most `n - 2`. -/
theorem Matrix.mulVec_mem_span_of_eq_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {k l : Fin n}
    {z : Fin n → ℝ} (hk : z k = 0) (hl : z l = 0) :
    A.mulVec z ∈ Submodule.span ℝ
      (Set.range fun j : {j : Fin n // j ≠ k ∧ j ≠ l} ↦ fun i ↦ A i j.val) := by
  have hmul : A.mulVec z = ∑ j, z j • fun i ↦ A i j := by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [hmul]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases hj : j ≠ k ∧ j ≠ l
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
  · have : z j = 0 := by
      rcases not_and_or.mp hj with h | h
      · rw [not_not.mp h, hk]
      · rw [not_not.mp h, hl]
    rw [this, zero_smul]
    exact Submodule.zero_mem _

/-- The span of all but two columns of a matrix with `n` columns has dimension at most `n - 2`. -/
theorem Matrix.finrank_span_add_two_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {k l : Fin n}
    (hkl : k ≠ l) :
    Module.finrank ℝ (Submodule.span ℝ
      (Set.range fun j : {j : Fin n // j ≠ k ∧ j ≠ l} ↦ fun i ↦ A i j.val)) + 2 ≤ n := by
  classical
  have h1 := finrank_range_le_card (R := ℝ) fun j : {j : Fin n // j ≠ k ∧ j ≠ l} ↦
    fun i ↦ A i j.val
  have h2 : Fintype.card {j : Fin n // j ≠ k ∧ j ≠ l} + 2 = n := by
    rw [Fintype.card_subtype]
    have : (Finset.univ.filter fun j : Fin n ↦ j ≠ k ∧ j ≠ l) = Finset.univ \ {k, l} := by
      ext j
      simp
    rw [this, Finset.card_univ_sdiff, Finset.card_pair hkl, Fintype.card_fin]
    have : 2 ≤ n := by
      have := Finset.card_pair hkl
      have := Finset.card_le_univ ({k, l} : Finset (Fin n))
      rw [Fintype.card_fin] at this
      omega
    omega
  exact (Nat.add_le_add_right h1 2).trans h2.le
