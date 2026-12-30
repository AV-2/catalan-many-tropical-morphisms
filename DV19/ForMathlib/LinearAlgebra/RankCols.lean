/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rank from a comparison of columns

Two matrices over a field whose rows correspond have the same rank when each column of one is a
column of the other, up to zero columns: `Matrix.rank_eq_of_forall_col`.
-/

@[expose] public section

/-- Two matrices with rows matched by `e` have the same rank when every column of `B` is a column
of `A` and every column of `A` is zero or a column of `B`. -/
theorem Matrix.rank_eq_of_forall_col {K m n m' n' : Type*} [Field K] (A : Matrix m n K)
    (B : Matrix m' n' K)
    (e : m' ≃ m) (h₁ : ∀ j', ∃ j, ∀ i', B i' j' = A (e i') j)
    (h₂ : ∀ j, (∀ i, A i j = 0) ∨ ∃ j', ∀ i', B i' j' = A (e i') j) : B.rank = A.rank := by
  rw [← A.rank_submatrix e (Equiv.refl n), ← finrank_span_range_col, ← finrank_span_range_col]
  suffices h : Submodule.span K (Set.range B.col) =
      Submodule.span K (Set.range (A.submatrix e (Equiv.refl n)).col) by rw [h]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j', rfl⟩
    obtain ⟨j, hj⟩ := h₁ j'
    refine Submodule.subset_span ⟨j, ?_⟩
    ext i'
    simp [Matrix.col, hj]
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rcases h₂ j with h0 | ⟨j', hj'⟩
    · have : (A.submatrix e (Equiv.refl n)).col j = 0 := by
        ext i'
        simp [Matrix.col, h0]
      rw [this]
      exact Submodule.zero_mem _
    · refine Submodule.subset_span ⟨j', ?_⟩
      ext i'
      simp [Matrix.col, hj']
