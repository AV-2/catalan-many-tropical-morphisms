/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Full row rank from private columns

If every row `i` of a matrix over a field has a column `c i` in which it is the only nonzero
row, the matrix has rank equal to its number of rows
(`Matrix.rank_eq_card_height_of_forall_ne_zero_iff`): the columns `c i` form an invertible
diagonal submatrix; more generally, an upper triangular square submatrix with nonzero diagonal
(`Matrix.rank_eq_card_height_of_triangular`). DV19 uses them for the edge-length matrices of
[CD18]'s constructions (CoolsDraisma/).
-/

@[expose] public section

namespace Matrix

variable {m n K : Type*} [Fintype m] [Finite n] [Field K]

/-- A matrix in which every row `i` has a column `c i` where it is the only nonzero row has full
row rank: the columns `c i` form an invertible diagonal submatrix. -/
theorem rank_eq_card_height_of_forall_ne_zero_iff (A : Matrix m n K) (c : m → n)
    (hc : ∀ i j, A j (c i) ≠ 0 ↔ j = i) : A.rank = Fintype.card m := by
  classical
  refine le_antisymm A.rank_le_card_height ?_
  have hd : A.submatrix id c = diagonal fun i ↦ A i (c i) := by
    ext j i
    by_cases h : j = i
    · subst h
      simp
    · rw [diagonal_apply_ne _ h, submatrix_apply, id]
      exact not_not.mp fun h' ↦ h ((hc i j).mp h')
  calc Fintype.card m = Fintype.card {i // A i (c i) ≠ 0} :=
        (Fintype.card_congr (Equiv.subtypeUnivEquiv fun i ↦ (hc i i).mpr rfl)).symm
    _ = (diagonal fun i ↦ A i (c i)).rank := (rank_diagonal _).symm
    _ = (A.submatrix id c).rank := by rw [hd]
    _ ≤ A.rank := rank_submatrix_le _ _ _

/-- A matrix with an upper triangular square submatrix with nonzero diagonal (columns `c i`, rows in
the order of `m`) has full row rank. -/
theorem rank_eq_card_height_of_triangular [LinearOrder m] (A : Matrix m n K) (c : m → n)
    (hdiag : ∀ i, A i (c i) ≠ 0) (hlow : ∀ i j, i < j → A j (c i) = 0) :
    A.rank = Fintype.card m := by
  classical
  refine le_antisymm A.rank_le_card_height ?_
  have hB : (A.submatrix id c).IsUpperTriangular := fun i j hji ↦ hlow j i hji
  have hdet : (A.submatrix id c).det ≠ 0 := by
    rw [det_of_isUpperTriangular hB]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag i
  have hunit : IsUnit (A.submatrix id c) := (isUnit_iff_isUnit_det _).mpr hdet.isUnit
  rw [← rank_of_isUnit _ hunit]
  exact rank_submatrix_le _ _ _

end Matrix
