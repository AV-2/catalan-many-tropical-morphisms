/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Deformation.Labelling
public import Mathlib.Algebra.GCDMonoid.FinsetLemmas

/-!
# The signed multiplicity (Var26, Def. 4.2)

Var26 (Part II), Def. 4.2 (L948–954): for a full-dimensional `φ`, with `d_i` the least common
denominator of row `i` of the edge-length matrix `A_φ`, `D_φ = ∏_i d_i` and `l(T)` the number of
leaves of `T`, the *signed multiplicity* is `Mult φ = D_φ / 2^{l(T)} · det A_φ`. Its sign depends on
the order of `E(H)` and `E(T)` (Rem. 4.4, L960–962), so here it is a function of a labelling
`DV19.GluingDatum.Labelling` (DV19, §5.2), which orders both.

The entries of `A_φ` are rational (`∑ 1 / m(e)`), but `DV19.DTMorphism.edgeLengthMatrix` is
real-valued, as the cones need. Denominators need `ℚ`, so this file adds the same matrix over `ℚ`
(`DV19.DTMorphism.edgeLengthMatrixRat`) and the cast between the two. The common denominator of a
row is Mathlib's `Finset.lcm` of the `Rat.den` of its entries (as in `Finset.den_sum_dvd_lcm_den`).

## Main definitions

* `DV19.DTMorphism.edgeLengthMatrixRat`: `A_φ` over `ℚ`.
* `DV19.GluingDatum.Labelling.matrixRat`, `DV19.GluingDatum.Labelling.rowDen`: `A_φ` over `ℚ` in a
  labelling, and the denominators `d_i`.
* `DV19.GluingDatum.Labelling.signedMult`: `Mult φ` in a labelling.

## Main statements

* `DV19.DTMorphism.edgeLengthMatrix_eq_map`: `A_φ` is the cast of its rational version.
-/

@[expose] public section

open Graph

namespace DV19

namespace DTMorphism

variable {α β α' β' : Type*} {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless]
  (φ : DTMorphism G T)

/-- DV19, §2.4, over `ℚ`: the entry at an edge `h` of `H(φ)` and an edge `t` of `T` is
`∑_{e ∈ h, φ(e) = t} 1 / m_φ(e)`. The same sum as `DV19.DTMorphism.edgeLengthMatrix`, which is
real-valued for the cones; Var26's multiplicity (Def. 4.2) needs the denominators of the entries. -/
noncomputable def edgeLengthMatrixRat : Matrix E(combinatorialType G) E(T) ℚ :=
  fun h t ↦ ∑ᶠ (e : E(G)) (_ : e.val ∈ h.val ∧ φ.edgeMap e = t), (1 : ℚ) / φ.edgeIndex e

/-- The edge-length matrix is the cast of its rational version. -/
theorem edgeLengthMatrix_eq_map [Finite E(G)] :
    φ.edgeLengthMatrix = φ.edgeLengthMatrixRat.map ((↑) : ℚ → ℝ) := by
  ext h t
  simp only [edgeLengthMatrix, edgeLengthMatrixRat, Matrix.map_apply]
  rw [← Rat.coe_castHom, map_finsum _ (Set.toFinite _)]
  refine finsum_congr fun e ↦ ?_
  by_cases hp : e.val ∈ h.val ∧ φ.edgeMap e = t <;> simp [hp]

end DTMorphism

namespace GluingDatum

namespace Labelling

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] {M : GluingDatum T d} {m n : ℕ}
  (L : M.Labelling m n)

/-- DV19, §2.4 and §5.2, over `ℚ`: the edge-length matrix `A_M` in the labelling `L`. -/
noncomputable def matrixRat : Matrix (Fin m) (Fin n) ℚ :=
  Matrix.reindex L.source L.tree M.toDTMorphism.edgeLengthMatrixRat

/-- The edge-length matrix in a labelling is the cast of its rational version. -/
theorem matrix_eq_map : L.matrix = L.matrixRat.map ((↑) : ℚ → ℝ) := by
  rw [matrix, matrixRat, M.toDTMorphism.edgeLengthMatrix_eq_map, Matrix.reindex_apply,
    Matrix.reindex_apply, Matrix.submatrix_map]

/-- Var26, Def. 4.2 (L948): `d_i`, the least common denominator of row `i` of `A_M`: the least
common multiple of the denominators of its entries. A row of zeros has `d_i = 1`. -/
noncomputable def rowDen (i : Fin m) : ℕ :=
  Finset.univ.lcm fun j ↦ (L.matrixRat i j).den

/-- Var26, Def. 4.2 (L948–954): the *signed multiplicity* `Mult M = D_M / 2^{l(T)} · det A_M`,
with `D_M = ∏_i d_i` and `l(T)` the number of leaves (vertices of valency one) of the base tree, in
the labelling `L`, which orders the rows and the columns and so fixes the sign (Rem. 4.4). The
paper defines it for `M ∈ 𝔽𝔻_g`; it is defined here for every square labelling. The leaves are
counted among all of `α`; points that are not vertices have degree `0`, so only vertices count.
Examples: `DV19.MultSanity`. -/
noncomputable def signedMult (L : M.Labelling m m) : ℝ :=
  (∏ i, (L.rowDen i : ℝ)) / 2 ^ {x | T.degree x = 1}.ncard * L.matrix.det

/-- A row of zeros has denominator `1`. -/
theorem rowDen_eq_one_of_forall_eq_zero {i : Fin m} (h : ∀ j, L.matrixRat i j = 0) :
    L.rowDen i = 1 := by
  simpa [rowDen, h] using Nat.dvd_one.mp (Finset.lcm_dvd_iff.mpr fun _ _ ↦ one_dvd 1)

end Labelling

end GluingDatum

end DV19
