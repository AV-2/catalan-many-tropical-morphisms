/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.PossiblyFull
public import DV19.ForMathlib.Matrix.PermSupport
public import DV19.Deformation.Segment

/-!
# Full dimension forces a perfect matching between `E(T)` and `E(H)`

The structural-rank (Hall / Frobenius–König) obstruction: if a set `S` of edges of `H(M)` crosses,
in total, fewer than `|S|`
edges of the base tree, then `det A_M = 0` and `M` is not full-dimensional.

Equivalently: the bipartite *support graph* of `A_M` (an edge of `H` joined to the edges of `T`
it crosses, those `t` with a nonzero entry `A_M(h, t)`) has a perfect matching. The proof is the
expansion of the determinant over permutations (`Matrix.det_apply`): a nonzero determinant has a
nonzero term `∏ i A(σ i, i)`.

## Main statements

* `Matrix.exists_perm_ne_zero_of_det_ne_zero` (in ForMathlib/Matrix/PermSupport): a square
  matrix with nonzero determinant has a permutation `σ` with every `A (σ i) i ≠ 0`.
* `DV19.GluingDatum.IsFD.exists_equiv_crosses`: in a full-dimensional `M`, the edges of `T` can be
  matched bijectively to edges of `H(M)` crossing them.
* `DV19.GluingDatum.IsFD.ncard_le_ncard_crossed`: A1(a), the Hall form.
* `DV19.GluingDatum.IsFD.linearIndependent_row`; A2 `IsFD.row_ne_smul`, A3 `IsFD.col_ne_smul`,
  A5 `IsFD.sum_row_ne_sum_row`: no proportional rows or columns, no relation between disjoint
  sums of rows; A4 `IsFD.linearIndependent_restrict_of_row`: one step of the single-entry
  reduction.
-/

@[expose] public section

open Graph


namespace DV19

namespace GluingDatum

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {g : ℤ}
  {M : GluingDatum T d}

/-- If `M` is full-dimensional, there is a bijection `β` from the edges of
the base tree to the edges of `H(M)` such that the chain `β t` crosses `t`: it contains an edge of
`G` above `t` (so `A_M(β t, t) ≠ 0`). From `Matrix.exists_perm_ne_zero_of_det_ne_zero` in a
labelling, with `det A_M ≠ 0` (full rank, `DV19.GluingDatum.IsFD.hasFullRank`, of a square
matrix). -/
theorem IsFD.exists_equiv_crosses (hM : M.IsFD g) :
    ∃ b : E(T) ≃ E(combinatorialType M.graph), ∀ t, ∃ e ∈ (b t).val, e.1 = t := by
  classical
  -- A labelling of the square matrix `A_M`, whose determinant is nonzero (full rank).
  let eT : E(T) ≃ Fin (Fintype.card E(T)) := Fintype.equivFin _
  let eH : E(combinatorialType M.graph) ≃ Fin (Fintype.card E(T)) :=
    Finite.equivFinOfCardEq hM.card_edgeSet_eq.symm
  let L : M.Labelling (Fintype.card E(T)) (Fintype.card E(T)) := ⟨eT, eH⟩
  have hrank : L.matrix.rank = Fintype.card E(T) := by
    rw [Labelling.matrix, Matrix.rank_reindex]
    exact hM.hasFullRank
  have hdet : L.matrix.det ≠ 0 := by
    have hu : IsUnit L.matrix := Matrix.mulVec_surjective_iff_isUnit.mp
      (Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hrank))
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  obtain ⟨σ, hσ⟩ := Matrix.exists_perm_ne_zero_of_det_ne_zero hdet
  refine ⟨eT.trans (σ.trans eH.symm), fun t ↦ ?_⟩
  have h := hσ (eT t)
  simp only [L, Labelling.matrix, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply] at h
  -- A nonzero entry `∑ 1/m(e)` has a term: an edge of the chain above `t`.
  by_contra hne
  simp only [not_exists, not_and] at hne
  apply h
  unfold DTMorphism.edgeLengthMatrix
  refine finsum_eq_zero_of_forall_eq_zero fun e ↦ ?_
  have hp : ¬ (e.val ∈ (eH.symm (σ (eT t))).val ∧ M.toDTMorphism.edgeMap e = t) :=
    fun hp ↦ hne e.val hp.1 hp.2
  rw [eq_false hp, finsum_false]

/-- If `M` is full-dimensional, every set `S` of edges of `H(M)`
crosses at least `|S|` edges of the base tree. So a set of edges of `H` crossing fewer edges of
`T` than it has members certifies that `M` is not full-dimensional. -/
theorem IsFD.ncard_le_ncard_crossed (hM : M.IsFD g) (S : Set E(combinatorialType M.graph)) :
    S.ncard ≤ {t : E(T) | ∃ h ∈ S, ∃ e ∈ h.val, e.1 = t}.ncard := by
  obtain ⟨b, hb⟩ := hM.exists_equiv_crosses
  refine Set.ncard_le_ncard_of_injOn b.symm (fun h hh ↦ ⟨h, hh, ?_⟩)
    b.symm.injective.injOn (Set.toFinite _)
  simpa using hb (b.symm h)

/-- Full dimension makes the rows of `A_M` linearly independent: `A_M` is square
(`DV19.GluingDatum.IsFD.card_edgeSet_eq`) of full rank. -/
theorem IsFD.linearIndependent_row (hM : M.IsFD g) :
    LinearIndependent ℝ M.toDTMorphism.edgeLengthMatrix.row := by
  classical
  have := Fintype.ofFinite E(combinatorialType M.graph)
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
    Matrix.finrank_span_range_row, hM.hasFullRank, hM.card_edgeSet_eq, Nat.card_eq_fintype_card]

/-- In a full-dimensional `M` no two rows of `A_M` are proportional: two edges of `H`
never cross the edges of `T` with weights in one ratio (typically two parallel edges of `H` with
the same image and indices). -/
theorem IsFD.row_ne_smul (hM : M.IsFD g) {h h' : E(combinatorialType M.graph)} (hne : h ≠ h')
    (c : ℝ) :
    M.toDTMorphism.edgeLengthMatrix.row h' ≠ c • M.toDTMorphism.edgeLengthMatrix.row h := by
  classical
  intro hc
  have key := linearIndependent_iff'.mp hM.linearIndependent_row {h', h}
    (fun i ↦ if i = h' then 1 else -c) (by
      rw [Finset.sum_pair hne.symm, ite_eq_left rfl, ite_eq_right hne, one_smul, neg_smul, hc,
        add_neg_cancel]) h' (Finset.mem_insert_self _ _)
  simp at key

/-- In a full-dimensional `M` no two columns of `A_M` are proportional: two edges of `T`
are never crossed by the same edges of `H` with weights in one ratio. -/
theorem IsFD.col_ne_smul (hM : M.IsFD g) {t t' : E(T)} (hne : t ≠ t') (c : ℝ) :
    M.toDTMorphism.edgeLengthMatrix.col t' ≠ c • M.toDTMorphism.edgeLengthMatrix.col t := by
  classical
  intro hc
  have key := linearIndependent_iff'.mp hM.hasFullRank.linearIndependent {t', t}
    (fun i ↦ if i = t' then 1 else -c) (by
      rw [Finset.sum_pair hne.symm, ite_eq_left rfl, ite_eq_right hne, one_smul, neg_smul, hc,
        add_neg_cancel]) t' (Finset.mem_insert_self _ _)
  simp at key

/-- In a full-dimensional `M`, two disjoint sets `P`, `Q` of edges of
`H`, not both empty, never cross every edge of `T` with the same total weight. For example: two
edge-disjoint paths of `H` between the same two vertices ("an evenly folded cycle"); A2 is the case
of single edges. -/
theorem IsFD.sum_row_ne_sum_row (hM : M.IsFD g) {P Q : Finset E(combinatorialType M.graph)}
    (hPQ : Disjoint P Q) (hne : (P ∪ Q).Nonempty) :
    ∑ h ∈ P, M.toDTMorphism.edgeLengthMatrix.row h ≠
      ∑ h ∈ Q, M.toDTMorphism.edgeLengthMatrix.row h := by
  classical
  intro heq
  obtain ⟨i, hi⟩ := hne
  have key := linearIndependent_iff'.mp hM.linearIndependent_row (P ∪ Q)
    (fun h ↦ if h ∈ P then 1 else -1) (by
      rw [Finset.sum_union hPQ]
      have hP : ∑ h ∈ P, (if h ∈ P then (1 : ℝ) else -1) •
          M.toDTMorphism.edgeLengthMatrix.row h = ∑ h ∈ P, M.toDTMorphism.edgeLengthMatrix.row h :=
        Finset.sum_congr rfl fun h hh ↦ by simp [hh]
      have hQ : ∑ h ∈ Q, (if h ∈ P then (1 : ℝ) else -1) •
          M.toDTMorphism.edgeLengthMatrix.row h =
            -∑ h ∈ Q, M.toDTMorphism.edgeLengthMatrix.row h := by
        have hQ' : ∀ h ∈ Q, (if h ∈ P then (1 : ℝ) else -1) •
            M.toDTMorphism.edgeLengthMatrix.row h = -M.toDTMorphism.edgeLengthMatrix.row h :=
          fun h hh ↦ by simp [Finset.disjoint_right.mp hPQ hh]
        rw [Finset.sum_congr rfl hQ', Finset.sum_neg_distrib]
      rw [hP, hQ, heq, add_neg_cancel]) i hi
  split_ifs at key <;> norm_num at key


/-- If the row of an edge `h` of `H` has a single nonzero
entry, at the edge `t` of `T` (an edge of `H` above one edge of `T`: a loop, a bridge, …), then in
a full-dimensional `M` the other rows stay linearly independent after column `t` is deleted. So
`M` is full-dimensional only if the reduced matrix is nonsingular, and A1–A3 and A5 can be
applied to it (Laplace expansion along the row of `h`). -/
theorem IsFD.linearIndependent_restrict_of_row (hM : M.IsFD g) {h : E(combinatorialType M.graph)}
    {t : E(T)} (hs : ∀ t', t' ≠ t → M.toDTMorphism.edgeLengthMatrix h t' = 0) :
    LinearIndependent ℝ fun h' : {h' // h' ≠ h} ↦ fun t' : {t' // t' ≠ t} ↦
      M.toDTMorphism.edgeLengthMatrix h'.val t'.val := by
  classical
  set A := M.toDTMorphism.edgeLengthMatrix
  have hli := hM.linearIndependent_row
  -- The row of `h` is nonzero, so its entry at `t` is nonzero.
  have hht : A h t ≠ 0 := by
    intro h0
    refine hli.ne_zero h (funext fun t' ↦ ?_)
    by_cases ht' : t' = t
    · subst ht'; exact h0
    · exact hs t' ht'
  rw [linearIndependent_iff']
  intro S c hc i hi
  -- The same combination of the full rows vanishes off `t`, so it is a multiple of the row of `h`.
  let w : E(T) → ℝ := ∑ j ∈ S, c j • A.row j.val
  have hw : ∀ t', t' ≠ t → w t' = 0 := fun t' ht' ↦ by
    have := congrFun hc ⟨t', ht'⟩
    simpa [w, Finset.sum_apply] using this
  let S' : Finset E(combinatorialType M.graph) := insert h (S.map (Function.Embedding.subtype _))
  let c' : E(combinatorialType M.graph) → ℝ := fun j ↦
    if hj : j = h then -(w t / A h t) else c ⟨j, hj⟩
  have hsum : ∑ j ∈ S', c' j • A.row j = 0 := by
    have hnot : h ∉ S.map (Function.Embedding.subtype _) := by simp
    rw [Finset.sum_insert hnot, Finset.sum_map]
    have hS : ∑ j ∈ S, c' ((Function.Embedding.subtype _) j) •
        A.row ((Function.Embedding.subtype _) j) = w :=
      Finset.sum_congr rfl fun j _ ↦ by simp [c', j.prop]
    rw [hS]
    funext t'
    simp only [c', ↓reduceDIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.row]
    by_cases ht' : t' = t
    · subst ht'
      field_simp
      ring
    · rw [hw t' ht', hs t' ht']
      ring
  have := linearIndependent_iff'.mp hli S' c' hsum i.val
    (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hi))
  simpa [c', i.prop] using this


end GluingDatum

end DV19
