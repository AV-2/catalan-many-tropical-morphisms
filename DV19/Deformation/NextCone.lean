/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.Lemma83

/-!
# Constructing the next cone

DV19, §5.3, Lemma 78 (construct next cone): if `M ∈ C*(M₀)` with `H(M₀) ≅ H(M)`, there is
`M̂ ∈ C*(M₀)`, labelled compatibly with `M` at `t`, with `sgn det A_M ≠ sgn det A_{M̂}`
(`DV19.GluingDatum.exists_sign_det_ne`). The proof is the paper's: by the balancing condition
(Lemma 83 in the form `DV19.GluingDatum.balancing_self`) `∑_q K_q det A^(q) = 0` with `K_q > 0`
over members of `P*(M₀)`. One of them is isomorphic to `M`, and an isomorphism of gluing datums
keeps the rank of the edge-length matrix (`DV19.GluingDatum.Iso.rank_edgeLengthMatrix_eq`), so its
determinant is not `0`; hence some member has a nonzero determinant of the other sign, and it is
full-dimensional (`DV19.GluingDatum.IsPossiblyFullDim.isFD_iff_det_ne_zero`).

Both are stated for base trees in `Type`. This restriction is about universes, not mathematics:
`balancing_self` describes the members of `P*(M₀)` by trees in `Type`, and `M` must be one of
them (Thm 2 only uses trees in `Type`). It is not in Deformation/Walk because it needs
Constructions/Lemma83, which imports Walk.

## Main statements

* `DV19.GluingDatum.exists_sign_det_ne` (Lemma 78), `DV19.GluingDatum.deformation_one`
  (Prop. 75, deformation I: near a point of `C_{M₀}`, a point of `C_H \ C_{M₀}` lies in `C_M` or
  in the cone of the member of the other sign, by Lemma 77).
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {g : ℤ} {m : ℕ}
  {M : GluingDatum T d} {t : E(T)} [(T.contract {t.val}).Loopless]
  {M₀ : GluingDatum (T.contract {t.val}) d}

omit [Fintype E(T)] in
/-- The labelled matrix of a gluing datum isomorphic to one with invertible labelled matrix is
invertible. -/
theorem Labelling.det_matrix_ne_zero_of_iso [Finite E(T)] {α' β' : Type*} {T' : Graph α' β'}
    [T'.Loopless] [Finite E(T')] {M' : GluingDatum T' d} (L : M.Labelling m m)
    (L' : M'.Labelling m m) (f : M'.Iso M) (hdet : L.matrix.det ≠ 0) : L'.matrix.det ≠ 0 := by
  classical
  have hr : L.matrix.rank = Fintype.card (Fin m) :=
    Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit)
  have hr' : L'.matrix.rank = Fintype.card (Fin m) := by
    rw [← hr, Labelling.matrix, Labelling.matrix, Matrix.rank_reindex, Matrix.rank_reindex,
      f.rank_edgeLengthMatrix_eq]
  have hu : IsUnit L'.matrix := Matrix.mulVec_surjective_iff_isUnit.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hr')
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

/-- DV19, Lemma 78 (construct next cone). If `M ∈ C*(M₀)` with `H(M₀) ≅ H(M)`, there is
`M̂ ∈ C*(M₀)`, labelled compatibly with `M` at `t`, with `sgn det A_M ≠ sgn det A_{M̂}`. Its proof
is the case work of §6 (Lemma 83). (Base trees in `Type`, as in `DV19.GluingDatum.balancing`.) -/
theorem exists_sign_det_ne (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m) :
    ∃ (α' β' : Type) (T' : Graph α' β') (_ : T'.Loopless) (_ : Fintype E(T'))
      (M' : GluingDatum T' d) (L' : M'.Labelling m m) (t' : E(T'))
      (_ : (T'.contract {t'.val}).Loopless) (M'₀ : GluingDatum (T'.contract {t'.val}) d),
      M'.IsFD g ∧ CompatibleAt L L' M₀ M'₀ ∧
        SignType.sign L'.matrix.det ≠ SignType.sign L.matrix.det := by
  obtain ⟨r, N, K, hK, hP, ⟨q₀, ⟨ι⟩⟩, hsum⟩ := balancing_self L hM h hg hH
  have hdet := L.det_matrix_ne_zero hM
  have hd := hM.two_mul_degree_eq
  have hprod : ∀ a : ℝ, SignType.sign a = SignType.sign L.matrix.det → 0 < a * L.matrix.det :=
    fun a ha ↦ by
      rw [← sign_eq_one_iff, sign_mul, ha]
      rcases hdet.lt_or_gt with h | h
      · rw [sign_neg h]
        rfl
      · rw [sign_pos h]
        rfl
  -- `M` itself is isomorphic to some `M^(q₀)`, whose determinant is not `0`
  have hdet₀ : (N q₀).labelling.matrix.det ≠ 0 :=
    Labelling.det_matrix_ne_zero_of_iso L (N q₀).labelling ι hdet
  -- some member has a nonzero determinant of the other sign
  obtain ⟨q, hq, hsign⟩ : ∃ q, (N q).labelling.matrix.det ≠ 0 ∧
      SignType.sign (N q).labelling.matrix.det ≠ SignType.sign L.matrix.det := by
    by_contra hno
    push Not at hno
    have hnn : ∀ q ∈ Finset.univ, 0 ≤ (K q : ℝ) * (N q).labelling.matrix.det * L.matrix.det :=
      fun q _ ↦ by
        by_cases hq : (N q).labelling.matrix.det = 0
        · rw [hq, mul_zero, zero_mul]
        · rw [mul_assoc]
          exact mul_nonneg (Nat.cast_nonneg _) (hprod _ (hno q hq)).le
    have hpos : 0 < ∑ q, (K q : ℝ) * (N q).labelling.matrix.det * L.matrix.det :=
      Finset.sum_pos' hnn ⟨q₀, Finset.mem_univ _, by
        rw [mul_assoc]
        exact mul_pos (Nat.cast_pos.mpr (hK q₀)) (hprod _ (hno q₀ hdet₀))⟩
    rw [← Finset.sum_mul, hsum, zero_mul] at hpos
    exact lt_irrefl _ hpos
  exact ⟨(N q).V, (N q).E, (N q).tree, inferInstance, inferInstance, (N q).datum,
    (N q).labelling, (N q).edge, inferInstance, (N q).limit,
    ((hP q).1.isFD_iff_det_ne_zero hd _).mpr hq, (N q).compatibleAt, hsign⟩

/-- DV19, Prop. 75 (deformation I). Let `M₀` be the limit at `t` of the full-dimensional `M`, with
`H(M₀) ≅ H(M) = H`, and `y₀ ∈ C_{M₀}`. There is `ε > 0` such that every `ŷ ∈ C_H \ C_{M₀}` with
`|y₀ - ŷ| < ε` lies in the cone of some `M̂ ∈ C*(M₀)`, labelled compatibly with `M` at `t` (so that
`H(M̂) ≅ H`). (Base trees in `Type`, as in `DV19.GluingDatum.exists_sign_det_ne`: if `ŷ ∈ C_M`, the
member is `M` itself.) -/
theorem deformation_one (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m)
    {y₀ : Fin m → ℝ} (hy₀ : y₀ ∈ L.face (L.tree t)) :
    ∃ ε > 0, ∀ ŷ : Fin m → ℝ, (∀ i, 0 < ŷ i) → ŷ ∉ L.face (L.tree t) → dist y₀ ŷ < ε →
      ∃ (α' β' : Type) (T' : Graph α' β') (_ : T'.Loopless) (_ : Fintype E(T'))
        (M' : GluingDatum T' d) (L' : M'.Labelling m m) (t' : E(T'))
        (_ : (T'.contract {t'.val}).Loopless) (M'₀ : GluingDatum (T'.contract {t'.val}) d),
        M'.IsFD g ∧ CompatibleAt L L' M₀ M'₀ ∧ ŷ ∈ L'.cone := by
  obtain ⟨ε, hε, hU⟩ := exists_mem_cone_iff_sign L hM hg hy₀
  refine ⟨ε, hε, fun ŷ hpos hface hdist ↦ ?_⟩
  by_cases hC : ŷ ∈ L.cone
  · -- `ŷ ∈ C_M`: `M` itself
    exact ⟨α, β, T, inferInstance, inferInstance, M, L, t, inferInstance, M₀, hM,
      CompatibleAt.refl L h (by omega), hC⟩
  · -- otherwise the member of the other sign (Lemma 78), by Lemma 77
    obtain ⟨α', β', T', _, _, M', L', t', _, M'₀, hM', hc, hsign⟩ :=
      exists_sign_det_ne L hM h hg hH
    exact ⟨α', β', T', inferInstance, inferInstance, M', L', t', inferInstance, M'₀, hM', hc,
      ((hU α' β' T' M' L' t' M'₀ hM' hc ŷ hpos hface hdist).2 hsign).mpr hC⟩

end GluingDatum

end DV19
