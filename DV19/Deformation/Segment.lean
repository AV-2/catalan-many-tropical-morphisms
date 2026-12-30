/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Deformation.WallIso
public import DV19.Deformation.Facet
public import DV19.ForMathlib.Analysis.SegmentAvoid
public import DV19.ForMathlib.LinearAlgebra.MatrixCone

/-!
# The walk along a segment

DV19, §5.4, the proof of Theorem 2: if some `M ∈ 𝔽𝔻_g` has `H(M) ≅ H`, then every point of
`C̄_H` lies in `C̄_{M'}` for some `M' ∈ 𝔽𝔻_g` with `H(M') ≅ H`
(`DV19.GluingDatum.exists_isFD_mem_closedCone_of_isFD`). The paper walks from a general point of
`C_M` along a segment and passes from cone to cone across the walls (Prop. 75). Here the walk is
a real induction on `[0, 1]` (`IsClosed.Icc_subset_of_forall_mem_nhdsWithin`) for the set of
times at which the point lies in the cone `A_{M'}(ℝ_{≥0}^m)` of a member labelled, through an
isomorphism `H ≅ H(M')`, by one fixed labelling of `E(H)`:
* it is closed, since only finitely many labelled matrices occur (`DV19.finite_setOf_matrix`) and
  each cone is closed (`Matrix.isClosed_setOf_mulVec`); so the paper's finiteness of `𝔽𝔻_g` is not
  needed;
* it contains each time `s < 1` with a neighbourhood to the right: inside a cone because `A_{M'}` is
  invertible; on a facet by Prop. 75 (`DV19.GluingDatum.deformation_one`), the limit keeping the
  genus and `H` because the coordinates are positive (`DV19.GluingDatum.exists_isLimit_of_mem_face`)
  and the isomorphism with `H` carried across (`DV19.GluingDatum.exists_iso_of_compatibleAt`);
  faces of codimension two are never met, by the choice of the starting point (Lemma 81,
  `exists_lineMap_notMem_iUnion`).
At the end point `s = 1`, Remark 80 (`DV19.genus_contract_eq_of_genus_contract_combinatorialType`)
gives the point of `C̄_{M'}`.

## Main statements

* `DV19.GluingDatum.Labelling.pos_of_mem_cone`, `DV19.GluingDatum.IsFD.card_edgeSet_eq`.
* `DV19.GluingDatum.exists_isFD_eq_mulVec_of_isFD`,
  `DV19.GluingDatum.exists_isFD_mem_closedCone_of_isFD`.
-/

@[expose] public section

open Graph Filter Topology

open scoped Matrix

namespace DV19

namespace GluingDatum

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {g : ℤ} {m : ℕ}
  {M : GluingDatum T d}

omit [Fintype E(T)] in
/-- The points of the open cone `C_M` have positive coordinates: every chain lies over some edge
of the base tree. -/
theorem Labelling.pos_of_mem_cone (L : M.Labelling m m) {y : Fin m → ℝ} (hy : y ∈ L.cone)
    (i : Fin m) : 0 < y i := by
  classical
  have : Fintype E(T) := Fintype.ofEquiv _ L.tree.symm
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨h, rfl⟩ := L.source.surjective i
  rw [L.matrix_mulVec_apply, DTMorphism.mulVec_edgeLengthMatrix]
  obtain ⟨e₀, he₀, hh⟩ := exists_eq_chain_of_mem_edgeSet h.prop
  have hsub : h.val ⊆ E(M.graph) := hh ▸ chain_subset_edgeSet _
  have hfin : h.val.Finite := (Set.toFinite E(M.graph)).subset hsub
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine Finset.sum_pos (fun e he ↦ ?_) ⟨e₀, hfin.mem_toFinset.mpr (hh ▸ mem_chain_self he₀)⟩
  have heE : e ∈ E(M.graph) := hsub (hfin.mem_toFinset.mp he)
  simp only [heE, ↓reduceDIte]
  exact div_pos (hz _) (Nat.cast_pos.mpr (M.toDTMorphism.edgeIndex_pos _))

/-- A member of `𝔽𝔻_g` has as many edges in its base tree as in `H(M)`: both are `3g - 3`. -/
theorem IsFD.card_edgeSet_eq (hM : M.IsFD g) :
    Fintype.card E(T) = Nat.card E(combinatorialType M.graph) := by
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  obtain ⟨-, hEH, hET, -⟩ := (M.toDTMorphism.isFullDimensional_iff M.hasDegree_toDTMorphism hM.1
    M.connected_graph hM.two_le_genus M.isTree).mp hM.2.1
  omega

/-- DV19, §5.4, the walk in the proof of Theorem 2: if `M ∈ 𝔽𝔻_g` and `H ≅ H(M)`, every point
`y ≥ 0` is `A_{M'} ℓ_T` with `ℓ_T ≥ 0` for a member `M'` of `𝔽𝔻_g` with `H ≅ H(M')`, read
through that isomorphism. Fix a labelling `λ` of
`E(H)` and walk along the segment from a general point `y*` of `C_M` (Lemma 81) to `y`. The set
of times `s` at which the point is in the cone `A_{M'}(ℝ_{≥0}^m)` of a member labelled by `λ`
through an isomorphism is closed (finitely many matrices occur, `DV19.finite_setOf_matrix`), and
before `s = 1` it reaches past each of its points: inside a cone since `A_{M'}` is invertible; on
a facet by Prop. 75 and `DV19.GluingDatum.exists_iso_of_compatibleAt`; a face of codimension two
is never met, by the choice of `y*`. -/
theorem exists_isFD_eq_mulVec_of_isFD {α₀ β₀ : Type} (H : Graph α₀ β₀) [Finite V(H)]
    [Finite E(H)] (hM : M.IsFD g) (f : H.Iso (combinatorialType M.graph)) {y : E(H) → ℝ}
    (hy : ∀ e, 0 ≤ y e) :
    ∃ (α' β' : Type) (T' : Graph α' β') (_ : T'.Loopless) (_ : Fintype E(T'))
      (M' : GluingDatum T' d) (f' : H.Iso (combinatorialType M'.graph)) (ℓT : E(T') → ℝ),
      M'.IsFD g ∧ (∀ t, 0 ≤ ℓT t) ∧
        (fun h ↦ y (f'.edgeEquiv.symm h)) = M'.toDTMorphism.edgeLengthMatrix.mulVec ℓT := by
  classical
  set n := Nat.card E(H) with hn
  set lam : E(H) ≃ Fin n := Finite.equivFin _ with hlam
  -- the members met by the walk, labelled by `λ` through an isomorphism, and their cones
  set P : (Fin n → ℝ) → Prop := fun Y ↦ ∃ (α' β' : Type) (T' : Graph α' β') (_ : T'.Loopless)
    (_ : Fintype E(T')) (M' : GluingDatum T' d) (L : M'.Labelling n n)
    (f' : H.Iso (combinatorialType M'.graph)), M'.IsFD g ∧
      (∀ e, L.source (f'.edgeEquiv e) = lam e) ∧
      ∃ z : Fin n → ℝ, (∀ i, 0 ≤ z i) ∧ Y = L.matrix.mulVec z with hP
  -- the end point
  have hend : P (y ∘ lam.symm) → ∃ (α' β' : Type) (T' : Graph α' β') (_ : T'.Loopless)
      (_ : Fintype E(T')) (M' : GluingDatum T' d) (f' : H.Iso (combinatorialType M'.graph))
      (ℓT : E(T') → ℝ), M'.IsFD g ∧ (∀ t, 0 ≤ ℓT t) ∧
        (fun h ↦ y (f'.edgeEquiv.symm h)) = M'.toDTMorphism.edgeLengthMatrix.mulVec ℓT := by
    rintro ⟨α', β', T', i1, i2, M', L, f', hM', hf', z, hz, hY⟩
    refine ⟨α', β', T', i1, i2, M', f', z ∘ L.tree, hM', fun t ↦ hz _, ?_⟩
    funext h
    rw [← L.matrix_mulVec_apply, ← hY]
    have := hf' (f'.edgeEquiv.symm h)
    rw [Equiv.apply_symm_apply] at this
    simp [this]
  -- the labelling of `M`
  have hcard : Fintype.card E(T) = n := by
    rw [hM.card_edgeSet_eq, hn, Nat.card_congr f.edgeEquiv]
  set L₀ : M.Labelling n n := ⟨Fintype.equivFinOfCardEq hcard, f.edgeEquiv.symm.trans lam⟩
    with hL₀
  have hf₀ : ∀ e, L₀.source (f.edgeEquiv e) = lam e := fun e ↦ by simp [hL₀]
  have hdet₀ := L₀.det_matrix_ne_zero hM
  -- the finitely many matrices
  set Ω : Set (Matrix (Fin n) (Fin n) ℝ) := {A | ∃ (α' β' : Type) (T' : Graph α' β')
    (_ : T'.Loopless) (_ : Fintype E(T')) (M' : GluingDatum T' d) (L : M'.Labelling n n)
    (f' : H.Iso (combinatorialType M'.graph)), M'.IsFD g ∧
      (∀ e, L.source (f'.edgeEquiv e) = lam e) ∧ L.matrix = A} with hΩ
  have hΩfin : Ω.Finite := (finite_setOf_matrix d n n).subset
    fun A ⟨_, _, _, _, _, _, L, _, _, _, hA⟩ i j ↦ hA ▸ L.matrix_apply_mem_range i j
  have hPset : {Y | P Y} = ⋃ A ∈ Ω,
      {Y : Fin n → ℝ | ∃ z : Fin n → ℝ, (∀ j, 0 ≤ z j) ∧ Y = A.mulVec z} := by
    ext Y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨α', β', T', i1, i2, M', L, f', hM', hf', z, hz, hY⟩
      exact ⟨L.matrix, ⟨α', β', T', i1, i2, M', L, f', hM', hf', rfl⟩, z, hz, hY⟩
    · rintro ⟨A, ⟨α', β', T', i1, i2, M', L, f', hM', hf', rfl⟩, z, hz, hY⟩
      exact ⟨α', β', T', i1, i2, M', L, f', hM', hf', z, hz, hY⟩
  have hPclosed : IsClosed {Y | P Y} := by
    rw [hPset]
    exact hΩfin.isClosed_biUnion fun A _ ↦ Matrix.isClosed_setOf_mulVec A
  -- the faces of codimension two
  set W : Matrix (Fin n) (Fin n) ℝ × Fin n × Fin n → AffineSubspace ℝ (Fin n → ℝ) := fun p ↦
    (Submodule.span ℝ (Set.range fun j : {j : Fin n // j ≠ p.2.1 ∧ j ≠ p.2.2} ↦
      fun i ↦ p.1 i j.val)).toAffineSubspace with hW
  set 𝓕 := W '' (Ω ×ˢ {kl : Fin n × Fin n | kl.1 ≠ kl.2}) with h𝓕
  have h𝓕c : 𝓕.Countable := ((hΩfin.prod (Set.toFinite _)).image W).countable
  have hcodim : ∀ L ∈ 𝓕, Module.finrank ℝ L.direction + 2 ≤ n := by
    rintro _ ⟨⟨A, k, l⟩, ⟨-, hkl⟩, rfl⟩
    rw [hW, Submodule.toAffineSubspace_direction]
    exact Matrix.finrank_span_add_two_le A hkl
  -- the starting point `y*`, general in `C_M`
  have hU : IsOpen {y' : Fin n → ℝ | ∀ j, 0 < (L₀.matrix⁻¹ *ᵥ y') j} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const
      ((continuous_apply j).comp (continuous_const.matrix_mulVec continuous_id))
  have hy₀ : L₀.matrix.mulVec (fun _ ↦ 1) ∈ {y' : Fin n → ℝ | ∀ j, 0 < (L₀.matrix⁻¹ *ᵥ y') j} :=
    (L₀.mem_cone_iff hdet₀ _).mp ⟨_, fun _ ↦ one_pos, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU _ hy₀
  obtain ⟨ys, hys, havoid⟩ := exists_lineMap_notMem_iUnion 𝓕 h𝓕c hcodim _ (y ∘ lam.symm) hε
  have hysC : ys ∈ L₀.cone := (L₀.mem_cone_iff hdet₀ ys).mpr (hball hys)
  have hyspos := L₀.pos_of_mem_cone hysC
  -- the segment
  set σ : ℝ → Fin n → ℝ := fun s ↦ AffineMap.lineMap ys (y ∘ lam.symm) s with hσ
  have hσc : Continuous σ := AffineMap.lineMap_continuous
  have hσpos : ∀ s, 0 ≤ s → s < 1 → ∀ i, 0 < σ s i := fun s h0 h1 i ↦ by
    simp only [hσ, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply]
    exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (hyspos i)) (mul_nonneg h0 (hy _))
  set S := {s : ℝ | P (σ s)} with hS
  have hSclosed : IsClosed S := hPclosed.preimage hσc
  have h0 : (0 : ℝ) ∈ S := by
    change P (σ 0)
    obtain ⟨z, hz, hzeq⟩ := hysC
    refine ⟨α, β, T, inferInstance, inferInstance, M, L₀, f, hM, hf₀, z, fun i ↦ (hz i).le, ?_⟩
    change AffineMap.lineMap ys (y ∘ lam.symm) (0 : ℝ) = _
    rw [AffineMap.lineMap_apply_zero, hzeq]
  have hstep : ∀ s ∈ S ∩ Set.Ico 0 1, S ∈ 𝓝[>] s := by
    rintro s ⟨hsP, hs0, hs1⟩
    obtain ⟨α', β', T', i1, i2, M', L, f', hM', hf', z, hz, hY⟩ := hsP
    have hdet := L.det_matrix_ne_zero hM'
    have hmem : ∀ s', (∃ z' : Fin n → ℝ, (∀ i, 0 ≤ z' i) ∧ σ s' = L.matrix.mulVec z') →
        s' ∈ S := fun s' ⟨z', hz', hY'⟩ ↦ ⟨α', β', T', i1, i2, M', L, f', hM', hf', z', hz', hY'⟩
    by_cases hall : ∀ i, 0 < z i
    · -- inside the cone: `A_{M'}` is invertible
      have hzY : L.matrix⁻¹ *ᵥ σ s = z := by
        rw [hY, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet.isUnit, Matrix.one_mulVec]
      have hopen : IsOpen {s' | ∀ j, 0 < (L.matrix⁻¹ *ᵥ σ s') j} := by
        rw [Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const
          ((continuous_apply j).comp (continuous_const.matrix_mulVec hσc))
      refine mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset
        (hopen.mem_nhds (show ∀ j, 0 < (L.matrix⁻¹ *ᵥ σ s) j by rw [hzY]; exact hall))
        fun s' hs' ↦ hmem s' ⟨_, fun i ↦ (hs' i).le, ?_⟩)
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet.isUnit, Matrix.one_mulVec]
    push Not at hall
    obtain ⟨k, hk⟩ := hall
    have hk0 : z k = 0 := le_antisymm hk (hz k)
    by_cases hone : ∀ l, l ≠ k → 0 < z l
    · -- on the facet `k`: Prop. 75
      have hface : σ s ∈ L.face k := ⟨z, hk0, hone, hY⟩
      obtain ⟨M₀, h, hg, hH⟩ := exists_isLimit_of_mem_face L hM' hface (hσpos s hs0 hs1)
      have : Finite V(T') := M'.finite_vertexSet.to_subtype
      have : (T'.contract {(L.tree.symm k).val}).Loopless := (M'.isTree.contract _).loopless
      have hface' : σ s ∈ L.face (L.tree (L.tree.symm k)) := by rwa [Equiv.apply_symm_apply]
      obtain ⟨δ, hδ, hV⟩ := deformation_one L hM' h hg hH hface'
      have hopen : IsOpen ({s' | dist (σ s) (σ s') < δ} ∩ Set.Iio 1) :=
        (isOpen_lt (continuous_const.dist hσc) continuous_const).inter isOpen_Iio
      refine mem_nhdsWithin.mpr ⟨_, hopen,
        ⟨show dist (σ s) (σ s) < δ by rw [dist_self]; exact hδ, hs1⟩,
        fun s' ⟨⟨hd, hs'1⟩, hs's⟩ ↦ ?_⟩
      have hs'0 : 0 ≤ s' := hs0.trans (le_of_lt hs's)
      by_cases hfc : σ s' ∈ L.face (L.tree (L.tree.symm k))
      · obtain ⟨z', hz'k, hz'pos, hY'⟩ := hfc
        refine hmem s' ⟨z', fun i ↦ ?_, hY'⟩
        by_cases hi : i = L.tree (L.tree.symm k)
        · rw [hi, hz'k]
        · exact (hz'pos i hi).le
      · obtain ⟨α₂, β₂, T₂, i3, i4, M₂, L₂, t₂, i5, M₂₀, hM₂, hc, hcone⟩ :=
          hV (σ s') (hσpos s' hs'0 hs'1) hfc hd
        obtain ⟨f₂, hf₂⟩ := exists_iso_of_compatibleAt hM' hM₂ hc hg hH lam f' hf'
        obtain ⟨z', hz', hY'⟩ := hcone
        exact ⟨α₂, β₂, T₂, i3, i4, M₂, L₂, f₂, hM₂, hf₂, z', fun i ↦ (hz' i).le, hY'⟩
    · -- on a face of codimension two: excluded by the choice of `y*`
      push Not at hone
      obtain ⟨l, hlk, hl⟩ := hone
      have hl0 : z l = 0 := le_antisymm hl (hz l)
      exfalso
      refine havoid s ⟨hs0, hs1⟩ (Set.mem_iUnion₂.mpr ⟨W (L.matrix, k, l),
        ⟨(L.matrix, k, l), ⟨⟨α', β', T', i1, i2, M', L, f', hM', hf', rfl⟩, hlk.symm⟩, rfl⟩, ?_⟩)
      change σ s ∈ W (L.matrix, k, l)
      rw [hW, Submodule.mem_toAffineSubspace, hY]
      exact L.matrix.mulVec_mem_span_of_eq_zero hk0 hl0
  have h1 : (1 : ℝ) ∈ S := (hSclosed.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin h0
    hstep ⟨zero_le_one, le_rfl⟩
  change P (AffineMap.lineMap ys (y ∘ lam.symm) (1 : ℝ)) at h1
  rw [AffineMap.lineMap_apply_one] at h1
  exact hend h1

/-- DV19, §5.4, the walk in the proof of Theorem 2, for points of `C̄_H`: if `M ∈ 𝔽𝔻_g` and
`H ≅ H(M)`, every point `y` of `C̄_H` lies in `C̄_{M'}` for a member `M'` of `𝔽𝔻_g` with
`H ≅ H(M')`. The walk gives `y` in the cone `A_{M'}(ℝ_{≥0}^{E(T')})`, and Remark 80
(`DV19.genus_contract_eq_of_genus_contract_combinatorialType`) gives the genus condition. -/
theorem exists_isFD_mem_closedCone_of_isFD {α₀ β₀ : Type} (H : Graph α₀ β₀) [Finite V(H)]
    [Finite E(H)] (hM : M.IsFD g) (f : H.Iso (combinatorialType M.graph)) {y : E(H) → ℝ}
    (hy : y ∈ closedCone H) :
    ∃ (α' β' : Type) (T' : Graph α' β') (_ : T'.Loopless) (_ : Fintype E(T'))
      (M' : GluingDatum T' d) (f' : H.Iso (combinatorialType M'.graph)),
      M'.IsFD g ∧ (fun h ↦ y (f'.edgeEquiv.symm h)) ∈ M'.toDTMorphism.closedCone := by
  obtain ⟨α', β', T', i1, i2, M', f', ℓT, hM', hℓ0, heq⟩ :=
    exists_isFD_eq_mulVec_of_isFD H hM f hy.1
  refine ⟨α', β', T', i1, i2, M', f', hM', ?_⟩
  have hy' := closedCone_iso f' hy
  rw [heq] at hy' ⊢
  exact ⟨_, hℓ0, genus_contract_eq_of_genus_contract_combinatorialType M'.connected_graph
    hM'.two_le_genus (fun c hc ↦ M'.toDTMorphism.mem_zeroEdges_mulVec_iff hℓ0 hc) hy'.2, rfl⟩

end GluingDatum

end DV19
