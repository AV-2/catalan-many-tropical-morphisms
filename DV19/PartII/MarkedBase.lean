/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.MarkedCount
public import DV19.PartII.CaterpillarCount

/-!
# Theorem 1 at the caterpillar of loops

Var26, proof of Theorem 1, the base of the walk, in the marked form (step 4h).

* `DV19.GluingDatum.IsFD.caterpillar_cone_eq`: over `H^CL_g` every labelled matrix is monomial
  with positive entries (Lemma 3.9: `A_M` is diagonal up to the bijections), so every marked cone
  is the whole open orthant.
* `DV19.MarkedClass.nat_card_caterpillar`: the marked classes over `H^CL_{2n}` are the classes of
  marked caterpillar morphisms, `C_n` of them (`DV19.MarkedCaterpillar.nat_card_quotient`).
* `DV19.markedCount_caterpillar`: every point `y > 0` sees all of them, each with `|Mult| = 1`
  (`DV19.GluingDatum.IsFD.caterpillar_abs_signedMult`), so the count is `C_n`.
-/

@[expose] public section

open Graph

open scoped Matrix

namespace DV19

namespace GluingDatum

open CatVertex CatEdge

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {M : GluingDatum T d}
  {g : ℕ}

/-- Var26, Lemma 3.9, with the proof of Theorem 1 (L1169): over the caterpillar of loops of genus
`g ≥ 4`, `A_M` is monomial with positive entries in every labelling (each edge of `H` passes over
exactly one edge of `T`, `DV19.GluingDatum.IsFD.caterpillar_passesOver_iff`), so the cone of `M` is
the whole open orthant. -/
theorem IsFD.caterpillar_cone_eq (hg : 4 ≤ g) (hM : M.IsFD g)
    (f : (caterpillarOfLoops g).Iso (combinatorialType M.graph)) {m : ℕ}
    (L : M.Labelling m m) : L.cone = {y | ∀ i, 0 < y i} := by
  classical
  obtain ⟨τ, hτ⟩ := hM.caterpillar_passesOver_iff hg f
  let σ : Equiv.Perm (Fin m) := L.source.symm.trans (f.edgeEquiv.symm.trans (τ.trans L.tree))
  have hzero : ∀ h t, ¬ M.toDTMorphism.PassesOver h t →
      M.toDTMorphism.edgeLengthMatrixRat h t = 0 := fun h t hno ↦ by
    refine finsum_eq_zero_of_forall_eq_zero fun e ↦ ?_
    have hp : ¬ (e.val ∈ h.val ∧ M.toDTMorphism.edgeMap e = t) := fun hp ↦ hno ⟨e, hp.1, hp.2⟩
    rw [eq_false hp, finsum_false]
  have happ : ∀ i j, L.matrixRat i j =
      M.toDTMorphism.edgeLengthMatrixRat (L.source.symm i) (L.tree.symm j) := fun i j ↦ by
    simp [Labelling.matrixRat, Matrix.reindex_apply]
  have hmono : ∀ i j, L.matrixRat i j ≠ 0 → j = σ i := by
    intro i j hij
    rw [happ] at hij
    have hp : M.toDTMorphism.PassesOver (f.edgeEquiv (f.edgeEquiv.symm (L.source.symm i)))
        (L.tree.symm j) := by
      rw [Equiv.apply_symm_apply]
      by_contra hno
      exact hij (hzero _ _ hno)
    rw [hτ] at hp
    simp [σ, ← hp]
  -- the entries on the support are positive: `2` on the loops, `1 / |e|` elsewhere
  have hpos' : ∀ x : E(caterpillarOfLoops g),
      0 < M.toDTMorphism.edgeLengthMatrixRat (f.edgeEquiv x) (τ x) := by
    rintro ⟨x, hxE⟩
    have hpass := (hτ ⟨x, hxE⟩ (τ ⟨x, hxE⟩)).mpr rfl
    by_cases hl : ∃ k, x = loop k
    · obtain ⟨k, rfl⟩ := hl
      rw [hM.caterpillar_entry_loop hg f hxE hpass]
      norm_num
    · push Not at hl
      obtain ⟨e, he, -⟩ := hM.caterpillar_existsUnique_edge hg f ⟨x, hxE⟩ hl
      rw [hM.caterpillar_entry hg f _ hl he hpass]
      have := M.toDTMorphism.edgeIndex_pos e
      positivity
  have hpos : ∀ i, 0 < L.matrix i (σ i) := fun i ↦ by
    have h := hpos' (f.edgeEquiv.symm (L.source.symm i))
    rw [Equiv.apply_symm_apply] at h
    have h' : 0 < L.matrixRat i (σ i) := by
      rw [happ]
      simpa [σ] using h
    rw [L.matrix_eq_map, Matrix.map_apply]
    exact_mod_cast h'
  have hmulVec : ∀ (z : Fin m → ℝ) i, (L.matrix *ᵥ z) i = L.matrix i (σ i) * z (σ i) := by
    intro z i
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_single (σ i) (fun j _ hj ↦ ?_) (by simp)
    have h0 : L.matrixRat i j = 0 := by
      by_contra h
      exact hj (hmono i j h)
    rw [L.matrix_eq_map, Matrix.map_apply, h0, Rat.cast_zero, zero_mul]
  ext y
  simp only [Labelling.cone, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, hz, rfl⟩ i
    rw [hmulVec]
    exact mul_pos (hpos i) (hz _)
  · intro hy
    refine ⟨fun j ↦ y (σ.symm j) / L.matrix (σ.symm j) j, fun j ↦ ?_, ?_⟩
    · have h := hpos (σ.symm j)
      rw [Equiv.apply_symm_apply] at h
      exact div_pos (hy _) h
    · funext i
      rw [hmulVec]
      simp only [Equiv.symm_apply_apply]
      field_simp [(hpos i).ne']

end GluingDatum

section Base

variable {n : ℕ}

/-- Compatible isomorphisms compose: if `ψ : M₁ ≅ M₂` carries `f₁` to `f₂` and `χ : M₁ ≅ M₃`
carries `f₁` to `f₃`, then `ψ⁻¹ ∘ χ` carries `f₂` to `f₃`. -/
theorem GluingDatum.Iso.typeEdgeEquiv_symm_trans {α₁ β₁ α₂ β₂ α₃ β₃ α₀ β₀ : Type*}
    {T₁ : Graph α₁ β₁} {T₂ : Graph α₂ β₂} {T₃ : Graph α₃ β₃} {d : ℕ} {M₁ : GluingDatum T₁ d}
    {M₂ : GluingDatum T₂ d} {M₃ : GluingDatum T₃ d} {K : Graph α₀ β₀}
    {f₁ : K.Iso (combinatorialType M₁.graph)} {f₂ : K.Iso (combinatorialType M₂.graph)}
    {f₃ : K.Iso (combinatorialType M₃.graph)} (ψ : M₁.Iso M₂)
    (hψ : ∀ x, ψ.typeEdgeEquiv (f₁.edgeEquiv x) = f₂.edgeEquiv x) (χ : M₁.Iso M₃)
    (hχ : ∀ x, χ.typeEdgeEquiv (f₁.edgeEquiv x) = f₃.edgeEquiv x) (x : E(K)) :
    (ψ.symm.trans χ).typeEdgeEquiv (f₂.edgeEquiv x) = f₃.edgeEquiv x := by
  rw [Iso.typeEdgeEquiv_trans, ← hψ x, Iso.typeEdgeEquiv_symm_apply, hχ x]

/-- The marked caterpillar morphism of a marked class over `H^CL_{2n}`, chosen. -/
noncomputable def MarkedRep.toMarkedCaterpillar (hn : 2 ≤ n)
    (P : MarkedRep (caterpillarOfLoops (2 * n)) n) : MarkedCaterpillar n :=
  (GluingDatum.IsFD.exists_markedCaterpillar_equiv hn P.isFD P.marking).choose

theorem MarkedRep.exists_iso_toMarkedCaterpillar (hn : 2 ≤ n)
    (P : MarkedRep (caterpillarOfLoops (2 * n)) n) :
    ∃ ψ : P.datum.Iso (P.toMarkedCaterpillar hn).datum,
      ∀ x, ψ.typeEdgeEquiv (P.marking.edgeEquiv x) =
        (P.toMarkedCaterpillar hn).marking.edgeEquiv x :=
  (GluingDatum.IsFD.exists_markedCaterpillar_equiv hn P.isFD P.marking).choose_spec

/-- The marked classes over `H^CL_{2n}` map to the classes of marked caterpillar morphisms. -/
noncomputable def MarkedClass.toCaterpillar (hn : 2 ≤ n) :
    MarkedClass (caterpillarOfLoops (2 * n)) n → Quotient (MarkedCaterpillar.setoid n) :=
  Quotient.lift (fun P ↦ Quotient.mk _ (P.toMarkedCaterpillar hn)) fun P P' h ↦ by
    obtain ⟨χ, hχ⟩ := h
    obtain ⟨ψ, hψ⟩ := P.exists_iso_toMarkedCaterpillar hn
    obtain ⟨ψ', hψ'⟩ := P'.exists_iso_toMarkedCaterpillar hn
    refine Quotient.sound ⟨ψ.symm.trans (χ.trans ψ'), fun x ↦ ?_⟩
    exact GluingDatum.Iso.typeEdgeEquiv_symm_trans ψ hψ (χ.trans ψ') (fun x ↦ by
      rw [GluingDatum.Iso.typeEdgeEquiv_trans, hχ x, hψ' x]) x

theorem MarkedClass.toCaterpillar_bijective (hn : 2 ≤ n) :
    Function.Bijective (MarkedClass.toCaterpillar (n := n) hn) := by
  constructor
  · rintro ⟨P⟩ ⟨P'⟩ h
    obtain ⟨χ, hχ⟩ := Quotient.exact h
    obtain ⟨ψ, hψ⟩ := P.exists_iso_toMarkedCaterpillar hn
    obtain ⟨ψ', hψ'⟩ := P'.exists_iso_toMarkedCaterpillar hn
    refine Quotient.sound ⟨ψ.trans (χ.trans ψ'.symm), fun x ↦ ?_⟩
    rw [GluingDatum.Iso.typeEdgeEquiv_trans, hψ x, GluingDatum.Iso.typeEdgeEquiv_trans, hχ x]
    rw [← hψ' x, GluingDatum.Iso.typeEdgeEquiv_symm_apply]
  · rintro ⟨Q⟩
    obtain ⟨P, χ, hχ⟩ := GluingDatum.IsFD.exists_markedRep_equiv Q.isFD Q.marking
    refine ⟨Quotient.mk _ P, Quotient.sound ?_⟩
    obtain ⟨ψ, hψ⟩ := P.exists_iso_toMarkedCaterpillar hn
    exact ⟨ψ.symm.trans χ.symm, fun x ↦ GluingDatum.Iso.typeEdgeEquiv_symm_trans ψ hψ χ.symm
      (fun y ↦ by rw [← hχ y, GluingDatum.Iso.typeEdgeEquiv_symm_apply]) x⟩

/-- Var26, Prop. 3.10 and Lemma 3.11, marked: there are `C_n` marked classes over `H^CL_{2n}`. -/
theorem MarkedClass.nat_card_caterpillar (hn : 2 ≤ n) :
    Nat.card (MarkedClass (caterpillarOfLoops (2 * n)) n) = catalan n := by
  rw [Nat.card_eq_of_bijective _ (MarkedClass.toCaterpillar_bijective hn),
    MarkedCaterpillar.nat_card_quotient hn]

/-- Var26, proof of Theorem 1 (L1160–1175), the base of the walk: over the caterpillar of loops
`H^CL_{2n}`, `n ≥ 2`, every point `y > 0` lies in all `C_n` marked cones
(`DV19.GluingDatum.IsFD.caterpillar_cone_eq`), each with `|Mult| = 1`
(`DV19.GluingDatum.IsFD.caterpillar_abs_signedMult`), so the marked count is `C_n`. -/
theorem markedCount_caterpillar (hn : 2 ≤ n)
    (lam : E(caterpillarOfLoops (2 * n)) ≃ Fin (6 * n - 3)) {y : Fin (6 * n - 3) → ℝ}
    (hy : ∀ i, 0 < y i) : markedCount (caterpillarOfLoops (2 * n)) n lam y = catalan n := by
  classical
  have hP : ∀ P : MarkedClass (caterpillarOfLoops (2 * n)) n,
      (if y ∈ P.cone lam then P.absMult lam else 0) = 1 := by
    intro P
    induction P using Quotient.ind with | _ P => ?_
    have hM : P.datum.IsFD ((2 * n : ℕ) : ℤ) := by
      have := P.isFD
      push_cast
      exact this
    have hc : y ∈ MarkedClass.cone lam (Quotient.mk _ P) := by
      change y ∈ (P.labelling lam).cone
      rw [hM.caterpillar_cone_eq (by omega) P.marking]
      exact hy
    simp only [hc, ↓reduceIte]
    exact hM.caterpillar_abs_signedMult (by omega) P.marking _
  unfold markedCount
  rw [finsum_congr hP]
  have := Fintype.ofFinite (MarkedClass (caterpillarOfLoops (2 * n)) n)
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    MarkedClass.nat_card_caterpillar hn, nsmul_eq_mul, mul_one]

end Base

end DV19
