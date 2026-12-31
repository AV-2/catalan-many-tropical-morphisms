/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Morphism.Local
public import DV19.ForMathlib.Matrix.Monomial

/-!
# Types whose cone is the whole cone of their source type

DV19 §2.4: the cone of sources `C_φ = A_φ(ℝ_{>0}^{E(T)})` lies in the open orthant on the edges
of the combinatorial type `H(φ)`. When it is the whole orthant and `φ` has full rank, `A_φ` is
square and invertible with a non-negative inverse, hence monomial
(`Matrix.existsUnique_ne_zero_of_nonneg_of_mul_eq_one`): every edge of `H(φ)` passes over exactly
one edge of `T`, and every edge of `T` lies under exactly one edge of `H(φ)`
(`DTMorphism.exists_equiv_passesOver_iff_of_cone_eq`).
-/

@[expose] public section

open Graph

namespace DV19

namespace DTMorphism

variable {α β α' β' : Type*} {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless]
  (φ : DTMorphism G T)

theorem edgeLengthMatrix_nonneg (h : E(combinatorialType G)) (t : E(T)) :
    0 ≤ φ.edgeLengthMatrix h t :=
  finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _)

/-- An edge of `H(φ)` passes over `t` exactly when its entry of `A_φ` in the column `t` is
non-zero (the entry is a sum of positive terms `1 / m_φ(e)`). -/
theorem passesOver_iff_edgeLengthMatrix_ne_zero [Finite E(G)] (h : E(combinatorialType G))
    (t : E(T)) : φ.PassesOver h t ↔ φ.edgeLengthMatrix h t ≠ 0 := by
  classical
  constructor
  · rintro ⟨e, he, het⟩
    have hfin : (Function.support fun e : E(G) ↦
        ∑ᶠ (_ : e.val ∈ h.val ∧ φ.edgeMap e = t), (1 : ℝ) / φ.edgeIndex e).Finite :=
      Set.toFinite _
    have hpos : 0 < (1 : ℝ) / φ.edgeIndex e :=
      div_pos one_pos (Nat.cast_pos.2 (φ.edgeIndex_pos e))
    have hle : (1 : ℝ) / φ.edgeIndex e ≤ φ.edgeLengthMatrix h t := by
      have h1 := single_le_finsum e hfin fun e' ↦
        finsum_nonneg fun _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg (φ.edgeIndex e'))
      rwa [finsum_eq_if, ite_eq_left (⟨he, het⟩ : e.val ∈ h.val ∧ φ.edgeMap e = t)] at h1
    exact (hpos.trans_le hle).ne'
  · intro hne
    by_contra hno
    apply hne
    refine finsum_eq_zero_of_forall_eq_zero fun e ↦ ?_
    rw [finsum_eq_if, ite_eq_right fun he ↦ hno ⟨e, he.1, he.2⟩]

/-- From `x + ε y > 0` for every `ε > 0`: `x ≥ 0`. -/
theorem nonneg_of_forall_pos_add_mul {x y : ℝ} (h : ∀ ε : ℝ, 0 < ε → 0 < x + ε * y) : 0 ≤ x := by
  by_contra hx
  push Not at hx
  have hε : 0 < -x / (2 * (|y| + 1)) := div_pos (by linarith) (by positivity)
  have h1 := h _ hε
  have h2 : -x / (2 * (|y| + 1)) * y ≤ -x / (2 * (|y| + 1)) * |y| :=
    mul_le_mul_of_nonneg_left (le_abs_self y) hε.le
  have h3 : -x / (2 * (|y| + 1)) * |y| ≤ -x / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [abs_nonneg y]
  linarith

variable [Fintype E(T)]

/-- **The cone is the whole orthant (W1).** If `φ` has full rank and its cone of sources is the
whole open orthant on `E(H(φ))`, then `A_φ` is monomial: there is a bijection `τ` from the edges
of `H(φ)` to those of `T` such that `h` passes over `t` exactly when `t = τ h`. -/
theorem exists_equiv_passesOver_iff_of_cone_eq [Finite E(G)] [Finite E(combinatorialType G)]
    (hfr : φ.HasFullRank)
    (hcone : φ.cone = {ℓ : E(combinatorialType G) → ℝ | ∀ h, 0 < ℓ h}) :
    ∃ τ : E(combinatorialType G) ≃ E(T), ∀ h t, φ.PassesOver h t ↔ t = τ h := by
  classical
  have := Fintype.ofFinite E(combinatorialType G)
  set A := φ.edgeLengthMatrix with hAdef
  have hA0 := φ.edgeLengthMatrix_nonneg
  -- `A` maps the positive orthant onto the positive orthant
  have hpos : ∀ v : E(combinatorialType G) → ℝ, (∀ h, 0 < v h) →
      ∃ ℓ : E(T) → ℝ, (∀ t, 0 < ℓ t) ∧ A.mulVec ℓ = v := fun v hv ↦ by
    have : v ∈ φ.cone := by rw [hcone]; exact hv
    obtain ⟨ℓ, hℓ, rfl⟩ := this
    exact ⟨ℓ, hℓ, rfl⟩
  -- surjective: the range contains the positive vectors, which span
  have hsurj : Function.Surjective A.mulVecLin := by
    intro x
    set c : ℝ := 1 + ∑ h, |x h|
    have hc : ∀ h, |x h| < c := fun h ↦ by
      have := Finset.single_le_sum (fun h _ ↦ abs_nonneg (x h)) (Finset.mem_univ h)
      linarith
    obtain ⟨ℓ₁, -, h₁⟩ := hpos (x + c • (1 : E(combinatorialType G) → ℝ)) fun h ↦ by
      have := neg_abs_le (x h)
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      linarith [hc h]
    obtain ⟨ℓ₂, -, h₂⟩ := hpos (c • (1 : E(combinatorialType G) → ℝ)) fun h ↦ by
      simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      linarith [hc h, abs_nonneg (x h)]
    refine ⟨ℓ₁ - ℓ₂, ?_⟩
    rw [map_sub, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, h₁, h₂]
    abel
  -- injective: full rank and rank–nullity
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot]
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have hr : Module.finrank ℝ (LinearMap.range A.mulVecLin) = Fintype.card E(T) := by
      rw [Matrix.finrank_range_mulVecLin]
      exact hfr
    rw [hr, Module.finrank_fintype_fun_eq_card] at hrn
    exact Submodule.finrank_eq_zero.1 (by omega)
  set e := LinearEquiv.ofBijective A.mulVecLin ⟨hinj, hsurj⟩ with he
  have he_apply : ∀ ℓ, e ℓ = A.mulVec ℓ := fun ℓ ↦ rfl
  -- the inverse matrix `B`, column `h'` = `e⁻¹ (e_{h'})`
  set B : Matrix E(T) E(combinatorialType G) ℝ :=
    Matrix.of fun t h' ↦ e.symm (Pi.single h' 1) t with hB
  have hAB : A * B = 1 := by
    ext h h'
    have : (A * B) h h' = A.mulVec (e.symm (Pi.single h' 1)) h := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, hB, Matrix.of_apply]
    rw [this, ← he_apply, LinearEquiv.apply_symm_apply, Matrix.one_apply, Pi.single_apply]
  have hBA : B * A = 1 := by
    ext t t'
    have hcol : (fun h ↦ A h t') = A.mulVec (Pi.single t' 1) := by
      ext h
      simp [Matrix.mulVec_single]
    have : (B * A) t t' = e.symm (fun h ↦ A h t') t := by
      have hsum : (fun h ↦ A h t') = ∑ h', A h' t' • Pi.single h' (1 : ℝ) := by
        ext h
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hsum, map_sum]
      simp only [Matrix.mul_apply, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hB,
        Matrix.of_apply]
      exact Finset.sum_congr rfl fun h _ ↦ mul_comm _ _
    rw [this, hcol, ← he_apply, LinearEquiv.symm_apply_apply, Matrix.one_apply, Pi.single_apply]
  -- `B ≥ 0`: `e⁻¹ (e_{h'} + ε 𝟙) > 0` for every `ε > 0`
  have hB0 : ∀ t h', 0 ≤ B t h' := by
    intro t h'
    refine nonneg_of_forall_pos_add_mul (y := e.symm 1 t) fun ε hε ↦ ?_
    obtain ⟨ℓ, hℓ, hAℓ⟩ := hpos (Pi.single h' 1 + ε • (1 : E(combinatorialType G) → ℝ))
      fun h ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
        have : 0 ≤ (Pi.single h' (1 : ℝ) : E(combinatorialType G) → ℝ) h := by
          rw [Pi.single_apply]; split_ifs <;> norm_num
        linarith
    have : e.symm (Pi.single h' 1 + ε • 1) = ℓ := by
      rw [← hAℓ, ← he_apply, LinearEquiv.symm_apply_apply]
    have h2 := hℓ t
    rw [← this, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
    exact h2
  -- monomial: one non-zero entry in each column and in each row
  have hcol := Matrix.existsUnique_ne_zero_of_nonneg_of_mul_eq_one hA0 hB0 hAB hBA
  have hrow : ∀ h, ∃! t, A h t ≠ 0 := by
    intro h
    have := Matrix.existsUnique_ne_zero_of_nonneg_of_mul_eq_one (A := A.transpose)
      (B := B.transpose) (fun t h ↦ hA0 h t) (fun h t ↦ hB0 t h)
      (by rw [← Matrix.transpose_mul, hBA, Matrix.transpose_one])
      (by rw [← Matrix.transpose_mul, hAB, Matrix.transpose_one]) h
    simpa [Matrix.transpose_apply] using this
  choose τ hτ hτu using hrow
  have hbij : Function.Bijective τ := by
    refine ⟨fun h h' hh ↦ ?_, fun t ↦ ?_⟩
    · obtain ⟨i, -, hi⟩ := hcol (τ h)
      have h1 := hi h (hτ h)
      have h2 := hi h' (hh ▸ hτ h')
      exact h1.trans h2.symm
    · obtain ⟨h, hh, -⟩ := hcol t
      exact ⟨h, (hτu h t hh).symm⟩
  refine ⟨Equiv.ofBijective τ hbij, fun h t ↦ ?_⟩
  rw [φ.passesOver_iff_edgeLengthMatrix_ne_zero, Equiv.ofBijective_apply]
  exact ⟨fun hne ↦ hτu h t hne, fun ht ↦ ht ▸ hτ h⟩

end DTMorphism

end DV19
