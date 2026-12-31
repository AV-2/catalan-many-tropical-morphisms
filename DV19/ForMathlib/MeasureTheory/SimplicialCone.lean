/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The exponential volume of a simplicial cone

Used for Var26, Lemma 6.1: for a square matrix `A` with column sums
`s_j > 0`, `∫_{A ℝ^ι_{>0}} e^{-⟨1, y⟩} dy = |det A| / ∏_j s_j`. In the lemma `A ≥ 0` and `det
A ≠ 0`. Positive column sums are enough: they make `⟨1, A x⟩ = ⟨s, x⟩` integrable on the orthant,
and when `det A = 0` both sides vanish (the image is a null set). With `A = 1`, the weight
`e^{-⟨1, y⟩}` has integral `1` over the orthant.

The paper phrases this with the probability measure `ν(K) = ∫_K e^{-⟨1, y⟩} dy` on `ℝ^ι_{>0}`, the
product of rate-one exponential distributions (`Measure.pi fun _ ↦ ProbabilityTheory.expMeasure 1`).
The volume identity (`DV19.PartIII.Volume`) needs only the integrals against Lebesgue measure, so
`ν` is not introduced.
-/

@[expose] public section

open MeasureTheory

namespace Matrix

variable {ι : Type*} [Fintype ι]

/-- The integral of `e^{-⟨1, y⟩}` over the open
simplicial cone `A ℝ^ι_{>0}` is `|det A| / ∏_j s_j`, where `s_j = ∑_i A i j` are the column sums,
assumed positive. -/
theorem integral_exp_neg_sum_image_mulVec [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hs : ∀ j, 0 < ∑ i, A i j) :
    ∫ y in A.mulVec '' {x | ∀ j, 0 < x j}, Real.exp (-∑ i, y i) = |A.det| / ∏ j, ∑ i, A i j := by
  set K : Set (ι → ℝ) := {x | ∀ j, 0 < x j} with hK
  have hKpi : K = Set.univ.pi fun _ ↦ Set.Ioi 0 := by ext x; simp [hK]
  have hKm : MeasurableSet K := hKpi ▸ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  by_cases hdet : A.det = 0
  · have h0 : volume (A.mulVec '' K) = 0 := by
      have := Measure.addHaar_image_linearMap volume (Matrix.toLin' A) K
      rw [LinearMap.det_toLin', hdet, abs_zero, ENNReal.ofReal_zero, zero_mul] at this
      exact this
    rw [setIntegral_measure_zero _ h0, hdet, abs_zero, zero_div]
  · let f : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' A)
    have hf : ⇑f = A.mulVec := funext fun x ↦ rfl
    have hinj : Function.Injective f := by
      rw [hf, mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det]
      exact isUnit_iff_ne_zero.mpr hdet
    have hdetf : f.det = A.det := LinearMap.det_toLin' A
    rw [← hf, integral_image_eq_integral_abs_det_fderiv_smul volume hKm
      (fun x _ ↦ f.hasFDerivAt.hasFDerivWithinAt) hinj.injOn]
    simp only [hdetf, smul_eq_mul]
    rw [integral_const_mul]
    have hprod : ∀ x : ι → ℝ,
        Real.exp (-∑ i, f x i) = ∏ j, Real.exp ((-∑ i, A i j) * x j) := by
      intro x
      rw [← Real.exp_sum, hf]
      congr 1
      simp only [mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib, neg_inj]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
    simp_rw [hprod]
    have hpi := integral_fintype_prod_eq_prod (fun j t ↦ Real.exp ((-∑ i, A i j) * t))
      (μ := fun _ : ι ↦ volume.restrict (Set.Ioi (0 : ℝ)))
    rw [hKpi, volume_pi, Measure.restrict_pi_pi, hpi]
    have h1 : ∀ j, ∫ t in Set.Ioi (0 : ℝ), Real.exp ((-∑ i, A i j) * t) = 1 / ∑ i, A i j := by
      intro j
      rw [integral_exp_mul_Ioi (neg_lt_zero.mpr (hs j)), mul_zero, Real.exp_zero, neg_div,
        div_neg, neg_neg]
    simp_rw [h1]
    rw [Finset.prod_div_distrib, Finset.prod_const_one, mul_one_div]

/-- The weight `e^{-⟨1, y⟩}` has integral `1` over the open
orthant (`ν` is a probability measure). -/
theorem integral_exp_neg_sum_orthant :
    ∫ y in {x : ι → ℝ | ∀ j, 0 < x j}, Real.exp (-∑ i, y i) = 1 := by
  have hKpi : {x : ι → ℝ | ∀ j, 0 < x j} = Set.univ.pi fun _ ↦ Set.Ioi 0 := by ext x; simp
  have hprod : ∀ y : ι → ℝ, Real.exp (-∑ i, y i) = ∏ i, Real.exp (-y i) := fun y ↦ by
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
  simp_rw [hprod]
  have hpi := integral_fintype_prod_eq_prod (fun (_ : ι) (t : ℝ) ↦ Real.exp (-t))
    (μ := fun _ : ι ↦ volume.restrict (Set.Ioi (0 : ℝ)))
  rw [hKpi, volume_pi, Measure.restrict_pi_pi, hpi, integral_exp_neg_Ioi_zero,
    Finset.prod_const_one]

/-- The weight `|det A| / ∏_j s_j(A)` does not change when the rows and the columns of `A` are
permuted. -/
theorem abs_det_div_prod_sum_submatrix [DecidableEq ι] (A : Matrix ι ι ℝ) (σ π : ι ≃ ι) :
    |(A.submatrix σ π).det| / ∏ j, ∑ i, A.submatrix σ π i j = |A.det| / ∏ j, ∑ i, A i j := by
  rw [abs_det_submatrix_equiv_equiv]
  congr 1
  simp only [submatrix_apply]
  rw [← Equiv.prod_comp π (fun j ↦ ∑ i, A i j)]
  exact Finset.prod_congr rfl fun j _ ↦ Equiv.sum_comp σ (fun i ↦ A i (π j))

/-- Sanity check: `A = !![1, 1; 0, 1]` has `|det A| = 1` and column sums
`1, 2`, so its cone `{y₁ > y₂ > 0}` has weight `1 / 2`. -/
example : ∫ y in (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).mulVec '' {x | ∀ j, 0 < x j},
    Real.exp (-∑ i, y i) = 1 / 2 := by
  rw [integral_exp_neg_sum_image_mulVec _ (by simp [Fin.forall_fin_two, Fin.sum_univ_two])]
  norm_num [det_fin_two, Fin.prod_univ_two, Fin.sum_univ_two]

end Matrix
