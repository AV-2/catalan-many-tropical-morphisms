/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Basic.Sign.Basic

/-!
# Signs, Cramer's rule, and a uniform neighbourhood for finitely many inverses

Generic facts behind DV19, Lemmas 76 and 77 (Deformation/Walk):
* comparing signs through `x b = y a` (`pos_iff_pos_of_mul_eq_mul_of_sign_eq`,
  `pos_iff_not_pos_of_mul_eq_mul_of_sign_ne`);
* matrices that agree outside column `k` have the same `updateCol k c`
  (`Matrix.updateCol_eq_updateCol_of_forall_ne`), and Cramer's rule in the form
  `det B · (B⁻¹ y)_k = det (B.updateCol k y)` (`Matrix.det_mul_inv_mulVec_apply`);
* for the finitely many invertible matrices with entries in a finite set that agree with `A`
  outside column `k`, one neighbourhood of `A z₀` keeps the other coordinates of `B⁻¹ y` positive
  when `z₀` is positive off `k` (`Matrix.exists_forall_pos_inv_mulVec_of_finite`).
-/

@[expose] public section

open Filter Topology

open scoped Matrix

section Sign

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {a b x y : K}

/-- If `x b = y a`, with `a` and `b` nonzero of the same sign, then `x` and `y` are positive
together. -/
theorem pos_iff_pos_of_mul_eq_mul_of_sign_eq (h : x * b = y * a) (ha : a ≠ 0)
    (hs : SignType.sign b = SignType.sign a) : 0 < x ↔ 0 < y := by
  rcases ha.lt_or_gt with ha | ha
  · have hb : b < 0 := sign_eq_neg_one_iff.mp (hs.trans (sign_neg ha))
    constructor <;> intro hp <;> nlinarith
  · have hb : 0 < b := sign_eq_one_iff.mp (hs.trans (sign_pos ha))
    constructor <;> intro hp <;> nlinarith

/-- If `x b = y a`, with `a`, `b` nonzero of different signs and `y ≠ 0`, then `x` is positive
exactly when `y` is not. -/
theorem pos_iff_not_pos_of_mul_eq_mul_of_sign_ne (h : x * b = y * a) (ha : a ≠ 0) (hb : b ≠ 0)
    (hy : y ≠ 0) (hs : SignType.sign b ≠ SignType.sign a) : 0 < x ↔ ¬ 0 < y := by
  rw [not_lt]
  rcases ha.lt_or_gt with ha | ha <;> rcases hb.lt_or_gt with hb | hb
  · exact absurd ((sign_neg hb).trans (sign_neg ha).symm) hs
  · constructor
    · intro hp
      nlinarith
    · intro hp
      have hy' : y < 0 := lt_of_le_of_ne hp hy
      nlinarith
  · constructor
    · intro hp
      nlinarith
    · intro hp
      have hy' : y < 0 := lt_of_le_of_ne hp hy
      nlinarith
  · exact absurd ((sign_pos hb).trans (sign_pos ha).symm) hs

end Sign

/-! ### Matrices -/

namespace Matrix

variable {m n R : Type*}

/-- Two matrices that agree outside column `k` become equal when column `k` is replaced. -/
theorem updateCol_eq_updateCol_of_forall_ne [DecidableEq n] {A B : Matrix m n R} {k : n}
    (h : ∀ i j, j ≠ k → A i j = B i j) (c : m → R) : A.updateCol k c = B.updateCol k c := by
  ext i j
  by_cases hj : j = k
  · subst hj
    simp only [updateCol_self]
  · simp only [updateCol_ne hj, h i j hj]

variable [Fintype n] [DecidableEq n]

/-- Cramer's rule at one coordinate: `det B · (B⁻¹ y)_k` is the determinant of `B` with column
`k` replaced by `y`. -/
theorem det_mul_inv_mulVec_apply [CommRing R] (B : Matrix n n R) (hB : IsUnit B.det)
    (y : n → R) (k : n) : B.det * (B⁻¹ *ᵥ y) k = (B.updateCol k y).det := by
  have := congrFun (B.det_smul_inv_mulVec_eq_cramer y hB) k
  rwa [Pi.smul_apply, smul_eq_mul, cramer_apply] at this

/-- Let `z₀` vanish at `k` and be positive elsewhere, and `S` a finite set of reals. There is
`ε > 0` such that for every invertible `B` with entries in `S` that agrees with `A` outside
column `k`, and every `y` within `ε` of `A z₀`, the coordinates of `B⁻¹ y` other than `k` are
positive. (There are finitely many such `B`, and `B⁻¹ (A z₀) = B⁻¹ (B z₀) = z₀`.) -/
theorem exists_forall_pos_inv_mulVec_of_finite {S : Set ℝ} (hS : S.Finite) (A : Matrix n n ℝ)
    {k : n} {z₀ : n → ℝ} (hk : z₀ k = 0) (hz₀ : ∀ j, j ≠ k → 0 < z₀ j) :
    ∃ ε > 0, ∀ B : Matrix n n ℝ, (∀ i j, B i j ∈ S) → (∀ i j, j ≠ k → A i j = B i j) →
      B.det ≠ 0 → ∀ y : n → ℝ, dist (A *ᵥ z₀) y < ε → ∀ j, j ≠ k → 0 < (B⁻¹ *ᵥ y) j := by
  -- the finitely many matrices in question
  set 𝒜 : Set (Matrix n n ℝ) :=
    {B | (∀ i j, B i j ∈ S) ∧ (∀ i j, j ≠ k → A i j = B i j) ∧ B.det ≠ 0}
  have hfin : 𝒜.Finite :=
    (Set.Finite.pi' fun _ ↦ Set.Finite.pi' fun _ ↦ hS).subset fun B hB ↦ hB.1
  -- each of them sends `A z₀` back to `z₀`
  have hB₀ : ∀ B ∈ 𝒜, B⁻¹ *ᵥ (A *ᵥ z₀) = z₀ := by
    rintro B ⟨-, hAB, hdet⟩
    have hAz : A *ᵥ z₀ = B *ᵥ z₀ := by
      ext i
      simp only [mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j = k
      · simp [hj, hk]
      · rw [hAB i j hj]
    rw [hAz, mulVec_mulVec, nonsing_inv_mul _ hdet.isUnit, one_mulVec]
  have hev : ∀ᶠ y in 𝓝 (A *ᵥ z₀), ∀ B ∈ 𝒜, ∀ j, j ≠ k → 0 < (B⁻¹ *ᵥ y) j := by
    refine (eventually_all_finite hfin).2 fun B hB ↦ eventually_all.2 fun j ↦ ?_
    by_cases hj : j = k
    · exact Eventually.of_forall fun _ h ↦ absurd hj h
    · have hc : Continuous fun y : n → ℝ ↦ (B⁻¹ *ᵥ y) j :=
        (continuous_apply j).comp (continuous_const.matrix_mulVec continuous_id)
      have ht := hc.tendsto (A *ᵥ z₀)
      simp only [hB₀ B hB] at ht
      exact (ht.eventually_const_lt (hz₀ j hj)).mono fun _ hy _ ↦ hy
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  exact ⟨ε, hε, fun B hBS hAB hdet y hy ↦ hball (by rwa [dist_comm]) B ⟨hBS, hAB, hdet⟩⟩

end Matrix
