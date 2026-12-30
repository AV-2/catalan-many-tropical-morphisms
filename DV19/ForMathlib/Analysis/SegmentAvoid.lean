/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# A segment that avoids a countable union of affine subspaces of codimension at least 2

DV19, Lemma 81: "Let `S = ⋃_{L ∈ 𝓕} L ⊆ ℝⁿ` be a countable union of affine linear spaces `L` of
codimension at least 2, and `y`, `y₁` be in `ℝⁿ`. For every `ε > 0` there is a point `y*` in the
radius-`ε` ball centred at `y` such that the half-open line segment `[y*, y₁)` does not intersect
`S`." The half-open segment is the image of `[0, 1)` under `AffineMap.lineMap y* y₁`. The ball is
that of the supremum metric of `Fin n → ℝ`; the statement for the Euclidean ball is equivalent,
since each ball contains a ball of the other kind with the same centre.

Mathlib has measure-zero results for proper affine subspaces
(`MeasureTheory.Measure.addHaar_affineSubspace`), but not this statement ("generic point line
avoids subspaces of codimension 2"; Loogle `AffineSubspace, segment`).
-/

@[expose] public section

/-- DV19, Lemma 81. A half-open segment from a point near `y` to `y₁` can avoid a countable union
of affine subspaces of codimension at least 2. -/
theorem exists_lineMap_notMem_iUnion {n : ℕ} (𝓕 : Set (AffineSubspace ℝ (Fin n → ℝ)))
    (h𝓕 : 𝓕.Countable) (hcodim : ∀ L ∈ 𝓕, Module.finrank ℝ L.direction + 2 ≤ n)
    (y y₁ : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ y' ∈ Metric.ball y ε, ∀ s ∈ Set.Ico (0 : ℝ) 1,
      AffineMap.lineMap y' y₁ s ∉ ⋃ L ∈ 𝓕, (L : Set (Fin n → ℝ)) := by
  -- the starting points whose segment meets `L` lie in the proper affine subspace `L ⊔ {y₁}`
  have hbad : ∀ L ∈ 𝓕, ∃ A : AffineSubspace ℝ (Fin n → ℝ), A ≠ ⊤ ∧
      ∀ y', ∀ s ∈ Set.Ico (0 : ℝ) 1, AffineMap.lineMap y' y₁ s ∈ L → y' ∈ A := by
    intro L hL
    by_cases hLe : (L : Set (Fin n → ℝ)).Nonempty
    · obtain ⟨p₀, hp₀⟩ := hLe
      refine ⟨L ⊔ affineSpan ℝ {y₁}, fun htop ↦ ?_, fun y' s hs hmem ↦ ?_⟩
      · have hdir := congrArg AffineSubspace.direction htop
        rw [AffineSubspace.direction_top, AffineSubspace.direction_sup hp₀
          (mem_affineSpan ℝ (Set.mem_singleton y₁)), direction_affineSpan,
          vectorSpan_singleton, sup_bot_eq] at hdir
        have h1 := Submodule.finrank_add_le_finrank_add_finrank L.direction
          (ℝ ∙ (y₁ -ᵥ p₀))
        have h2 : Module.finrank ℝ (ℝ ∙ (y₁ -ᵥ p₀)) ≤ 1 :=
          (finrank_span_le_card ({y₁ -ᵥ p₀} : Set (Fin n → ℝ))).trans (by simp)
        rw [hdir, finrank_top, Module.finrank_fin_fun] at h1
        have := hcodim L hL
        omega
      · have hs1 : (1 : ℝ) - s ≠ 0 := by linarith [hs.2]
        have hy' : y' = AffineMap.lineMap y₁ (AffineMap.lineMap y' y₁ s) (1 - s)⁻¹ := by
          rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
          ext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp
          ring
        rw [hy']
        exact AffineMap.lineMap_mem _ (le_sup_right (a := L) (mem_affineSpan ℝ
          (Set.mem_singleton y₁))) (le_sup_left (b := affineSpan ℝ {y₁}) hmem)
    · refine ⟨⊥, bot_ne_top, fun y' s _ hmem ↦ (hLe ⟨_, hmem⟩).elim⟩
  choose! A hA hAsub using hbad
  have hB : MeasureTheory.volume (⋃ L ∈ 𝓕, (A L : Set (Fin n → ℝ))) = 0 :=
    (MeasureTheory.measure_biUnion_null_iff h𝓕).mpr fun L hL ↦
      MeasureTheory.Measure.addHaar_affineSubspace _ _ (hA L hL)
  obtain ⟨y', hy', hy'B⟩ : ∃ y' ∈ Metric.ball y ε, y' ∉ ⋃ L ∈ 𝓕, (A L : Set (Fin n → ℝ)) := by
    by_contra h
    push Not at h
    exact (Metric.measure_ball_pos MeasureTheory.volume y hε).ne'
      (MeasureTheory.measure_mono_null h hB)
  refine ⟨y', hy', fun s hs hmem ↦ hy'B ?_⟩
  obtain ⟨L, hL, hLmem⟩ := Set.mem_iUnion₂.mp hmem
  exact Set.mem_iUnion₂.mpr ⟨L, hL, hAsub L hL y' s hs hLmem⟩
