/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Analysis.SegmentAvoid
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Walking across a finite arrangement of hyperplanes

A finite family of hyperplanes `ker ℓᵢ` in `ℝⁿ` (`ℓᵢ ≠ 0`). A point is *general* when no `ℓᵢ`
vanishes there. If a function is constant on the general points near every point of a convex open
set `U` that lies on at most one hyperplane, it is constant on the general points of `U`
(`Convex.eq_of_forall_exists_ball_eq`). This is the segment argument of Var26, §4 (the proof of
Theorem 1): join two general points by a segment that meets no intersection of two distinct
hyperplanes (DV19, Lemma 81, `exists_lineMap_notMem_iUnion`) and walk along it, as in Part I's walk
(`DV19.GluingDatum.exists_isFD_eq_mulVec_of_isFD`).

## Main statements

* `Module.Dual.dense_setOf_forall_ne_zero`: the general points are dense.
* `Module.Dual.finrank_ker_inf_ker_add_two_le`: two distinct hyperplanes meet in codimension 2.
* `Convex.eq_of_forall_exists_ball_eq`: the walk.
-/

@[expose] public section

open Module Metric Topology

namespace Module.Dual

variable {n : ℕ}

/-- The points where none of countably many nonzero linear functionals vanishes are dense: each
kernel is a proper subspace, of measure zero (`MeasureTheory.Measure.addHaar_submodule`). -/
theorem dense_setOf_forall_ne_zero {ι : Type*} [Countable ι] (ℓ : ι → Dual ℝ (Fin n → ℝ))
    (hℓ : ∀ i, ℓ i ≠ 0) : Dense {y : Fin n → ℝ | ∀ i, ℓ i y ≠ 0} := by
  refine MeasureTheory.Measure.dense_of_ae (μ := MeasureTheory.volume)
    (MeasureTheory.ae_all_iff.mpr fun i ↦ ?_)
  have hne : LinearMap.ker (ℓ i) ≠ ⊤ := fun h ↦ hℓ i (LinearMap.ker_eq_top.mp h)
  filter_upwards [MeasureTheory.measure_eq_zero_iff_ae_notMem.mp
    (MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume _ hne)] with y hy
  exact fun h ↦ hy (LinearMap.mem_ker.mpr h)

/-- Two distinct hyperplanes `ker f ≠ ker g` of `ℝⁿ` meet in a subspace of codimension 2. -/
theorem finrank_ker_inf_ker_add_two_le {f g : Dual ℝ (Fin n → ℝ)} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : LinearMap.ker f ≠ LinearMap.ker g) :
    finrank ℝ ↥(LinearMap.ker f ⊓ LinearMap.ker g) + 2 ≤ n := by
  have hf1 := finrank_ker_add_one_of_ne_zero hf
  have hg1 := finrank_ker_add_one_of_ne_zero hg
  rw [finrank_fin_fun] at hf1 hg1
  have hlt : LinearMap.ker f ⊓ LinearMap.ker g < LinearMap.ker f := by
    refine lt_of_le_of_ne inf_le_left fun heq ↦ h ?_
    have hle : LinearMap.ker f ≤ LinearMap.ker g := heq ▸ inf_le_right
    exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have := Submodule.finrank_lt_finrank_of_lt hlt
  omega

/-- A point near which the general points have one value of `c`: every point of a small ball
around a point of that ball is approached by general points with that value. -/
theorem exists_mem_ball_of_mem_ball {ι γ : Type*} [Countable ι] (ℓ : ι → Dual ℝ (Fin n → ℝ))
    (hℓ : ∀ i, ℓ i ≠ 0) (c : (Fin n → ℝ) → γ) {w z : Fin n → ℝ} {ε δ : ℝ} {K : γ}
    (hz : z ∈ ball w ε) (hδ : 0 < δ) (hK : ∀ y ∈ ball w ε, (∀ i, ℓ i y ≠ 0) → c y = K) :
    ∃ y ∈ ball z δ, (∀ i, ℓ i y ≠ 0) ∧ c y = K := by
  obtain ⟨y, ⟨hyz, hyw⟩, hy⟩ := (dense_setOf_forall_ne_zero ℓ hℓ).inter_open_nonempty _
    (isOpen_ball.inter isOpen_ball) ⟨z, mem_ball_self hδ, hz⟩
  exact ⟨y, hyz, hy, hK y hyw hy⟩

end Module.Dual

/-- **The walk across a hyperplane arrangement** (Var26, §4, the proof of Theorem 1). Let
`ker ℓᵢ` be finitely many hyperplanes of `ℝⁿ` and `U` a convex open set. Suppose that near each
point `y₀ ∈ U` lying on at most one of the hyperplanes, `c` takes one value on the general points
(those on no hyperplane). Then `c` takes one value on all general points of `U`. Walk from a
general point `y` to a general point `y'` along a segment that misses the codimension-2
intersections (Lemma 81, `exists_lineMap_notMem_iUnion`, after moving `y` a little); the times
whose point is approached by general points with the value `c y` form a closed set that reaches
past each of its points (`IsClosed.Icc_subset_of_forall_mem_nhdsWithin`). -/
theorem Convex.eq_of_forall_exists_ball_eq {ι γ : Type*} [Finite ι] {n : ℕ}
    {U : Set (Fin n → ℝ)} (hUc : Convex ℝ U) (hUo : IsOpen U) (ℓ : ι → Dual ℝ (Fin n → ℝ))
    (hℓ : ∀ i, ℓ i ≠ 0) (c : (Fin n → ℝ) → γ)
    (hloc : ∀ y₀ ∈ U, (∀ i j, ℓ i y₀ = 0 → ℓ j y₀ = 0 →
        LinearMap.ker (ℓ i) = LinearMap.ker (ℓ j)) →
      ∃ ε > 0, ∀ y ∈ ball y₀ ε, ∀ y' ∈ ball y₀ ε, (∀ i, ℓ i y ≠ 0) → (∀ i, ℓ i y' ≠ 0) →
        c y = c y')
    {y y' : Fin n → ℝ} (hy : y ∈ U) (hy' : y' ∈ U) (hgy : ∀ i, ℓ i y ≠ 0)
    (hgy' : ∀ i, ℓ i y' ≠ 0) : c y = c y' := by
  classical
  have : Countable ι := Finite.to_countable
  -- the intersections of two distinct hyperplanes
  set 𝓕 : Set (AffineSubspace ℝ (Fin n → ℝ)) :=
    (fun p : ι × ι ↦ (LinearMap.ker (ℓ p.1) ⊓ LinearMap.ker (ℓ p.2)).toAffineSubspace) ''
      {p | LinearMap.ker (ℓ p.1) ≠ LinearMap.ker (ℓ p.2)} with h𝓕
  have h𝓕c : 𝓕.Countable := (Set.toFinite _).countable.image _
  have hcodim : ∀ L ∈ 𝓕, finrank ℝ L.direction + 2 ≤ n := by
    rintro _ ⟨p, hp, rfl⟩
    rw [Submodule.toAffineSubspace_direction]
    exact Dual.finrank_ker_inf_ker_add_two_le (hℓ _) (hℓ _) hp
  have hnone : ∀ z, (∀ i, ℓ i z ≠ 0) → ∀ i j, ℓ i z = 0 → ℓ j z = 0 →
      LinearMap.ker (ℓ i) = LinearMap.ker (ℓ j) := fun z hz i _ hi ↦ absurd hi (hz i)
  -- the starting point `y″`, near `y`
  obtain ⟨ε₁, hε₁, hc₁⟩ := hloc y hy (hnone y hgy)
  obtain ⟨ε₂, hε₂, hU₂⟩ := Metric.isOpen_iff.mp hUo y hy
  obtain ⟨y'', hy'', havoid⟩ := exists_lineMap_notMem_iUnion 𝓕 h𝓕c hcodim y y'
    (lt_min hε₁ hε₂)
  have hy''U : y'' ∈ U := hU₂ (ball_subset_ball (min_le_right _ _) hy'')
  -- the segment
  set p : ℝ → Fin n → ℝ := fun s ↦ AffineMap.lineMap y'' y' s with hp
  have hpc : Continuous p := AffineMap.lineMap_continuous
  have hpU : ∀ s ∈ Set.Icc (0 : ℝ) 1, p s ∈ U := fun s hs ↦ hUc.lineMap_mem hy''U hy' hs
  have hpone : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j, ℓ i (p s) = 0 → ℓ j (p s) = 0 →
      LinearMap.ker (ℓ i) = LinearMap.ker (ℓ j) := by
    intro s hs i j hi hj
    rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · exact hnone _ (by simpa [hp] using hgy') i j hi hj
    by_contra hne
    refine havoid s ⟨hs.1, hs1⟩ (Set.mem_iUnion₂.mpr ⟨_, ⟨(i, j), hne, rfl⟩, ?_⟩)
    exact Submodule.mem_toAffineSubspace.mpr ⟨LinearMap.mem_ker.mpr hi,
      LinearMap.mem_ker.mpr hj⟩
  -- the general points with the value `c y`
  set G : Set (Fin n → ℝ) := {z | (∀ i, ℓ i z ≠ 0) ∧ c z = c y} with hG
  have hball : ∀ w ε, (∀ z ∈ ball w ε, (∀ i, ℓ i z ≠ 0) → c z = c y) →
      ∀ z ∈ ball w ε, z ∈ closure G := fun w ε hK z hz ↦
    Metric.mem_closure_iff.mpr fun δ hδ ↦ by
      obtain ⟨x, hx, hgx, hcx⟩ := Dual.exists_mem_ball_of_mem_ball ℓ hℓ c hz hδ hK
      exact ⟨x, ⟨hgx, hcx⟩, by rwa [dist_comm, ← mem_ball]⟩
  have hspread : ∀ w ∈ U, (∀ i j, ℓ i w = 0 → ℓ j w = 0 →
      LinearMap.ker (ℓ i) = LinearMap.ker (ℓ j)) → w ∈ closure G →
      ∃ ε > 0, ∀ z ∈ ball w ε, (∀ i, ℓ i z ≠ 0) → c z = c y := by
    intro w hw hw1 hwG
    obtain ⟨ε, hε, hcε⟩ := hloc w hw hw1
    obtain ⟨x, ⟨hgx, hcx⟩, hx⟩ := Metric.mem_closure_iff.mp hwG ε hε
    exact ⟨ε, hε, fun z hz hgz ↦ (hcε z hz x (mem_ball'.mpr hx) hgz hgx).trans hcx⟩
  set S := {s : ℝ | p s ∈ closure G} with hS
  have hSc : IsClosed S := isClosed_closure.preimage hpc
  have h0 : (0 : ℝ) ∈ S := by
    change AffineMap.lineMap y'' y' (0 : ℝ) ∈ closure G
    rw [AffineMap.lineMap_apply_zero]
    exact hball y ε₁ (fun z hz hgz ↦ hc₁ z hz y (mem_ball_self hε₁) hgz hgy)
      y'' (ball_subset_ball (min_le_left _ _) hy'')
  have hstep : ∀ s ∈ S ∩ Set.Ico 0 1, S ∈ 𝓝[>] s := by
    rintro s ⟨hsS, hs0, hs1⟩
    have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0, hs1.le⟩
    obtain ⟨ε, hε, hcε⟩ := hspread _ (hpU s hsI) (hpone s hsI) hsS
    refine mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset
      ((isOpen_lt (hpc.dist continuous_const) continuous_const).mem_nhds
        (show dist (p s) (p s) < ε by rw [dist_self]; exact hε)) fun s' hs' ↦ ?_)
    exact hball (p s) ε hcε (p s') hs'
  have h1 : (1 : ℝ) ∈ S := (hSc.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin h0
    hstep ⟨zero_le_one, le_rfl⟩
  have hp1 : p 1 = y' := AffineMap.lineMap_apply_one y'' y'
  obtain ⟨ε, hε, hcε⟩ := hspread y' hy' (hnone y' hgy') (hp1 ▸ h1)
  exact (hcε y' (mem_ball_self hε) hgy').symm
