/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Finitely generated cones are closed

`isClosed_cone`: in a finite-dimensional real vector space, the cone `{∑ tᵢ vᵢ | tᵢ ≥ 0}` of a
finite family `v` is closed. By the conic Carathéodory theorem (`exists_linearIndependent_cone`)
each point of it lies in the cone of a linearly independent subfamily, and such a cone is the image
of the closed orthant under an injective linear map, a closed embedding.
-/

@[expose] public section

open Finset

variable {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]

/-- **Conic Carathéodory.** A nonnegative combination of a finite family is a nonnegative
combination of a linearly independent subfamily: take one with fewest nonzero coefficients; a
linear relation among the vectors it uses would let one coefficient be pushed to zero. -/
theorem exists_linearIndependent_cone (v : ι → E) (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) :
    ∃ (s : Finset ι) (t' : ι → ℝ), LinearIndependent ℝ (fun i : s ↦ v i) ∧ (∀ i, 0 ≤ t' i) ∧
      (∀ i ∉ s, t' i = 0) ∧ ∑ i, t' i • v i = ∑ i, t i • v i := by
  classical
  suffices key : ∀ n, ∀ t : ι → ℝ, (∀ i, 0 ≤ t i) → #(univ.filter fun i ↦ t i ≠ 0) = n →
      ∃ (s : Finset ι) (t' : ι → ℝ), LinearIndependent ℝ (fun i : s ↦ v i) ∧ (∀ i, 0 ≤ t' i) ∧
        (∀ i ∉ s, t' i = 0) ∧ ∑ i, t' i • v i = ∑ i, t i • v i from key _ t ht rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t ht hn
  set s := univ.filter fun i ↦ t i ≠ 0 with hs
  have hts : ∀ i ∉ s, t i = 0 := fun i hi ↦ by simpa [hs] using hi
  by_cases hli : LinearIndependent ℝ (fun i : s ↦ v i)
  · exact ⟨s, t, hli, ht, hts, rfl⟩
  -- a relation among the vectors used
  obtain ⟨g, hg, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hli
  -- extended by zero, with a positive coefficient
  obtain ⟨G, hG, hGs, j₀, hj₀s, hj₀⟩ : ∃ G : ι → ℝ, ∑ i, G i • v i = 0 ∧ (∀ i ∉ s, G i = 0) ∧
      ∃ j ∈ s, 0 < G j := by
    set G₀ : ι → ℝ := fun i ↦ if h : i ∈ s then g ⟨i, h⟩ else 0 with hG₀
    have hsum : ∑ i, G₀ i • v i = 0 := by
      rw [← hg, ← Finset.sum_subset (subset_univ s) fun i _ hi ↦ by simp [hG₀, hi],
        ← Finset.sum_coe_sort s]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [hG₀, i.prop]
    have hG₀s : ∀ i ∉ s, G₀ i = 0 := fun i hi ↦ by simp [hG₀, hi]
    rcases (hi₀ : g i₀ ≠ 0).lt_or_gt with hneg | hpos
    · refine ⟨-G₀, by simp [neg_smul, Finset.sum_neg_distrib, hsum], fun i hi ↦ by
        simp [hG₀s i hi], i₀, i₀.prop, ?_⟩
      simp [hG₀, i₀.prop, hneg]
    · exact ⟨G₀, hsum, hG₀s, i₀, i₀.prop, by simp [hG₀, i₀.prop, hpos]⟩
  -- push the coefficients along `-G` until one of them vanishes
  set P := s.filter fun i ↦ 0 < G i with hP
  have hPne : P.Nonempty := ⟨j₀, by simp [hP, hj₀s, hj₀]⟩
  obtain ⟨j₁, hj₁P, hj₁⟩ := P.exists_min_image (fun i ↦ t i / G i) hPne
  set lam := t j₁ / G j₁ with hlam
  have hj₁' : j₁ ∈ s ∧ 0 < G j₁ := by simpa [hP] using hj₁P
  set t' : ι → ℝ := fun i ↦ t i - lam * G i with ht'
  have hlam0 : 0 ≤ lam := div_nonneg (ht j₁) hj₁'.2.le
  have ht'0 : ∀ i, 0 ≤ t' i := fun i ↦ by
    simp only [ht']
    by_cases hGi : 0 < G i
    · by_cases his : i ∈ s
      · have := hj₁ i (by simp [hP, his, hGi])
        rw [le_div_iff₀ hGi] at this
        linarith
      · simp [hGs i his] at hGi
    · nlinarith [ht i, not_lt.mp hGi]
  have hsum' : ∑ i, t' i • v i = ∑ i, t i • v i := by
    simp only [ht', sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hG,
      smul_zero, sub_zero]
  have hlt : #(univ.filter fun i ↦ t' i ≠ 0) < n := by
    rw [← hn]
    refine Finset.card_lt_card ⟨fun i hi ↦ ?_, fun hsub ↦ ?_⟩
    · simp only [hs, mem_filter, mem_univ, true_and] at hi ⊢
      refine fun hti ↦ hi ?_
      simp [ht', hti, hGs i (by simp [hs, hti])]
    · have := hsub (show j₁ ∈ univ.filter fun i ↦ t i ≠ 0 from hj₁'.1)
      simp only [mem_filter, mem_univ, true_and] at this
      refine this ?_
      simp only [ht', hlam]
      rw [div_mul_cancel₀ _ hj₁'.2.ne', sub_self]
  obtain ⟨s', t'', h1, h2, h3, h4⟩ := ih _ hlt t' ht'0 rfl
  exact ⟨s', t'', h1, h2, h3, h4.trans hsum'⟩

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]

/-- The cone of a linearly independent finite family is closed: it is the image of the closed
orthant under an injective linear map. -/
theorem isClosed_cone_of_linearIndependent {κ : Type*} [Fintype κ] {w : κ → E}
    (hw : LinearIndependent ℝ w) :
    IsClosed {x | ∃ t : κ → ℝ, (∀ i, 0 ≤ t i) ∧ x = ∑ i, t i • w i} := by
  set L : (κ → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ w with hL
  have hinj : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact linearIndependent_iff_injective_fintypeLinearCombination.mp hw
  have hset : {x | ∃ t : κ → ℝ, (∀ i, 0 ≤ t i) ∧ x = ∑ i, t i • w i} =
      L '' {t | ∀ i, 0 ≤ t i} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, hL, Fintype.linearCombination_apply]
    exact ⟨fun ⟨t, ht, hx⟩ ↦ ⟨t, ht, hx.symm⟩, fun ⟨t, ht, hx⟩ ↦ ⟨t, ht, hx.symm⟩⟩
  rw [hset]
  refine (LinearMap.isClosedEmbedding_of_injective hinj).isClosedMap _ ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)

/-- **Finitely generated cones are closed.** In a finite-dimensional real vector space the cone
`{∑ tᵢ vᵢ | tᵢ ≥ 0}` of a finite family is closed: it is the finite union of the cones of its
linearly independent subfamilies (`exists_linearIndependent_cone`). -/
theorem isClosed_cone (v : ι → E) :
    IsClosed {x | ∃ t : ι → ℝ, (∀ i, 0 ≤ t i) ∧ x = ∑ i, t i • v i} := by
  classical
  have hunion : {x | ∃ t : ι → ℝ, (∀ i, 0 ≤ t i) ∧ x = ∑ i, t i • v i} =
      ⋃ s ∈ (univ.filter fun s : Finset ι ↦ LinearIndependent ℝ (fun i : s ↦ v i)),
        {x | ∃ t : s → ℝ, (∀ i, 0 ≤ t i) ∧ x = ∑ i, t i • v i} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_filter, mem_univ, true_and, exists_prop]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨s, t', hli, ht', hts, hsum⟩ := exists_linearIndependent_cone v t ht
      refine ⟨s, hli, fun i ↦ t' i, fun i ↦ ht' i, ?_⟩
      rw [← hsum, ← Finset.sum_subset (subset_univ s) fun i _ hi ↦ by simp [hts i hi],
        ← Finset.sum_coe_sort s]
    · rintro ⟨s, -, t, ht, rfl⟩
      refine ⟨fun i ↦ if h : i ∈ s then t ⟨i, h⟩ else 0, fun i ↦ by
        dsimp only
        split_ifs
        · exact ht _
        · exact le_rfl, ?_⟩
      rw [← Finset.sum_subset (subset_univ s) fun i _ hi ↦ by simp [hi], ← Finset.sum_coe_sort s]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [i.prop]
  rw [hunion]
  exact isClosed_biUnion_finset fun s hs ↦
    isClosed_cone_of_linearIndependent (by simpa using hs)
