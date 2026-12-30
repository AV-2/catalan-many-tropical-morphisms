/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Set.Card
public import Mathlib.Basic.Real.Basic

/-!
# Double counting through a relation

`finsum_mem_eq_of_rel`: if every `a ∈ A` is related to `k a > 0` elements of `B`, every `b ∈ B` to
`k' b > 0` elements of `A`, and related elements have equal weights and equal counts, then the
weights of `A` and of `B` have the same sum. Each `w a` is spread evenly over the pairs at `a`.
-/

@[expose] public section

open Finset

/-- Double counting through a relation `R` between finite sets `A` and `B`: the weights `w` on `A`
and `w'` on `B` have the same sum when every element is related to a positive number of elements
of the other set, and related elements have equal weights and equal numbers of partners. -/
theorem finsum_mem_eq_of_rel {ι κ : Type*} {A : Set ι} {B : Set κ} (hA : A.Finite)
    (hB : B.Finite) (R : ι → κ → Prop) (w : ι → ℝ) (w' : κ → ℝ) (k : ι → ℕ) (k' : κ → ℕ)
    (hk : ∀ a ∈ A, {b | b ∈ B ∧ R a b}.ncard = k a ∧ 0 < k a)
    (hk' : ∀ b ∈ B, {a | a ∈ A ∧ R a b}.ncard = k' b ∧ 0 < k' b)
    (hw : ∀ a ∈ A, ∀ b ∈ B, R a b → w a = w' b ∧ k a = k' b) :
    ∑ᶠ a ∈ A, w a = ∑ᶠ b ∈ B, w' b := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ hA, finsum_mem_eq_finite_toFinset_sum _ hB]
  set A' := hA.toFinset
  set B' := hB.toFinset
  have hcardA : ∀ a ∈ A', (B'.filter (R a)).card = k a := fun a ha ↦ by
    rw [← (hk a (hA.mem_toFinset.mp ha)).1, ← Set.ncard_coe_finset]
    congr 1
    ext b
    simp [B']
  have hcardB : ∀ b ∈ B', (A'.filter (R · b)).card = k' b := fun b hb ↦ by
    rw [← (hk' b (hB.mem_toFinset.mp hb)).1, ← Set.ncard_coe_finset]
    congr 1
    ext a
    simp [A']
  calc ∑ a ∈ A', w a = ∑ a ∈ A', ∑ b ∈ B'.filter (R a), w a / k a := by
        refine sum_congr rfl fun a ha ↦ ?_
        rw [sum_const, hcardA a ha, nsmul_eq_mul, mul_div_cancel₀]
        exact_mod_cast (hk a (hA.mem_toFinset.mp ha)).2.ne'
    _ = ∑ b ∈ B', ∑ a ∈ A'.filter (R · b), w a / k a := by
        refine sum_comm' fun a b ↦ ?_
        simp only [mem_filter]
        tauto
    _ = ∑ b ∈ B', ∑ a ∈ A'.filter (R · b), w' b / k' b := by
        refine sum_congr rfl fun b hb ↦ sum_congr rfl fun a ha ↦ ?_
        rw [mem_filter] at ha
        obtain ⟨h1, h2⟩ := hw a (hA.mem_toFinset.mp ha.1) b (hB.mem_toFinset.mp hb) ha.2
        rw [h1, h2]
    _ = ∑ b ∈ B', w' b := by
        refine sum_congr rfl fun b hb ↦ ?_
        rw [sum_const, hcardB b hb, nsmul_eq_mul, mul_div_cancel₀]
        exact_mod_cast (hk' b (hB.mem_toFinset.mp hb)).2.ne'
