/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

/-!
# Real numbers summing to zero: each sign carries half of the absolute total

If `∑ aᵢ = 0`, the terms of sign `σ ≠ 0` have absolute values summing to half of `∑ |aᵢ|`
(`Finset.sum_ite_sign_eq_half`). This is the balance of a star of signed multiplicities at a wall
(Var26, Prop. 4.9): the members on either side carry half of the total `|Mult|`.
-/

@[expose] public section

/-- Two nonzero signs that differ are opposite. -/
theorem SignType.eq_neg_of_ne {s σ : SignType} (hs : s ≠ 0) (hσ : σ ≠ 0) (h : s ≠ σ) :
    s = -σ := by
  decide +revert

namespace Finset

/-- If `∑ aᵢ = 0`, the terms of sign `σ ≠ 0` carry half of `∑ |aᵢ|`: with `s = σ`,
`s · aᵢ` is `|aᵢ|` on those terms and `-|aᵢ|` on the others, and sums to `0`. -/
theorem sum_ite_sign_eq_half {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (hs : ∑ i ∈ s, a i = 0) {σ : SignType} (hσ : σ ≠ 0) :
    ∑ i ∈ s, (if SignType.sign (a i) = σ then |a i| else 0) = (∑ i ∈ s, |a i|) / 2 := by
  have hpt : ∀ i, (σ : ℝ) * a i =
      (if SignType.sign (a i) = σ then |a i| else 0) -
        (if SignType.sign (a i) = σ then 0 else |a i|) := fun i ↦ by
    rcases lt_trichotomy (a i) 0 with h | h | h <;>
      rcases σ with _ | _ | _ <;>
      simp_all [sign_neg, sign_pos, abs_of_neg, abs_of_pos]
  have hsplit : ∀ i, |a i| = (if SignType.sign (a i) = σ then |a i| else 0) +
      (if SignType.sign (a i) = σ then 0 else |a i|) := fun i ↦ by
    split_ifs <;> simp
  have h0 : ∑ i ∈ s, ((if SignType.sign (a i) = σ then |a i| else 0) -
      (if SignType.sign (a i) = σ then 0 else |a i|)) = 0 := by
    simp_rw [← hpt, ← Finset.mul_sum, hs, mul_zero]
  rw [Finset.sum_sub_distrib, sub_eq_zero] at h0
  rw [Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_add_distrib, ← h0]
  ring

/-- Sanity check: `1 + (-1) = 0`, and the positive term carries half of `|1| + |-1| = 2`. -/
example : ∑ i : Fin 2, (if SignType.sign ((![1, -1] : Fin 2 → ℝ) i) = 1 then
    |(![1, -1] : Fin 2 → ℝ) i| else 0) = (∑ i : Fin 2, |(![1, -1] : Fin 2 → ℝ) i|) / 2 :=
  sum_ite_sign_eq_half _ _ (by simp [Fin.sum_univ_two]) one_ne_zero

end Finset
