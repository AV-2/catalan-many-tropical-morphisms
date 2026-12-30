/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Analysis.HyperplaneWalk

/-!
# A point of a coordinate hyperplane off the other hyperplanes

`Module.Dual.exists_eq_zero_forall_pos_ker_eq`: given countably many hyperplanes of `ℝ^m`, there is
a point on `{y_{i₀} = 0}`, with its other coordinates positive, that lies on no hyperplane except
`{y_{i₀} = 0}` itself. Project onto `{y_{i₀} = 0}` by zeroing the `i₀`-th coordinate: a hyperplane
other than `{y_{i₀} = 0}` pulls back to a hyperplane (two nested hyperplanes are equal), so
`Module.Dual.dense_setOf_forall_ne_zero` applies to the pullbacks.

Use: Var26 Theorem 1, the points of the move step (item hmove).
-/

@[expose] public section

open Module

namespace Module.Dual

variable {m : ℕ}

/-- Two nonzero linear functionals on a finite-dimensional space with nested kernels have equal
kernels. -/
theorem ker_eq_of_ker_le {f g : Dual ℝ (Fin m → ℝ)} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : LinearMap.ker g ≤ LinearMap.ker f) : LinearMap.ker g = LinearMap.ker f :=
  Submodule.eq_of_le_of_finrank_eq h (by
    have h1 := finrank_ker_add_one_of_ne_zero hf
    have h2 := finrank_ker_add_one_of_ne_zero hg
    omega)

/-- A point of the coordinate hyperplane `{y_{i₀} = 0}`, with its other coordinates positive, on
none of countably many hyperplanes `ker ℓ i` other than `{y_{i₀} = 0}`. -/
theorem exists_eq_zero_forall_pos_ker_eq (i₀ : Fin m) {ι : Type*} [Countable ι]
    (ℓ : ι → Dual ℝ (Fin m → ℝ)) (hℓ : ∀ i, ℓ i ≠ 0) :
    ∃ y₀ : Fin m → ℝ, y₀ i₀ = 0 ∧ (∀ i, i ≠ i₀ → 0 < y₀ i) ∧
      ∀ i, ℓ i y₀ = 0 → LinearMap.ker (ℓ i) = LinearMap.ker (LinearMap.proj i₀) := by
  classical
  -- the projection zeroing the coordinate `i₀`
  let P : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    LinearMap.pi fun j ↦ if j = i₀ then 0 else LinearMap.proj j
  have hP : ∀ z j, P z j = if j = i₀ then 0 else z j := fun z j ↦ by
    by_cases hj : j = i₀ <;> simp [P, hj]
  have hproj : (LinearMap.proj i₀ : Dual ℝ (Fin m → ℝ)) ≠ 0 := fun h ↦ by
    have := congrArg (fun f : Dual ℝ (Fin m → ℝ) ↦ f (Pi.single i₀ 1)) h
    simp at this
  -- the hyperplanes other than `{y_{i₀} = 0}`, pulled back along `P`
  let ι' := {i // LinearMap.ker (ℓ i) ≠ LinearMap.ker (LinearMap.proj i₀)}
  have hℓ' : ∀ i : ι', (ℓ i.val).comp P ≠ 0 := by
    rintro ⟨i, hi⟩ h0
    refine hi (ker_eq_of_ker_le (hℓ i) hproj fun z hz ↦ ?_).symm
    have hPz : P z = z := funext fun j ↦ by
      rw [hP]
      split_ifs with hj
      · subst hj
        exact hz.symm
      · rfl
    have := congrArg (fun f : Dual ℝ (Fin m → ℝ) ↦ f z) h0
    simp only [LinearMap.comp_apply, hPz, LinearMap.zero_apply] at this
    exact this
  -- a point of the dense set in the open set `{z | ∀ i ≠ i₀, 0 < z i}`
  have hO : IsOpen {z : Fin m → ℝ | ∀ i, i ≠ i₀ → 0 < z i} := by
    have : {z : Fin m → ℝ | ∀ i, i ≠ i₀ → 0 < z i} = ⋂ i, {z | i ≠ i₀ → 0 < z i} := by
      ext z
      simp
    rw [this]
    refine isOpen_iInter_of_finite fun i ↦ ?_
    by_cases hi : i = i₀
    · simp [hi]
    · simp only [hi, ne_eq, not_false_eq_true, forall_const]
      exact isOpen_lt continuous_const (continuous_apply i)
  obtain ⟨z, hzO, hzD⟩ := (dense_setOf_forall_ne_zero (fun i : ι' ↦ (ℓ i.val).comp P) hℓ')
    |>.inter_open_nonempty _ hO ⟨fun _ ↦ 1, fun _ _ ↦ one_pos⟩
  refine ⟨P z, by simp [hP], fun i hi ↦ by simpa [hP, hi] using hzO i hi, fun i hi ↦ ?_⟩
  by_contra hne
  exact hzD ⟨i, hne⟩ hi

end Module.Dual
