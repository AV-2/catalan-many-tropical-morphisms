/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.MarkedWalk
public import DV19.Background.ModuliSpace
public import DV19.ForMathlib.Graph.ContractIso

/-!
# A witness for the unmarked count

The unmarked count (Var26, (eq:fiber-count), PartII/Unmarked) assumes lengths `y` on the edges of
`H` that are general (`DV19.IsGeneral`, read in the labels `λ`), pairwise distinct, and in the
closed cone of `H`. Such lengths exist (`DV19.exists_isGeneral_injective`): the walls and the
hyperplanes `{y_i = y_j}` (`i ≠ j`) are finitely many nonzero linear forms, so the points off all
of them are dense (`Module.Dual.dense_setOf_forall_ne_zero`) and meet the open orthant; positive
lengths contract nothing, so they lie in the closed cone.
-/

@[expose] public section

open Graph

namespace DV19

variable {α β : Type} {H : Graph α β} {n : ℕ}

/-- Non-vacuity of the unmarked count: there are lengths `y` on the edges of `H` that are general
in the labels `λ`, pairwise distinct, and in the closed cone `C̄_H`. -/
theorem exists_isGeneral_injective [Finite V(H)] [Finite E(H)] (lam : E(H) ≃ Fin (6 * n - 3)) :
    ∃ y : E(H) → ℝ, IsGeneral H n lam (y ∘ lam.symm) ∧ Function.Injective y ∧
      y ∈ closedCone H := by
  classical
  -- the walls, and the hyperplanes `{z_i = z_j}`
  let ℓ : (MarkedRep H n × Fin (6 * n - 3)) ⊕
      {p : Fin (6 * n - 3) × Fin (6 * n - 3) // p.1 ≠ p.2} →
      Module.Dual ℝ (Fin (6 * n - 3) → ℝ) :=
    Sum.elim (fun q ↦ q.1.wall lam q.2)
      fun p ↦ (LinearMap.proj p.val.1 : Module.Dual ℝ (Fin (6 * n - 3) → ℝ)) -
        LinearMap.proj p.val.2
  have hℓ : ∀ i, ℓ i ≠ 0 := by
    rintro (q | ⟨⟨i, j⟩, hij⟩)
    · exact q.1.wall_ne_zero lam q.2
    · intro h
      have := congrArg (fun f : Module.Dual ℝ (Fin (6 * n - 3) → ℝ) ↦ f (Pi.single i 1)) h
      simp [ℓ, Ne.symm hij] at this
  obtain ⟨z, hzpos, hz⟩ := (Module.Dual.dense_setOf_forall_ne_zero ℓ hℓ).inter_open_nonempty _
    isOpen_setOf_forall_pos ⟨fun _ ↦ 1, fun _ ↦ one_pos⟩
  have hcomp : (z ∘ lam) ∘ lam.symm = z := funext fun i ↦ by simp
  refine ⟨z ∘ lam, by rw [hcomp]; exact ⟨hzpos, fun P j ↦ hz (.inl (P, j))⟩,
    fun a b hab ↦ lam.injective ?_, ?_⟩
  · by_contra hne
    have := hz (.inr ⟨(lam a, lam b), hne⟩)
    simp only [ℓ, Sum.elim_inr, LinearMap.sub_apply, LinearMap.proj_apply, ne_eq,
      sub_eq_zero] at this
    exact this hab
  · -- positive lengths contract nothing
    have h0 : zeroEdges H (z ∘ lam) = ∅ := by
      ext e
      simp only [zeroEdges, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      exact fun he h ↦ (hzpos _).ne' h
    refine ⟨fun e ↦ (hzpos _).le, ?_⟩
    rw [h0]
    exact (isoContract fun _ h ↦ absurd h (Set.notMem_empty _)).genus_eq

end DV19
