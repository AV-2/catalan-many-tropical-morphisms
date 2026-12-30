/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.MarkedWalk

/-!
# General points for two graphs at once

Var26 Theorem 1, the move step (item hmove): near a point `y₀` of `{y_{i₀} ≥ 0}` with its other
coordinates positive, there are points general for two graphs `H`, `H'` at once
(`DV19.exists_isGeneral_isGeneral_mem_ball`), as `DV19.exists_isGeneral_mem_ball` with the walls
of both.
-/

@[expose] public section

open Graph Metric

namespace DV19

variable {α β : Type*} {n : ℕ}

/-- Near a point `y₀` with `y₀_{i₀} ≥ 0` and its other coordinates positive, some point is general
for both `H` and `H'`: the walls of both are finitely many hyperplanes
(`Module.Dual.dense_setOf_forall_ne_zero`), and the ball meets the open orthant (at
`y₀ + (ε/2) e_{i₀}`). -/
theorem exists_isGeneral_isGeneral_mem_ball {H H' : Graph α β} [Finite V(H)] [Finite E(H)]
    [Finite V(H')] [Finite E(H')] (lam : E(H) ≃ Fin (6 * n - 3))
    (lam' : E(H') ≃ Fin (6 * n - 3)) {y₀ : Fin (6 * n - 3) → ℝ} {i₀ : Fin (6 * n - 3)}
    (hpos : ∀ i, i ≠ i₀ → 0 < y₀ i) (hy₀ : 0 ≤ y₀ i₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ ball y₀ ε, IsGeneral H n lam y ∧ IsGeneral H' n lam' y := by
  classical
  -- a point of the ball in the open orthant
  set p : Fin (6 * n - 3) → ℝ := y₀ + Pi.single i₀ (ε / 2)
  have hp : p ∈ ball y₀ ε ∩ {y | ∀ i, 0 < y i} := by
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [mem_ball, dist_eq_norm, show p - y₀ = Pi.single i₀ (ε / 2) by simp [p],
        Pi.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    · by_cases hi : i = i₀
      · subst hi
        simp only [p, Pi.add_apply, Pi.single_eq_same]
        linarith
      · simp only [p, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]
        exact hpos i hi
  obtain ⟨y, ⟨hyb, hypos⟩, hy⟩ := (Module.Dual.dense_setOf_forall_ne_zero
    (Sum.elim (fun q : MarkedRep H n × Fin (6 * n - 3) ↦ q.1.wall lam q.2)
      fun q : MarkedRep H' n × Fin (6 * n - 3) ↦ q.1.wall lam' q.2)
    (by
      rintro (q | q)
      · exact q.1.wall_ne_zero lam q.2
      · exact q.1.wall_ne_zero lam' q.2)).inter_open_nonempty _
    (isOpen_ball.inter isOpen_setOf_forall_pos) ⟨p, hp⟩
  exact ⟨y, hyb, ⟨hypos, fun P j ↦ hy (.inl (P, j))⟩, hypos, fun P j ↦ hy (.inr (P, j))⟩

end DV19
