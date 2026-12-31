/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.NWallFace

/-!
# The count near a face point of a wall of the second kind

Var26 Theorem 1, step 4f ("Near"): at `y₀` with `y₀_{i₀} = 0`, whose vanishing walls are all
`{y_{i₀} = 0}`, the marked count on the side `y_{i₀} > 0` near `y₀` is the sum of `|Mult|` over
the facet classes (`DV19.markedCount_eq_finsum_facetClasses`). No class contains `y₀` (cones have
positive coordinates); a class with `y₀` on its boundary contains the nearby points with `y_{i₀}
> 0` (`DV19.MarkedRep.exists_ball_mem_cone_iff`); the other classes miss a ball around `y₀`.
-/

@[expose] public section

open Graph Metric

namespace DV19

variable {α β : Type*} {H : Graph α β} {n : ℕ}

/-- `DV19.markedCountOn_eq_finsum_facetClasses_on` with the hypothesis on the walls for the
branches of the facet classes only: the other classes miss a neighbourhood of `y₀`, on whatever
walls `y₀` lies for them. -/
theorem markedCountOn_eq_finsum_facetClasses_of_facet {H : Graph α β} [Finite V(H)]
    [Finite E(H)] (C : Set (MarkedClass H n)) (lam : E(H) ≃ Fin (6 * n - 3))
    {y₀ : Fin (6 * n - 3) → ℝ} {i₀ : Fin (6 * n - 3)} (hy₀ : y₀ i₀ = 0)
    (hone : ∀ (P : MarkedRep H n), (⟦P⟧ : MarkedClass H n) ∈ facetClasses H n lam y₀ →
      ∀ j, P.wall lam j y₀ = 0 →
        LinearMap.ker (P.wall lam j) = LinearMap.ker (LinearMap.proj i₀)) :
    ∃ ε > 0, ∀ ŷ ∈ ball y₀ ε, 0 < ŷ i₀ →
      markedCountOn C lam ŷ = ∑ᶠ c ∈ facetClasses H n lam y₀ ∩ C, c.absMult lam := by
  classical
  set F := facetClasses H n lam y₀ with hF
  -- around `y₀`, each class contains the points with `y_{i₀} > 0` (facet classes) or none
  have hε : ∀ c : MarkedClass H n, ∃ ε > 0, ∀ ŷ ∈ ball y₀ ε, 0 < ŷ i₀ →
      (ŷ ∈ c.cone lam ↔ c ∈ F) := by
    intro c
    induction c using Quotient.inductionOn with
    | h P =>
      have hnot : y₀ ∉ (P.labelling lam).cone := fun h ↦
        ((P.labelling lam).pos_of_mem_cone h i₀).ne' hy₀
      by_cases hcl : y₀ ∈ closure (P.labelling lam).cone
      · obtain ⟨ε, hε, hball⟩ := P.exists_ball_mem_cone_iff lam hcl hnot (hone P ⟨hcl, hnot⟩)
        refine ⟨ε, hε, fun ŷ hŷ hŷi ↦ ?_⟩
        have hmem : (⟦P⟧ : MarkedClass H n) ∈ F := ⟨hcl, hnot⟩
        rw [MarkedClass.cone_mk]
        exact ⟨fun _ ↦ hmem, fun _ ↦ (hball ŷ hŷ).mpr hŷi⟩
      · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl y₀ hcl
        refine ⟨ε, hε, fun ŷ hŷ _ ↦ ?_⟩
        rw [MarkedClass.cone_mk]
        exact ⟨fun h ↦ absurd (subset_closure h) (hball hŷ), fun h ↦ absurd h.1 hcl⟩
  choose ε hεpos hεc using hε
  -- the least radius
  have hV : IsOpen (⋂ c : MarkedClass H n, ball y₀ (ε c)) :=
    isOpen_iInter_of_finite fun _ ↦ isOpen_ball
  have hy₀V : y₀ ∈ ⋂ c : MarkedClass H n, ball y₀ (ε c) :=
    Set.mem_iInter.mpr fun c ↦ mem_ball_self (hεpos c)
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.mp hV y₀ hy₀V
  refine ⟨δ, hδ, fun ŷ hŷ hŷi ↦ ?_⟩
  have hŷV := Set.mem_iInter.mp (hδV hŷ)
  rw [markedCountOn, finsum_mem_def, finsum_mem_def]
  refine finsum_congr fun c ↦ ?_
  have hiff := hεc c ŷ (hŷV c) hŷi
  rw [Set.indicator_apply, Set.indicator_apply]
  by_cases hcC : c ∈ C
  · rw [ite_eq_left hcC]
    exact if_congr (hiff.trans ⟨fun h ↦ ⟨h, hcC⟩, fun h ↦ h.1⟩) rfl rfl
  · rw [ite_eq_right hcC, ite_eq_right fun h ↦ hcC h.2]

/-- Near a face point `y₀` of the wall `y_{i₀} = 0`, the count of `C` at points with
`y_{i₀} > 0` is the sum of `|Mult|` over the facet classes in `C`. -/
theorem markedCountOn_eq_finsum_facetClasses_on {H : Graph α β} [Finite V(H)] [Finite E(H)]
    (C : Set (MarkedClass H n)) (lam : E(H) ≃ Fin (6 * n - 3)) {y₀ : Fin (6 * n - 3) → ℝ}
    {i₀ : Fin (6 * n - 3)} (hy₀ : y₀ i₀ = 0)
    (hone : ∀ (P : MarkedRep H n) j, P.wall lam j y₀ = 0 →
      LinearMap.ker (P.wall lam j) = LinearMap.ker (LinearMap.proj i₀)) :
    ∃ ε > 0, ∀ ŷ ∈ ball y₀ ε, 0 < ŷ i₀ →
      markedCountOn C lam ŷ = ∑ᶠ c ∈ facetClasses H n lam y₀ ∩ C, c.absMult lam :=
  markedCountOn_eq_finsum_facetClasses_of_facet C lam hy₀ fun P _ ↦ hone P

/-- Near a point `y₀` with `y₀_{i₀} = 0`, whose vanishing walls are all `{y_{i₀} = 0}`, the
marked count at points with `y_{i₀} > 0` is the sum of `|Mult|` over the facet classes at `y₀`. -/
theorem markedCount_eq_finsum_facetClasses [Finite V(H)] [Finite E(H)]
    (lam : E(H) ≃ Fin (6 * n - 3)) {y₀ : Fin (6 * n - 3) → ℝ} {i₀ : Fin (6 * n - 3)}
    (hy₀ : y₀ i₀ = 0)
    (hone : ∀ (P : MarkedRep H n) j, P.wall lam j y₀ = 0 →
      LinearMap.ker (P.wall lam j) = LinearMap.ker (LinearMap.proj i₀)) :
    ∃ ε > 0, ∀ ŷ ∈ ball y₀ ε, 0 < ŷ i₀ →
      markedCount H n lam ŷ = ∑ᶠ c ∈ facetClasses H n lam y₀, c.absMult lam := by
  obtain ⟨ε, hε, h⟩ := markedCountOn_eq_finsum_facetClasses_on Set.univ lam hy₀ hone
  exact ⟨ε, hε, by simpa only [markedCountOn_univ, Set.inter_univ] using h⟩

end DV19
