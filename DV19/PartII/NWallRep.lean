/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.MarkedNWall
public import DV19.PartII.NWallFace

/-!
# Facet representatives at a face point of a wall of the second kind

Var26 Theorem 1, step 4f, at `y₀` with `y₀_{i₀} = 0` and its other coordinates positive:

* `DV19.GluingDatum.Labelling.apply_eq_zero_iff_subset_edgesAbove`: at a point of the facet `k`,
  the coordinate of a chain vanishes exactly when the chain lies above the facet edge;
* `DV19.NFacetRep.exists_rep`, `DV19.NFacetRep.mem_facetClasses`: the facet classes are exactly
  the classes of the facet representatives `DV19.NFacetRep`, as `DV19.FacetRep.exists_rep` and
  `DV19.FacetRep.mem_facetClasses` at walls of the first kind.
-/

@[expose] public section

open Graph Metric

open scoped Matrix

namespace DV19

namespace GluingDatum

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {m : ℕ}
  {M : GluingDatum T d}

omit [Fintype E(T)] in
/-- At a point `y` of the facet `k` of `C_M`, the coordinate of the chain `c` vanishes exactly when
`c` lies above the edge with label `k`: `y = A_M ℓ_T` with `ℓ_T` zero exactly on that edge
(`DTMorphism.mem_zeroEdges_mulVec_iff`). -/
theorem Labelling.apply_eq_zero_iff_subset_edgesAbove (L : M.Labelling m m) {k : Fin m}
    {y : Fin m → ℝ} (hy : y ∈ L.face k) (c : E(combinatorialType M.graph)) :
    y (L.source c) = 0 ↔ c.val ⊆ M.edgesAbove (L.tree.symm k) := by
  classical
  have : Fintype E(T) := Fintype.ofEquiv _ L.tree.symm
  obtain ⟨z, hzk, hzpos, rfl⟩ := hy
  set t := L.tree.symm k with ht
  set ℓT : E(T) → ℝ := z ∘ L.tree with hℓT
  have hℓT0 : ∀ s, 0 ≤ ℓT s := fun s ↦ by
    by_cases hs : L.tree s = k
    · simp [hℓT, hs, hzk]
    · exact (hzpos _ hs).le
  have hℓTz : ∀ s, ℓT s = 0 ↔ s = t := fun s ↦ by
    constructor
    · intro h
      by_contra hs
      have hs' : L.tree s ≠ k := fun h' ↦ hs (by rw [ht, ← h', Equiv.symm_apply_apply])
      exact (hzpos _ hs').ne' h
    · rintro rfl
      simp [hℓT, ht, hzk]
  have hF : {e | ∃ he : e ∈ E(M.graph), ℓT (M.toDTMorphism.edgeMap ⟨e, he⟩) = 0} =
      M.edgesAbove t := by
    ext e
    simp only [Set.mem_ofPred_eq, edgesAbove]
    constructor
    · rintro ⟨he, h0⟩
      exact (hℓTz _).mp h0
    · intro he
      exact ⟨M.mem_edgeSet_graph' e, (hℓTz _).mpr he⟩
  rw [L.matrix_mulVec_apply, ← hF, ← M.toDTMorphism.mem_zeroEdges_mulVec_iff hℓT0 c.prop,
    mem_zeroEdges_iff c]

end GluingDatum

variable {α β : Type*} {n : ℕ}

namespace NFacetRep

variable {K : Graph α β} {lam : E(K) ≃ Fin (6 * n - 3)} {y₀ : Fin (6 * n - 3) → ℝ}

/-- A facet representative is in a facet class: `y₀` is on the boundary of its cone. -/
theorem mem_facetClasses (X : NFacetRep K lam y₀) :
    (⟦X.rep⟧ : MarkedClass K n) ∈ facetClasses K n lam y₀ := by
  obtain ⟨z, hzk, hzpos, hy⟩ := X.face
  set L := X.rep.labelling lam
  set k := L.tree X.edge
  have hdet := L.det_matrix_ne_zero X.rep.isFD
  refine ⟨?_, fun hc ↦ ?_⟩
  · -- `y₀` is the limit of `A (z + s e_k)` as `s → 0⁺`
    set p : ℝ → Fin (6 * n - 3) → ℝ := fun s ↦ L.matrix *ᵥ (z + s • Pi.single k 1) with hp
    have hpc : Continuous p := continuous_const.matrix_mulVec
      (continuous_const.add (continuous_id.smul continuous_const))
    have h0 : p 0 = y₀ := by simp [hp, hy]
    have hcl := hpc.continuousWithinAt.mem_closure_image (s := Set.Ioi 0) (x := 0)
      (by rw [closure_Ioi]; exact Set.mem_Ici.mpr le_rfl)
    rw [h0] at hcl
    refine closure_mono ?_ hcl
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨z + s • Pi.single k 1, fun j ↦ ?_, rfl⟩
    by_cases hj : j = k
    · rw [hj, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, hzk,
        zero_add]
      exact hs
    · rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero, add_zero]
      exact hzpos j hj
  · have hc' : y₀ ∈ L.cone := hc
    exact ((L.mem_cone_iff hdet y₀).mp hc' k).ne' ((L.mem_face_iff hdet k y₀).mp X.face).1

/-- `DV19.NFacetRep.exists_rep` with one facet: a facet class at `y₀`, with `y₀_{i₀} = 0` and the
other coordinates positive, has a facet representative of the second kind on a branch `P` of it,
if `y₀` is on at most one of the walls of `P`. -/
theorem exists_rep_of_unique_wall {i₀ : Fin (6 * n - 3)} (hy₀ : y₀ i₀ = 0)
    (hpos : ∀ i, i ≠ i₀ → 0 < y₀ i)
    (hloop : ∀ x, ¬ K.IsLink (lam.symm i₀).val x x) {P : MarkedRep K n}
    (hP : (⟦P⟧ : MarkedClass K n) ∈ facetClasses K n lam y₀)
    (huniq : ∀ j k, P.wall lam j y₀ = 0 → P.wall lam k y₀ = 0 → j = k) :
    ∃ X : NFacetRep K lam y₀, X.rep = P := by
  set L := P.labelling lam
  have hdet := L.det_matrix_ne_zero P.isFD
  have hcl : closure L.cone ⊆ {y | ∀ j, 0 ≤ P.wall lam j y} := by
    refine closure_minimal (fun y hy j ↦ ((P.mem_cone_iff lam y).mp hy j).le) ?_
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_le continuous_const
      (P.wall lam j).continuous_of_finiteDimensional
  have hge : ∀ j, 0 ≤ P.wall lam j y₀ := hcl hP.1
  have hnot : ¬ ∀ j, 0 < P.wall lam j y₀ := fun h ↦ hP.2 ((P.mem_cone_iff lam y₀).mpr h)
  simp only [not_forall, not_lt] at hnot
  obtain ⟨k, hk⟩ := hnot
  have hk0 : P.wall lam k y₀ = 0 := le_antisymm hk (hge k)
  have hposw : ∀ j, j ≠ k → 0 < P.wall lam j y₀ := fun j hj ↦
    lt_of_le_of_ne (hge j) fun h ↦ hj (huniq j k h.symm hk0)
  have hface : y₀ ∈ L.face k := (L.mem_face_iff hdet k y₀).mpr ⟨hk0, hposw⟩
  -- the edge `λ_H⁻¹ i₀` of `H(P)` is the image of `lam⁻¹ i₀`, not a loop
  have hloop' : ∀ x, ¬ (combinatorialType P.datum.graph).IsLink (L.source.symm i₀).val x x := by
    intro x hx
    have he : (L.source.symm i₀) = P.marking.edgeEquiv (lam.symm i₀) := rfl
    rw [he] at hx
    obtain ⟨x', hx'⟩ := P.marking.vertexEquiv.surjective ⟨x, hx.left_mem⟩
    have hxv : (P.marking.vertexEquiv x').val = x := congrArg Subtype.val hx'
    rw [← hxv] at hx
    exact hloop x' ((P.marking.map_isLink_iff _ _ _).mp hx)
  obtain ⟨M₀, hlim, hg, hH⟩ := GluingDatum.exists_isLimit_of_mem_face_of_eq_zero L P.isFD hface
    hy₀ hpos hloop'
  exact ⟨⟨P, L.tree.symm k, by rwa [Equiv.apply_symm_apply], M₀, hlim, hg, hH⟩, rfl⟩

/-- A facet class at `y₀` (with `y₀_{i₀} = 0`, positive elsewhere, every vanishing wall the
hyperplane `{y_{i₀} = 0}`) has a facet representative of the second kind on each of its marked
branches: one wall vanishes at `y₀` (`y₀` is in the closure, not in the open cone), and only one
(distinct walls of one branch, `MarkedRep.ker_wall_ne`); the limit at the facet edge is
`GluingDatum.exists_isLimit_of_mem_face_of_eq_zero`, whose edge `λ_H⁻¹ i₀` is the image of the edge
`lam⁻¹ i₀` of `K` under the marking, not a loop. -/
theorem exists_rep {i₀ : Fin (6 * n - 3)} (hy₀ : y₀ i₀ = 0) (hpos : ∀ i, i ≠ i₀ → 0 < y₀ i)
    (hone : ∀ (P : MarkedRep K n) j, P.wall lam j y₀ = 0 →
      LinearMap.ker (P.wall lam j) = LinearMap.ker (LinearMap.proj i₀))
    (hloop : ∀ x, ¬ K.IsLink (lam.symm i₀).val x x) {P : MarkedRep K n}
    (hP : (⟦P⟧ : MarkedClass K n) ∈ facetClasses K n lam y₀) :
    ∃ X : NFacetRep K lam y₀, X.rep = P :=
  exists_rep_of_unique_wall hy₀ hpos hloop hP fun j k hj hk ↦ by
    by_contra hjk
    exact P.ker_wall_ne lam hjk ((hone P j hj).trans (hone P k hk).symm)

end NFacetRep

end DV19
