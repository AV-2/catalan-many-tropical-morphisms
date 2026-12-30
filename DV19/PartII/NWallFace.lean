/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Deformation.Facet
public import DV19.Deformation.Segment
public import DV19.PartII.MarkedWalk
public import DV19.ForMathlib.Graph.ContractSingleton

/-!
# Face points of a wall of the second kind

Var26 §5.1, at a point `y₀` on the coordinate hyperplane `{y_{i₀} = 0}` of the walk of Theorem 1
(design and "(N)"):

* `DV19.GluingDatum.exists_isLimit_of_mem_face_of_eq_zero`: at a point of the facet `k` of `C_M`
  whose only zero coordinate is `y_{i₀}`, the limit at the edge with label `k` exists, keeps the
  genus and contracts exactly the edge `λ_H⁻¹ i₀` of `H`, provided that edge is not a loop (as
  `DV19.GluingDatum.exists_isLimit_of_mem_face`, with one chain of length zero).
* `DV19.MarkedRep.exists_ball_mem_cone_iff`: near such a boundary point of a marked cone, whose
  vanishing walls are `{y_{i₀} = 0}`, a point lies in the cone exactly when `y_{i₀} > 0`.
-/

@[expose] public section

open Graph Metric

namespace DV19

namespace GluingDatum

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {g : ℤ} {m : ℕ}
  {M : GluingDatum T d}

/-- DV19 §5.4 at a wall of the second kind: at a point `y` of the facet `k` of `C_M` whose only
zero coordinate is `y i₀`, the limit `M₀` of `M` at the edge with label `k` exists, keeps the genus
and contracts exactly the edge `c = λ_H⁻¹ i₀` of `H`, provided `c` is not a loop. The chains of
length zero are `c` alone, and contracting the non-loop `c` of `H(M)` keeps its genus. -/
theorem exists_isLimit_of_mem_face_of_eq_zero (L : M.Labelling m m) (hM : M.IsFD g) {k : Fin m}
    {y : Fin m → ℝ} (hy : y ∈ L.face k) {i₀ : Fin m} (hy₀ : y i₀ = 0)
    (hpos : ∀ i, i ≠ i₀ → 0 < y i)
    (hloop : ∀ x, ¬ (combinatorialType M.graph).IsLink (L.source.symm i₀).val x x) :
    ∃ M₀ : GluingDatum (T.contract {(L.tree.symm k).val}) d, M₀.IsLimit M ∧
      M₀.graph.genus = M.graph.genus ∧ Nat.card E(combinatorialType M₀.graph) + 1 = m := by
  classical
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
  have hG := M.connected_graph
  have hg2 := hM.two_le_genus
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have : Finite V(M.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(M.graph) := by rw [edgeSet_graph]; infer_instance
  have : Finite V(combinatorialType M.graph) :=
    ((Set.toFinite V(M.graph)).subset fun x (hx : x ∈ essentialVertices M.graph) ↦
      vertexSet_deleteDangling_subset hx.1).to_subtype
  have : Finite E(combinatorialType M.graph) := Finite.of_equiv _ L.source.symm
  set c := L.source.symm i₀ with hc
  -- the chains of length zero: `c` alone
  have hzero : ∀ h : E(combinatorialType M.graph),
      M.toDTMorphism.edgeLengthMatrix.mulVec ℓT h = 0 ↔ h = c := fun h ↦ by
    rw [← L.matrix_mulVec_apply]
    constructor
    · intro h0
      by_contra hne
      have : L.source h ≠ i₀ := fun h' ↦ hne (by rw [hc, ← h', Equiv.symm_apply_apply])
      exact (hpos _ this).ne' h0
    · rintro rfl
      rw [hc, Equiv.apply_symm_apply]
      exact hy₀
  have hZ : ∀ c' ∈ E(combinatorialType M.graph), c' ∈ ({c.val} : Set _) ↔
      c' ⊆ {e | ∃ he : e ∈ E(M.graph), ℓT (M.toDTMorphism.edgeMap ⟨e, he⟩) = 0} := by
    intro c' hc'
    rw [← M.toDTMorphism.mem_zeroEdges_mulVec_iff hℓT0 hc', mem_zeroEdges_iff ⟨c', hc'⟩,
      hzero ⟨c', hc'⟩, Set.mem_singleton_iff, ← Subtype.val_inj]
  have hF : {e | ∃ he : e ∈ E(M.graph), ℓT (M.toDTMorphism.edgeMap ⟨e, he⟩) = 0} =
      M.edgesAbove t := by
    ext e
    simp only [Set.mem_ofPred_eq, edgesAbove]
    constructor
    · rintro ⟨he, h0⟩
      exact (hℓTz _).mp h0
    · intro he
      exact ⟨M.mem_edgeSet_graph' e, (hℓTz _).mpr he⟩
  have hgZ : ((combinatorialType M.graph).contract {c.val}).genus =
      (combinatorialType M.graph).genus :=
    genus_contract_singleton fun x ↦ hloop x
  have hgF := genus_contract_eq_of_genus_contract_combinatorialType hG hg2 hZ hgZ
  rw [hF] at hgF
  obtain ⟨M₀, h⟩ := M.exists_isLimit t hgF
  have hg₀ : M₀.graph.genus = M.graph.genus := by
    have := h.contractIso.genus_eq
    omega
  refine ⟨M₀, h, hg₀, ?_⟩
  rw [h.card_edgeSet_combinatorialType hg₀]
  have hiff : ∀ H : E(combinatorialType M.graph), (∃ e ∈ H.val, e ∉ M.edgesAbove t) ↔ H ≠ c := by
    intro H
    rw [Ne, ← Subtype.val_inj, ← Set.mem_singleton_iff, hZ H.val H.prop, hF, Set.not_subset]
  have := Fintype.ofFinite E(combinatorialType M.graph)
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card,
    Nat.card_congr L.source, Nat.card_fin]
  have : 0 < m := Fin.pos i₀
  omega

end GluingDatum


variable {α β : Type*} {H : Graph α β} {n : ℕ}

namespace MarkedRep

/-- Near a point `y₀` on the boundary of the cone of `P`, where every vanishing wall is the
coordinate hyperplane `{y_{i₀} = 0}`: the walls are `≥ 0` on the closure of the cone, so one wall
vanishes at `y₀`; it is a positive multiple of the coordinate `y_{i₀}` (same kernel, and the points
of the cone have positive coordinates, `Labelling.pos_of_mem_cone`); the other walls stay positive
near `y₀`. So near `y₀`, `ŷ` is in the cone exactly when `ŷ_{i₀} > 0`. -/
theorem exists_ball_mem_cone_iff (P : MarkedRep H n) (lam : E(H) ≃ Fin (6 * n - 3))
    {y₀ : Fin (6 * n - 3) → ℝ} {i₀ : Fin (6 * n - 3)}
    (hcl : y₀ ∈ closure (P.labelling lam).cone) (hnot : y₀ ∉ (P.labelling lam).cone)
    (hone : ∀ j, P.wall lam j y₀ = 0 →
      LinearMap.ker (P.wall lam j) = LinearMap.ker (LinearMap.proj i₀)) :
    ∃ ε > 0, ∀ ŷ ∈ ball y₀ ε, ŷ ∈ (P.labelling lam).cone ↔ 0 < ŷ i₀ := by
  classical
  set L := P.labelling lam
  -- the walls are `≥ 0` on the closure, and one of them vanishes at `y₀`
  have hcl' : closure L.cone ⊆ {y | ∀ j, 0 ≤ P.wall lam j y} := by
    refine closure_minimal (fun y hy j ↦ ((P.mem_cone_iff lam y).mp hy j).le) ?_
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_le continuous_const
      (P.wall lam j).continuous_of_finiteDimensional
  have hge : ∀ j, 0 ≤ P.wall lam j y₀ := hcl' hcl
  have hn : ¬ ∀ j, 0 < P.wall lam j y₀ := fun h ↦ hnot ((P.mem_cone_iff lam y₀).mpr h)
  simp only [not_forall, not_lt] at hn
  obtain ⟨k, hk⟩ := hn
  have hk0 : P.wall lam k y₀ = 0 := le_antisymm hk (hge k)
  have hpos : ∀ j, j ≠ k → 0 < P.wall lam j y₀ := fun j hj ↦
    lt_of_le_of_ne (hge j) fun h ↦ P.ker_wall_ne lam hj ((hone j h.symm).trans (hone k hk0).symm)
  -- the vanishing wall is `α · y_{i₀}` with `α > 0`
  set x : Fin (6 * n - 3) → ℝ := Pi.single i₀ 1
  set a := P.wall lam k x
  have hker := hone k hk0
  have hx : (LinearMap.proj i₀ : (Fin (6 * n - 3) → ℝ) →ₗ[ℝ] ℝ) x = 1 := by simp [x]
  have ha : a ≠ 0 := fun h ↦ by
    have : x ∈ LinearMap.ker (P.wall lam k) := h
    rw [hker, LinearMap.mem_ker, hx] at this
    exact one_ne_zero this
  have hwall : P.wall lam k = a • (LinearMap.proj i₀ : (Fin (6 * n - 3) → ℝ) →ₗ[ℝ] ℝ) := by
    refine Module.Dual.eq_of_ker_eq_of_apply_eq x ?_ (by simp [a, hx]) ha
    rw [hker, LinearMap.ker_smul _ _ ha]
  have hapos : 0 < a := by
    set p := L.matrix.mulVec fun _ ↦ (1 : ℝ)
    have hp : p ∈ L.cone := ⟨fun _ ↦ 1, fun _ ↦ one_pos, rfl⟩
    have h1 := (P.mem_cone_iff lam p).mp hp k
    have h2 := L.pos_of_mem_cone hp i₀
    rw [hwall] at h1
    simp only [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul] at h1
    exact pos_of_mul_pos_left h1 h2.le
  -- the other walls stay positive near `y₀`
  set U := ⋂ j, {y | j ≠ k → 0 < P.wall lam j y}
  have hU : IsOpen U := isOpen_iInter_of_finite fun j ↦ by
    by_cases hj : j = k
    · simp [hj]
    · simp only [hj, ne_eq, not_false_eq_true, forall_const]
      exact isOpen_lt continuous_const (P.wall lam j).continuous_of_finiteDimensional
  have hy₀U : y₀ ∈ U := Set.mem_iInter.mpr fun j hj ↦ hpos j hj
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y₀ hy₀U
  refine ⟨ε, hε, fun ŷ hŷ ↦ ?_⟩
  have hŷ := Set.mem_iInter.mp (hball hŷ)
  rw [P.mem_cone_iff lam ŷ]
  constructor
  · intro h
    have := h k
    rw [hwall] at this
    simp only [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul] at this
    exact pos_of_mul_pos_right this hapos.le
  · intro h j
    by_cases hj : j = k
    · rw [hj, hwall]
      simp only [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
      exact mul_pos hapos h
    · exact hŷ j hj

end MarkedRep

end DV19
