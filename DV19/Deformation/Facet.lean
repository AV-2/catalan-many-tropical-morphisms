/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Deformation.ClosedCone
public import DV19.Deformation.Walk
public import DV19.Constructions.PossiblyFull

/-!
# Crossing a facet of a cone (for the walk of §5.4)

DV19, §5.4, proof of Theorem 2: walking along a segment inside `C_H`, the walk meets the cone `C_M`
of the current `M ∈ 𝔽𝔻_H` in the relative interior of a facet `{z_k = 0}`. There Prop. 75 applies
to the limit `M₀` of `M` at the edge `t` with label `k`: `M₀` exists, keeps the genus, and
contracts no edge of `H` (`DV19.GluingDatum.exists_isLimit_of_mem_face`). Both follow from the
positivity of the point. A cycle of `G` above `t` would give a cycle of `H(M)` of length zero
(`DV19.genus_contract_eq_of_genus_contract_combinatorialType`), and a chain above `t` alone would
be an edge of `H` of length zero.

## Main statements

* `DV19.GluingDatum.Labelling.matrix_mulVec_apply`, `DV19.GluingDatum.exists_isLimit_of_mem_face`,
  `DV19.GluingDatum.finite_setOf_matrix`.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {g : ℤ} {m : ℕ}
  {M : GluingDatum T d}

/-- The labelled matrix applied to `z` is `A_M` applied to `z ∘ λ_T`, read through `λ_H`. -/
theorem Labelling.matrix_mulVec_apply (L : M.Labelling m m) (z : Fin m → ℝ)
    (h : E(combinatorialType M.graph)) :
    L.matrix.mulVec z (L.source h) = M.toDTMorphism.edgeLengthMatrix.mulVec (z ∘ L.tree) h := by
  simp only [Labelling.matrix, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv,
    Function.comp_apply, Equiv.symm_apply_apply]
  rfl

/-- DV19, §5.4: at a point `y` with positive coordinates on the facet `k` of `C_M`, the limit
`M₀` of `M` at the edge `t` with label `k` exists, keeps the genus and contracts no edge of `H`,
as Prop. 75 needs. A chain above `t` alone, or a cycle of `G` above `t`, would give `y` a zero
coordinate. -/
theorem exists_isLimit_of_mem_face (L : M.Labelling m m) (hM : M.IsFD g) {k : Fin m}
    {y : Fin m → ℝ} (hy : y ∈ L.face k) (hpos : ∀ i, 0 < y i) :
    ∃ M₀ : GluingDatum (T.contract {(L.tree.symm k).val}) d, M₀.IsLimit M ∧
      M₀.graph.genus = M.graph.genus ∧ Nat.card E(combinatorialType M₀.graph) = m := by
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
  -- `A_M ℓ_T` has positive entries, so it has no zero chains
  have hpos' : ∀ h, 0 < M.toDTMorphism.edgeLengthMatrix.mulVec ℓT h := fun h ↦ by
    rw [← L.matrix_mulVec_apply]
    exact hpos _
  have hZ : ∀ c ∈ E(combinatorialType M.graph), c ∈ (∅ : Set (Set _)) ↔
      c ⊆ {e | ∃ he : e ∈ E(M.graph), ℓT (M.toDTMorphism.edgeMap ⟨e, he⟩) = 0} := by
    intro c hc
    rw [← M.toDTMorphism.mem_zeroEdges_mulVec_iff hℓT0 hc]
    simp only [Set.mem_empty_iff_false, false_iff]
    intro h0
    exact (hpos' ⟨c, hc⟩).ne' ((mem_zeroEdges_iff ⟨c, hc⟩).mp h0)
  have hι : (combinatorialType M.graph).Iso ((combinatorialType M.graph).contract ∅) :=
    isoContract fun _ h ↦ absurd h (Set.notMem_empty _)
  have hF : {e | ∃ he : e ∈ E(M.graph), ℓT (M.toDTMorphism.edgeMap ⟨e, he⟩) = 0} =
      M.edgesAbove t := by
    ext e
    simp only [Set.mem_ofPred_eq, edgesAbove]
    constructor
    · rintro ⟨he, h0⟩
      exact (hℓTz _).mp h0
    · intro he
      exact ⟨M.mem_edgeSet_graph' e, (hℓTz _).mpr he⟩
  have hgF := genus_contract_eq_of_genus_contract_combinatorialType hG hg2 hZ hι.genus_eq
  rw [hF] at hgF
  obtain ⟨M₀, h⟩ := M.exists_isLimit t hgF
  have hg₀ : M₀.graph.genus = M.graph.genus := by
    have := h.contractIso.genus_eq
    omega
  refine ⟨M₀, h, hg₀, ?_⟩
  rw [h.card_edgeSet_combinatorialType hg₀]
  have hall : ∀ H : E(combinatorialType M.graph), ∃ e ∈ H.val, e ∉ M.edgesAbove t := fun H ↦ by
    by_contra hno
    push Not at hno
    have hsub : H.val ⊆ {e | ∃ he : e ∈ E(M.graph), ℓT (M.toDTMorphism.edgeMap ⟨e, he⟩) = 0} := by
      rw [hF]
      exact hno
    exact (hZ H.val H.prop).mpr hsub
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), Nat.card_congr L.source, Nat.card_fin]

/-- DV19, §5.4: the labelled edge-length matrices of the gluing datums of degree `d` form a finite
set: their entries lie in the finite range of `DV19.GluingDatum.Labelling.matrix_apply_mem_range`.
(The walk needs only finitely many cones, not finitely many datums.) -/
theorem finite_setOf_matrix (d m n : ℕ) :
    {A : Matrix (Fin m) (Fin n) ℝ | ∀ i j, A i j ∈
      Set.range fun c : Fin (d + 1) → Fin (d + 1) ↦
        ∑ j : Fin (d + 1), (c j : ℝ) / (j : ℕ)}.Finite := by
  have hR := Set.finite_range fun c : Fin (d + 1) → Fin (d + 1) ↦
    ∑ j : Fin (d + 1), (c j : ℝ) / (j : ℕ)
  exact (Set.Finite.pi fun _ ↦ Set.Finite.pi fun _ ↦ hR).subset fun A hA i _ j _ ↦ hA i j

end GluingDatum

end DV19
