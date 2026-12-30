/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Deformation.Inherited

/-!
# Full rank lifts from a limit that loses one edge of `H` (Var26, §5)

The converse of DV19, Lemma 70 (`DV19.GluingDatum.IsLimit.hasFullRank`) in Var26's case: if the
limit `M₀` of `M` at `t` keeps the genus and has full rank, and some edge `h₁` of `H(M)` lies above
`t`, then `M` has full rank. In the row of `h₁` only the column of `t` is nonzero, which kills the
coefficient of `t` in a relation between the columns of `A_M`; what is left is a relation between
the columns of `A_{M₀}` (`DV19.GluingDatum.IsLimit.edgeLengthMatrix_entry_eq`). Var26 uses this
without saying so, in the cofactor step of Lemma 5.2 (L1319).

## Main statements

* `DV19.GluingDatum.IsLimit.hasFullRank_of_subset_edgesAbove`.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

namespace IsLimit

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] {t : E(T)}
  [(T.contract {t.val}).Loopless] {M : GluingDatum T d} {M₀ : GluingDatum (T.contract {t.val}) d}

open scoped Classical in
/-- If the genus-keeping limit `M₀` of `M` has full rank and an edge `h₁` of `H(M)` lies above `t`,
then `M` has full rank. -/
theorem hasFullRank_of_subset_edgesAbove [Fintype E(T)] [Fintype E(T.contract {t.val})]
    (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hM₀ : M₀.toDTMorphism.HasFullRank) {h₁ : E(combinatorialType M.graph)}
    (hh₁ : h₁.val ⊆ M.edgesAbove t) : M.toDTMorphism.HasFullRank := by
  have hli₀ := Fintype.linearIndependent_iff.mp hM₀.linearIndependent
  have hli : LinearIndependent ℝ M.toDTMorphism.edgeLengthMatrix.col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hrow : ∀ hH, ∑ t', c t' * M.toDTMorphism.edgeLengthMatrix hH t' = 0 := fun hH ↦ by
      have := congrFun hc hH
      simpa only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul,
        Pi.zero_apply] using this
    -- the row of `h₁`: only the column of `t`
    have h0 : ∀ t', t' ≠ t → M.toDTMorphism.edgeLengthMatrix h₁ t' = 0 := fun t' ht' ↦ by
      unfold DTMorphism.edgeLengthMatrix
      refine finsum_eq_zero_of_forall_eq_zero fun e ↦ ?_
      rw [finsum_eq_if]
      exact ite_eq_right_iff.mpr fun ⟨he, hmap⟩ ↦ absurd ((hmap.symm.trans (hh₁ he))) ht'
    have hpos : 0 < M.toDTMorphism.edgeLengthMatrix h₁ t := by
      obtain ⟨e₀, he₀, hh⟩ := exists_eq_chain_of_mem_edgeSet h₁.prop
      have he₀h : e₀ ∈ h₁.val := hh ▸ mem_chain_self he₀
      have : Fintype E(M.graph) := Fintype.ofFinite _
      unfold DTMorphism.edgeLengthMatrix
      rw [finsum_cond_eq_sum_of_cond_iff _ (t := Finset.univ.filter fun e : E(M.graph) ↦
        e.val ∈ h₁.val ∧ M.toDTMorphism.edgeMap e = t) (by simp)]
      refine Finset.sum_pos (fun e _ ↦ div_pos one_pos
        (Nat.cast_pos.mpr (M.toDTMorphism.edgeIndex_pos e))) ⟨⟨e₀, M.mem_edgeSet_graph' e₀⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨he₀h, hh₁ he₀h⟩
    have hct : c t = 0 := by
      have := hrow h₁
      rw [Finset.sum_eq_single t (fun t' _ ht' ↦ by rw [h0 t' ht', mul_zero])
        (fun h' ↦ absurd (Finset.mem_univ t) h')] at this
      exact (mul_eq_zero.mp this).resolve_right hpos.ne'
    -- what is left is a relation between the columns of `A_{M₀}`
    have hc₀ : ∑ s : E(T.contract {t.val}),
        c (ofContractEdge s) • M₀.toDTMorphism.edgeLengthMatrix.col s = 0 := by
      funext h₀
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul,
        Pi.zero_apply]
      obtain ⟨e₀, he₀, hh0⟩ := exists_eq_chain_of_mem_edgeSet h₀.prop
      have hnd : ¬ M₀.graph.IsDanglingEdge e₀ := by
        rw [edgeSet_deleteDangling] at he₀
        exact he₀.2
      have hg2 : 2 ≤ M.graph.genus := hg ▸
        two_le_genus_of_mem_edgeSet_combinatorialType M₀.connected_graph h₀.prop
      have heK : h.edgeOver e₀ ∈ E(M.graph.deleteDangling) := by
        rw [edgeSet_deleteDangling]
        exact ⟨M.mem_edgeSet_graph' _, (h.isDanglingEdge_edgeOver_iff hg e₀).not.mpr hnd⟩
      set hH : E(combinatorialType M.graph) :=
        ⟨chain M.graph (h.edgeOver e₀),
          chain_mem_edgeSet_combinatorialType M.connected_graph hg2 heK⟩
      have hre : ∑ t', c t' * M.toDTMorphism.edgeLengthMatrix hH t' =
          ∑ s : E(T.contract {t.val}),
            c (ofContractEdge s) * M.toDTMorphism.edgeLengthMatrix hH (ofContractEdge s) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ t), hct, zero_mul, add_zero]
        refine (Finset.sum_bij (fun s _ ↦ ofContractEdge s) (fun s _ ↦ ?_) (fun s _ s' _ hss ↦ ?_)
          (fun t' ht' ↦ ?_) fun _ _ ↦ rfl).symm
        · exact Finset.mem_erase.mpr ⟨fun h' ↦ s.prop.2 (congrArg Subtype.val h'),
            Finset.mem_univ _⟩
        · exact Subtype.ext (congrArg Subtype.val hss : _)
        · have hne := (Finset.mem_erase.mp ht').1
          exact ⟨⟨t'.val, t'.prop, fun h' ↦ hne (Subtype.ext h')⟩, Finset.mem_univ _, rfl⟩
      rw [← hrow hH, hre]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      congr 1
      simp only [DTMorphism.edgeLengthMatrix, hh0]
      exact h.edgeLengthMatrix_entry_eq hg hnd s
    intro t'
    by_cases ht : t' = t
    · rw [ht, hct]
    · have := hli₀ _ hc₀ ⟨t'.val, t'.prop, fun h' ↦ ht (Subtype.ext h')⟩
      exact this
  rw [DTMorphism.HasFullRank, ← Matrix.finrank_span_range_col, ← Set.finrank]
  exact (linearIndependent_iff_card_eq_finrank_span.mp hli).symm

end IsLimit

end GluingDatum

end DV19
