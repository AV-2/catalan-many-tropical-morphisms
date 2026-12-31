/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Deformation.Walk
public import DV19.Deformation.LimitIso

/-!
# Two gluing datums with a common face

`DV19.GluingDatum.ShareFace`: the limit of `M` at the edge `t` and the limit of `N` at the edge `t'`
keep the genus and are isomorphic. For full-dimensional datums the cones of these limits are faces
of codimension 1 of the completed cones (Var26, §3.1).
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

/-- The gluing datum `M` at the edge `t` and the gluing datum `N` at the edge `t'` have the same
face: limits (DV19, Def. 63) `M₀` of `M` at `t` and `N₀` of `N` at `t'` that keep the genus (faces
of drop 0) and are isomorphic. The isomorphism is not asked to carry the merged vertex to the merged
vertex. Off `t` and `t'` the relations over the edges correspond, so a sum over the edges of `T`,
like the dilation `∑ c(π_e)`, changes by its terms at `t` and `t'` only. -/
def ShareFace {α β α' β' : Type*} {T : Graph α β} {T' : Graph α' β'} {d : ℕ}
    (M : GluingDatum T d) (t : E(T)) (N : GluingDatum T' d) (t' : E(T')) : Prop :=
  ∃ (M₀ : GluingDatum (T.contract {t.val}) d) (N₀ : GluingDatum (T'.contract {t'.val}) d),
    M₀.IsLimit M ∧ M₀.graph.genus = M.graph.genus ∧ N₀.IsLimit N ∧
      N₀.graph.genus = N.graph.genus ∧ Nonempty (M₀.Iso N₀)

variable {α β α' β' : Type*} {T : Graph α β} {T' : Graph α' β'} {d : ℕ}

theorem ShareFace.symm {M : GluingDatum T d} {N : GluingDatum T' d} {t : E(T)} {t' : E(T')}
    (h : M.ShareFace t N t') : N.ShareFace t' M t := by
  obtain ⟨M₀, N₀, hM, hgM, hN, hgN, ⟨ψ⟩⟩ := h
  exact ⟨N₀, M₀, hN, hgN, hM, hgM, ⟨ψ.symm⟩⟩

/-- Limits of isomorphic gluing datums: if `M₀` is a limit of `M` at `s` that keeps the genus, then
`M' ≅ M` has one at the image of `s`, isomorphic to `M₀`. -/
theorem exists_isLimit_of_iso {α β α' β' : Type*} {T : Graph α β} {T' : Graph α' β'} {d : ℕ}
    {M : GluingDatum T d} {M' : GluingDatum T' d} (φ : M.Iso M') (s : E(T))
    {M₀ : GluingDatum (T.contract {s.val}) d} (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) :
    ∃ M₀' : GluingDatum (T'.contract {(φ.tree.edgeEquiv s).val}) d,
      M₀'.IsLimit M' ∧ M₀'.graph.genus = M'.graph.genus ∧ Nonempty (M₀.Iso M₀') := by
  have := M.isTree.loopless
  have := M'.isTree.loopless
  have himage : ∀ x : E(M.graph), x.val ∈ M.edgesAbove s ↔
      (φ.toGraphIso.edgeEquiv x).val ∈ M'.edgesAbove (φ.tree.edgeEquiv s) := by
    intro x
    change x.val.1 = s ↔ (φ.toGraphIso.edgeEquiv x).val.1 = φ.tree.edgeEquiv s
    rw [φ.toGraphIso_edgeEquiv_apply]
    exact (φ.tree.edgeEquiv.injective.eq_iff).symm
  have hg' : (M'.graph.contract (M'.edgesAbove (φ.tree.edgeEquiv s))).genus = M'.graph.genus := by
    rw [(φ.toGraphIso.contract himage).genus_eq, h.genus_contract_eq hg]
    exact φ.toGraphIso.genus_eq.symm
  obtain ⟨M₀', h'⟩ := M'.exists_isLimit _ hg'
  obtain ⟨ψ, -⟩ := IsLimit.exists_iso h h' φ rfl
  have hg₀ : M₀'.graph.genus = M'.graph.genus := by
    rw [ψ.toGraphIso.genus_eq, hg, φ.toGraphIso.genus_eq]
  exact ⟨M₀', h', hg₀, ⟨ψ⟩⟩

/-- Sharing a face depends only on the isomorphism classes; the edges are carried along. -/
theorem ShareFace.of_iso {α₁ β₁ α₂ β₂ : Type*} {T₁ : Graph α₁ β₁} {T₂ : Graph α₂ β₂}
    {M : GluingDatum T d} {N : GluingDatum T' d} {M' : GluingDatum T₁ d} {N' : GluingDatum T₂ d}
    {t : E(T)} {t' : E(T')} (h : M.ShareFace t N t') (φ : M.Iso M') (ψ : N.Iso N') :
    M'.ShareFace (φ.tree.edgeEquiv t) N' (ψ.tree.edgeEquiv t') := by
  obtain ⟨M₀, N₀, hM, hgM, hN, hgN, ⟨χ⟩⟩ := h
  obtain ⟨M₀', hM', hgM', ⟨χM⟩⟩ := exists_isLimit_of_iso φ t hM hgM
  obtain ⟨N₀', hN', hgN', ⟨χN⟩⟩ := exists_isLimit_of_iso ψ t' hN hgN
  exact ⟨M₀', N₀', hM', hgM', hN', hgN', ⟨χM.symm.trans (χ.trans χN)⟩⟩

end GluingDatum

end DV19
