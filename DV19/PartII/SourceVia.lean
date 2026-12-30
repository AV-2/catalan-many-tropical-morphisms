/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartIII.Positions
public import DV19.Deformation.WallIso

/-!
# Compatibility of the row labels through an isomorphism of limits (D5)

Def. 68 of DV19 (`DV19.GluingDatum.CompatibleVia`) asks an isomorphism `f : M₁₀ ≅ M₂₀` of limits
to carry two things: the labels of the edges of the base trees, and the labels of the edges of
`H(M_q)`. In the marked count of Var26, Theorem 1, the tree labels of a marked branch are
arbitrary, and only the row labels are fixed (by the marking). This file isolates the second
clause, `DV19.GluingDatum.SourceVia`, and shows:
* it is reflexive, symmetric and transitive along isomorphisms of limits that keep the genus
  (`SourceVia.refl`, `.symm`, `.trans`);
* an isomorphism of datums that keeps the row labels induces one on the limits
  (`IsLimit.exists_iso`) along which it holds (`SourceVia.of_iso`);
* it fixes the row labels of the target, when the limit keeps the edges of `H`
  (`SourceVia.source_eq`): every chain has a sheet off the contracted edge.

, D5. The proofs follow `DV19.GluingDatum.CompatibleVia.trans_of_self` and
`CompatibleVia.trans_limitIso` (Positions).
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α₁ β₁ α₂ β₂ α₃ β₃ : Type*} {T₁ : Graph α₁ β₁} {T₂ : Graph α₂ β₂} {T₃ : Graph α₃ β₃}
  {d m n : ℕ} {M₁ : GluingDatum T₁ d} {M₂ : GluingDatum T₂ d} {M₃ : GluingDatum T₃ d}
  {t₁ : E(T₁)} {t₂ : E(T₂)} {t₃ : E(T₃)}
  {M₁₀ : GluingDatum (T₁.contract {t₁.val}) d} {M₂₀ : GluingDatum (T₂.contract {t₂.val}) d}
  {M₃₀ : GluingDatum (T₃.contract {t₃.val}) d}

/-- The row-label clause of DV19, Def. 68 (`DV19.GluingDatum.CompatibleVia`, its second
component): the isomorphism `f : M₁₀ ≅ M₂₀` of limits carries the labels of the edges of `H(M₁)`
to those of `H(M₂)`. If the sheet `[s, j]` of `G₁` lies in the chain `h₁` and the sheet
`f[s, j]` of `G₂` lies in `h₂`, then `h₁` and `h₂` have one label. Unlike `CompatibleVia`, the
labels of the tree edges are free: for marked branches only the row labels are fixed. -/
def SourceVia (L₁ : M₁.Labelling m n) (L₂ : M₂.Labelling m n) (f : M₁₀.Iso M₂₀) : Prop :=
  ∀ (h₁ : E(combinatorialType M₁.graph)) (h₂ : E(combinatorialType M₂.graph))
    (s : E(T₁.contract {t₁.val})) (j : Fin d),
    (⟨ofContractEdge s, Quotient.mk _ j⟩ : Σ t : E(T₁), Quotient (M₁.edgeRel t)) ∈ h₁.val →
    (⟨ofContractEdge (f.tree.edgeEquiv s), Quotient.mk _ (f.edgePerm s j)⟩ :
      Σ t : E(T₂), Quotient (M₂.edgeRel t)) ∈ h₂.val →
    L₁.source h₁ = L₂.source h₂

/-- Compatibility (Def. 68) includes the row-label clause. -/
theorem CompatibleVia.sourceVia {L₁ : M₁.Labelling m n} {L₂ : M₂.Labelling m n}
    {f : M₁₀.Iso M₂₀} (h : CompatibleVia L₁ L₂ f) : SourceVia L₁ L₂ f :=
  h.2

namespace SourceVia

/-- A labelling carries its row labels through the identity of its limit: two chains that share a
sheet are equal. -/
theorem refl (L : M₁.Labelling m n) : SourceVia L L (Iso.refl M₁₀) := by
  intro h₁ h₂ s j hj₁ hj₂
  have hj₂' : (⟨ofContractEdge s, Quotient.mk _ j⟩ : Σ t : E(T₁), Quotient (M₁.edgeRel t)) ∈
      h₂.val := hj₂
  rw [show h₁ = h₂ from Subtype.ext ((val_eq_chain_of_mem hj₁).trans
    (val_eq_chain_of_mem hj₂').symm)]

/-- The row-label clause holds back along the inverse isomorphism. -/
theorem symm {L₁ : M₁.Labelling m n} {L₂ : M₂.Labelling m n} {f : M₁₀.Iso M₂₀}
    (h₂ : M₂₀.IsLimit M₂) (hf : SourceVia L₁ L₂ f) : SourceVia L₂ L₁ f.symm := by
  intro c₂ c₁ s j hm₂ hm₁
  have hm₂' : h₂.edgeOver (f.graphEdge (f.symm.graphEdge ⟨s, Quotient.mk _ j⟩)) ∈ c₂.val := by
    rw [Iso.graphEdge_graphEdge_symm]
    exact hm₂
  exact (hf c₁ c₂ _ _ hm₁ hm₂').symm

/-- The row-label clause composes, the limits keeping the genus: the middle chain is the chain
of the sheet `f[s, j]` of `G₂`, which is in the core because `[s, j]` is. -/
theorem trans {L₁ : M₁.Labelling m n} {L₂ : M₂.Labelling m n} {L₃ : M₃.Labelling m n}
    {f : M₁₀.Iso M₂₀} {g : M₂₀.Iso M₃₀} (h₁ : M₁₀.IsLimit M₁)
    (hg₁ : M₁₀.graph.genus = M₁.graph.genus) (h₂ : M₂₀.IsLimit M₂)
    (hg₂ : M₂₀.graph.genus = M₂.graph.genus) (hgM₂ : 2 ≤ M₂.graph.genus)
    (hf : SourceVia L₁ L₂ f) (hg : SourceVia L₂ L₃ g) : SourceVia L₁ L₃ (f.trans g) := by
  intro c₁ c₃ s j hm₁ hm₃
  rw [sheet_trans] at hm₃
  set e₀ : Σ s : E(T₁.contract {t₁.val}), Quotient (M₁₀.edgeRel s) := ⟨s, Quotient.mk _ j⟩
  change h₁.edgeOver e₀ ∈ c₁.val at hm₁
  have hmD : h₁.edgeOver e₀ ∈ E(M₁.graph.deleteDangling) := by
    have := hm₁
    rw [val_eq_chain_of_mem hm₁] at this
    exact this.1
  have he₀ : e₀ ∈ E(M₁₀.graph.deleteDangling) := by
    rw [edgeSet_deleteDangling] at hmD ⊢
    exact ⟨M₁₀.mem_edgeSet_graph' _, (h₁.isDanglingEdge_edgeOver_iff hg₁ e₀).not.mp hmD.2⟩
  have hm₂ : h₂.edgeOver (f.graphEdge e₀) ∈ E(M₂.graph.deleteDangling) := by
    have := f.graphEdge_mem_core he₀
    rw [edgeSet_deleteDangling] at this ⊢
    exact ⟨M₂.mem_edgeSet_graph' _, (h₂.isDanglingEdge_edgeOver_iff hg₂ _).not.mpr this.2⟩
  let c₂ : E(combinatorialType M₂.graph) :=
    ⟨_, chain_mem_edgeSet_combinatorialType M₂.connected_graph hgM₂ hm₂⟩
  exact (hf c₁ c₂ s j hm₁ (mem_chain_self hm₂)).trans
    (hg c₂ c₃ (f.tree.edgeEquiv s) (f.edgePerm s j) (mem_chain_self hm₂) hm₃)

/-- An isomorphism `ψ : M₁ ≅ M₂` of gluing datums that keeps the row labels carries them along
the isomorphism `ψ₀` it induces on the limits (`DV19.GluingDatum.IsLimit.exists_iso`): the sheet
`ψ₀[s, j]` is `ψ` of the sheet `[s, j]`, so its chain is `ψ` of the chain of `[s, j]`. -/
theorem of_iso {L₁ : M₁.Labelling m n} {L₂ : M₂.Labelling m n} (h₁ : M₁₀.IsLimit M₁)
    (h₂ : M₂₀.IsLimit M₂) (ψ : M₁.Iso M₂)
    (hψ : ∀ h, L₂.source (ψ.typeEdgeEquiv h) = L₁.source h) {ψ₀ : M₁₀.Iso M₂₀}
    (hψ₀ : ∀ e₀, h₂.edgeOver (ψ₀.graphEdge e₀) = ψ.graphEdge (h₁.edgeOver e₀)) :
    SourceVia L₁ L₂ ψ₀ := by
  intro c₁ c₂ s j hm₁ hm₂
  change h₂.edgeOver (ψ₀.graphEdge ⟨s, Quotient.mk _ j⟩) ∈ c₂.val at hm₂
  change h₁.edgeOver ⟨s, Quotient.mk _ j⟩ ∈ c₁.val at hm₁
  rw [hψ₀] at hm₂
  have hm : ψ.graphEdge (h₁.edgeOver ⟨s, Quotient.mk _ j⟩) ∈ (ψ.typeEdgeEquiv c₁).val := by
    rw [Iso.typeEdgeEquiv_apply]
    exact Set.mem_image_of_mem _ hm₁
  rw [← hψ c₁, show ψ.typeEdgeEquiv c₁ = c₂ from Subtype.ext ((val_eq_chain_of_mem hm).trans
    (val_eq_chain_of_mem hm₂).symm)]

/-- An isomorphism of gluing datums that keeps the row labels and sends `t₁` to `t₂` induces an
isomorphism of the limits that carries the row labels. -/
theorem exists_of_iso {L₁ : M₁.Labelling m n} {L₂ : M₂.Labelling m n} (h₁ : M₁₀.IsLimit M₁)
    (h₂ : M₂₀.IsLimit M₂) (ψ : M₁.Iso M₂) (ht : ψ.tree.edgeEquiv t₁ = t₂)
    (hψ : ∀ h, L₂.source (ψ.typeEdgeEquiv h) = L₁.source h) :
    ∃ ψ₀ : M₁₀.Iso M₂₀, SourceVia L₁ L₂ ψ₀ := by
  obtain ⟨ψ₀, -, hψ₀⟩ := IsLimit.exists_iso h₁ h₂ ψ ht
  exact ⟨ψ₀, of_iso h₁ h₂ ψ hψ hψ₀⟩

/-- The row-label clause fixes the row label of a chain `h₂` of `G₂` with a sheet `[s', j']` off
the contracted edge: the chain of the sheet `f⁻¹[s', j']` of `G₁` gives both labels of `h₂`. -/
theorem source_apply_eq {L₁ : M₁.Labelling m n} {L₂ L₂' : M₂.Labelling m n} {f : M₁₀.Iso M₂₀}
    (h₁ : M₁₀.IsLimit M₁) (hg₁ : M₁₀.graph.genus = M₁.graph.genus) (hgM₁ : 2 ≤ M₁.graph.genus)
    (h₂ : M₂₀.IsLimit M₂) (hg₂ : M₂₀.graph.genus = M₂.graph.genus)
    (hf : SourceVia L₁ L₂ f) (hf' : SourceVia L₁ L₂' f) (c₂ : E(combinatorialType M₂.graph))
    (hc : ¬ c₂.val ⊆ M₂.edgesAbove t₂) : L₂.source c₂ = L₂'.source c₂ := by
  obtain ⟨e, he, heF⟩ := Set.not_subset.mp hc
  obtain ⟨⟨t', ht'⟩, a⟩ := e
  have hne : t' ≠ t₂.val := fun h ↦ heF (Subtype.ext h)
  obtain ⟨j', rfl⟩ := Quotient.exists_rep a
  set s' : E(T₂.contract {t₂.val}) := ⟨t', ht', hne⟩
  set e₀' : Σ s : E(T₂.contract {t₂.val}), Quotient (M₂₀.edgeRel s) := ⟨s', Quotient.mk _ j'⟩
  have he' : h₂.edgeOver e₀' ∈ c₂.val := he
  -- the sheet of `G₁` over `f⁻¹[s', j']` is in the core
  have hmD : h₂.edgeOver e₀' ∈ E(M₂.graph.deleteDangling) := by
    have := he'
    rw [val_eq_chain_of_mem he'] at this
    exact this.1
  have he₀' : e₀' ∈ E(M₂₀.graph.deleteDangling) := by
    rw [edgeSet_deleteDangling] at hmD ⊢
    exact ⟨M₂₀.mem_edgeSet_graph' _, (h₂.isDanglingEdge_edgeOver_iff hg₂ e₀').not.mp hmD.2⟩
  have hm₁ : h₁.edgeOver (f.symm.graphEdge e₀') ∈ E(M₁.graph.deleteDangling) := by
    have := f.symm.graphEdge_mem_core he₀'
    rw [edgeSet_deleteDangling] at this ⊢
    exact ⟨M₁.mem_edgeSet_graph' _, (h₁.isDanglingEdge_edgeOver_iff hg₁ _).not.mpr this.2⟩
  let c₁ : E(combinatorialType M₁.graph) :=
    ⟨_, chain_mem_edgeSet_combinatorialType M₁.connected_graph hgM₁ hm₁⟩
  have hm₂ : h₂.edgeOver (f.graphEdge (f.symm.graphEdge e₀')) ∈ c₂.val := by
    rw [Iso.graphEdge_graphEdge_symm]
    exact he'
  exact (hf c₁ c₂ _ _ (mem_chain_self hm₁) hm₂).symm.trans
    (hf' c₁ c₂ _ _ (mem_chain_self hm₁) hm₂)

/-- The row-label clause fixes the row labels of the target, when the limits keep the genus and
the limit `M₂₀` keeps the edges of `H(M₂)`: each chain `h₂` of `G₂` has a sheet off the contracted
edge (`DV19.GluingDatum.IsLimit.not_subset_edgesAbove`, `source_apply_eq`). -/
theorem source_eq {L₁ : M₁.Labelling m n} {L₂ L₂' : M₂.Labelling m n} {f : M₁₀.Iso M₂₀}
    (h₁ : M₁₀.IsLimit M₁) (hg₁ : M₁₀.graph.genus = M₁.graph.genus) (hgM₁ : 2 ≤ M₁.graph.genus)
    (h₂ : M₂₀.IsLimit M₂) (hg₂ : M₂₀.graph.genus = M₂.graph.genus)
    (hH₂ : Nat.card E(combinatorialType M₂₀.graph) = Nat.card E(combinatorialType M₂.graph))
    (hf : SourceVia L₁ L₂ f) (hf' : SourceVia L₁ L₂' f) : L₂.source = L₂'.source :=
  Equiv.ext fun c₂ ↦ source_apply_eq h₁ hg₁ hgM₁ h₂ hg₂ hf hf' c₂
    (h₂.not_subset_edgesAbove hg₂ hH₂ c₂.prop)

/-- `source_eq` at a wall of the second kind (`|E(H(M₂₀))| + 1 = |E(H(M₂))|`): every chain but the
one `h₁` above the contracted edge (`IsLimit.existsUnique_subset_edgesAbove`) has a sheet off it
(`source_apply_eq`), and the label of `h₁` is the one left over, both sources being bijections. -/
theorem source_eq_of_card_add_one {L₁ : M₁.Labelling m n} {L₂ L₂' : M₂.Labelling m n}
    {f : M₁₀.Iso M₂₀} (h₁ : M₁₀.IsLimit M₁) (hg₁ : M₁₀.graph.genus = M₁.graph.genus)
    (hgM₁ : 2 ≤ M₁.graph.genus) (h₂ : M₂₀.IsLimit M₂) (hg₂ : M₂₀.graph.genus = M₂.graph.genus)
    (hH₂ : Nat.card E(combinatorialType M₂₀.graph) + 1 = Nat.card E(combinatorialType M₂.graph))
    (hf : SourceVia L₁ L₂ f) (hf' : SourceVia L₁ L₂' f) : L₂.source = L₂'.source := by
  obtain ⟨c₀, -, huniq⟩ := IsLimit.existsUnique_subset_edgesAbove h₂ hg₂ hH₂
  have hoff : ∀ c₂, c₂ ≠ c₀ → L₂.source c₂ = L₂'.source c₂ := fun c₂ hc ↦
    source_apply_eq h₁ hg₁ hgM₁ h₂ hg₂ hf hf' c₂ fun hsub ↦ hc (huniq c₂ hsub)
  refine Equiv.ext fun c₂ ↦ ?_
  by_cases hc : c₂ = c₀
  swap
  · exact hoff c₂ hc
  obtain ⟨y, hy⟩ := L₂'.source.surjective (L₂.source c₂)
  by_cases hyc : y = c₂
  · rw [hyc] at hy
    exact hy.symm
  exfalso
  have := (hoff y fun h' ↦ hyc (h'.trans hc.symm)).trans hy
  exact hyc (L₂.source.injective this)

end SourceVia

/-- Sanity check: every labelling carries its row labels through the identity of its limit. -/
example (L : M₁.Labelling m n) : SourceVia L L (Iso.refl M₁₀) :=
  SourceVia.refl L

/-- Sanity check, failing: through the identity of a limit that keeps the genus and the edges of
`H`, two labellings with different row labels do not carry each other's row labels. -/
example {L L' : M₁.Labelling m n} (h₁ : M₁₀.IsLimit M₁)
    (hg₁ : M₁₀.graph.genus = M₁.graph.genus) (hgM₁ : 2 ≤ M₁.graph.genus)
    (hH₁ : Nat.card E(combinatorialType M₁₀.graph) = Nat.card E(combinatorialType M₁.graph))
    (hne : L.source ≠ L'.source) : ¬ SourceVia L L' (Iso.refl M₁₀) := fun h ↦
  hne (SourceVia.source_eq h₁ hg₁ hgM₁ h₁ hg₁ hH₁ (SourceVia.refl L) h)

end GluingDatum

end DV19
