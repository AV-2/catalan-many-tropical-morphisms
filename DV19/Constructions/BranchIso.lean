/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.Branch

/-!
# Same branch from an isomorphism that follows the identifications (Var26, Rem. 4.6)

Two compatible members `N`, `N'` of `P*(M₀)`, with identifications `f : M₀ ≅ N₀`, `f' : M₀ ≅ N'₀`
of their limits compatible with the labellings, are the same branch
(`DV19.GluingDatum.CompatibleMember.SameBranch`) as soon as an isomorphism `ψ : N ≅ N'` follows
`f' ∘ f⁻¹` on the contracted tree and on the non-dangling edges over it, and sends the contracted
edge to the contracted edge (`sameBranch_of_iso`). The tree labels follow from `CompatibleVia`;
an edge of `H` with an edge over the contracted tree takes the label of the corresponding edge of
`H(M)` on both sides; at most one edge of `H` lies wholly over the contracted edge
(`free_subsingleton`, from `m ≤ |E(H(N₀))| + 1`), and it takes the label left over. The labelled
uniqueness rows of Part 2 go through this bridge.

## Main statements

* `DV19.GluingDatum.Iso.isDanglingEdge_graphEdge_iff`.
* `DV19.GluingDatum.CompatibleMember.labels_of_iso` (the labels are carried by the isomorphism),
  `DV19.GluingDatum.CompatibleMember.sameBranch_of_iso`.
* `DV19.GluingDatum.CompatibleMember.free_subsingleton`.
* `DV19.GluingDatum.CompatibleMember.exists_source_eq_of_mem`,
  `DV19.GluingDatum.CompatibleMember.fst_eq_edge_of_mem_source_symm`: labels come from `H(M)`.
* `DV19.GluingDatum.CompatibleMember.SameBranchVia.sameBranch`, `.symm`, `.trans`.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type*} {T : Graph α β} {d m : ℕ} {t : E(T)} {M : GluingDatum T d}
  {L : M.Labelling m m} {M₀ : GluingDatum (T.contract {t.val}) d}

namespace Iso

/-- Dangling edges correspond along an isomorphism of gluing datums. -/
theorem isDanglingEdge_graphEdge_iff {α' β' : Type*} {T' : Graph α' β'} {M₁ : GluingDatum T d}
    {M₂ : GluingDatum T' d} (ψ : M₁.Iso M₂) (e : Σ s : E(T), Quotient (M₁.edgeRel s)) :
    M₂.graph.IsDanglingEdge (ψ.graphEdge e) ↔ M₁.graph.IsDanglingEdge e := by
  have : Finite V(T) := M₁.finite_vertexSet.to_subtype
  have : Finite V(M₁.graph) := by rw [vertexSet_graph]; infer_instance
  have h := ψ.toGraphIso.isDanglingEdge_edgeEquiv_iff M₁.connected_graph
    ⟨e, M₁.mem_edgeSet_graph' _⟩
  rwa [ψ.toGraphIso_edgeEquiv_apply] at h

end Iso

namespace CompatibleMember

/-- Var26 Rem. 4.6: an isomorphism `ψ` of two compatible members that follows `f' ∘ f⁻¹` on the
contracted tree and on the non-dangling edges over it, and sends the contracted edge to the
contracted edge, carries the labels of the base tree and of `H`. At most one edge of `H` may lie
wholly over the contracted edge (`hfree`): its label is the one left over. -/
theorem labels_of_iso {N N' : CompatibleMember L M₀}
    (hg : M₀.graph.genus = M.graph.genus) (hgN : N.limit.graph.genus = N.datum.graph.genus)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f)
    (f' : M₀.Iso N'.limit) (hf' : CompatibleVia L N'.labelling f')
    (ψ : N.datum.Iso N'.datum)
    (hψt : ψ.tree.edgeEquiv N.edge = N'.edge)
    (hψc : ∀ s : E(T.contract {t.val}),
      ψ.tree.edgeEquiv (ofContractEdge (f.tree.edgeEquiv s)) =
        ofContractEdge (f'.tree.edgeEquiv s))
    (hψs : ∀ (s : E(T.contract {t.val})) (j : Fin d),
      ¬ N.datum.graph.IsDanglingEdge
          ⟨ofContractEdge (f.tree.edgeEquiv s), Quotient.mk _ (f.edgePerm s j)⟩ →
        ψ.graphEdge ⟨ofContractEdge (f.tree.edgeEquiv s), Quotient.mk _ (f.edgePerm s j)⟩ =
          ⟨ofContractEdge (f'.tree.edgeEquiv s), Quotient.mk _ (f'.edgePerm s j)⟩)
    (hfree : ∀ h₁ h₂ : E(combinatorialType N.datum.graph),
      (∀ e ∈ h₁.val, e.1 = N.edge) → (∀ e ∈ h₂.val, e.1 = N.edge) → h₁ = h₂) :
    (∀ s, N'.labelling.tree (ψ.tree.edgeEquiv s) = N.labelling.tree s) ∧
      ∀ h, N'.labelling.source (ψ.typeEdgeEquiv h) = N.labelling.source h := by
  classical
  have hM₀ : M₀.IsLimit M := N.compatibleAt.1
  have hNl : N.limit.IsLimit N.datum := N.compatibleAt.2.1
  have hLt : L.tree t = N.labelling.tree N.edge := N.compatibleAt.2.2.1
  have hLt' : L.tree t = N'.labelling.tree N'.edge := N'.compatibleAt.2.2.1
  -- every edge of `N.tree` other than `N.edge` is `ofContractEdge (f s)`
  have hof : ∀ s : E(N.tree), s ≠ N.edge →
      ∃ s₀ : E(T.contract {t.val}), s = ofContractEdge (f.tree.edgeEquiv s₀) := fun s hs ↦ by
    have hmem : s.val ∈ E(N.tree.contract {N.edge.val}) :=
      ⟨s.prop, fun h ↦ hs (Subtype.ext h)⟩
    refine ⟨f.tree.edgeEquiv.symm ⟨s.val, hmem⟩, ?_⟩
    rw [Equiv.apply_symm_apply]
    rfl
  refine ⟨fun s ↦ ?_, ?_⟩
  · -- the tree labels
    by_cases hs : s = N.edge
    · rw [hs, hψt, ← hLt, ← hLt']
    · obtain ⟨s₀, rfl⟩ := hof s hs
      rw [hψc, hf'.1, hf.1]
  · -- the labels of `H`: first the edges with a representative off `N.edge`
    have hnf : ∀ h : E(combinatorialType N.datum.graph), (∃ e ∈ h.val, e.1 ≠ N.edge) →
        N'.labelling.source (ψ.typeEdgeEquiv h) = N.labelling.source h := by
      rintro h ⟨⟨s, c⟩, he, hs⟩
      obtain ⟨s₀, rfl⟩ := hof s hs
      obtain ⟨k, rfl⟩ := Quotient.exists_rep c
      obtain ⟨j, rfl⟩ := (f.edgePerm s₀).surjective k
      -- the edge is non-dangling in `N`, so in `N.limit`, `M₀` and `M`
      obtain ⟨e₀, he₀, hh⟩ := exists_eq_chain_of_mem_edgeSet h.prop
      have hdd : (⟨ofContractEdge (f.tree.edgeEquiv s₀), Quotient.mk _ (f.edgePerm s₀ j)⟩ :
          Σ s : E(N.tree), Quotient (N.datum.edgeRel s)) ∈ E(N.datum.graph.deleteDangling) := by
        rw [hh] at he
        exact he.1
      rw [edgeSet_deleteDangling] at hdd
      have hndN : ¬ N.datum.graph.IsDanglingEdge
          ⟨ofContractEdge (f.tree.edgeEquiv s₀), Quotient.mk _ (f.edgePerm s₀ j)⟩ := hdd.2
      have hndl : ¬ N.limit.graph.IsDanglingEdge
          ⟨f.tree.edgeEquiv s₀, Quotient.mk _ (f.edgePerm s₀ j)⟩ := fun hd ↦
        hndN ((hNl.isDanglingEdge_edgeOver_iff hgN _).mpr hd)
      have hnd₀ : ¬ M₀.graph.IsDanglingEdge ⟨s₀, Quotient.mk _ j⟩ := fun hd ↦
        hndl ((f.isDanglingEdge_graphEdge_iff _).mpr hd)
      have hndM : ¬ M.graph.IsDanglingEdge ⟨ofContractEdge s₀, Quotient.mk _ j⟩ := fun hd ↦
        hnd₀ ((hM₀.isDanglingEdge_edgeOver_iff hg _).mp hd)
      have hgM : 2 ≤ M.graph.genus := by
        have h2 := two_le_genus_of_mem_edgeSet_combinatorialType N.datum.connected_graph h.prop
        rwa [← hgN, f.toGraphIso.genus_eq, hg] at h2
      have heM : (⟨ofContractEdge s₀, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          E(M.graph.deleteDangling) := by
        rw [edgeSet_deleteDangling]
        exact ⟨M.mem_edgeSet_graph' _, hndM⟩
      set h₁ : E(combinatorialType M.graph) :=
        ⟨_, chain_mem_edgeSet_combinatorialType M.connected_graph hgM heM⟩
      have hmem₁ : (⟨ofContractEdge s₀, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h₁.val := mem_chain_self heM
      have hl := hf.2 h₁ h s₀ j hmem₁ he
      have hmem' : (⟨ofContractEdge (f'.tree.edgeEquiv s₀), Quotient.mk _ (f'.edgePerm s₀ j)⟩ :
          Σ s : E(N'.tree), Quotient (N'.datum.edgeRel s)) ∈ (ψ.typeEdgeEquiv h).val := by
        rw [← hψs s₀ j hndN]
        exact ⟨_, he, rfl⟩
      have hl' := hf'.2 h₁ (ψ.typeEdgeEquiv h) s₀ j hmem₁ hmem'
      rw [← hl, ← hl']
    -- then the free edge, by counting
    intro h
    by_cases hfr : ∃ e ∈ h.val, e.1 ≠ N.edge
    · exact hnf h hfr
    push Not at hfr
    set e' := ψ.typeEdgeEquiv.trans N'.labelling.source
    set h₂ := e'.symm (N.labelling.source h)
    have hlab : N'.labelling.source (ψ.typeEdgeEquiv h₂) = N.labelling.source h :=
      e'.apply_symm_apply _
    by_cases hfr₂ : ∃ e ∈ h₂.val, e.1 ≠ N.edge
    · have h22 : h₂ = h := N.labelling.source.injective ((hnf h₂ hfr₂).symm.trans hlab)
      obtain ⟨e, he, hne⟩ := hfr₂
      rw [h22] at he
      exact absurd (hfr e he) hne
    · push Not at hfr₂
      rwa [hfree h₂ h hfr₂ hfr] at hlab

/-- Var26 Rem. 4.6: an isomorphism of two compatible members that follows `f' ∘ f⁻¹` on the
contracted tree and on the non-dangling edges over it, and sends the contracted edge to the
contracted edge, makes them the same branch (`DV19.GluingDatum.CompatibleMember.labels_of_iso`). -/
theorem sameBranch_of_iso {N N' : CompatibleMember L M₀}
    (hg : M₀.graph.genus = M.graph.genus) (hgN : N.limit.graph.genus = N.datum.graph.genus)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f)
    (f' : M₀.Iso N'.limit) (hf' : CompatibleVia L N'.labelling f')
    (ψ : N.datum.Iso N'.datum)
    (hψt : ψ.tree.edgeEquiv N.edge = N'.edge)
    (hψc : ∀ s : E(T.contract {t.val}),
      ψ.tree.edgeEquiv (ofContractEdge (f.tree.edgeEquiv s)) =
        ofContractEdge (f'.tree.edgeEquiv s))
    (hψs : ∀ (s : E(T.contract {t.val})) (j : Fin d),
      ¬ N.datum.graph.IsDanglingEdge
          ⟨ofContractEdge (f.tree.edgeEquiv s), Quotient.mk _ (f.edgePerm s j)⟩ →
        ψ.graphEdge ⟨ofContractEdge (f.tree.edgeEquiv s), Quotient.mk _ (f.edgePerm s j)⟩ =
          ⟨ofContractEdge (f'.tree.edgeEquiv s), Quotient.mk _ (f'.edgePerm s j)⟩)
    (hfree : ∀ h₁ h₂ : E(combinatorialType N.datum.graph),
      (∀ e ∈ h₁.val, e.1 = N.edge) → (∀ e ∈ h₂.val, e.1 = N.edge) → h₁ = h₂) :
    N.SameBranch N' :=
  ⟨ψ, labels_of_iso hg hgN f hf f' hf' ψ hψt hψc hψs hfree⟩

/-- At most one edge of `H(M')` lies wholly over the contracted edge `t'`: those that do collapse
in the limit, and `m ≤ |E(H(M'₀))| + 1` (Def. 68). With the genus kept by the limit. -/
theorem free_subsingleton (N : CompatibleMember L M₀)
    (hgN : N.limit.graph.genus = N.datum.graph.genus) (h₁ h₂ : E(combinatorialType N.datum.graph))
    (hh₁ : ∀ e ∈ h₁.val, e.1 = N.edge) (hh₂ : ∀ e ∈ h₂.val, e.1 = N.edge) : h₁ = h₂ := by
  classical
  have hNl : N.limit.IsLimit N.datum := N.compatibleAt.2.1
  have hm : m ≤ Nat.card E(combinatorialType N.limit.graph) + 1 := N.compatibleAt.2.2.2.2.1
  have : Finite E(combinatorialType N.datum.graph) := Finite.of_equiv _ N.labelling.source.symm
  have := Fintype.ofFinite E(combinatorialType N.datum.graph)
  set P : E(combinatorialType N.datum.graph) → Prop :=
    fun H ↦ ∃ e ∈ H.val, e ∉ N.datum.edgesAbove N.edge
  have hc : Nat.card E(combinatorialType N.limit.graph) = Nat.card {H // P H} :=
    hNl.card_edgeSet_combinatorialType hgN
  have hall : Fintype.card E(combinatorialType N.datum.graph) = m := by
    rw [Fintype.card_congr N.labelling.source, Fintype.card_fin]
  have hcompl := Fintype.card_subtype_compl P
  rw [Nat.card_eq_fintype_card (α := {H // P H})] at hc
  have hle : Fintype.card {H // ¬ P H} ≤ 1 := by omega
  have hsub : Subsingleton {H // ¬ P H} := Fintype.card_le_one_iff_subsingleton.mp hle
  have hP : ∀ H : E(combinatorialType N.datum.graph), (∀ e ∈ H.val, e.1 = N.edge) → ¬ P H :=
    fun H hH ⟨e, he, hne⟩ ↦ hne (hH e he)
  exact congrArg Subtype.val (hsub.elim ⟨h₁, hP h₁ hh₁⟩ ⟨h₂, hP h₂ hh₂⟩)

/-- The labels of `H(N)` come from `H(M)`: an edge `h` of `H(N)` through the edge over `f s₀` on
the sheet `f_{s₀} j` has the label of the edge of `H(M)` through the edge over `s₀` on the sheet
`j` (`CompatibleVia`, with the limits keeping the genus). -/
theorem exists_source_eq_of_mem {N : CompatibleMember L M₀}
    (hg : M₀.graph.genus = M.graph.genus) (hgN : N.limit.graph.genus = N.datum.graph.genus)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f)
    (h : E(combinatorialType N.datum.graph)) (s₀ : E(T.contract {t.val})) (j : Fin d)
    (he : (⟨ofContractEdge (f.tree.edgeEquiv s₀), Quotient.mk _ (f.edgePerm s₀ j)⟩ :
      Σ s : E(N.tree), Quotient (N.datum.edgeRel s)) ∈ h.val) :
    ∃ h' : E(combinatorialType M.graph),
      (⟨ofContractEdge s₀, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈ h'.val ∧
        L.source h' = N.labelling.source h := by
  have hM₀ : M₀.IsLimit M := N.compatibleAt.1
  have hNl : N.limit.IsLimit N.datum := N.compatibleAt.2.1
  obtain ⟨e₀, -, hh⟩ := exists_eq_chain_of_mem_edgeSet h.prop
  have hdd : (⟨ofContractEdge (f.tree.edgeEquiv s₀), Quotient.mk _ (f.edgePerm s₀ j)⟩ :
      Σ s : E(N.tree), Quotient (N.datum.edgeRel s)) ∈ E(N.datum.graph.deleteDangling) := by
    rw [hh] at he
    exact he.1
  rw [edgeSet_deleteDangling] at hdd
  have hndl : ¬ N.limit.graph.IsDanglingEdge
      ⟨f.tree.edgeEquiv s₀, Quotient.mk _ (f.edgePerm s₀ j)⟩ := fun hd ↦
    hdd.2 ((hNl.isDanglingEdge_edgeOver_iff hgN _).mpr hd)
  have hnd₀ : ¬ M₀.graph.IsDanglingEdge ⟨s₀, Quotient.mk _ j⟩ := fun hd ↦
    hndl ((f.isDanglingEdge_graphEdge_iff _).mpr hd)
  have hndM : ¬ M.graph.IsDanglingEdge ⟨ofContractEdge s₀, Quotient.mk _ j⟩ := fun hd ↦
    hnd₀ ((hM₀.isDanglingEdge_edgeOver_iff hg _).mp hd)
  have hgM : 2 ≤ M.graph.genus := by
    have h2 := two_le_genus_of_mem_edgeSet_combinatorialType N.datum.connected_graph h.prop
    rwa [← hgN, f.toGraphIso.genus_eq, hg] at h2
  have heM : (⟨ofContractEdge s₀, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
      E(M.graph.deleteDangling) := by
    rw [edgeSet_deleteDangling]
    exact ⟨M.mem_edgeSet_graph' _, hndM⟩
  refine ⟨⟨_, chain_mem_edgeSet_combinatorialType M.connected_graph hgM heM⟩,
    mem_chain_self heM, ?_⟩
  exact hf.2 _ h s₀ j (mem_chain_self heM) he

/-- The edge of `H(N)` with the label of the edge `h₁` of `H(M)` lying above `t` lies above the
contracted edge `t'` of `N`: it is the contracted edge of `H(N)`. -/
theorem fst_eq_edge_of_mem_source_symm {N : CompatibleMember L M₀}
    (hg : M₀.graph.genus = M.graph.genus) (hgN : N.limit.graph.genus = N.datum.graph.genus)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) {h₁ : E(combinatorialType M.graph)}
    (hh₁ : h₁.val ⊆ M.edgesAbove t) {e : Σ s : E(N.tree), Quotient (N.datum.edgeRel s)}
    (he : e ∈ (N.labelling.source.symm (L.source h₁)).val) : e.1 = N.edge := by
  by_contra hne
  obtain ⟨s, c⟩ := e
  have hmem : s.val ∈ E(N.tree.contract {N.edge.val}) := ⟨s.prop, fun h ↦ hne (Subtype.ext h)⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : E(T.contract {t.val}), ofContractEdge (f.tree.edgeEquiv s₀) = s :=
    ⟨f.tree.edgeEquiv.symm ⟨s.val, hmem⟩, by rw [Equiv.apply_symm_apply]; rfl⟩
  subst hs₀
  obtain ⟨k, rfl⟩ := Quotient.exists_rep c
  obtain ⟨j, rfl⟩ := (f.edgePerm s₀).surjective k
  obtain ⟨h', hmem', hl⟩ := exists_source_eq_of_mem hg hgN f hf _ s₀ j he
  rw [Equiv.apply_symm_apply] at hl
  have : h' = h₁ := L.source.injective hl
  subst this
  exact s₀.prop.2 (congrArg Subtype.val (hh₁ hmem' : ofContractEdge s₀ = t))

namespace SameBranchVia

/-- A branch with its identifications carries the labelling: `SameBranchVia` gives `SameBranch`
(`sameBranch_of_iso`, with `free_subsingleton`). -/
theorem sameBranch {N N' : CompatibleMember L M₀} {f : M₀.Iso N.limit} {f' : M₀.Iso N'.limit}
    (hg : M₀.graph.genus = M.graph.genus) (hgN : N.limit.graph.genus = N.datum.graph.genus)
    (hf : CompatibleVia L N.labelling f) (hf' : CompatibleVia L N'.labelling f')
    (h : N.SameBranchVia f N' f') : N.SameBranch N' :=
  let ⟨ψ, h₁, h₂, h₃⟩ := h
  sameBranch_of_iso hg hgN f hf f' hf' ψ h₁ h₂ h₃ (N.free_subsingleton hgN)

/-- The non-dangling edges over the contracted tree correspond through `f`, `f'` when both limits
keep the genus. -/
theorem not_isDanglingEdge_iff {N N' : CompatibleMember L M₀} (f : M₀.Iso N.limit)
    (f' : M₀.Iso N'.limit) (hgN : N.limit.graph.genus = N.datum.graph.genus)
    (hgN' : N'.limit.graph.genus = N'.datum.graph.genus) (s : E(T.contract {t.val})) (j : Fin d) :
    N.datum.graph.IsDanglingEdge
        ⟨ofContractEdge (f.tree.edgeEquiv s), Quotient.mk _ (f.edgePerm s j)⟩ ↔
      N'.datum.graph.IsDanglingEdge
        ⟨ofContractEdge (f'.tree.edgeEquiv s), Quotient.mk _ (f'.edgePerm s j)⟩ := by
  exact (N.compatibleAt.2.1.isDanglingEdge_edgeOver_iff hgN
      ⟨f.tree.edgeEquiv s, Quotient.mk _ (f.edgePerm s j)⟩).trans
    ((f.isDanglingEdge_graphEdge_iff ⟨s, Quotient.mk _ j⟩).trans
      ((f'.isDanglingEdge_graphEdge_iff ⟨s, Quotient.mk _ j⟩).symm.trans
        (N'.compatibleAt.2.1.isDanglingEdge_edgeOver_iff hgN'
          ⟨f'.tree.edgeEquiv s, Quotient.mk _ (f'.edgePerm s j)⟩).symm))

/-- `SameBranchVia` is symmetric (the limits keeping the genus). -/
theorem symm {N N' : CompatibleMember L M₀} {f : M₀.Iso N.limit} {f' : M₀.Iso N'.limit}
    (hgN : N.limit.graph.genus = N.datum.graph.genus)
    (hgN' : N'.limit.graph.genus = N'.datum.graph.genus) (h : N.SameBranchVia f N' f') :
    N'.SameBranchVia f' N f := by
  obtain ⟨ψ, h₁, h₂, h₃⟩ := h
  refine ⟨ψ.symm, ?_, fun s ↦ ?_, fun s j hnd ↦ ?_⟩
  · rw [Iso.symm_tree, Graph.Iso.symm_edgeEquiv, Equiv.symm_apply_eq, h₁]
  · rw [Iso.symm_tree, Graph.Iso.symm_edgeEquiv, Equiv.symm_apply_eq, h₂]
  · rw [← h₃ s j ((not_isDanglingEdge_iff f f' hgN hgN' s j).not.mpr hnd),
      Iso.graphEdge_symm_graphEdge]

/-- `SameBranchVia` is transitive. -/
theorem trans {N N' N'' : CompatibleMember L M₀} {f : M₀.Iso N.limit} {f' : M₀.Iso N'.limit}
    {f'' : M₀.Iso N''.limit} (h : N.SameBranchVia f N' f') (h' : N'.SameBranchVia f' N'' f'') :
    N.SameBranchVia f N'' f'' := by
  obtain ⟨ψ, h₁, h₂, h₃⟩ := h
  obtain ⟨ψ', h₁', h₂', h₃'⟩ := h'
  refine ⟨ψ.trans ψ', ?_, fun s ↦ ?_, fun s j hnd ↦ ?_⟩
  · change (ψ.tree.trans ψ'.tree).edgeEquiv N.edge = _
    rw [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply, h₁, h₁']
  · change (ψ.tree.trans ψ'.tree).edgeEquiv _ = _
    rw [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply, h₂, h₂']
  · have hnd' : ¬ N'.datum.graph.IsDanglingEdge
        ⟨ofContractEdge (f'.tree.edgeEquiv s), Quotient.mk _ (f'.edgePerm s j)⟩ := by
      rw [← h₃ s j hnd, ψ.isDanglingEdge_graphEdge_iff]
      exact hnd
    rw [Iso.graphEdge_trans, h₃ s j hnd, h₃' s j hnd']

end SameBranchVia

end CompatibleMember

end GluingDatum

end DV19
