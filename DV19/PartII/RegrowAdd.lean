/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.Setup

/-!
# Regrown members at a limit that loses an edge of `H`

Var26, §5 (E rows): the members of `P*(M₀)` at a limit `M₀` of `M ∈ 𝔽𝔻_g` that loses one edge
of `H(M)` (`|E(H₀)| + 1 = |E(H)|`) are regrown from `M₀` as in DV19, §6.4
(Constructions/RegrowDatum), but one edge of `H` of the member, the one through the new edge `e₁`
at `A`, lies wholly above the new edge `t₁` of the tree. DV19's member constructor
`DV19.GluingDatum.CompatibleMember.regrowVia` assumes `|E(H₀)| = m` (the trivalent case), and its
count of `E(H)` assumes that every edge of `H` meets an old edge. This file gives the two
replacements:

* `DV19.GluingDatum.CompatibleMember.regrowAdd`: the regrown member, compatible with `L`, with
  `regrowAdd_spec` (in `P*(M₀)`, compatible through `φ` and `isoRegrowLimit`) and
  `side_regrowAdd_some` (its side at `some w₀` is `S`);
* `DV19.GluingDatum.card_edgeSet_combinatorialType_regrowDatum_add_one`: one edge of `H` wholly
  above `t₁` gives `|E(H)| = |E(H₀)| + 1`;
* `DV19.GluingDatum.CompatibleMember.source_eq_of_subset_edgesAbove`: in a member of `P*(M₀)`
  that edge carries the label `λ(h₁)` of the edge `h₁` of `H(M)` that contracts.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

section RegrowAdd

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ M₀' : GluingDatum (T.contract {t.val}) d} {w : Quot (T.ContractLink {t.val})}
  {S : Set β} {hw : w ∈ V(T.contract {t.val})}

/-- Var26, §5, with DV19, §6.4 and Remark 72: a possibly full-dimensional member regrown from a
copy `M₀' ≅ M₀` of a limit that loses one edge of `H(M)` has a labelling compatible with `L`
through `φ` followed by `isoRegrowLimit` (as `DV19.GluingDatum.exists_labelling_regrowDatum_via`,
whose `|E(H₀)| = m` is DV19's case). -/
theorem exists_labelling_regrowDatum_via_of_card_add_one
    [Fintype E((T.contract {t.val}).regrow w S)] (L : M.Labelling m m) (hM : M.IsFD g)
    (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (φ : M₀.Iso M₀') (R : RegrowSetoids M₀' w S hw)
    (hP : (regrowDatum R).IsPossiblyFullDim g) :
    ∃ L' : (regrowDatum R).Labelling m m, CompatibleAt L L' M₀ (M₀'.regrowLimit S hw) ∧
      CompatibleVia L L' (φ.trans (isoRegrowLimit (M₀ := M₀') hw)) := by
  have h3 : Nat.card E(combinatorialType M.graph) = m := by
    simpa using Nat.card_congr L.source
  refine Labelling.exists_compatibleAt_via L h (isLimit_regrowLimit R)
    (φ.trans (isoRegrowLimit hw)) hg ?_ (by omega) ?_
  · rw [hP.2.1]
    have h1 := (φ.trans (isoRegrowLimit (M₀ := M₀') (S := S) hw)).toGraphIso.genus_eq
    rw [h1, hg, hM.2.2]
  · have h1 := hP.2.2.2.2.2.2
    have h2 := (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.2.2.2.2
    omega

/-- Var26, §5: a possibly full-dimensional member regrown from a copy `M₀' ≅ M₀` of a limit that
loses one edge of `H(M)`, as a member compatible with `L` at `t`. -/
noncomputable def CompatibleMember.regrowAdd [Fintype E((T.contract {t.val}).regrow w S)]
    (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (φ : M₀.Iso M₀') (R : RegrowSetoids M₀' w S hw)
    (hP : (regrowDatum R).IsPossiblyFullDim g) : CompatibleMember L M₀ where
  V := Option (Quot (T.ContractLink {t.val}))
  E := Option β
  tree := (T.contract {t.val}).regrow w S
  datum := regrowDatum R
  labelling := (exists_labelling_regrowDatum_via_of_card_add_one L hM h hg hH φ R hP).choose
  edge := regrowNewEdge S hw
  limit := M₀'.regrowLimit S hw
  compatibleAt :=
    (exists_labelling_regrowDatum_via_of_card_add_one L hM h hg hH φ R hP).choose_spec.1

/-- The member `regrowAdd` is in `P*(M₀)`, compatible with `L` through `φ` followed by
`isoRegrowLimit`. -/
theorem CompatibleMember.regrowAdd_spec [Fintype E((T.contract {t.val}).regrow w S)]
    (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (φ : M₀.Iso M₀') (R : RegrowSetoids M₀' w S hw)
    (hP : (regrowDatum R).IsPossiblyFullDim g) :
    (CompatibleMember.regrowAdd L hM h hg hH φ R hP).datum.InPStar g M₀ ∧
      CompatibleVia L (CompatibleMember.regrowAdd L hM h hg hH φ R hP).labelling
        (φ.trans (isoRegrowLimit (M₀ := M₀') hw)) :=
  ⟨⟨hP, regrowNewEdge S hw, M₀'.regrowLimit S hw, isLimit_regrowLimit R,
      ⟨(regrowLimitIso hw).trans φ.symm⟩⟩,
    (exists_labelling_regrowDatum_via_of_card_add_one L hM h hg hH φ R hP).choose_spec.2⟩

/-- The side of `regrowAdd`, through an isomorphism `φ` fixing the edges of the tree, is `S` at
`some w₀` (as `DV19.GluingDatum.side_regrowVia_some`). -/
theorem side_regrowAdd_some [Fintype E((T.contract {t.val}).regrow w S)]
    (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (φ : M₀.Iso M₀') (hφ : ∀ s, φ.tree.edgeEquiv s = s) (R : RegrowSetoids M₀' w S hw)
    (hP : (regrowDatum R).IsPossiblyFullDim g) (s : E(T.contract {t.val})) :
    s ∈ (CompatibleMember.regrowAdd L hM h hg hH φ R hP).side
      (φ.trans (isoRegrowLimit (M₀ := M₀') hw)) ⟨some w, some_mem_vertexSet_regrow.mpr hw⟩ ↔
      (T.contract {t.val}).Inc s.val w ∧ s.val ∈ S := by
  change ((T.contract {t.val}).regrow w S).Inc
    (ofContractEdge ((φ.tree.trans (isoRegrowLimit (M₀ := M₀') (S := S) hw).tree).edgeEquiv
      s)).val (some w) ↔ _
  rw [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply, hφ]
  change ((T.contract {t.val}).regrow w S).Inc
    (ofContractEdge ((contractRegrowIso (S := S) hw).symm.edgeEquiv s)).val (some w) ↔ _
  rw [Graph.Iso.symm_edgeEquiv]
  change ((T.contract {t.val}).regrow w S).Inc (some s.val) (some w) ↔ _
  rw [regrow_inc_some_some]
  exact ⟨fun h ↦ ⟨h.1, h.2 rfl⟩, fun h ↦ ⟨h.1, fun _ ↦ h.2⟩⟩

end RegrowAdd

section Count

variable {α β : Type*} {T₀ : Graph α β} {d : ℕ} {M₀ : GluingDatum T₀ d} {w : α}
  {S : Set β} {hw : w ∈ V(T₀)}

/-- Var26, §5.1: if exactly one edge of `H` of the regrown member lies wholly above the new edge
`t₁` (the chain of `e₁`), then `H` has one edge more than `H(M₀)`: the others are the edges of
`H(M₀)` (`DV19.GluingDatum.IsLimit.card_edgeSet_combinatorialType`). -/
theorem card_edgeSet_combinatorialType_regrowDatum_add_one (R : RegrowSetoids M₀ w S hw)
    (hgen : (regrowDatum R).graph.genus = M₀.graph.genus)
    (h1 : ∃! H : E(combinatorialType (regrowDatum R).graph),
      H.val ⊆ (regrowDatum R).edgesAbove (regrowNewEdge S hw)) :
    Nat.card E(combinatorialType (regrowDatum R).graph) =
      Nat.card E(combinatorialType M₀.graph) + 1 := by
  classical
  have : (T₀.regrow w S).Loopless := (regrowDatum R).isTree.loopless
  have : ((T₀.regrow w S).contract {(regrowNewEdge S hw).val}).Loopless :=
    (M₀.regrowLimit S hw).isTree.loopless
  have hgL : (M₀.regrowLimit S hw).graph.genus = (regrowDatum R).graph.genus :=
    ((regrowLimitIso (M₀ := M₀) (S := S) hw).toGraphIso.genus_eq).symm.trans hgen.symm
  rw [← Nat.card_congr (regrowLimitIso (M₀ := M₀) (S := S) hw).typeEdgeEquiv,
    (isLimit_regrowLimit R).card_edgeSet_combinatorialType hgL]
  have : Finite E((regrowDatum R).graph) := by
    have := (regrowDatum R).finite_edgeSet.to_subtype
    rw [edgeSet_graph]; infer_instance
  have : Finite V((regrowDatum R).graph) := by
    have := (regrowDatum R).finite_vertexSet.to_subtype
    rw [vertexSet_graph]; infer_instance
  have := Fintype.ofFinite E(combinatorialType (regrowDatum R).graph)
  set P : E(combinatorialType (regrowDatum R).graph) → Prop :=
    fun H ↦ ∃ e ∈ H.val, e ∉ (regrowDatum R).edgesAbove (regrowNewEdge S hw)
  have hcompl := Fintype.card_subtype_compl P
  have hle := Fintype.card_subtype_le P
  have h1' : Fintype.card {H // ¬ P H} = 1 := by
    obtain ⟨H₁, hH₁, hu⟩ := h1
    refine Fintype.card_eq_one_iff.mpr ⟨⟨H₁, fun ⟨e, he, hne⟩ ↦ hne (hH₁ he)⟩, ?_⟩
    rintro ⟨H, hH⟩
    exact Subtype.ext (hu H fun e he ↦ by_contra fun hne ↦ hH ⟨e, he, hne⟩)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := {H // P H})]
  omega

end Count

section Label

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  {g : ℤ} {m : ℕ} {M : GluingDatum T d} {M₀ : GluingDatum (T.contract {t.val}) d}
  {L : M.Labelling m m}

/-- Var26, §5 and Def. 68: in a member `N` of `P*(M₀)`, compatible with `L`, an edge of `H(N)`
lying wholly above the contracted edge `t'` has the label `λ(h₁)` of the edge `h₁` of `H(M)` that
contracts. (Exactly one edge of `H(N)` lies above `t'`, `existsUnique_subset_edgesAbove` for `N`,
and the edge labelled `λ(h₁)` is one, `fst_eq_edge_of_mem_source_symm`.) -/
theorem CompatibleMember.source_eq_of_subset_edgesAbove (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) {h₁ : E(combinatorialType M.graph)}
    (hh₁ : h₁.val ⊆ M.edgesAbove t) {H : E(combinatorialType N.datum.graph)}
    (hH₁ : H.val ⊆ N.datum.edgesAbove N.edge) :
    N.labelling.source H = L.source h₁ := by
  obtain ⟨f, hf⟩ := N.compatibleAt.2.2.2.2.2
  have hgN := N.genus_limit_eq hM hg hN f
  -- The edge of `H(N)` labelled `λ(h₁)` lies above `t'`.
  have hsub : (N.labelling.source.symm (L.source h₁)).val ⊆ N.datum.edgesAbove N.edge :=
    fun e he ↦ fst_eq_edge_of_mem_source_symm hg hgN f hf hh₁ he
  -- Exactly one edge of `H(N)` lies above `t'`.
  have hPM := (InCStar.inPStar ⟨hM, t, M₀, N.compatibleAt.1, ⟨Iso.refl M₀⟩⟩).1
  have h1 := hPM.2.2.2.2.2.2
  have h2 := hN.1.2.2.2.2.2.2
  have h3 : Nat.card E(combinatorialType N.limit.graph) =
      Nat.card E(combinatorialType M₀.graph) := (Nat.card_congr f.typeEdgeEquiv).symm
  have hHN : Nat.card E(combinatorialType N.limit.graph) + 1 =
      Nat.card E(combinatorialType N.datum.graph) := by omega
  obtain ⟨H₁, -, hu⟩ := IsLimit.existsUnique_subset_edgesAbove N.compatibleAt.2.1 hgN hHN
  rw [hu H hH₁, ← hu _ hsub, Equiv.apply_symm_apply]

end Label

end GluingDatum

end DV19
