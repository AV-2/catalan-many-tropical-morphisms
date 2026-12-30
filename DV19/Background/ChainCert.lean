/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Background.ChainLabel

/-!
# Certificates for the combinatorial type

DV19, §1.3. `DV19.IsChainLabel G K σ lab` bundles the hypotheses of
`DV19.isoCombinatorialTypeOfLab`: labels of the edges of `G̃` by the edges of `K`, constant across
divalent vertices, one chain per label, and a bijection `σ` from `V(K)` onto the essential
vertices respecting multiplicities. A certificate gives `K ≅ H(G)` (`DV19.IsChainLabel.iso`), and
an isomorphism `K ≅ H(G)` gives a certificate (`DV19.IsChainLabel.exists_of_iso`). The
constructions of [CD18] (CoolsDraisma/) carry certificates through their steps; every check is
local.

Not in Mathlib or Tau Ceti (combinatorial types are DV19's, Background/CombinatorialType).

## Main statements

* `DV19.IsChainLabel`, `DV19.IsChainLabel.iso`, `DV19.IsChainLabel.exists_of_iso`.
-/

@[expose] public section

open Graph

namespace DV19

variable {α β α₀ β₀ : Type*}

/-- DV19, §1.3, by a certificate: the edges of `G̃` carry labels in `E(K)`, constant across the
divalent vertices of `G̃`, with one chain for each label, and `σ` maps `V(K)` bijectively onto
the essential vertices, the edges of the class of `e` meeting `σ a` as often as `e` meets `a`.
Then `K ≅ H(G)` (`DV19.IsChainLabel.iso`); conversely every isomorphism gives one
(`DV19.IsChainLabel.exists_of_iso`). The hypotheses of `DV19.isoCombinatorialTypeOfLab`, bundled
so that the constructions of [CD18] (CoolsDraisma/) can carry them from step to step. -/
structure IsChainLabel (G : Graph α β) (K : Graph α₀ β₀) (σ : α₀ → α) (lab : β → β₀) :
    Prop where
  /-- Labels are edges of `K`. -/
  mem : ∀ f ∈ E(G.deleteDangling), lab f ∈ E(K)
  /-- Labels are constant across divalent vertices. -/
  step : ∀ f g, ChainStep G f g → lab f = lab g
  /-- Each label class is one chain. -/
  conn : ∀ f ∈ E(G.deleteDangling), ∀ g ∈ E(G.deleteDangling), lab f = lab g →
    Relation.EqvGen (ChainStep G) f g
  /-- `σ` is a bijection onto the essential vertices. -/
  bijOn : Set.BijOn σ V(K) (essentialVertices G)
  /-- Multiplicities: the class of `e` meets `σ a` as often as `e` meets `a`. -/
  mult : ∀ e ∈ E(K), ∀ a ∈ V(K),
    ∑ᶠ f ∈ {f | f ∈ E(G.deleteDangling) ∧ lab f = e}, G.deleteDangling.incMult f (σ a) =
      K.incMult e a

namespace IsChainLabel

variable {G : Graph α β} {K : Graph α₀ β₀} {σ : α₀ → α} {lab : β → β₀}

/-- The isomorphism `K ≅ H(G)` of a certificate. -/
noncomputable def iso [Finite V(G)] [Finite E(G)] (h : IsChainLabel G K σ lab) :
    K.Iso (combinatorialType G) :=
  isoCombinatorialTypeOfLab h.mem h.step h.conn h.bijOn h.mult

theorem iso_edgeEquiv [Finite V(G)] [Finite E(G)] (h : IsChainLabel G K σ lab) (e : E(K)) :
    (h.iso.edgeEquiv e).val = {f | f ∈ E(G.deleteDangling) ∧ lab f = e.val} :=
  rfl

/-- An isomorphism `K ≅ H(G)` gives a certificate: `σ` is the map on vertices and an edge of
`G̃` is labelled by the edge of `K` that goes to its chain. The label class of `e` is the chain
`ι e`. -/
theorem exists_of_iso_eq [Finite V(G)] [Finite E(G)] (hG : G.Connected) (hg : 2 ≤ G.genus)
    (ι : K.Iso (combinatorialType G)) :
    ∃ σ lab, IsChainLabel G K σ lab ∧ (∀ a (ha : a ∈ V(K)), σ a = (ι.vertexEquiv ⟨a, ha⟩).val) ∧
      ∀ e (he : e ∈ E(K)),
        {f | f ∈ E(G.deleteDangling) ∧ lab f = e} = (ι.edgeEquiv ⟨e, he⟩).val := by
  classical
  obtain ⟨x₀, hx₀⟩ := nonempty_essentialVertices hG hg
  obtain ⟨e₀, he₀⟩ : (E(G.deleteDangling)).Nonempty := by
    have h2 := two_le_degree_deleteDangling hG hx₀.1
    obtain ⟨f, hf⟩ := exists_inc_of_degree_ne_zero (G := G.deleteDangling) (x := x₀) (by omega)
    exact ⟨f, hf.edge_mem⟩
  obtain ⟨k₀, -⟩ := ι.edgeEquiv.symm ⟨_, chain_mem_edgeSet_combinatorialType hG hg he₀⟩
  set σ : α₀ → α := fun a ↦ if ha : a ∈ V(K) then (ι.vertexEquiv ⟨a, ha⟩).val else x₀
  set lab : β → β₀ := fun f ↦ if hf : f ∈ E(G.deleteDangling) then
    (ι.edgeEquiv.symm ⟨_, chain_mem_edgeSet_combinatorialType hG hg hf⟩).val else k₀
  have hσ : ∀ a (ha : a ∈ V(K)), σ a = (ι.vertexEquiv ⟨a, ha⟩).val := fun a ha ↦ by
    simp only [σ, ha, ↓reduceDIte]
  have hlab : ∀ f (hf : f ∈ E(G.deleteDangling)),
      lab f = (ι.edgeEquiv.symm ⟨_, chain_mem_edgeSet_combinatorialType hG hg hf⟩).val :=
    fun f hf ↦ by simp only [lab, hf, ↓reduceDIte]
  -- Two edges of `G̃` have the same label iff they have the same chain.
  have hlab_eq : ∀ f (hf : f ∈ E(G.deleteDangling)) g (hg' : g ∈ E(G.deleteDangling)),
      lab f = lab g ↔ chain G f = chain G g := by
    intro f hf g hg'
    rw [hlab f hf, hlab g hg', ← Subtype.ext_iff, ι.edgeEquiv.symm.injective.eq_iff,
      Subtype.mk.injEq]
  have hbij : Set.BijOn σ V(K) (essentialVertices G) := by
    refine ⟨fun a ha ↦ ?_, fun a ha b hb hab ↦ ?_, fun x hx ↦ ?_⟩
    · rw [hσ a ha]
      exact (ι.vertexEquiv ⟨a, ha⟩).prop
    · rw [hσ a ha, hσ b hb] at hab
      exact congrArg Subtype.val (ι.vertexEquiv.injective (Subtype.ext hab))
    · obtain ⟨⟨a, ha⟩, h⟩ := ι.vertexEquiv.surjective ⟨x, hx⟩
      exact ⟨a, ha, by rw [hσ a ha, h]⟩
  -- The class of `e` is the chain `ι e`.
  have hcls : ∀ e (he : e ∈ E(K)),
      {f | f ∈ E(G.deleteDangling) ∧ lab f = e} = (ι.edgeEquiv ⟨e, he⟩).val := by
    intro e he
    ext f
    constructor
    · rintro ⟨hf, hfe⟩
      rw [hlab f hf] at hfe
      have h' : ι.edgeEquiv.symm ⟨_, chain_mem_edgeSet_combinatorialType hG hg hf⟩ =
          ⟨e, he⟩ := Subtype.ext hfe
      rw [Equiv.symm_apply_eq] at h'
      rw [← h']
      exact mem_chain_self hf
    · intro hf
      have hfG : f ∈ E(G.deleteDangling) := mem_edgeSet_deleteDangling_of_mem hf
      refine ⟨hfG, ?_⟩
      have h' : (⟨chain G f, chain_mem_edgeSet_combinatorialType hG hg hfG⟩ :
          E(combinatorialType G)) = ι.edgeEquiv ⟨e, he⟩ :=
        Subtype.ext (val_eq_chain_of_mem hf).symm
      rw [hlab f hfG, h', Equiv.symm_apply_apply]
  refine ⟨σ, lab, ⟨fun f hf ↦ ?_, fun f g hfg ↦ ?_, fun f hf g hg' h ↦ ?_, hbij, ?_⟩, hσ,
    hcls⟩
  · rw [hlab f hf]
    exact Subtype.prop _
  · obtain ⟨x, hx, hf, hg'⟩ := hfg
    exact (hlab_eq f hf.edge_mem g hg'.edge_mem).mpr
      (chain_eq_of_mem (mem_chain_of_inc hx hf hg')).symm
  · have h' := (hlab_eq f hf g hg').mp h
    have hg'' : g ∈ chain G f := h' ▸ mem_chain_self hg'
    exact hg''.2
  · intro e he a ha
    obtain ⟨a', b', hab⟩ := exists_isLink_of_mem_edgeSet he
    have hι := (ι.map_isLink_iff ⟨e, he⟩ ⟨a', hab.left_mem⟩ ⟨b', hab.right_mem⟩).mpr hab
    have hends := hι.2.2.2
    have hfin : (ι.edgeEquiv ⟨e, he⟩).val.Finite :=
      (Set.toFinite E(G)).subset fun f hf ↦
        edgeSet_deleteDangling_subset (mem_edgeSet_deleteDangling_of_mem hf)
    have hess : (essentialVertices G).Finite :=
      (Set.toFinite V(G)).subset fun x hx ↦ vertexSet_deleteDangling_subset hx.1
    rw [hcls e he, finsum_mem_eq_finite_toFinset_sum _ hfin,
      ← count_chainEnds hfin hess (hbij.mapsTo ha), hends, hab.incMult_eq_count,
      ← hσ a' hab.left_mem, ← hσ b' hab.right_mem]
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
    rw [hbij.injOn.eq_iff ha hab.left_mem, hbij.injOn.eq_iff ha hab.right_mem]

/-- An isomorphism `K ≅ H(G)` gives a certificate. -/
theorem exists_of_iso [Finite V(G)] [Finite E(G)] (hG : G.Connected) (hg : 2 ≤ G.genus)
    (ι : K.Iso (combinatorialType G)) : ∃ σ lab, IsChainLabel G K σ lab := by
  obtain ⟨σ, lab, h, -⟩ := exists_of_iso_eq hG hg ι
  exact ⟨σ, lab, h⟩

end IsChainLabel

end DV19
