/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Morphism.TypeExists
public import DV19.Background.ContractType
public import DV19.ForMathlib.Graph.ContractIso

/-!
# The combinatorial type of a DT-morphism keeps `H(G)`

DV19, §2.5: the combinatorial type `φ₀ : G₀ → T₀` of a DT-morphism `φ : G → T` to a tree
(`DV19.DTMorphism.exists_isCombinatorialType`, Morphism/TypeExists) also has the combinatorial type
of the source: `H(G₀) ≅ H(G)` (`DV19.DTMorphism.exists_isCombinatorialType_iso`). Deleting the
dangling fibres keeps `G̃`; contracting the edges above `t₂` at a divalent target vertex of
change `0` contracts no whole chain (`DV19.DTMorphism.ZeroChange.not_subset_F`), so
`H(G / F) ≅ H(G)` by Background/ContractType. This is what turns the morphism of [CD18]'s
theorem (Thm 33) into a member of `𝔽𝔻_H` (DV19, §5.4).

## Main statements

* `DV19.DTMorphism.ZeroChange.nonempty_iso_combinatorialType`,
  `DV19.DTMorphism.exists_isCombinatorialType_iso`.
-/

@[expose] public section

open Graph

universe u v u' v'

namespace DV19

namespace DTMorphism

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'} {G : Graph α β}
  {T : Graph α' β'} [G.Loopless] [T.Loopless] {φ : DTMorphism G T}

namespace ZeroChange

variable (D : φ.ZeroChange) [Finite V(G)] [Finite E(G)] [Finite E(T)]

/-- No chain of `G` lies inside the edges above `t₂`: at its end `A` above `v`, a chain through an
edge above `t₂` goes on along the other edge of `G̃` at `A`, and `A` has only one edge above
`t₂`. -/
theorem not_subset_F (hG : G.Connected) {c : Set β} (hc : c ∈ E(combinatorialType G)) :
    ¬ c ⊆ D.F := by
  intro hcF
  obtain ⟨f, hf, rfl⟩ := exists_eq_chain_of_mem_edgeSet hc
  obtain ⟨hfE, hft⟩ := hcF (mem_chain_self hf)
  obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet hfE
  have hDL : G.deleteDangling.Loopless := Loopless.anti deleteDangling_le
  have hnd : ¬ G.IsDanglingEdge f := by
    rw [edgeSet_deleteDangling] at hf
    exact hf.2
  -- the end `A` of `f` above `v`
  obtain ⟨A, hAf, hAv⟩ : ∃ A : V(G), G.Inc f A.val ∧ φ.vertexMap A = D.v := by
    rcases D.ends_of_mem_F ⟨hfE, hft⟩ hxy with ⟨⟨hx, hxv⟩, -⟩ | ⟨-, ⟨hy, hyv⟩⟩
    · exact ⟨⟨x, hx⟩, hxy.inc_left, hxv⟩
    · exact ⟨⟨y, hy⟩, hxy.inc_right, hyv⟩
  have hAfK : G.deleteDangling.Inc f A.val := hAf.deleteDangling hnd
  have hdeg : G.deleteDangling.degree A.val = 2 := by
    have h1 := two_le_degree_deleteDangling hG hAfK.vertex_mem
    have h2 := degree_le_of_le (deleteDangling_le (G := G)) A.val
    have h3 := D.degree_eq_two hAv
    omega
  rcases exists_of_degree_eq_two hdeg with ⟨a, ha, -⟩ | ⟨a, b, hab, -, hinc⟩
  · exact G.deleteDangling.not_isLoopAt a A.val ha
  -- the other edge `f'` of `G̃` at `A`
  obtain ⟨f', hf'A, hf'f⟩ : ∃ f', G.deleteDangling.Inc f' A.val ∧ f' ≠ f := by
    rcases (hinc f).mp hAfK with rfl | rfl
    · exact ⟨b, (hinc b).mpr (.inr rfl), hab.symm⟩
    · exact ⟨a, (hinc a).mpr (.inl rfl), hab⟩
  obtain ⟨hf'E, hf't⟩ := hcF (mem_chain_of_inc hdeg hAfK hf'A)
  have hu := (D.existsUnique_inc hAv ((D.inc_iff D.t₂).mpr (.inr rfl))).unique
    (y₁ := ⟨f, hfE⟩) (y₂ := ⟨f', hf'E⟩) ⟨hAf, hft⟩ ⟨(deleteDangling_inc_iff.mp hf'A).1, hf't⟩
  exact hf'f (congrArg Subtype.val hu).symm

/-- Contracting the edges above `t₂` keeps the combinatorial type: no chain lies inside them
(`not_subset_F`), so `H(G / F) ≅ H(G) / ∅ ≅ H(G)` (`DV19.isChainLabel_contract`). -/
theorem nonempty_iso_combinatorialType (hG : G.Connected) (hg : 2 ≤ G.genus) :
    Nonempty ((combinatorialType (G.contract D.F)).Iso (combinatorialType G)) := by
  have := D.loopless_source
  have hZ : ∀ c ∈ E(combinatorialType G), c ∈ (∅ : Set (Set β)) ↔ c ⊆ D.F := fun c hc ↦
    ⟨fun h ↦ absurd h (Set.notMem_empty c), fun h ↦ absurd h (D.not_subset_F hG hc)⟩
  have hι : (combinatorialType G).Iso ((combinatorialType G).contract ∅) :=
    isoContract fun _ h ↦ absurd h (Set.notMem_empty _)
  have hgZ : ((combinatorialType G).contract ∅).genus = (combinatorialType G).genus :=
    hι.genus_eq
  exact ⟨((isChainLabel_contract hG hg D.genus_eq hZ hgZ).iso.symm).trans hι.symm⟩

end ZeroChange

variable (φ)

/-- Step (b) with the combinatorial type: deleting the dangling fibres keeps `G̃`, hence `H(G)`. -/
theorem exists_restrict_of_isDanglingEdgeFibre_eq [Finite V(G)] [Finite E(G)] [Fintype E(T)]
    (hG : G.Connected) (hT : T.IsTree) (hg : 2 ≤ G.genus) {d : ℕ} (hd : φ.HasDegree d)
    {t : E(T)} (ht : φ.IsDanglingEdgeFibre t) :
    ∃ (G₀ : Graph α β) (T₀ : Graph α' β') (_ : G₀.Loopless) (_ : T₀.Loopless)
      (φ₀ : DTMorphism G₀ T₀) (_ : Fintype E(T₀)), G₀ ≤ G ∧ E(T₀).ncard < E(T).ncard ∧
      G₀.Connected ∧ T₀.IsTree ∧ G₀.genus = G.genus ∧ φ₀.dimCone = φ.dimCone ∧
      (∃ k ≤ d, φ₀.HasDegree k) ∧ combinatorialType G₀ = combinatorialType G := by
  classical
  obtain ⟨x₀, hx₀, hnx₀⟩ := exists_not_isDanglingVertex hG (by omega)
  have hx₀K : x₀ ∈ V(G.deleteDangling) := by
    rw [vertexSet_deleteDangling]
    exact ⟨hx₀, hnx₀⟩
  have : Fintype E(φ.nonDanglingTarget) := Fintype.ofFinite _
  refine ⟨φ.coreComponent x₀, φ.nonDanglingTarget, inferInstance, inferInstance,
    φ.restrictCore hx₀K, this, coreComponent_le, ?_, connected_coreComponent hx₀,
    isTree_nonDanglingTarget hG (by omega) hT hx₀K, genus_coreComponent hG (by omega) hx₀K,
    dimCone_restrictCore hG hg hx₀K, exists_hasDegree_restrictCore hG (by omega) hT hx₀K hd,
    combinatorialType_congr (deleteDangling_coreComponent hG (by omega) hx₀K).1⟩
  rw [edgeSet_nonDanglingTarget]
  refine Set.ncard_lt_ncard ⟨fun s hs ↦ hs.1, fun h ↦ ?_⟩ (Set.toFinite _)
  obtain ⟨_, hnd⟩ := h t.prop
  exact hnd ht

/-- Step (c) with the combinatorial type: the contraction at a divalent vertex of change `0`
keeps `H(G)` up to isomorphism. -/
theorem exists_contract_of_change_eq_zero_iso [Finite V(G)] [Finite E(G)] [Fintype E(T)]
    (hG : G.Connected) (hT : T.IsTree) (hg : 2 ≤ G.genus) {d : ℕ} (hd : φ.HasDegree d)
    {v : V(T)} (hv : T.degree v.val = 2) (hch : φ.change v < 1) :
    ∃ (α₁ : Type u) (α₁' : Type u') (G₁ : Graph α₁ β) (T₁ : Graph α₁' β') (_ : G₁.Loopless)
      (_ : T₁.Loopless) (φ₁ : DTMorphism G₁ T₁) (_ : Finite V(G₁)) (_ : Finite E(G₁))
      (_ : Fintype E(T₁)), E(T₁).ncard < E(T).ncard ∧ G₁.Connected ∧ T₁.IsTree ∧
      G₁.genus = G.genus ∧ φ₁.dimCone = φ.dimCone ∧ φ₁.HasDegree d ∧
      Nonempty ((combinatorialType G₁).Iso (combinatorialType G)) := by
  classical
  have : Finite V(T) := (φ.finite_vertexSet_of_hasDegree hG.nonempty hd).to_subtype
  have hch0 : φ.change v = 0 := by
    have : 0 ≤ φ.change v := finsum_nonneg fun A ↦ finsum_nonneg fun _ ↦ φ.r_nonneg A
    omega
  obtain ⟨t₁, t₂, hne, h12⟩ := exists_inc_iff_of_degree_eq_two hv
  obtain ⟨u, hu⟩ := (h12 t₁).mpr (.inl rfl)
  obtain ⟨w, hw⟩ := (h12 t₂).mpr (.inr rfl)
  have huw : u ≠ w := fun h ↦ hne (Subtype.ext (hT.2.eq_of_isLink (h ▸ hw) hu))
  let D : φ.ZeroChange := ⟨v, t₁, t₂, u, w, hv, hch0, hne, h12, hu, hw, huw⟩
  have iE : Fintype E(T.contract {D.t₂.val}) := Fintype.ofFinite _
  have := D.loopless_target
  have := D.loopless_source
  exact ⟨_, _, G.contract D.F, T.contract {D.t₂.val}, inferInstance, inferInstance, D.morphism,
    inferInstance, inferInstance, iE, D.ncard_edgeSet_lt, hG.contract,
    hT.contract_singleton _, D.genus_eq, D.dimCone_morphism hG hg, D.hasDegree hT hd,
    D.nonempty_iso_combinatorialType hG hg⟩

/-- The statement of `exists_isCombinatorialType_iso`, for the induction on `|E(T)|`. -/
private def TypeIsoStatement (n : ℕ) : Prop :=
  ∀ (α : Type u) (β : Type v) (α' : Type u') (β' : Type v') (G : Graph α β) (T : Graph α' β')
    (_ : G.Loopless) (_ : T.Loopless) (φ : DTMorphism G T) (_ : Finite V(G)) (_ : Finite E(G))
    (_ : Fintype E(T)), E(T).ncard = n → G.Connected → T.IsTree → ∀ d : ℕ, φ.HasDegree d →
    2 ≤ G.genus →
    ∃ (α₁ : Type u) (β₁ : Type v) (α₁' : Type u') (β₁' : Type v') (G₀ : Graph α₁ β₁)
      (T₀ : Graph α₁' β₁') (_ : G₀.Loopless) (_ : T₀.Loopless) (φ₀ : DTMorphism G₀ T₀)
      (_ : Finite V(G₀)) (_ : Finite E(G₀)) (_ : Fintype E(T₀)), G₀.Connected ∧
      φ₀.IsCombinatorialType ∧ T₀.IsTree ∧ G₀.genus = G.genus ∧ φ₀.dimCone = φ.dimCone ∧
      (∃ k ≤ d, φ₀.HasDegree k) ∧ Nonempty ((combinatorialType G₀).Iso (combinatorialType G))

private theorem typeIsoStatement (n : ℕ) : TypeIsoStatement.{u, v, u', v'} n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro α β α' β' G T iG iT φ iV iE iE' hn hG hT d hd hg
  by_cases hc : φ.IsCombinatorialType
  · exact ⟨α, β, α', β', G, T, iG, iT, φ, iV, iE, iE', hG, hc, hT, rfl, rfl, ⟨d, le_rfl, hd⟩,
      ⟨Iso.refl _⟩⟩
  rcases φ.exists_of_not_isCombinatorialType hG hT.connected (by omega) hc with
    ⟨t, ht⟩ | ⟨v, hv, hch⟩
  · obtain ⟨G₀, T₀, iG₀, iT₀, φ₀, iE₀, hle, hlt, hG₀, hT₀, hgG₀, hdim, ⟨k, hk, hdk⟩, hH⟩ :=
      φ.exists_restrict_of_isDanglingEdgeFibre_eq hG hT hg hd ht
    have iV₀ : Finite V(G₀) := Finite.Set.subset V(G) hle.vertexSet_mono
    have iE₀' : Finite E(G₀) := Finite.Set.subset E(G) hle.edgeSet_mono
    obtain ⟨α₁, β₁, α₁', β₁', G₂, T₂, i₁, i₂, φ₂, i₃, i₄, i₅, h₁, h₂, h₃, h₄, h₅,
      ⟨k', hk', h₆⟩, ⟨ι⟩⟩ :=
      ih _ (hn ▸ hlt) α β α' β' G₀ T₀ iG₀ iT₀ φ₀ iV₀ iE₀' iE₀ rfl hG₀ hT₀ k hdk (hgG₀ ▸ hg)
    exact ⟨α₁, β₁, α₁', β₁', G₂, T₂, i₁, i₂, φ₂, i₃, i₄, i₅, h₁, h₂, h₃, h₄.trans hgG₀,
      h₅.trans hdim, ⟨k', hk'.trans hk, h₆⟩, ⟨hH ▸ ι⟩⟩
  · obtain ⟨α₁, α₁', G₁, T₁, iG₁, iT₁, φ₁, iV₁, iE₁, iE₁', hlt, hG₁, hT₁, hg₁, hdim, hd₁, ⟨ι₁⟩⟩ :=
      φ.exists_contract_of_change_eq_zero_iso hG hT hg hd hv hch
    obtain ⟨α₂, β₂, α₂', β₂', G₂, T₂, i₁, i₂, φ₂, i₃, i₄, i₅, h₁, h₂, h₃, h₄, h₅,
      ⟨k', hk', h₆⟩, ⟨ι⟩⟩ :=
      ih _ (hn ▸ hlt) α₁ β α₁' β' G₁ T₁ iG₁ iT₁ φ₁ iV₁ iE₁ iE₁' rfl hG₁ hT₁ d hd₁ (hg₁ ▸ hg)
    exact ⟨α₂, β₂, α₂', β₂', G₂, T₂, i₁, i₂, φ₂, i₃, i₄, i₅, h₁, h₂, h₃, h₄.trans hg₁,
      h₅.trans hdim, ⟨k', hk', h₆⟩, ⟨ι.trans ι₁⟩⟩

/-- DV19, §2.5: the combinatorial type of a DT-morphism to a tree exists, with the same cone
dimension, a degree at most `d`, and the same combinatorial type `H(G)` of the source, up to
isomorphism. (`exists_isCombinatorialType` without the last conclusion.) -/
theorem exists_isCombinatorialType_iso [Finite V(G)] [Finite E(G)] [Fintype E(T)]
    (hG : G.Connected) (hT : T.IsTree) {d : ℕ} (hd : φ.HasDegree d) (hg : 2 ≤ G.genus) :
    ∃ (α₁ : Type u) (β₁ : Type v) (α₁' : Type u') (β₁' : Type v') (G₀ : Graph α₁ β₁)
      (T₀ : Graph α₁' β₁') (_ : G₀.Loopless) (_ : T₀.Loopless) (φ₀ : DTMorphism G₀ T₀)
      (_ : Finite V(G₀)) (_ : Finite E(G₀)) (_ : Fintype E(T₀)), G₀.Connected ∧
      φ₀.IsCombinatorialType ∧ T₀.IsTree ∧ G₀.genus = G.genus ∧ φ₀.dimCone = φ.dimCone ∧
      (∃ k ≤ d, φ₀.HasDegree k) ∧ Nonempty ((combinatorialType G₀).Iso (combinatorialType G)) :=
  typeIsoStatement.{u, v, u', v'} E(T).ncard α β α' β' G T inferInstance inferInstance φ
    inferInstance inferInstance inferInstance rfl hG hT d hd hg

end DTMorphism

end DV19
