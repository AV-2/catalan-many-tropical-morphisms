/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Background.ContractType
public import DV19.Background.ChainIso
public import DV19.ForMathlib.Graph.ContractIso
public import DV19.Deformation.NextCone

/-!
# Crossing a wall keeps the identification with `H`

DV19, §5.4. In the walk of the proof of Theorem 2 every member `M ∈ 𝔽𝔻_H` met along the segment
comes with an isomorphism `f : H ≅ H(M)` along which the edge labelling `λ_H` of `M` is a fixed
labelling of `E(H)`. Prop. 75 gives the next member `M'` only with labellings *compatible at
`t_k`* (Def. 68): an isomorphism `M₀ ≅ M'₀` of the limits that carries the labels. When the limit
contracts no edge of `H` (the walk crosses the wall at a point with positive coordinates), the
chains of `G` and `G'` correspond through `G / F ≅ G₀ ≅ G'₀ ≅ G' / F'`, and this gives
`f' : H ≅ H(M')` with the same labels (`DV19.GluingDatum.exists_iso_of_compatibleAt`).

The graph part (`DV19.exists_iso_combinatorialType_of_iso_contract`) uses the certificates of
Background/ChainCert: `H(G) ≅ H(G / S)` sends a chain `c` to `c \ S` when no chain lies inside `S`
(`DV19.exists_iso_combinatorialType_contract`, from `DV19.isChainLabel_contract`), and a
certificate moves along an isomorphism of cores (`DV19.IsChainLabel.exists_of_iso_deleteDangling`).

Not in Mathlib or Tau Ceti (combinatorial types and gluing datums are DV19's).

## Main statements

* `DV19.exists_iso_combinatorialType_contract`,
  `DV19.exists_iso_combinatorialType_of_iso_contract`.
* `DV19.GluingDatum.IsLimit.not_subset_edgesAbove`,
  `DV19.GluingDatum.exists_iso_of_compatibleAt`.
-/

@[expose] public section

open Graph

namespace DV19

variable {α β α' β' α₀ β₀ : Type*} {G : Graph α β} {G' : Graph α' β'} {S : Set β} {S' : Set β'}
  {K : Graph α₀ β₀}

/-- `H(G) ≅ H(G / S)` when contracting `S` keeps the genus and no chain of `G` lies inside `S`:
the chain `c` goes to `c \ S` (`DV19.isChainLabel_contract` with no chain contracted). -/
theorem exists_iso_combinatorialType_contract [Finite V(G)] [Finite E(G)] [G.Loopless]
    [(G.contract S).Loopless] (hG : G.Connected) (hg : 2 ≤ G.genus)
    (hgS : (G.contract S).genus = G.genus) (hS : ∀ c ∈ E(combinatorialType G), ¬ c ⊆ S) :
    ∃ Φ : (combinatorialType G).Iso (combinatorialType (G.contract S)),
      ∀ c, (Φ.edgeEquiv c).val = c.val \ S := by
  have h0 : ∀ e ∈ (∅ : Set (Set β)), e ∉ E(combinatorialType G) :=
    fun _ h ↦ absurd h (Set.notMem_empty _)
  have hZ : ∀ c ∈ E(combinatorialType G), c ∈ (∅ : Set (Set β)) ↔ c ⊆ S := fun c hc ↦
    ⟨fun h ↦ absurd h (Set.notMem_empty _), fun h ↦ absurd h (hS c hc)⟩
  refine ⟨(isoContract h0).trans
    (isChainLabel_contract hG hg hgS hZ (isoContract h0).genus_eq).iso, fun c ↦ ?_⟩
  rw [Iso.trans_edgeEquiv, Equiv.trans_apply, IsChainLabel.iso_edgeEquiv,
    isoContract_edgeEquiv_val]
  exact setOf_chain_eq_sdiff hG (cyclesLeave_of_genus_contract_eq hgS) c.prop

/-- An isomorphism `K ≅ H(G)` moves along an isomorphism `ψ : G / S ≅ G' / S'` of contractions
that keep the genus and contract no chain: there is `K ≅ H(G')` under which an edge of `G` not in
`S`, in the chain of `e`, goes by `ψ` into the chain of `e`. -/
theorem exists_iso_combinatorialType_of_iso_contract [Finite V(G)] [Finite E(G)] [G.Loopless]
    [(G.contract S).Loopless] [Finite V(G')] [Finite E(G')] [G'.Loopless]
    [(G'.contract S').Loopless] (hG : G.Connected) (hg : 2 ≤ G.genus)
    (hgS : (G.contract S).genus = G.genus) (hS : ∀ c ∈ E(combinatorialType G), ¬ c ⊆ S)
    (hG' : G'.Connected) (hgS' : (G'.contract S').genus = G'.genus)
    (hS' : ∀ c ∈ E(combinatorialType G'), ¬ c ⊆ S') (ψ : (G.contract S).Iso (G'.contract S'))
    (ι : K.Iso (combinatorialType G)) :
    ∃ ι' : K.Iso (combinatorialType G'), ∀ e (x : E(G.contract S)),
      x.val ∈ (ι.edgeEquiv e).val → (ψ.edgeEquiv x).val ∈ (ι'.edgeEquiv e).val := by
  classical
  have hg' : 2 ≤ G'.genus := by
    have := ψ.genus_eq
    omega
  obtain ⟨Φ, hΦ⟩ := exists_iso_combinatorialType_contract hG hg hgS hS
  obtain ⟨Φ', hΦ'⟩ := exists_iso_combinatorialType_contract hG' hg' hgS' hS'
  have hGS : (G.contract S).Connected := hG.contract
  obtain ⟨σ₁, lab₁, hc₁, -, hlab₁⟩ := IsChainLabel.exists_of_iso_eq hGS (by omega) (ι.trans Φ)
  have : Nonempty β₀ := by
    obtain ⟨e₀⟩ : Nonempty E(combinatorialType G) := by
      by_contra h
      rw [not_nonempty_iff] at h
      have h0 : E(combinatorialType G).ncard = 0 := by
        rw [Set.isEmpty_coe_sort.mp h, Set.ncard_empty]
      have hV : 0 < V(combinatorialType G).ncard :=
        (Set.ncard_pos (Set.toFinite _)).2 (by
          obtain ⟨x, hx⟩ := nonempty_essentialVertices hG hg
          exact ⟨x, hx⟩)
      have := genus_combinatorialType hG (by omega)
      rw [genus_def] at this
      omega
    exact ⟨(ι.edgeEquiv.symm e₀).val⟩
  have : Nonempty (Quot (G'.ContractLink S')) := by
    obtain ⟨x, -⟩ := hG'.nonempty
    exact ⟨Quot.mk _ x⟩
  obtain ⟨σ₂, lab₂, hc₂, -, hlab₂⟩ := hc₁.exists_of_iso_deleteDangling (ψ.deleteDangling hGS)
  refine ⟨hc₂.iso.trans Φ'.symm, fun e x hx ↦ ?_⟩
  have hxS : x.val ∈ (Φ.edgeEquiv (ι.edgeEquiv e)).val := by
    rw [hΦ]
    refine ⟨hx, ?_⟩
    have : x.val ∈ E(G) \ S := by
      rw [← edgeSet_contract]
      exact x.prop
    exact this.2
  rw [show (Φ.edgeEquiv (ι.edgeEquiv e)) = (ι.trans Φ).edgeEquiv ⟨e.val, e.prop⟩ by
    rw [Iso.trans_edgeEquiv, Equiv.trans_apply], ← hlab₁ e.val e.prop] at hxS
  obtain ⟨hxD, hxl⟩ := hxS
  have hmem : (ψ.edgeEquiv x).val ∈ (hc₂.iso.edgeEquiv e).val := by
    rw [hc₂.iso_edgeEquiv]
    have h1 := hlab₂ x.val hxD
    rw [Iso.deleteDangling_edgeEquiv] at h1
    refine ⟨?_, ?_⟩
    · have := ((ψ.deleteDangling hGS).edgeEquiv ⟨x.val, hxD⟩).prop
      rwa [Iso.deleteDangling_edgeEquiv] at this
    · rw [h1, hxl]
  have hΦ'' := hΦ' (Φ'.symm.edgeEquiv (hc₂.iso.edgeEquiv e))
  rw [Iso.symm_edgeEquiv, Equiv.apply_symm_apply] at hΦ''
  rw [hΦ''] at hmem
  rw [Iso.trans_edgeEquiv, Equiv.trans_apply, Iso.symm_edgeEquiv]
  exact hmem.1

namespace GluingDatum

variable {α β α' β' : Type*} {T : Graph α β} {T' : Graph α' β'} {d : ℕ} [T.Loopless]
  [T'.Loopless] {M : GluingDatum T d} {M' : GluingDatum T' d} {t : E(T)} {t' : E(T')}
  [(T.contract {t.val}).Loopless] [(T'.contract {t'.val}).Loopless]
  {M₀ : GluingDatum (T.contract {t.val}) d} {M'₀ : GluingDatum (T'.contract {t'.val}) d}

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- If the limit keeps the genus and the number of edges of `H`, no chain of `G` lies above
`t`. -/
theorem IsLimit.not_subset_edgesAbove (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    {c : Set (Σ t : E(T), Quotient (M.edgeRel t))} (hc : c ∈ E(combinatorialType M.graph)) :
    ¬ c ⊆ M.edgesAbove t := by
  intro hcF
  have hlt := Finite.card_subtype_lt (p := fun H : E(combinatorialType M.graph) ↦
    ∃ e ∈ H.val, e ∉ M.edgesAbove t) (x := ⟨c, hc⟩) (fun ⟨e, he, heF⟩ ↦ heF (hcF he))
  rw [← h.card_edgeSet_combinatorialType hg] at hlt
  omega

variable {m : ℕ} [Fintype E(T)] [Fintype E(T')] {g : ℤ}

omit [(T.contract {t.val}).Loopless] [(T'.contract {t'.val}).Loopless] in
/-- DV19, §5.4, crossing a wall: if `L` and `L'` are compatible at `t_k` through limits that keep
the genus and the edges of `H`, an isomorphism `f : K ≅ H(M)` along which `L` reads `λ` gives one
`f' : K ≅ H(M')` along which `L'` reads `λ`. The edge `h` of `H(M)` contains an edge of `G` not
above `t`; its image under `G / F ≅ G₀ ≅ G'₀ ≅ G' / F'` lies in `f'(f⁻¹ h)`, and Def. 68 makes
the two labels equal. -/
theorem exists_iso_of_compatibleAt {α₀ β₀ : Type*} {K : Graph α₀ β₀} {L : M.Labelling m m}
    {L' : M'.Labelling m m} (hM : M.IsFD g) (hM' : M'.IsFD g) (hc : CompatibleAt L L' M₀ M'₀)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (lam : E(K) ≃ Fin m) (f : K.Iso (combinatorialType M.graph))
    (hf : ∀ e, L.source (f.edgeEquiv e) = lam e) :
    ∃ f' : K.Iso (combinatorialType M'.graph), ∀ e, L'.source (f'.edgeEquiv e) = lam e := by
  classical
  obtain ⟨h, h', -, -, -, f₀, -, hv⟩ := hc
  have hm : Nat.card E(combinatorialType M.graph) = m := by
    rw [Nat.card_congr L.source, Nat.card_fin]
  have hm' : Nat.card E(combinatorialType M'.graph) = m := by
    rw [Nat.card_congr L'.source, Nat.card_fin]
  have hg' : M'₀.graph.genus = M'.graph.genus := by
    rw [hM'.2.2, ← hM.2.2, ← hg, f₀.toGraphIso.genus_eq]
  have hH' : Nat.card E(combinatorialType M'₀.graph) = m := by
    rw [← Nat.card_congr f₀.typeEdgeEquiv, hH]
  have hg2 : 2 ≤ M.graph.genus := hM.two_le_genus
  have := h.loopless_contract
  have := h'.loopless_contract
  set ψ := h.contractIso.trans (f₀.toGraphIso.trans h'.contractIso.symm) with hψ
  obtain ⟨f', hf'⟩ := exists_iso_combinatorialType_of_iso_contract M.connected_graph hg2
    (h.genus_contract_eq hg) (fun _ hc ↦ h.not_subset_edgesAbove hg (hH.trans hm.symm) hc)
    M'.connected_graph (h'.genus_contract_eq hg')
    (fun _ hc ↦ h'.not_subset_edgesAbove hg' (hH'.trans hm'.symm) hc) ψ f
  refine ⟨f', fun e ↦ ?_⟩
  rw [← hf e]
  -- an edge of `G` in `f e`, not above `t`
  obtain ⟨x, hx, hxF⟩ := Set.not_subset.mp
    (h.not_subset_edgesAbove hg (hH.trans hm.symm) (f.edgeEquiv e).prop)
  have hxE : x ∈ E(M.graph.contract (M.edgesAbove t)) :=
    ⟨M.mem_edgeSet_graph' x, hxF⟩
  obtain ⟨⟨s, q⟩, hsq⟩ := h.exists_edgeOver_eq hxE
  obtain ⟨j, rfl⟩ := Quotient.exists_rep q
  have hψx := hf' e ⟨x, hxE⟩ hx
  have hx' : (ψ.edgeEquiv ⟨x, hxE⟩).val =
      ⟨ofContractEdge (f₀.tree.edgeEquiv s), Quotient.mk _ (f₀.edgePerm s j)⟩ := by
    have h1 : h.contractIso.edgeEquiv ⟨x, hxE⟩ =
        ⟨⟨s, Quotient.mk _ j⟩, by rw [edgeSet_graph]; exact Set.mem_univ _⟩ := by
      rw [IsLimit.contractIso_edgeEquiv, Equiv.symm_apply_eq]
      exact Subtype.ext hsq.symm
    rw [hψ, Iso.trans_edgeEquiv, Equiv.trans_apply, h1, Iso.trans_edgeEquiv, Equiv.trans_apply,
      Iso.symm_edgeEquiv, IsLimit.contractIso_edgeEquiv, Equiv.symm_symm,
      IsLimit.contractEdgeEquiv_val, Iso.toGraphIso_edgeEquiv_apply, Iso.graphEdge_mk]
    rfl
  rw [hx'] at hψx
  rw [← hsq] at hx
  exact (hv _ _ s j hx hψx).symm

end GluingDatum

end DV19
