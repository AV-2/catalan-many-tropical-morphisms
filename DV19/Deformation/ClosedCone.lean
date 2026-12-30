/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Morphism.Tropical
public import DV19.Background.ModuliSpace
public import DV19.Morphism.Cone
public import DV19.Morphism.ConeEntries
public import DV19.Morphism.ContractEdges
public import DV19.Background.ContractType
public import DV19.ForMathlib.LinearAlgebra.ConeClosed
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The closed cone of a DT-morphism

DV19, §5.4: "For a given `ℓ_T` in `ℝ_{≥0}^{E(T)}` contract all the edges of `T` for which
`ℓ_T(e) = 0` to get `M₀`; the pair `(M, ℓ_T)` refers to the tropical morphism `(M₀, ℓ|_{T₀})`.
Denote by `C̄_M` the image under `A_M` of the points `ℓ_T` in `ℝ_{≥0}^{E(T)}` such that the source
of `(M, ℓ_T)` has genus `g`." The source of `(M, ℓ_T)` is `G` with the edges above the zero edges
contracted, so the condition is that this contraction keeps the genus of `G`
(`DV19.DTMorphism.closedCone`). Remark 80: `C̄_M ⊆ C̄_{H(M)}` is closed in the topology that
`ℝ^{E(H(M))}` induces on `C̄_{H(M)}`. Every point of `C̄_M` is the source of a tropical morphism of
degree `deg M` to a tree, up to tropical modification
(`DV19.DTMorphism.hasTreeGonalityLE_of_mem_closedCone`): with `Z` the edges of length zero and
`F` the edges of `G` above them, the contraction `φ₀ : G / F → T / Z`
(`DV19.DTMorphism.contractMorphism`) has the same degree, and with the lengths `ℓ_T|` its source
is, up to tropical modification, `(H(G / F), ℓ_H) ≅ (H(G) / {ℓ_H = 0}, ℓ_H)`
(`DV19.isLengthIso_contract_combinatorialType`).

## Main definitions

* `DV19.DTMorphism.closedCone` (`C̄_φ`, §5.4).

## Main statements

* `DV19.DTMorphism.closedCone_subset`, `DV19.DTMorphism.isClosed_closedCone` (Remark 80): a cycle
  of `H(φ)` of length zero gives one of `G` above the zero edges and conversely
  (Background/ContractType), so inside `C̄_{H(φ)}` the cone `C̄_φ` is `A_φ(ℝ_{≥0}^{E(T)})`, closed
  as a finitely generated cone (ForMathlib/LinearAlgebra/ConeClosed).
* `DV19.DTMorphism.hasTreeGonalityLE_of_mem_closedCone` (§5.4).
-/

@[expose] public section

open Graph

namespace DV19

namespace DTMorphism

variable {α β α' β' : Type} {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless]
  (φ : DTMorphism G T) [Fintype E(T)]

/-- DV19, §5.4. The closed cone `C̄_φ`: the image under `A_φ` of the `ℓ_T ≥ 0` for which
contracting the edges of `G` above the edges of length 0 keeps the genus. -/
def closedCone : Set (E(combinatorialType G) → ℝ) :=
  {ℓH | ∃ ℓT : E(T) → ℝ, (∀ t, 0 ≤ ℓT t) ∧
    (G.contract {e | ∃ he : e ∈ E(G), ℓT (φ.edgeMap ⟨e, he⟩) = 0}).genus = G.genus ∧
    ℓH = φ.edgeLengthMatrix.mulVec ℓT}

variable [Finite V(G)] [Finite E(G)]

omit [Finite V(G)] in
/-- The entries of `A_φ ℓ_T` are nonnegative when `ℓ_T` is. -/
theorem mulVec_edgeLengthMatrix_nonneg {ℓT : E(T) → ℝ} (hℓT0 : ∀ t, 0 ≤ ℓT t)
    (h : E(combinatorialType G)) : 0 ≤ φ.edgeLengthMatrix.mulVec ℓT h := by
  classical
  obtain ⟨e₀, -, he₀⟩ := exists_eq_chain_of_mem_edgeSet h.prop
  have hfin : h.val.Finite := he₀ ▸ (Set.toFinite E(G)).subset (chain_subset_edgeSet _)
  rw [mulVec_edgeLengthMatrix, finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine Finset.sum_nonneg fun e _ ↦ ?_
  split_ifs
  · exact div_nonneg (hℓT0 _) (Nat.cast_nonneg _)
  · exact le_rfl

omit [Finite V(G)] in
/-- For `ℓ_T ≥ 0`, a chain has length zero in `A_φ ℓ_T` iff it lies over edges of length zero. -/
theorem mem_zeroEdges_mulVec_iff {ℓT : E(T) → ℝ} (hℓT0 : ∀ t, 0 ≤ ℓT t)
    {c : Set β} (hc : c ∈ E(combinatorialType G)) :
    c ∈ zeroEdges (combinatorialType G) (φ.edgeLengthMatrix.mulVec ℓT) ↔
      c ⊆ {e | ∃ he : e ∈ E(G), ℓT (φ.edgeMap ⟨e, he⟩) = 0} := by
  classical
  have hnn : ∀ e, 0 ≤ (if he : e ∈ E(G) then ℓT (φ.edgeMap ⟨e, he⟩) / φ.edgeIndex ⟨e, he⟩
      else 0) := fun e ↦ by
    split_ifs
    · exact div_nonneg (hℓT0 _) (Nat.cast_nonneg _)
    · exact le_rfl
  have hfin : c.Finite := by
    obtain ⟨e, -, rfl⟩ := exists_eq_chain_of_mem_edgeSet hc
    exact (Set.toFinite E(G)).subset (chain_subset_edgeSet _)
  rw [mem_zeroEdges_iff (H := combinatorialType G) ⟨c, hc⟩, mulVec_edgeLengthMatrix,
    finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_eq_zero_iff_of_nonneg
      fun e _ ↦ hnn e]
  constructor
  · intro h e he
    have heG : e ∈ E(G) := by
      obtain ⟨e₀, -, rfl⟩ := exists_eq_chain_of_mem_edgeSet hc
      exact chain_subset_edgeSet e₀ he
    have h0 := h e (hfin.mem_toFinset.mpr he)
    simp only [heG, ↓reduceDIte, div_eq_zero_iff, Nat.cast_eq_zero] at h0
    exact ⟨heG, h0.resolve_right (φ.edgeIndex_pos _).ne'⟩
  · intro h e he
    obtain ⟨heG, h0⟩ := h (hfin.mem_toFinset.mp he)
    simp only [heG, ↓reduceDIte, h0, zero_div]

/-- DV19, §5.4: `C̄_φ ⊆ C̄_{H(φ)}`. A cycle of `H(φ)` of length zero would give a cycle of `G`
above edges of length zero (`DV19.genus_contract_combinatorialType_eq`). -/
theorem closedCone_subset (hG : G.Connected) (hg : 2 ≤ G.genus) :
    φ.closedCone ⊆ DV19.closedCone (combinatorialType G) := by
  rintro _ ⟨ℓT, hℓT0, hgF, rfl⟩
  exact ⟨φ.mulVec_edgeLengthMatrix_nonneg hℓT0, genus_contract_combinatorialType_eq hG hg
    (fun c hc ↦ φ.mem_zeroEdges_mulVec_iff hℓT0 hc) hgF⟩

/-- DV19, Remark 80. `C̄_φ` is closed in the topology that `ℝ^{E(H(φ))}` induces on
`C̄_{H(φ)}`. Inside `C̄_{H(φ)}` it is the finitely generated cone `A_φ(ℝ_{≥0}^{E(T)})`: a point of
that cone in `C̄_{H(φ)}` has no cycle of length zero, so neither has `G` above the zero edges
(`DV19.genus_contract_eq_of_genus_contract_combinatorialType`); and finitely generated cones are
closed (`isClosed_cone`). -/
theorem isClosed_closedCone (hG : G.Connected) (hg : 2 ≤ G.genus) :
    IsClosed ((↑) ⁻¹' φ.closedCone : Set (DV19.closedCone (combinatorialType G))) := by
  set K : Set (E(combinatorialType G) → ℝ) := {x | ∃ ℓT : E(T) → ℝ, (∀ t, 0 ≤ ℓT t) ∧
    x = ∑ t, ℓT t • fun h ↦ φ.edgeLengthMatrix h t} with hK
  have hmul : ∀ ℓT : E(T) → ℝ, φ.edgeLengthMatrix.mulVec ℓT =
      ∑ t, ℓT t • fun h ↦ φ.edgeLengthMatrix h t := fun ℓT ↦ by
    ext h
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have heq : ((↑) ⁻¹' φ.closedCone : Set (DV19.closedCone (combinatorialType G))) =
      (↑) ⁻¹' K := by
    ext ⟨y, hy⟩
    simp only [Set.mem_preimage]
    constructor
    · rintro ⟨ℓT, hℓT0, -, rfl⟩
      exact ⟨ℓT, hℓT0, hmul ℓT⟩
    · rintro ⟨ℓT, hℓT0, rfl⟩
      rw [← hmul ℓT] at hy ⊢
      exact ⟨ℓT, hℓT0, genus_contract_eq_of_genus_contract_combinatorialType hG hg
        (fun c hc ↦ φ.mem_zeroEdges_mulVec_iff hℓT0 hc) hy.2, rfl⟩
  rw [heq]
  exact (isClosed_cone _).preimage continuous_subtypeVal

/-- DV19, §5.4. A point `ℓ_H` of `C̄_φ` is realized: the metric graph `(H(φ), ℓ_H)` has tree
gonality at most `deg φ`, through the tropical morphism `(φ₀, ℓ_T|_{T₀})` of the contraction of
the zero edges. (`hℓ'` is `closedCone_subset` applied to `hℓ`; it is needed to name the metric
graph.) -/
theorem hasTreeGonalityLE_of_mem_closedCone [Finite V(T)] (hG : G.Connected) (hT : T.IsTree)
    (hg : 2 ≤ G.genus) {d : ℕ} (hd : φ.HasDegree d) {ℓH : E(combinatorialType G) → ℝ}
    (hℓ : ℓH ∈ φ.closedCone) (hV : V(combinatorialType G).Finite)
    (hE : E(combinatorialType G).Finite) (hℓ' : ℓH ∈ DV19.closedCone (combinatorialType G)) :
    HasTreeGonalityLE (Realization.ofClosedCone (combinatorialType G) hV hE hℓ') d := by
  classical
  obtain ⟨ℓT, hℓT0, hgF, hℓH⟩ := hℓ
  -- the edges of `T` of length zero, and the edges of `G` above them
  set Zt : Set β' := {t | ∃ ht : t ∈ E(T), ℓT ⟨t, ht⟩ = 0} with hZt
  have hF : φ.edgesOver Zt = {e | ∃ he : e ∈ E(G), ℓT (φ.edgeMap ⟨e, he⟩) = 0} := by
    ext e
    simp only [edgesOver, hZt, Set.mem_ofPred_eq]
    exact ⟨fun ⟨he, _, h⟩ ↦ ⟨he, h⟩, fun ⟨he, h⟩ ↦ ⟨he, (φ.edgeMap _).prop, h⟩⟩
  rw [← hF] at hgF
  have hTZ : (T.contract Zt).IsTree := hT.contract Zt
  have : (T.contract Zt).Loopless := hTZ.loopless
  have hgT : (T.contract Zt).genus = T.genus := by
    rw [((isTree_iff_connected_and_genus_eq_zero _).mp hTZ).2,
      ((isTree_iff_connected_and_genus_eq_zero _).mp hT).2]
  have hψd := φ.hasDegree_contractMorphism hgF hgT hG hT.1 (by omega) hd
  -- the tropical morphism `(φ₀, ℓ_T|)` of the contraction
  let τ : TropicalMorphism (G.contract (φ.edgesOver Zt)) (T.contract Zt) :=
    { toDTMorphism := φ.contractMorphism hgF hgT
      targetLength := fun t ↦ if ht : t ∈ E(T) then ℓT ⟨t, ht⟩ else 0
      targetLength_pos := fun t ht ↦ by
        obtain ⟨ht₁, ht₂⟩ := ht
        have ht₁' : t ∈ E(T) := ht₁
        simp only [ht₁', ↓reduceDIte]
        exact lt_of_le_of_ne (hℓT0 _) fun h ↦ ht₂ ⟨ht₁, h.symm⟩ }
  have hVF : V(G.contract (φ.edgesOver Zt)).Finite := Set.toFinite _
  have hEF : E(G.contract (φ.edgesOver Zt)).Finite := Set.toFinite _
  refine ⟨_, _, _, _, G.contract (φ.edgesOver Zt), T.contract Zt, inferInstance, inferInstance, τ,
    hVF, hEF, d, hTZ, Set.toFinite _, Set.toFinite _, le_rfl, hψd, ?_⟩
  -- the source lengths: `ℓ_T(φ(e)) / m_φ(e)`, and `0` on the contracted edges
  have hsL : ∀ e, τ.sourceLength e =
      if he : e ∈ E(G) then ℓT (φ.edgeMap ⟨e, he⟩) / φ.edgeIndex ⟨e, he⟩ else 0 := by
    intro e
    by_cases heF : e ∈ E(G.contract (φ.edgesOver Zt))
    · have he : e ∈ E(G) := heF.1
      rw [τ.sourceLength_of_mem heF]
      simp only [he, ↓reduceDIte]
      have hmem : (φ.edgeMap ⟨e, he⟩).val ∈ E(T) := (φ.edgeMap _).prop
      change (if ht : (φ.edgeMap ⟨e, he⟩).val ∈ E(T) then ℓT ⟨_, ht⟩ else 0) /
        (φ.edgeIndex ⟨e, he⟩ : ℝ) = _
      simp only [hmem, ↓reduceDIte]
    · simp only [TropicalMorphism.sourceLength, heF, ↓reduceDIte]
      by_cases he : e ∈ E(G)
      · simp only [he, ↓reduceDIte]
        have heS : e ∈ φ.edgesOver Zt := by
          by_contra h
          exact heF ⟨he, h⟩
        rw [hF] at heS
        obtain ⟨_, h0⟩ := heS
        rw [h0, zero_div]
      · simp only [he, ↓reduceDIte]
  have hsL0 : ∀ f ∈ φ.edgesOver Zt, τ.sourceLength f = 0 := fun f hf ↦ by
    have hf' : f ∉ E(G.contract (φ.edgesOver Zt)) := fun h ↦ h.2 hf
    simp only [TropicalMorphism.sourceLength, hf', ↓reduceDIte]
  have hlen : ∀ c (hc : c ∈ E(combinatorialType G)),
      chainLength τ.sourceLength c = ℓH ⟨c, hc⟩ := by
    intro c hc
    rw [hℓH, mulVec_edgeLengthMatrix, chainLength]
    exact finsum_mem_congr rfl fun e _ ↦ hsL e
  -- a chain has length zero iff it lies over edges of length zero
  have hZ : ∀ c ∈ E(combinatorialType G),
      c ∈ zeroEdges (combinatorialType G) ℓH ↔ c ⊆ φ.edgesOver Zt := by
    intro c hc
    rw [mem_zeroEdges_iff (H := combinatorialType G) ⟨c, hc⟩, ← hlen c hc, chainLength]
    have hcfin : c.Finite := (Set.toFinite E(G)).subset fun e he ↦ by
      obtain ⟨e₀, -, rfl⟩ := exists_eq_chain_of_mem_edgeSet hc
      exact chain_subset_edgeSet e₀ he
    have hnn : ∀ e, 0 ≤ τ.sourceLength e := fun e ↦ by
      rw [hsL]
      split_ifs
      · exact div_nonneg (hℓT0 _) (Nat.cast_nonneg _)
      · exact le_rfl
    rw [finsum_mem_eq_finite_toFinset_sum _ hcfin,
      Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ hnn e]
    constructor
    · intro h e he
      by_contra heS
      have heG : e ∈ E(G) := by
        obtain ⟨e₀, -, rfl⟩ := exists_eq_chain_of_mem_edgeSet hc
        exact chain_subset_edgeSet e₀ he
      exact (τ.sourceLength_pos ⟨heG, heS⟩).ne' (h e (hcfin.mem_toFinset.mpr he))
    · intro h e he
      exact hsL0 e (h (hcfin.mem_toFinset.mp he))
  have hB3 := isLengthIso_contract_combinatorialType (S := φ.edgesOver Zt)
    (Z := zeroEdges (combinatorialType G) ℓH) hG hg hgF hZ hℓ'.2 τ.sourceLength hsL0
  have hgΓ : 2 ≤ (τ.sourceRealization hVF hEF).genus := by
    change 2 ≤ (G.contract (φ.edgesOver Zt)).genus
    omega
  refine (Realization.tropEquiv_combinatorialType _ hG.contract hgΓ).trans _ _ _
    (.rel _ _ (.isometry (.iso (hB3.symm.trans ⟨Iso.refl _, fun e ↦ ?_⟩))))
  rw [Iso.refl_edgeEquiv]
  obtain ⟨he₁, -⟩ := e.prop
  exact (Realization.length_ofClosedCone (combinatorialType G) hV hE hℓ' ⟨e.val, he₁⟩).trans
    (hlen e.val he₁).symm


end DTMorphism

end DV19
