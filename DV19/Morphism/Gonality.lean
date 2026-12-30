/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Morphism.Tropical
public import DV19.Morphism.Dimension
public import DV19.Morphism.Smoothing

/-!
# Tree gonality: the dimension bound and the main theorem

DV19, Corollary 32: "Let `g`, `d` be positive integers. The locus of metric graphs in `M_g^trop`
with tree gonality at most `d` has dimension at most `min(2g + 2d - 5, 3g - 3)`." Its proof: such
a metric graph lies in the cone `C_φ` of the combinatorial type `φ : G → T` of a tropical morphism
of degree at most `d` to a tree; `dim C_φ ≤ min(2g + 2d - 5, 3g - 3)`; and `|E(T)|` and
`|E(G)| ≤ d · |E(T)|` are bounded, so there are finitely many such `φ`. As `M_g^trop` is not built
as a space (decision 1), we state this content: every such metric graph is the source of a
tropical morphism whose model is a combinatorial type of bounded size, with a cone of dimension
at most `min(2g + 2d - 5, 3g - 3)`. The paper also writes `|E(T)| ≤ 3g - 3`; the finiteness
argument needs only `|E(T)| ≤ 2g + 2d - 5`, which is what we state.

DV19, Theorem 2: "If `𝐆` is a metric graph of genus `g`, then its tree gonality is at most
`⌈g/2⌉ + 1`." In `ℕ`, `⌈g/2⌉ = (g + 1) / 2`. Metric graphs are connected.

## Main statements

* `DV19.Realization.exists_combinatorialType_of_hasTreeGonalityLE` (Corollary 32): the
  combinatorial type `σ` of the given morphism (Def. 21, Morphism/Modification and Smoothing);
  `|E(T)| ≤ 2g + 2k - 5` by Prop. 29 and Lemma 27, `|E(G)| ≤ k |E(T)|`
  (`DV19.DTMorphism.ncard_edgeSet_le_mul`), and `dim C_σ` by Cor. 30 and
  `rk A_σ ≤ |E(H)| ≤ 3g - 3` (`DV19.ncard_edgeSet_combinatorialType_le`).
* Theorem 2 itself (`DV19.Realization.hasTreeGonalityLE_genus`, `.treeGonality_le_genus`) is proved
  in DV19/Main from its cases.
-/

@[expose] public section

open Graph

namespace DV19

/-- DV19, §1.3 and proof of Corollary 32: the combinatorial type of a connected graph of genus
`g ≥ 2` has at most `3g - 3` edges. Its valencies are at least 3
(`DV19.three_le_degree_combinatorialType`) and its genus is `g`
(`DV19.genus_combinatorialType`), so `3 |V(H)| ≤ 2 |E(H)| = 2 (|V(H)| + g - 1)`. -/
theorem ncard_edgeSet_combinatorialType_le {α β : Type*} {G : Graph α β} [Finite V(G)]
    [Finite E(G)] (hG : G.Connected) (hg : 2 ≤ G.genus) :
    (E(combinatorialType G).ncard : ℤ) ≤ 3 * G.genus - 3 := by
  have hsum := sum_toFinset_degree (G := combinatorialType G)
  have h3 : 3 * V(combinatorialType G).ncard ≤ 2 * E(combinatorialType G).ncard := by
    rw [← hsum, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    calc 3 * (Set.toFinite V(combinatorialType G)).toFinset.card =
          ∑ x ∈ (Set.toFinite V(combinatorialType G)).toFinset, 3 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun x hx ↦
          three_le_degree_combinatorialType hG hg ((Set.Finite.mem_toFinset _).mp hx)
  have hgH := genus_combinatorialType hG (by omega)
  rw [genus_def] at hgH
  omega

namespace DTMorphism

variable {α β α' β' : Type*} {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless]
  (φ : DTMorphism G T)

/-- DV19, proof of Corollary 32: `|E(G)| ≤ d · |E(T)|`. Above an edge `t` of `T` the indices of
the edges add up to the degree (`DV19.DTMorphism.degreeAt_eq_finsum_edgeIndex`), and each is at
least 1. -/
theorem ncard_edgeSet_le_mul [Finite V(G)] [Finite E(G)] [Finite E(T)] {d : ℕ}
    (hd : φ.HasDegree d) : E(G).ncard ≤ d * E(T).ncard := by
  classical
  have := Fintype.ofFinite E(G)
  have := Fintype.ofFinite E(T)
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := φ.edgeMap) (t := Finset.univ) fun _ _ ↦
      Finset.mem_univ _, mul_comm d, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  obtain ⟨v, w, hvw⟩ := exists_isLink_of_mem_edgeSet t.prop
  have hdeg := φ.degreeAt_eq_finsum_edgeIndex (v := ⟨v, hvw.left_mem⟩) (w := ⟨w, hvw.right_mem⟩) hvw
  rw [hd, finsum_cond_eq_sum_of_cond_iff _ (t := {e : E(G) | φ.edgeMap e = t}) (by simp)]
    at hdeg
  rw [hdeg]
  calc (Finset.univ.filter fun e ↦ φ.edgeMap e = t).card =
        ∑ e ∈ Finset.univ.filter (fun e ↦ φ.edgeMap e = t), 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun e _ ↦ φ.edgeIndex_pos e

end DTMorphism

namespace Realization

/-- DV19, Corollary 32, as the statement its proof gives. If `Γ` (connected, of genus `g ≥ 2`) has
tree gonality at most `d`, it is the source, up to isometry and tropical modification, of a
tropical morphism of some degree `k ≤ d` to a finite tree whose model is a combinatorial type with
`|E(T)| ≤ 2g + 2k - 5` and `|E(G)| ≤ k · |E(T)|`, and whose cone has dimension at most
`min(2g + 2d - 5, 3g - 3)`. -/
theorem exists_combinatorialType_of_hasTreeGonalityLE (Γ : Realization) (hΓ : Γ.graph.Connected)
    (hg : 2 ≤ Γ.genus) {d : ℕ} (hd : HasTreeGonalityLE Γ d) :
    ∃ (α β α' β' : Type) (G : Graph α β) (T : Graph α' β') (_ : G.Loopless) (_ : T.Loopless)
      (τ : TropicalMorphism G T) (hV : V(G).Finite) (hE : E(G).Finite) (_ : Fintype E(T))
      (k : ℕ), T.IsTree ∧ V(T).Finite ∧ k ≤ d ∧ τ.HasDegree k ∧ τ.IsCombinatorialType ∧
      (E(T).ncard : ℤ) ≤ 2 * Γ.genus + 2 * k - 5 ∧ E(G).ncard ≤ k * E(T).ncard ∧
      (τ.dimCone : ℤ) ≤ min (2 * Γ.genus + 2 * d - 5) (3 * Γ.genus - 3) ∧
      (τ.sourceRealization hV hE).TropEquiv Γ := by
  obtain ⟨α, β, α', β', G, T, _, _, τ, hV, hE, k, hT, hVT, hET, hkd, hk, hΓτ⟩ := hd
  have : Finite V(G) := hV.to_subtype
  have : Finite E(G) := hE.to_subtype
  obtain ⟨hcG, hgG⟩ := hΓτ.connected_iff_and_genus_eq
  have hG : G.Connected := hcG.mpr hΓ
  have hgG' : Γ.genus = G.genus := hgG
  -- the combinatorial type `σ` of `τ`
  obtain ⟨σ, hσ⟩ := MorphismRealization.exists_isCombinatorialTypeOf
    (τ.toMorphismRealization hV hE hVT hET) hG hT (show 1 ≤ G.genus by omega)
  have hσct := hσ.isCombinatorialType hG
  have hσT := hσ.isTree hG hT
  obtain ⟨k', hk'k, hσk⟩ := hσ.exists_hasDegree_le hG hk
  have hσΓ : σ.sourceRealization.TropEquiv Γ :=
    (hσ.tropEquiv hG).sourceRealization.trans _ _ _ hΓτ
  obtain ⟨hcσ, hgσ⟩ := hσΓ.connected_iff_and_genus_eq
  have hGσ : σ.source.Connected := hcσ.mpr hΓ
  have hgσ' : Γ.genus = σ.source.genus := hgσ
  have : Finite V(σ.source) := σ.finite_vertexSet_source.to_subtype
  have : Finite E(σ.source) := σ.finite_edgeSet_source.to_subtype
  have : Finite V(σ.target) := σ.finite_vertexSet_target.to_subtype
  have : Finite E(σ.target) := σ.finite_edgeSet_target.to_subtype
  have : Fintype E(σ.target) := Fintype.ofFinite _
  have hT0 : σ.target.genus = 0 := ((isTree_iff_connected_and_genus_eq_zero _).mp hσT).2
  -- `|E(T)| ≤ 2g + 2k - 5`: Prop. 29 with `g(T) = 0`, and Lemma 27
  have hdf := σ.morphism.dimension_formula hσk
  have hsum : 0 ≤ ∑ᶠ v : V(σ.target), (σ.morphism.change v + σ.target.degree v.val - 3) :=
    finsum_nonneg fun v ↦ by
      have := DTMorphism.IsCombinatorialType.three_le_change_add_degree σ.morphism.toDTMorphism
        hGσ hσct v
      omega
  rw [hT0] at hdf
  -- the cone: Cor. 30, and `rk A ≤ |E(H)| ≤ 3g - 3`
  have hdim := σ.morphism.dimCone_le hσk hGσ hσT (by omega)
  rw [hT0] at hdim
  have hdim3 : (σ.morphism.dimCone : ℤ) ≤ 3 * Γ.genus - 3 := by
    have := Fintype.ofFinite E(DV19.combinatorialType σ.source)
    have hr := Matrix.rank_le_card_height σ.morphism.edgeLengthMatrix
    have hH := ncard_edgeSet_combinatorialType_le hGσ (by omega)
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hH
    rw [σ.morphism.finrank_span_cone_eq_rank, hgσ']
    omega
  refine ⟨σ.V, σ.E, σ.V', σ.E', σ.source, σ.target, inferInstance, inferInstance, σ.morphism,
    σ.finite_vertexSet_source, σ.finite_edgeSet_source, inferInstance, k', hσT,
    σ.finite_vertexSet_target, hk'k.trans hkd, hσk, hσct, by omega,
    σ.morphism.ncard_edgeSet_le_mul hσk, le_min (by omega) hdim3, hσΓ⟩

end Realization

end DV19
