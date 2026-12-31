/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.Realize
public import DV19.PartII.Unmarked
public import DV19.Deformation.ClosedCone

/-!
# The points of the space of tropical morphisms (Var26, §3.1), without its topology

Var26, §3.1. For a full-dimensional `φ` and `ℓ_T ≥ 0` the pair `(φ, ℓ_T)` is the tropical morphism
in which the edges of `T` of length `0`, and the edges of `G` above them, are contracted
(`DV19.DTMorphism.realizationOfNonneg`), if this keeps the genus. The points of the space `TM(n + 1,
2n)` are the classes of these morphisms, for all full-dimensional `φ`, under isomorphism and
tropical modification (`DV19.MorphismRealization.IsSpacePoint`). The fibre of `Π` over a metric
graph `Γ` consists of the points whose source is `Γ` (`DV19.spaceFibre`); here `Γ` is any metric
graph of genus `2n`, trivalent or not.

**The topology of the space (Def. 3.1) is not defined.** `DV19.fibre` is the part of the fibre in
the open top cells, over a trivalent graph (`DV19.fibre_subset_spaceFibre`). -/

@[expose] public section

open Graph

namespace DV19

namespace DTMorphism

variable {α β α' β' : Type} {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless]
  [Finite V(G)] [Finite E(G)] [Finite V(T)] [Finite E(T)]

/-- Var26, §3.1: **the tropical morphism `(φ, ℓ_T)` for `ℓ_T ≥ 0`** on a tree `T`: contract the
edges of `T` of length `0` and the edges of `G` above them; the other edges of `T` keep their
lengths. The hypothesis `hg` says that the source keeps its genus. -/
noncomputable def realizationOfNonneg (φ : DTMorphism G T) (hT : T.IsTree) (ℓ : E(T) → ℝ)
    (h0 : ∀ t, 0 ≤ ℓ t)
    (hg : (G.contract (φ.edgesOver (zeroEdges T ℓ))).genus = G.genus) : MorphismRealization :=
  have : (T.contract (zeroEdges T ℓ)).Loopless := (hT.contract _).loopless
  { V := _
    E := _
    V' := _
    E' := _
    source := G.contract (φ.edgesOver (zeroEdges T ℓ))
    target := T.contract (zeroEdges T ℓ)
    morphism :=
      { toDTMorphism := φ.contractMorphism hg (by
          rw [((isTree_iff_connected_and_genus_eq_zero _).mp (hT.contract _)).2,
            ((isTree_iff_connected_and_genus_eq_zero _).mp hT).2])
        targetLength := fun t ↦ open Classical in if ht : t ∈ E(T) then ℓ ⟨t, ht⟩ else 0
        targetLength_pos := fun t ht ↦ by
          obtain ⟨h1, h2⟩ := ht
          have h1' : t ∈ E(T) := h1
          simp only [h1', ↓reduceDIte]
          exact lt_of_le_of_ne (h0 _) fun h ↦ h2 ⟨h1, h.symm⟩ }
    finite_vertexSet_source := Set.toFinite _
    finite_edgeSet_source := Set.toFinite _
    finite_vertexSet_target := Set.toFinite _
    finite_edgeSet_target := Set.toFinite _ }

end DTMorphism

namespace DTMorphism

variable {α β α' β' : Type} {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless]
  [Finite V(G)] [Finite E(G)] [Finite V(T)] [Finite E(T)]

omit [Finite V(G)] [Finite E(G)] [Finite V(T)] [Finite E(T)] in
/-- The edges of `G` above the edges of `T` of length `0`. -/
private theorem edgesOver_zeroEdges (φ : DTMorphism G T) (ℓ : E(T) → ℝ) :
    φ.edgesOver (zeroEdges T ℓ) = {e | ∃ he : e ∈ E(G), ℓ (φ.edgeMap ⟨e, he⟩) = 0} := by
  ext e
  simp only [edgesOver, zeroEdges, Set.mem_ofPred_eq]
  exact ⟨fun ⟨he, _, h⟩ ↦ ⟨he, h⟩, fun ⟨he, h⟩ ↦ ⟨he, (φ.edgeMap _).prop, h⟩⟩

/-- DV19, §5.4: the source of `(φ, ℓ_T)`, `ℓ_T ≥ 0`, is the metric graph `(H(φ), A_φ ℓ_T)` up to
isometry and tropical modification. The argument of
`DV19.DTMorphism.hasTreeGonalityLE_of_mem_closedCone`. -/
theorem sourceRealization_realizationOfNonneg_tropEquiv (φ : DTMorphism G T)
    (hG : G.Connected) (hT : T.IsTree) (hg2 : 2 ≤ G.genus) (ℓ : E(T) → ℝ) (h0 : ∀ t, 0 ≤ ℓ t)
    (hg : (G.contract (φ.edgesOver (zeroEdges T ℓ))).genus = G.genus) [Fintype E(T)]
    {y : E(combinatorialType G) → ℝ} (hyℓ : y = φ.edgeLengthMatrix.mulVec ℓ)
    (hV : V(combinatorialType G).Finite) (hE : E(combinatorialType G).Finite)
    (hy : y ∈ DV19.closedCone (combinatorialType G)) :
    (φ.realizationOfNonneg hT ℓ h0 hg).sourceRealization.TropEquiv
      (Realization.ofClosedCone (combinatorialType G) hV hE hy) := by
  classical
  set Zt : Set β' := zeroEdges T ℓ with hZt
  have hF : φ.edgesOver Zt = {e | ∃ he : e ∈ E(G), ℓ (φ.edgeMap ⟨e, he⟩) = 0} :=
    φ.edgesOver_zeroEdges ℓ
  have hTZ : (T.contract Zt).IsTree := hT.contract Zt
  have : (T.contract Zt).Loopless := hTZ.loopless
  have hgT : (T.contract Zt).genus = T.genus := by
    rw [((isTree_iff_connected_and_genus_eq_zero _).mp hTZ).2,
      ((isTree_iff_connected_and_genus_eq_zero _).mp hT).2]
  let τ : TropicalMorphism (G.contract (φ.edgesOver Zt)) (T.contract Zt) :=
    { toDTMorphism := φ.contractMorphism hg hgT
      targetLength := fun t ↦ if ht : t ∈ E(T) then ℓ ⟨t, ht⟩ else 0
      targetLength_pos := fun t ht ↦ by
        obtain ⟨ht₁, ht₂⟩ := ht
        have ht₁' : t ∈ E(T) := ht₁
        simp only [ht₁', ↓reduceDIte]
        exact lt_of_le_of_ne (h0 _) fun h ↦ ht₂ ⟨ht₁, h.symm⟩ }
  have hVF : V(G.contract (φ.edgesOver Zt)).Finite := Set.toFinite _
  have hEF : E(G.contract (φ.edgesOver Zt)).Finite := Set.toFinite _
  change (τ.sourceRealization hVF hEF).TropEquiv _
  have hsL : ∀ e, τ.sourceLength e =
      if he : e ∈ E(G) then ℓ (φ.edgeMap ⟨e, he⟩) / φ.edgeIndex ⟨e, he⟩ else 0 := by
    intro e
    by_cases heF : e ∈ E(G.contract (φ.edgesOver Zt))
    · have he : e ∈ E(G) := heF.1
      rw [τ.sourceLength_of_mem heF]
      simp only [he, ↓reduceDIte]
      have hmem : (φ.edgeMap ⟨e, he⟩).val ∈ E(T) := (φ.edgeMap _).prop
      change (if ht : (φ.edgeMap ⟨e, he⟩).val ∈ E(T) then ℓ ⟨_, ht⟩ else 0) /
        (φ.edgeIndex ⟨e, he⟩ : ℝ) = _
      simp only [hmem, ↓reduceDIte]
    · simp only [TropicalMorphism.sourceLength, heF, ↓reduceDIte]
      by_cases he : e ∈ E(G)
      · simp only [he, ↓reduceDIte]
        have heS : e ∈ φ.edgesOver Zt := by
          by_contra h
          exact heF ⟨he, h⟩
        rw [hF] at heS
        obtain ⟨_, h1⟩ := heS
        rw [h1, zero_div]
      · simp only [he, ↓reduceDIte]
  have hsL0 : ∀ f ∈ φ.edgesOver Zt, τ.sourceLength f = 0 := fun f hf ↦ by
    have hf' : f ∉ E(G.contract (φ.edgesOver Zt)) := fun h ↦ h.2 hf
    simp only [TropicalMorphism.sourceLength, hf', ↓reduceDIte]
  have hlen : ∀ c (hc : c ∈ E(combinatorialType G)),
      chainLength τ.sourceLength c = y ⟨c, hc⟩ := by
    intro c hc
    rw [hyℓ, mulVec_edgeLengthMatrix, chainLength]
    exact finsum_mem_congr rfl fun e _ ↦ hsL e
  have hZ : ∀ c ∈ E(combinatorialType G),
      c ∈ zeroEdges (combinatorialType G) y ↔ c ⊆ φ.edgesOver Zt := by
    intro c hc
    rw [mem_zeroEdges_iff (H := combinatorialType G) ⟨c, hc⟩, ← hlen c hc, chainLength]
    have hcfin : c.Finite := (Set.toFinite E(G)).subset fun e he ↦ by
      obtain ⟨e₀, -, rfl⟩ := exists_eq_chain_of_mem_edgeSet hc
      exact chain_subset_edgeSet e₀ he
    have hnn : ∀ e, 0 ≤ τ.sourceLength e := fun e ↦ by
      rw [hsL]
      split_ifs
      · exact div_nonneg (h0 _) (Nat.cast_nonneg _)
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
    (Z := zeroEdges (combinatorialType G) y) hG hg2 hg hZ hy.2 τ.sourceLength hsL0
  have hgΓ : 2 ≤ (τ.sourceRealization hVF hEF).genus := by
    change 2 ≤ (G.contract (φ.edgesOver Zt)).genus
    omega
  refine (Realization.tropEquiv_combinatorialType _ hG.contract hgΓ).trans _ _ _
    (.rel _ _ (.isometry (.iso (hB3.symm.trans ⟨Iso.refl _, fun e ↦ ?_⟩))))
  rw [Iso.refl_edgeEquiv]
  obtain ⟨he₁, -⟩ := e.prop
  exact (Realization.length_ofClosedCone (combinatorialType G) hV hE hy ⟨e.val, he₁⟩).trans
    (hlen e.val he₁).symm

end DTMorphism

/-- Var26, Def. 3.1: **`τ` is a point of the space `TM(n + 1, 2n)`.** Up to isomorphism and tropical
modification it is `(φ_M, ℓ_T)` for a gluing datum `M ∈ 𝔽𝔻_{2n}` of degree `n + 1` and lengths `ℓ_T
≥ 0` for which the source keeps its genus: a point of the completed cone of `M`. -/
def MorphismRealization.IsSpacePoint (τ : MorphismRealization) (n : ℕ) : Prop :=
  ∃ (α' β' : Type) (T : Graph α' β') (_ : T.Loopless) (_ : Finite V(T)) (_ : Fintype E(T))
    (M : GluingDatum T (n + 1)) (ℓ : E(T) → ℝ) (h0 : ∀ t, 0 ≤ ℓ t)
    (hg : (M.graph.contract (M.toDTMorphism.edgesOver (zeroEdges T ℓ))).genus = M.graph.genus),
    M.IsFD (2 * n) ∧ τ.TropEquiv (M.toDTMorphism.realizationOfNonneg M.isTree ℓ h0 hg)

/-- Var26, §3.1 and Theorem 1: **the fibre of `Π` over the metric graph `Γ`**, of any combinatorial
type: the points of `TM(n + 1, 2n)` whose source is `Γ`, up to isometry and tropical modification.
-/
def spaceFibre (Γ : Realization) (n : ℕ) : Set (Quot MorphismRealization.TropEquiv) :=
  {p | ∃ τ, Quot.mk _ τ = p ∧ τ.IsSpacePoint n ∧ τ.sourceRealization.TropEquiv Γ}

/-- A morphism in an open top cell is a point of the space: its lengths are positive, so nothing is
contracted. -/
theorem MorphismRealization.IsTopCell.isSpacePoint {τ : MorphismRealization} {n : ℕ}
    (h : τ.IsTopCell n) : τ.IsSpacePoint n := by
  classical
  obtain ⟨α', β', T, i1, i2, i3, M, ℓ, hℓ, hM, hτ⟩ := h
  have hZ : zeroEdges T (fun t : E(T) ↦ ℓ t.val) = ∅ :=
    Set.eq_empty_of_forall_notMem fun t ⟨ht, h⟩ ↦ (hℓ _ ht).ne' h
  have hF : M.toDTMorphism.edgesOver (zeroEdges T (fun t : E(T) ↦ ℓ t.val)) = ∅ := by
    rw [hZ]
    exact Set.eq_empty_of_forall_notMem fun e ⟨_, h⟩ ↦ h
  set γ := isoContract (G := M.graph) (S := M.toDTMorphism.edgesOver
    (zeroEdges T fun t : E(T) ↦ ℓ t.val)) (fun e he ↦ by rw [hF] at he; exact he.elim) with hγ
  set γ' := isoContract (G := T) (S := zeroEdges T fun t : E(T) ↦ ℓ t.val)
    (fun e he ↦ by rw [hZ] at he; exact he.elim) with hγ'
  have hg := γ.genus_eq
  refine ⟨α', β', T, i1, i2, i3, M, fun t ↦ ℓ t.val, fun t ↦ (hℓ _ t.prop).le, hg, hM,
    hτ.trans _ _ _ (.rel _ _ (.isometry (.iso ⟨⟨γ, γ', fun A ↦ ?_, fun e ↦ ?_, fun A ↦ ?_,
      fun e ↦ rfl⟩, fun t ↦ ?_⟩)))⟩
  · exact Subtype.ext (M.toDTMorphism.contractVertexMap_eq (γ.vertexEquiv A) A.prop rfl).symm
  · exact Subtype.ext rfl
  · change M.toDTMorphism.contractVertexIndex (γ.vertexEquiv A) = M.toDTMorphism.vertexIndex A
    have : (T.contract (zeroEdges T fun t : E(T) ↦ ℓ t.val)).Loopless :=
      (M.isTree.contract _).loopless
    rw [M.toDTMorphism.contractVertexIndex_eq (γ.vertexEquiv A)
      (a := (M.toDTMorphism.vertexMap A).val)
      (M.toDTMorphism.contractVertexMap_eq (γ.vertexEquiv A) A.prop rfl).symm,
      DTMorphism.classSum]
    refine (finsum_congr (g := fun B ↦ ∑ᶠ _ : B = A, M.toDTMorphism.vertexIndex B)
      fun B ↦ ?_).trans finsum_cond_eq_left
    refine finsum_congr_Prop (propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩) fun _ ↦ rfl
    · exact γ.vertexEquiv.injective (Subtype.ext h.1)
    · subst h
      exact ⟨rfl, rfl⟩
  · change (if ht : t.val ∈ E(T) then ℓ t.val else 0) = ℓ t.val
    exact dite_eq_left t.prop

/-- The fibre in the open top cells, over a trivalent `(H, y)`, is a part of the fibre. -/
theorem fibre_subset_spaceFibre {α β : Type} (H : Graph α β) [Finite V(H)] [Finite E(H)] (n : ℕ)
    {y : E(H) → ℝ} (hy : y ∈ closedCone H) :
    fibre H n hy ⊆
      spaceFibre (Realization.ofClosedCone H (Set.toFinite _) (Set.toFinite _) hy) n := by
  rintro p ⟨τ, hτ, hc, hs⟩
  exact ⟨τ, hτ, hc.isSpacePoint, hs⟩

/-- A point of the closed cone of a full-dimensional `M` gives a point of the fibre over the metric
graph `(H(M), y)` (Var26, §3.1: `(φ, ℓ_T)` is a morphism from a tropical modification of it). -/
theorem GluingDatum.IsFD.spaceFibre_nonempty_of_mem_closedCone {α' β' : Type} {T : Graph α' β'}
    [T.Loopless] [Finite V(T)] [Fintype E(T)] {n : ℕ} {M : GluingDatum T (n + 1)}
    (hM : M.IsFD (2 * n)) {y : E(combinatorialType M.graph) → ℝ}
    (hyM : y ∈ M.toDTMorphism.closedCone) (hy : y ∈ closedCone (combinatorialType M.graph)) :
    (spaceFibre (Realization.ofClosedCone (combinatorialType M.graph) (Set.toFinite _)
      (Set.toFinite _) hy) n).Nonempty := by
  classical
  obtain ⟨ℓ, h0, hgF, hyℓ⟩ := hyM
  have : Finite E(T) := Finite.of_fintype _
  have hg : (M.graph.contract (M.toDTMorphism.edgesOver (zeroEdges T ℓ))).genus =
      M.graph.genus := by
    rw [M.toDTMorphism.edgesOver_zeroEdges]
    exact hgF
  refine ⟨Quot.mk _ (M.toDTMorphism.realizationOfNonneg M.isTree ℓ h0 hg), _, rfl,
    ⟨α', β', T, inferInstance, inferInstance, inferInstance, M, ℓ, h0, hg, hM,
      Relation.EqvGen.refl _⟩, ?_⟩
  exact M.toDTMorphism.sourceRealization_realizationOfNonneg_tropEquiv M.connected_graph M.isTree
    hM.two_le_genus ℓ h0 hg hyℓ _ _ hy

end DV19
