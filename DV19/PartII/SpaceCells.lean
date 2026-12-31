/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.SpacePoints
public import DV19.PartII.GenericPath
public import DV19.Morphism.IsoCone
public import DV19.Morphism.FullRank
public import DV19.PartII.TypeFinite
public import DV19.PartII.MarkedCount
public import DV19.Deformation.WallIso
public import DV19.Morphism.DeletionMoves
public import DV19.Morphism.Smoothing
public import DV19.PartII.Realize
public import DV19.Morphism.WholeCone

/-!
# The cells of the space of tropical morphisms and its finite fibres (Var26, §3.1 and §3.2)

Var26, §3, for every degree `d` and genus `g`; no topology. `𝔽_{d,g}` is the set of the
change-minimal morphisms of full rank (`DV19.GluingDatum.IsFullRankMinimal`), and the points of the
space `TM(d, g)` are the pairs `(φ, ℓ_T)`, `φ ∈ 𝔽_{d,g}`, `ℓ_T ≥ 0`, for which the source keeps its
genus (`DV19.MorphismRealization.IsSpacePointOf`). For `d = n + 1`, `g = 2n` these are the points of
`DV19.MorphismRealization.IsSpacePoint` (`DV19.MorphismRealization.isSpacePointOf_iff`).

Let `φ` be any morphism of full rank with connected source of genus at least 2 and `H = H(φ)`; its
open cone `C_φ` is `DV19.DTMorphism.cone`.

* `DV19.DTMorphism.typeAut`: `Aut_φ H(φ)`.
* `DV19.DTMorphism.realizes_tropEquiv_iff`: **Lemma 3.3.** Two points of `C_φ` define isomorphic
  tropical morphisms iff they lie in the same orbit of `Aut_φ H(φ)`.
* `DV19.DTMorphism.IsSpaceType`: `φ` arises from an element of `𝔽_{d,g}` by contracting edges of the
  tree, and keeps the genus. `DV19.spaceCells d g` is the set of the cells `C_φ / ≅` of these `φ`.
* `DV19.DTMorphism.IsSpaceType.ncard_spaceFibreOf_inter_cell`,
  `DV19.DTMorphism.IsSpaceType.ncard_spaceFibreOf_inter_cell_mul`: **Lemma 3.4.**
* `DV19.sUnion_spaceCells`, `DV19.pairwiseDisjoint_spaceCells`, `DV19.finite_spaceCells`: the space
  is the disjoint union of finitely many cells.
* `DV19.ncard_spaceFibreOf_eq_finsum`: **equation (S)**, for every metric graph.
* `DV19.finite_spaceFibreOf`, `DV19.finite_spaceFibre`: **every fibre of `Π` is finite.**

The versions for full-dimensional `φ` over a marked graph are in `DV19/PartII/OrbitCount`. -/

@[expose] public section

open Graph

namespace DV19

namespace DTMorphism

/-! ### Automorphisms of a morphism, and their action on the edges of `H(φ)` -/

section Aut

variable {α₁ β₁ α₁' β₁' α₂ β₂ : Type} {G₁ : Graph α₁ β₁} {T₁ : Graph α₁' β₁'} {G₂ : Graph α₂ β₂}
  [G₁.Loopless] [T₁.Loopless] [G₂.Loopless] {φ₁ : DTMorphism G₁ T₁}

/-- The identity of a DT-morphism. -/
def Iso.refl (φ₁ : DTMorphism G₁ T₁) : φ₁.Iso φ₁ where
  source := Graph.Iso.refl G₁
  target := Graph.Iso.refl T₁
  comm_vertex _ := by simp only [Graph.Iso.refl_vertexEquiv, Equiv.refl_apply]
  comm_edge _ := by simp only [Graph.Iso.refl_edgeEquiv, Equiv.refl_apply]
  vertexIndex_eq _ := by simp only [Graph.Iso.refl_vertexEquiv, Equiv.refl_apply]
  edgeIndex_eq _ := by simp only [Graph.Iso.refl_edgeEquiv, Equiv.refl_apply]

/-- An isomorphism of sources carries an edge `h` of `H(φ)`, a set of edges of `G`, to its image. -/
theorem mem_combinatorialTypeEdgeEquiv [Finite V(G₁)] [Finite E(G₁)] (f : G₁.Iso G₂)
    (hG : G₁.Connected) (h : E(combinatorialType G₁)) (e : E(G₁)) :
    (f.edgeEquiv e).val ∈ (f.combinatorialTypeEdgeEquiv hG h).val ↔ e.val ∈ h.val := by
  change (f.edgeEquiv e).val ∈ f.imageEdges h.val ↔ _
  constructor
  · rintro ⟨x, hx, hxe⟩
    rwa [f.edgeEquiv.injective (Subtype.ext hxe)] at hx
  · exact fun he ↦ ⟨e, he, rfl⟩

/-- Var26, §3.2: **the group `Aut_φ H(φ)`**, the permutations of the edges of `H(φ)` that come from
automorphisms of `φ`. For a gluing datum the nearest notion is `DV19.GluingDatum.edgeAut`, whose
automorphisms are those of the datum. -/
def typeAut [Finite V(G₁)] [Finite E(G₁)] (φ₁ : DTMorphism G₁ T₁) (hG : G₁.Connected) :
    Subgroup (Equiv.Perm E(combinatorialType G₁)) where
  carrier := {σ | ∃ ψ : φ₁.Iso φ₁, ψ.source.combinatorialTypeEdgeEquiv hG = σ}
  mul_mem' := by
    rintro _ _ ⟨ψ, rfl⟩ ⟨χ, rfl⟩
    refine ⟨χ.trans ψ, Equiv.ext fun h ↦ Subtype.ext ?_⟩
    change (χ.source.trans ψ.source).imageEdges h.val =
      ψ.source.imageEdges (χ.source.imageEdges h.val)
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨χ.source.edgeEquiv x, ⟨x, hx, rfl⟩, by
        rw [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply]⟩
    · rintro ⟨z, ⟨x, hx, hxz⟩, rfl⟩
      exact ⟨x, hx, by
        rw [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply, Subtype.ext hxz]⟩
  one_mem' := by
    refine ⟨Iso.refl φ₁, Equiv.ext fun h ↦ Subtype.ext ?_⟩
    change (Graph.Iso.refl G₁).imageEdges h.val = h.val
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [Graph.Iso.refl_edgeEquiv, Equiv.refl_apply]
    · exact fun hy ↦ ⟨⟨y, edgeSet_deleteDangling_subset (mem_edgeSet_deleteDangling_of_mem hy)⟩, hy,
        by rw [Graph.Iso.refl_edgeEquiv, Equiv.refl_apply]⟩
  inv_mem' := by
    rintro _ ⟨ψ, rfl⟩
    refine ⟨ψ.symm, Equiv.ext fun h ↦ ?_⟩
    obtain ⟨h, rfl⟩ := (ψ.source.combinatorialTypeEdgeEquiv hG).surjective h
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    refine Subtype.ext ?_
    change ψ.source.symm.imageEdges (ψ.source.imageEdges h.val) = h.val
    ext y
    constructor
    · rintro ⟨z, ⟨x, hx, hxz⟩, rfl⟩
      rw [← Subtype.ext hxz, Graph.Iso.symm_edgeEquiv, Equiv.symm_apply_apply]
      exact hx
    · intro hy
      let x : E(G₁) :=
        ⟨y, edgeSet_deleteDangling_subset (mem_edgeSet_deleteDangling_of_mem hy)⟩
      exact ⟨ψ.source.edgeEquiv x, ⟨x, hy, rfl⟩, by
        rw [Graph.Iso.symm_edgeEquiv, Equiv.symm_apply_apply]⟩

theorem mem_typeAut [Finite V(G₁)] [Finite E(G₁)] {hG : G₁.Connected}
    {σ : Equiv.Perm E(combinatorialType G₁)} :
    σ ∈ φ₁.typeAut hG ↔ ∃ ψ : φ₁.Iso φ₁, ψ.source.combinatorialTypeEdgeEquiv hG = σ :=
  Iff.rfl

/-- Sanity check, degenerate: the identity of `φ` gives the identity permutation. -/
example [Finite V(G₁)] [Finite E(G₁)] (hG : G₁.Connected) :
    (Iso.refl φ₁).source.combinatorialTypeEdgeEquiv hG ∈ φ₁.typeAut hG :=
  ⟨_, rfl⟩

end Aut

/-! ### The tropical morphisms of a cone `C_φ`, and Lemma 3.3 -/

section Cone

variable {α β α' β' : Type} {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless]
  [Finite V(G)] [Finite E(G)] [Finite V(T)] [Fintype E(T)]

/-- DV19, Def. 16: the tropical morphism `(φ, ℓ_T)` for target lengths `ℓ_T > 0`. For a gluing datum
this is `DV19.GluingDatum.realization` (`DV19.GluingDatum.realization_eq`). -/
noncomputable def realization (φ : DTMorphism G T) (ℓ : β' → ℝ) (hℓ : ∀ t ∈ E(T), 0 < ℓ t) :
    MorphismRealization :=
  TropicalMorphism.toMorphismRealization
    { toDTMorphism := φ, targetLength := ℓ, targetLength_pos := hℓ }
    (Set.toFinite _) (Set.toFinite _) (Set.toFinite _) (Set.toFinite _)

theorem _root_.DV19.GluingDatum.realization_eq {d : ℕ} (M : GluingDatum T d) (ℓ : β' → ℝ)
    (hℓ : ∀ t ∈ E(T), 0 < ℓ t) : M.realization ℓ hℓ = M.toDTMorphism.realization ℓ hℓ :=
  rfl

/-- `τ` is the tropical morphism that the point `y` of `C_φ` defines: `τ` is equivalent to
`(φ, ℓ_T)`, for `ℓ_T > 0` with `A_φ ℓ_T = y`. -/
def Realizes (φ : DTMorphism G T) (y : E(combinatorialType G) → ℝ) (τ : MorphismRealization) :
    Prop :=
  ∃ (ℓ : β' → ℝ) (hℓ : ∀ t ∈ E(T), 0 < ℓ t),
    (∀ x, ∑ t : E(T), φ.edgeLengthMatrix x t * ℓ t = y x) ∧ τ.TropEquiv (φ.realization ℓ hℓ)

/-- Isomorphic morphisms with matching target lengths define equivalent tropical morphisms. -/
private theorem realization_tropEquiv_of_iso {α₂ β₂ α₂' β₂' : Type} {G₂ : Graph α₂ β₂}
    {T₂ : Graph α₂' β₂'} [G₂.Loopless] [T₂.Loopless] [Finite V(G₂)] [Finite E(G₂)]
    [Finite V(T₂)] [Fintype E(T₂)] {φ : DTMorphism G T} {φ₂ : DTMorphism G₂ T₂} (f : φ.Iso φ₂)
    {ℓ : β' → ℝ} {hℓ : ∀ t ∈ E(T), 0 < ℓ t} {ℓ₂ : β₂' → ℝ} {hℓ₂ : ∀ t ∈ E(T₂), 0 < ℓ₂ t}
    (h : ∀ t : E(T), ℓ₂ (f.target.edgeEquiv t).val = ℓ t.val) :
    (φ.realization ℓ hℓ).TropEquiv (φ₂.realization ℓ₂ hℓ₂) :=
  Relation.EqvGen.rel _ _ (.isometry (.iso ⟨f, h⟩))

omit [Finite V(T)] in
/-- The chain lengths carried along an isomorphism of morphisms. -/
private theorem sum_edgeLengthMatrix_iso {α₂ β₂ α₂' β₂' : Type} {G₂ : Graph α₂ β₂}
    {T₂ : Graph α₂' β₂'} [G₂.Loopless] [T₂.Loopless] [Finite V(G₂)] [Finite E(G₂)]
    [Fintype E(T₂)] {φ : DTMorphism G T} {φ₂ : DTMorphism G₂ T₂} (f : φ.Iso φ₂)
    (hG : G.Connected) {ℓ : β' → ℝ} {ℓ₂ : β₂' → ℝ}
    (h : ∀ t : E(T), ℓ₂ (f.target.edgeEquiv t).val = ℓ t.val)
    (x : E(combinatorialType G)) :
    ∑ t : E(T₂), φ₂.edgeLengthMatrix (f.source.combinatorialTypeEdgeEquiv hG x) t * ℓ₂ t =
      ∑ t : E(T), φ.edgeLengthMatrix x t * ℓ t := by
  refine (Fintype.sum_equiv f.target.edgeEquiv _ _ fun t ↦ ?_).symm
  rw [f.edgeLengthMatrix_apply_eq hG, h]

omit [T.Loopless] [Finite V(T)] [Fintype E(T)] in
/-- The target lengths carried along an isomorphism of morphisms. -/
private theorem exists_lengths_iso {α₂' β₂' : Type} {T₂ : Graph α₂' β₂'} (τ : T.Iso T₂)
    {ℓ : β' → ℝ} (hℓ : ∀ t ∈ E(T), 0 < ℓ t) :
    ∃ ℓ₂ : β₂' → ℝ, (∀ t ∈ E(T₂), 0 < ℓ₂ t) ∧
      ∀ t : E(T), ℓ₂ (τ.edgeEquiv t).val = ℓ t.val := by
  classical
  refine ⟨fun t ↦ if ht : t ∈ E(T₂) then ℓ (τ.edgeEquiv.symm ⟨t, ht⟩).val else 1,
    fun t ht ↦ ?_, fun t ↦ ?_⟩
  · simp only [ht, ↓reduceDIte]
    exact hℓ _ (τ.edgeEquiv.symm _).prop
  · simp only [(τ.edgeEquiv t).prop, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]

omit [Finite V(T)] in
/-- A morphism of full rank from a connected graph of genus at least 2 to a tree is a
combinatorial type: the tree has an edge, else `G` would be a point. -/
private theorem isCombinatorialType_of_hasFullRank {φ : DTMorphism G T} (hG : G.Connected)
    (hg : 2 ≤ G.genus) (hT : T.IsTree) (hφ : φ.HasFullRank) : φ.IsCombinatorialType := by
  refine DTMorphism.HasFullRank.isCombinatorialType φ hG hT.1 ?_ hφ
  by_contra hE
  have hGE : E(G) = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦
    hE ⟨_, (φ.edgeMap ⟨e, he⟩).prop⟩
  have h1 := G.genus_def
  rw [hGE, Set.ncard_empty] at h1
  have h2 : 0 < V(G).ncard := hG.nonempty.ncard_pos (Set.toFinite _)
  omega

/-- Two morphisms of full rank whose tropical morphisms are equivalent are isomorphic, by an
isomorphism that carries the target lengths of one to those of the other (DV19, Lemma 24). -/
theorem exists_iso_of_realization_tropEquiv {α₂ β₂ α₂' β₂' : Type} {G₂ : Graph α₂ β₂}
    {T₂ : Graph α₂' β₂'} [G₂.Loopless] [T₂.Loopless] [Finite V(G₂)] [Finite E(G₂)]
    [Finite V(T₂)] [Fintype E(T₂)] {φ : DTMorphism G T} {φ₂ : DTMorphism G₂ T₂}
    (hG : G.Connected) (hg : 2 ≤ G.genus) (hT : T.IsTree) (hφ : φ.HasFullRank)
    (hG₂ : G₂.Connected) (hg₂ : 2 ≤ G₂.genus) (hT₂ : T₂.IsTree) (hφ₂ : φ₂.HasFullRank)
    {ℓ : β' → ℝ} {hℓ : ∀ t ∈ E(T), 0 < ℓ t} {ℓ₂ : β₂' → ℝ} {hℓ₂ : ∀ t ∈ E(T₂), 0 < ℓ₂ t}
    (h : (φ.realization ℓ hℓ).TropEquiv (φ₂.realization ℓ₂ hℓ₂)) :
    ∃ f : φ.Iso φ₂, ∀ t : E(T), ℓ₂ (f.target.edgeEquiv t).val = ℓ t.val := by
  have hg' : 1 ≤ G₂.genus := by omega
  have : Finite V((φ.realization ℓ hℓ).source) := inferInstanceAs (Finite V(G))
  have : Finite V((φ₂.realization ℓ₂ hℓ₂).source) := inferInstanceAs (Finite V(G₂))
  have : Finite E((φ.realization ℓ hℓ).source) := inferInstanceAs (Finite E(G))
  have : Finite E((φ₂.realization ℓ₂ hℓ₂).source) := inferInstanceAs (Finite E(G₂))
  have : Finite V((φ.realization ℓ hℓ).target) := inferInstanceAs (Finite V(T))
  have : Finite V((φ₂.realization ℓ₂ hℓ₂).target) := inferInstanceAs (Finite V(T₂))
  let : Fintype E((φ.realization ℓ hℓ).target) := inferInstanceAs (Fintype E(T))
  let : Fintype E((φ₂.realization ℓ₂ hℓ₂).target) := inferInstanceAs (Fintype E(T₂))
  obtain ⟨σ, hσ⟩ := MorphismRealization.exists_isCombinatorialTypeOf (φ₂.realization ℓ₂ hℓ₂)
    hG₂ hT₂ hg'
  have h1 := MorphismRealization.isIso_of_isCombinatorialType
    (τ := φ₂.realization ℓ₂ hℓ₂) (ψ := φ.realization ℓ hℓ) (σ := σ) hG₂ h
    (isCombinatorialType_of_hasFullRank hG hg hT hφ) hσ
  have h2 := MorphismRealization.isIso_of_isCombinatorialType
    (τ := φ₂.realization ℓ₂ hℓ₂) (ψ := φ₂.realization ℓ₂ hℓ₂) (σ := σ) hG₂
    (Relation.EqvGen.refl _) (isCombinatorialType_of_hasFullRank hG₂ hg₂ hT₂ hφ₂) hσ
  exact h1.trans h2.symm

/-- The points of `C_φ` are those that define a tropical morphism. -/
theorem mem_cone_iff_exists_realizes (φ : DTMorphism G T) {y : E(combinatorialType G) → ℝ} :
    y ∈ φ.cone ↔ ∃ τ, φ.Realizes y τ := by
  classical
  constructor
  · rintro ⟨z, hz, hzy⟩
    let ℓ : β' → ℝ := fun t ↦ if ht : t ∈ E(T) then z ⟨t, ht⟩ else 1
    have hℓ : ∀ t ∈ E(T), 0 < ℓ t := fun t ht ↦ by
      simp only [ℓ, ht, ↓reduceDIte]
      exact hz _
    refine ⟨φ.realization ℓ hℓ, ℓ, hℓ, fun x ↦ ?_, Relation.EqvGen.refl _⟩
    rw [hzy]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [ℓ, t.prop, ↓reduceDIte, Subtype.coe_eta]
  · rintro ⟨τ, ℓ, hℓ, hy, -⟩
    exact ⟨fun t ↦ ℓ t.val, fun t ↦ hℓ _ t.prop, funext fun x ↦ (hy x).symm⟩

/-- **Var26, Lemma 3.3.** Let `φ` have full rank, with connected source of genus at least 2 and a
tree as target. Let `y₁`, `y₂` lie in `C_φ` and let `τ₁`, `τ₂` be the tropical morphisms that they
define. These are isomorphic, up to tropical modification, iff `y₁` and `y₂` lie in the same orbit
of `Aut_φ H(φ)`, which acts by `σ · y = y ∘ σ⁻¹`. -/
theorem realizes_tropEquiv_iff {φ : DTMorphism G T} (hG : G.Connected) (hg : 2 ≤ G.genus)
    (hT : T.IsTree) (hφ : φ.HasFullRank) {y₁ y₂ : E(combinatorialType G) → ℝ}
    {τ₁ τ₂ : MorphismRealization} (h₁ : φ.Realizes y₁ τ₁) (h₂ : φ.Realizes y₂ τ₂) :
    τ₁.TropEquiv τ₂ ↔ ∃ σ ∈ φ.typeAut hG, y₂ = y₁ ∘ σ.symm := by
  obtain ⟨ℓ₁, hℓ₁, hy₁, hτ₁⟩ := h₁
  obtain ⟨ℓ₂, hℓ₂, hy₂, hτ₂⟩ := h₂
  constructor
  · intro h
    have hR : (φ.realization ℓ₁ hℓ₁).TropEquiv (φ.realization ℓ₂ hℓ₂) :=
      (Relation.EqvGen.symm _ _ hτ₁).trans _ _ _ (h.trans _ _ _ hτ₂)
    obtain ⟨f, hf⟩ := exists_iso_of_realization_tropEquiv hG hg hT hφ hG hg hT hφ hR
    refine ⟨f.source.combinatorialTypeEdgeEquiv hG, ⟨f, rfl⟩, funext fun x ↦ ?_⟩
    obtain ⟨x, rfl⟩ := (f.source.combinatorialTypeEdgeEquiv hG).surjective x
    rw [Function.comp_apply, Equiv.symm_apply_apply, ← hy₂, ← hy₁]
    exact sum_edgeLengthMatrix_iso f hG hf x
  · rintro ⟨σ, ⟨f, rfl⟩, rfl⟩
    classical
    -- `ℓ₂ ∘ f` has the chain lengths `y₁`, and `A_φ` has full rank
    have hA : ∀ x, ∑ t : E(T), φ.edgeLengthMatrix x t *
        (ℓ₂ (f.target.edgeEquiv t).val - ℓ₁ t.val) = 0 := by
      intro x
      simp only [mul_sub, Finset.sum_sub_distrib, hy₁]
      rw [sub_eq_zero, ← sum_edgeLengthMatrix_iso f hG (ℓ₂ := ℓ₂)
        (ℓ := fun t ↦ if ht : t ∈ E(T) then ℓ₂ (f.target.edgeEquiv ⟨t, ht⟩).val else 0)
        (fun t ↦ by simp [t.prop]) x |>.trans (Finset.sum_congr rfl fun t _ ↦ by simp [t.prop]),
        hy₂, Function.comp_apply, Equiv.symm_apply_apply]
    have hzero := Fintype.linearIndependent_iff.mp hφ.linearIndependent
      (fun t ↦ ℓ₂ (f.target.edgeEquiv t).val - ℓ₁ t.val) (funext fun x ↦ by
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, Matrix.col_apply, smul_eq_mul, Pi.zero_apply]
        rw [← hA x]
        exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _)
    have h12 : (φ.realization ℓ₁ hℓ₁).TropEquiv (φ.realization ℓ₂ hℓ₂) :=
      realization_tropEquiv_of_iso f fun t ↦ sub_eq_zero.mp (hzero t)
    exact hτ₁.trans _ _ _ (h12.trans _ _ _ (Relation.EqvGen.symm _ _ hτ₂))

/-- Var26, §3.2: **the cell `C_φ / ≅`**, the classes of the tropical morphisms that the points of
`C_φ` define. -/
def cell (φ : DTMorphism G T) : Set (Quot MorphismRealization.TropEquiv) :=
  {p | ∃ y τ, Quot.mk _ τ = p ∧ φ.Realizes y τ}

/-- Equal classes are tropically equivalent. -/
private theorem tropEquiv_of_quot_eq {τ τ' : MorphismRealization}
    (h : (Quot.mk MorphismRealization.TropEquiv τ) = Quot.mk _ τ') : τ.TropEquiv τ' :=
  (Equivalence.eqvGen_iff (Relation.EqvGen.equivalence _)).mp (Quot.eqvGen_exact h)

/-- A cell is contained in that of each isomorphic morphism. -/
private theorem cell_subset_of_iso {α₂ β₂ α₂' β₂' : Type} {G₂ : Graph α₂ β₂}
    {T₂ : Graph α₂' β₂'} [G₂.Loopless] [T₂.Loopless] [Finite V(G₂)] [Finite E(G₂)]
    [Finite V(T₂)] [Fintype E(T₂)] {φ : DTMorphism G T} {φ₂ : DTMorphism G₂ T₂}
    (f : φ.Iso φ₂) : φ.cell ⊆ φ₂.cell := by
  rintro p ⟨y, τ, rfl, ℓ, hℓ, -, hτ⟩
  obtain ⟨ℓ₂, hℓ₂, h⟩ := exists_lengths_iso f.target hℓ
  exact ⟨fun x ↦ ∑ t : E(T₂), φ₂.edgeLengthMatrix x t * ℓ₂ t, τ, rfl, ℓ₂, hℓ₂,
    fun _ ↦ rfl, hτ.trans _ _ _ (realization_tropEquiv_of_iso f h)⟩

/-- The cells of two morphisms of full rank are equal if these are isomorphic, and disjoint if
not. -/
theorem cell_eq_or_disjoint {α₂ β₂ α₂' β₂' : Type} {G₂ : Graph α₂ β₂} {T₂ : Graph α₂' β₂'}
    [G₂.Loopless] [T₂.Loopless] [Finite V(G₂)] [Finite E(G₂)] [Finite V(T₂)] [Fintype E(T₂)]
    {φ : DTMorphism G T} {φ₂ : DTMorphism G₂ T₂} (hG : G.Connected) (hg : 2 ≤ G.genus)
    (hT : T.IsTree) (hφ : φ.HasFullRank) (hG₂ : G₂.Connected) (hg₂ : 2 ≤ G₂.genus)
    (hT₂ : T₂.IsTree) (hφ₂ : φ₂.HasFullRank) :
    Nonempty (φ.Iso φ₂) ∧ φ.cell = φ₂.cell ∨ IsEmpty (φ.Iso φ₂) ∧ Disjoint φ.cell φ₂.cell := by
  rcases isEmpty_or_nonempty (φ.Iso φ₂) with h | ⟨⟨f⟩⟩
  · refine .inr ⟨h, Set.disjoint_left.mpr ?_⟩
    rintro p ⟨y, τ, rfl, ℓ, hℓ, -, hτ⟩ ⟨y', τ', hq, ℓ', hℓ', -, hτ'⟩
    have hR : (φ.realization ℓ hℓ).TropEquiv (φ₂.realization ℓ' hℓ') :=
      (Relation.EqvGen.symm _ _ hτ).trans _ _ _
        ((tropEquiv_of_quot_eq hq.symm).trans _ _ _ hτ')
    obtain ⟨f, -⟩ := exists_iso_of_realization_tropEquiv hG hg hT hφ hG₂ hg₂ hT₂ hφ₂ hR
    exact h.false f
  · exact .inl ⟨⟨f⟩, Set.Subset.antisymm (cell_subset_of_iso f) (cell_subset_of_iso f.symm)⟩

end Cone

end DTMorphism

/-! ### The space for every degree and genus -/

/-- Var26, §3.1: **`M ∈ 𝔽_{d,g}`**, a change-minimal morphism of full rank, of degree `d` and genus
`g`. `DV19.GluingDatum.IsFD` is the case `d = g / 2 + 1`; `DV19.GluingDatum.IsRigidMinimal` also
asks for non-dangling valencies at most 3, which fails for some `M ∈ 𝔽_{d,g}` of smaller degree. -/
def GluingDatum.IsFullRankMinimal {α' β' : Type} {T : Graph α' β'} [T.Loopless] [Fintype E(T)]
    {d : ℕ} (M : GluingDatum T d) (g : ℤ) : Prop :=
  M.toDTMorphism.IsChangeMinimal ∧ M.toDTMorphism.HasFullRank ∧ M.graph.genus = g

/-- The elements of `𝔽_{d,g}` have genus at least 2: in genus 0 and 1 the combinatorial type has no
edges, so full rank leaves a one-vertex tree, which is not change-minimal. -/
theorem GluingDatum.IsFullRankMinimal.two_le {α' β' : Type} {T : Graph α' β'} [T.Loopless]
    [Finite V(T)] [Fintype E(T)] {d : ℕ} {M : GluingDatum T d} {g : ℤ}
    (h : M.IsFullRankMinimal g) : 2 ≤ g := by
  classical
  obtain ⟨hcm, hfr, hg⟩ := h
  have hG := M.connected_graph
  have : Finite V(M.graph) := by rw [M.vertexSet_graph]; infer_instance
  have : Finite E(M.graph) := by rw [M.edgeSet_graph]; infer_instance
  by_contra hlt
  -- without genus 2 the stable model has no edge, so the rank is 0 and `T` has no edge
  have hH : IsEmpty E(combinatorialType M.graph) := ⟨fun h ↦ by
    have := two_le_genus_of_mem_edgeSet_combinatorialType hG h.prop
    omega⟩
  have hET : IsEmpty E(T) := Fintype.card_eq_zero_iff.mp <| by
    have : Fintype E(combinatorialType M.graph) := Fintype.ofFinite _
    have h1 := Matrix.rank_le_card_height M.toDTMorphism.edgeLengthMatrix
    rw [hfr] at h1
    have h2 : Fintype.card E(combinatorialType M.graph) = 0 := Fintype.card_eq_zero
    omega
  -- a tree without edges is a point, where the change is even
  obtain ⟨v, hv⟩ := M.isTree.connected.nonempty
  have h3 := hcm ⟨v, hv⟩
  have hET' : E(T) = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦ hET.false ⟨e, he⟩
  have hGE : E(M.graph) = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦
    hET.false (M.toDTMorphism.edgeMap ⟨e, he⟩)
  have hdT : T.degree v = 0 := by
    have : T.incidenceSet v = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦ by
      have := he.edge_mem
      rw [hET'] at this
      exact this
    rw [degree_eq_incidenceCount, incidenceCount_def, this, Set.ncard_empty]
  have hr : ∀ A : V(M.graph), M.toDTMorphism.vertexMap A = ⟨v, hv⟩ →
      Even (M.toDTMorphism.r A) := by
    intro A hA
    have hdG : M.graph.degree A.val = 0 := by
      have : M.graph.incidenceSet A.val = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦ by
        have := he.edge_mem
        rw [hGE] at this
        exact this
      rw [degree_eq_incidenceCount, incidenceCount_def, this, Set.ncard_empty]
    rw [DTMorphism.r, hdG, hA, hdT]
    exact ⟨(M.toDTMorphism.vertexIndex A : ℤ) - 1, by push_cast; ring⟩
  have heven : Even (M.toDTMorphism.change ⟨v, hv⟩) := by
    rw [DTMorphism.change]
    have : Fintype V(M.graph) := Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype]
    refine Finset.even_sum _ fun A _ ↦ ?_
    rw [finsum_eq_if]
    split_ifs with h
    · exact hr A h
    · exact Even.zero
  rw [DTMorphism.IsChangeMinimalAt] at h3
  change M.toDTMorphism.change ⟨v, hv⟩ + (T.degree v : ℤ) = 3 at h3
  rw [hdT, Nat.cast_zero, add_zero] at h3
  rw [h3] at heven
  exact absurd heven (by decide)

/-- A change-minimal morphism of degree `d` onto a tree has `2g + 2d - 5` tree edges (DV19,
Prop. 29). -/
private theorem GluingDatum.card_edgeSet_of_isChangeMinimal {α' β' : Type} {T : Graph α' β'}
    [T.Loopless] [Finite V(T)] [Fintype E(T)] {d : ℕ} (M : GluingDatum T d)
    (hcm : M.toDTMorphism.IsChangeMinimal) :
    (Fintype.card E(T) : ℤ) = 2 * M.graph.genus + 2 * d - 5 := by
  have : Finite V(M.graph) := by rw [M.vertexSet_graph]; infer_instance
  have : Finite E(M.graph) := by rw [M.edgeSet_graph]; infer_instance
  have hdf := M.toDTMorphism.dimension_formula M.hasDegree_toDTMorphism
  have h0 : ∑ᶠ v : V(T), (M.toDTMorphism.change v + T.degree v.val - 3) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun v ↦ by
      have h1 := hcm v
      rw [DTMorphism.IsChangeMinimalAt] at h1
      omega
  have hT0 : T.genus = 0 := ((isTree_iff_connected_and_genus_eq_zero T).mp M.isTree).2
  rw [h0, hT0, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hdf
  omega

/-- Sanity check, failing: no morphism of genus 1 lies in `𝔽_{d,1}`. The circle folded onto a
segment (`d = 2`) is change-minimal, but its rank is 0. -/
example {α' β' : Type} {T : Graph α' β'} [T.Loopless] [Finite V(T)] [Fintype E(T)] {d : ℕ}
    (M : GluingDatum T d) : ¬ M.IsFullRankMinimal 1 :=
  fun h ↦ absurd h.two_le (by norm_num)

/-- Var26, §3.1: `𝔽𝔻_{2n}` is `𝔽_{n+1,2n}`. -/
theorem GluingDatum.isFullRankMinimal_iff_isFD {α' β' : Type} {T : Graph α' β'} [T.Loopless]
    [Finite V(T)] [Fintype E(T)] {n : ℕ} {M : GluingDatum T (n + 1)} :
    M.IsFullRankMinimal (2 * n) ↔ M.IsFD (2 * n) := by
  constructor
  · intro h
    have h2 := h.two_le
    obtain ⟨hcm, hfr, hg⟩ := h
    have hG := M.connected_graph
    have : Finite V(M.graph) := by rw [M.vertexSet_graph]; infer_instance
    have : Finite E(M.graph) := by rw [M.edgeSet_graph]; infer_instance
    have hg2 : 2 ≤ M.graph.genus := by omega
    have hET := M.card_edgeSet_of_isChangeMinimal hcm
    have hE : E(T).Nonempty := by
      have : 0 < Fintype.card E(T) := by omega
      obtain ⟨e⟩ := Fintype.card_pos_iff.mp this
      exact ⟨e.val, e.prop⟩
    have hct := DTMorphism.HasFullRank.isCombinatorialType M.toDTMorphism hG M.isTree.1 hE hfr
    have hgH := genus_combinatorialType hG (by omega)
    refine ⟨hct, ⟨n + 1, M.hasDegree_toDTMorphism, ?_, ?_⟩, hg⟩
    · rw [M.toDTMorphism.finrank_span_cone_eq_rank, hfr, hgH]
      push_cast at hET ⊢
      omega
    · rw [hgH]
      push_cast
      omega
  · intro h
    exact ⟨h.isChangeMinimal, h.hasFullRank, h.2.2⟩

/-- Var26, Def. 3.1: **`τ` is a point of the space `TM(d, g)`**: up to isomorphism and tropical
modification it is `(φ_M, ℓ_T)` for `M ∈ 𝔽_{d,g}` and lengths `ℓ_T ≥ 0` for which the source keeps
its genus. -/
def MorphismRealization.IsSpacePointOf (τ : MorphismRealization) (d : ℕ) (g : ℤ) : Prop :=
  ∃ (α' β' : Type) (T : Graph α' β') (_ : T.Loopless) (_ : Finite V(T)) (_ : Fintype E(T))
    (M : GluingDatum T d) (ℓ : E(T) → ℝ) (h0 : ∀ t, 0 ≤ ℓ t)
    (hg : (M.graph.contract (M.toDTMorphism.edgesOver (zeroEdges T ℓ))).genus = M.graph.genus),
    M.IsFullRankMinimal g ∧ τ.TropEquiv (M.toDTMorphism.realizationOfNonneg M.isTree ℓ h0 hg)

/-- For `d = n + 1` and `g = 2n` these are the points of `DV19.MorphismRealization.IsSpacePoint`. -/
theorem MorphismRealization.isSpacePointOf_iff {τ : MorphismRealization} {n : ℕ} :
    τ.IsSpacePointOf (n + 1) (2 * n) ↔ τ.IsSpacePoint n := by
  simp only [IsSpacePointOf, IsSpacePoint, GluingDatum.isFullRankMinimal_iff_isFD]

/-- Var26, §3.1: **the fibre of `Π : TM(d, g) → M_g^trop` over the metric graph `Γ`**, of any
combinatorial type. -/
def spaceFibreOf (Γ : Realization) (d : ℕ) (g : ℤ) : Set (Quot MorphismRealization.TropEquiv) :=
  {p | ∃ τ, Quot.mk _ τ = p ∧ τ.IsSpacePointOf d g ∧ τ.sourceRealization.TropEquiv Γ}

theorem spaceFibreOf_eq_spaceFibre (Γ : Realization) (n : ℕ) :
    spaceFibreOf Γ (n + 1) (2 * n) = spaceFibre Γ n := by
  simp only [spaceFibreOf, spaceFibre, MorphismRealization.isSpacePointOf_iff]

namespace DTMorphism

/-- The composite of two isomorphisms of DT-morphisms. -/
def isoTrans {α₁ β₁ α₁' β₁' α₂ β₂ α₂' β₂' α₃ β₃ α₃' β₃' : Type} {G₁ : Graph α₁ β₁}
    {T₁ : Graph α₁' β₁'} {G₂ : Graph α₂ β₂} {T₂ : Graph α₂' β₂'} {G₃ : Graph α₃ β₃}
    {T₃ : Graph α₃' β₃'} [G₁.Loopless] [T₁.Loopless] [G₂.Loopless] [T₂.Loopless] [G₃.Loopless]
    [T₃.Loopless] {φ₁ : DTMorphism G₁ T₁} {φ₂ : DTMorphism G₂ T₂} {φ₃ : DTMorphism G₃ T₃}
    (f : φ₁.Iso φ₂) (g : φ₂.Iso φ₃) : φ₁.Iso φ₃ where
  source := f.source.trans g.source
  target := f.target.trans g.target
  comm_vertex A := by
    simp only [Graph.Iso.trans_vertexEquiv, Equiv.trans_apply, f.comm_vertex, g.comm_vertex]
  comm_edge e := by
    simp only [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply, f.comm_edge, g.comm_edge]
  vertexIndex_eq A := by
    simp only [Graph.Iso.trans_vertexEquiv, Equiv.trans_apply, g.vertexIndex_eq, f.vertexIndex_eq]
  edgeIndex_eq e := by
    simp only [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply, g.edgeIndex_eq, f.edgeIndex_eq]

/-- The degree is invariant under isomorphism. -/
private theorem hasDegree_of_iso {α₁ β₁ α₁' β₁' α₂ β₂ α₂' β₂' : Type} {G₁ : Graph α₁ β₁}
    {T₁ : Graph α₁' β₁'} {G₂ : Graph α₂ β₂} {T₂ : Graph α₂' β₂'} [G₁.Loopless] [T₁.Loopless]
    [G₂.Loopless] [T₂.Loopless] {φ₁ : DTMorphism G₁ T₁} {φ₂ : DTMorphism G₂ T₂}
    (f : φ₁.Iso φ₂) {d : ℕ} (h : φ₂.HasDegree d) : φ₁.HasDegree d := by
  intro v
  refine Eq.trans ?_ (h (f.target.vertexEquiv v))
  simp only [DTMorphism.degreeAt]
  rw [← finsum_comp_equiv f.source.vertexEquiv]
  refine finsum_congr fun A ↦ finsum_congr_Prop (propext ?_) fun _ ↦ (f.vertexIndex_eq A).symm
  rw [← f.comm_vertex, f.target.vertexEquiv.apply_eq_iff_eq]

/-- Isomorphic morphisms have isomorphic contractions, along sets of edges that correspond. -/
theorem nonempty_iso_contract {α₁ β₁ α₁' β₁' α₂ β₂ α₂' β₂' : Type} {G₁ : Graph α₁ β₁}
    {T₁ : Graph α₁' β₁'} {G₂ : Graph α₂ β₂} {T₂ : Graph α₂' β₂'} [G₁.Loopless] [T₁.Loopless]
    [G₂.Loopless] [T₂.Loopless] [Finite V(G₁)] [Finite E(G₁)] [Finite V(T₁)] [Finite E(T₁)]
    [Finite V(G₂)] [Finite E(G₂)] [Finite V(T₂)] [Finite E(T₂)] {φ₁ : DTMorphism G₁ T₁}
    {φ₂ : DTMorphism G₂ T₂} (ψ : φ₁.Iso φ₂) {Z₁ : Set β₁'} {Z₂ : Set β₂'}
    (hZ : ∀ t : E(T₁), t.val ∈ Z₁ ↔ (ψ.target.edgeEquiv t).val ∈ Z₂)
    [(T₁.contract Z₁).Loopless] [(T₂.contract Z₂).Loopless]
    (hG₁ : (G₁.contract (φ₁.edgesOver Z₁)).genus = G₁.genus)
    (hT₁ : (T₁.contract Z₁).genus = T₁.genus)
    (hG₂ : (G₂.contract (φ₂.edgesOver Z₂)).genus = G₂.genus)
    (hT₂ : (T₂.contract Z₂).genus = T₂.genus) :
    ∃ κ : (φ₁.contractMorphism hG₁ hT₁).Iso (φ₂.contractMorphism hG₂ hT₂),
      ∀ t : E(T₁.contract Z₁), (κ.target.edgeEquiv t).val =
        (ψ.target.edgeEquiv ⟨t.val, t.prop.1⟩).val := by
  have hF : ∀ e : E(G₁), e.val ∈ φ₁.edgesOver Z₁ ↔
      (ψ.source.edgeEquiv e).val ∈ φ₂.edgesOver Z₂ := by
    intro e
    have h1 : (ψ.target.edgeEquiv (φ₁.edgeMap e)).val ∈ Z₂ ↔
        (φ₂.edgeMap (ψ.source.edgeEquiv e)).val ∈ Z₂ := by rw [ψ.comm_edge]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨(ψ.source.edgeEquiv e).prop, h1.mp ((hZ _).mp h)⟩,
      fun ⟨_, h⟩ ↦ ⟨e.prop, (hZ _).mpr (h1.mpr h)⟩⟩
  set γ := ψ.source.contract hF with hγ
  set γ' := ψ.target.contract hZ with hγ'
  have hsrc : ∀ a : V(G₁), γ.vertexEquiv (contractVertex _ a) =
      contractVertex _ (ψ.source.vertexEquiv a) := fun a ↦
    ψ.source.contractVertexMap_contractVertex (fun e ↦ (hF e).mp) a
  have htgt : ∀ a : V(T₁), γ'.vertexEquiv (contractVertex _ a) =
      contractVertex _ (ψ.target.vertexEquiv a) := fun a ↦
    ψ.target.contractVertexMap_contractVertex (fun e ↦ (hZ e).mp) a
  have hvm : ∀ (a : V(G₁)), φ₁.contractVertexMap (Z := Z₁) (contractVertex _ a) =
      contractVertex _ (φ₁.vertexMap a) := fun a ↦
    Subtype.ext (φ₁.contractVertexMap_eq (contractVertex _ a) a.prop rfl)
  have hvm₂ : ∀ (a : V(G₂)), φ₂.contractVertexMap (Z := Z₂) (contractVertex _ a) =
      contractVertex _ (φ₂.vertexMap a) := fun a ↦
    Subtype.ext (φ₂.contractVertexMap_eq (contractVertex _ a) a.prop rfl)
  have hsurj : ∀ X : V(G₁.contract (φ₁.edgesOver Z₁)), ∃ a : V(G₁), X = contractVertex _ a := by
    rintro ⟨q, a, ha, hq⟩
    exact ⟨⟨a, ha⟩, Subtype.ext hq.symm⟩
  have hmk : ∀ a b : V(G₁), contractVertex (φ₂.edgesOver Z₂) (ψ.source.vertexEquiv b) =
      contractVertex _ (ψ.source.vertexEquiv a) ↔
        contractVertex (φ₁.edgesOver Z₁) b = contractVertex _ a := by
    intro a b
    rw [← hsrc, ← hsrc, γ.vertexEquiv.apply_eq_iff_eq]
  refine ⟨⟨γ, γ', fun X ↦ ?_, fun e ↦ ?_, fun X ↦ ?_, fun e ↦ ?_⟩, fun t ↦ rfl⟩
  · obtain ⟨a, rfl⟩ := hsurj X
    change γ'.vertexEquiv (φ₁.contractVertexMap (contractVertex _ a)) =
      φ₂.contractVertexMap (γ.vertexEquiv (contractVertex _ a))
    rw [hvm, htgt, hsrc, hvm₂, ψ.comm_vertex]
  · refine Subtype.ext ?_
    exact (show (ψ.target.edgeEquiv (φ₁.edgeMap ⟨e.val, e.prop.1⟩)).val =
      (φ₂.edgeMap (ψ.source.edgeEquiv ⟨e.val, e.prop.1⟩)).val from
        congrArg Subtype.val (ψ.comm_edge _))
  · obtain ⟨a, rfl⟩ := hsurj X
    change φ₂.contractVertexIndex (γ.vertexEquiv (contractVertex _ a)) =
      φ₁.contractVertexIndex (contractVertex _ a)
    rw [hsrc]
    rw [φ₂.contractVertexIndex_eq (contractVertex _ (ψ.source.vertexEquiv a))
        (a := (φ₂.vertexMap (ψ.source.vertexEquiv a)).val)
        (congrArg Subtype.val (congrArg Subtype.val (show
          (⟨contractVertex Z₂ (φ₂.vertexMap (ψ.source.vertexEquiv a)), trivial⟩ :
            {_x // True}) =
          ⟨φ₂.contractVertexMap (contractVertex _ (ψ.source.vertexEquiv a)), trivial⟩ by
            rw [hvm₂]))),
      φ₁.contractVertexIndex_eq (contractVertex _ a) (a := (φ₁.vertexMap a).val)
        (congrArg Subtype.val (hvm a)).symm, DTMorphism.classSum, DTMorphism.classSum,
      ← finsum_comp_equiv ψ.source.vertexEquiv]
    refine finsum_congr fun b ↦ finsum_congr_Prop (propext ?_) fun _ ↦ ψ.vertexIndex_eq b
    have h1 : (φ₂.vertexMap (ψ.source.vertexEquiv b)).val =
        (φ₂.vertexMap (ψ.source.vertexEquiv a)).val ↔
          (φ₁.vertexMap b).val = (φ₁.vertexMap a).val := by
      rw [← ψ.comm_vertex, ← ψ.comm_vertex, Subtype.val_inj,
        ψ.target.vertexEquiv.apply_eq_iff_eq, Subtype.val_inj]
    have h2 := hmk a b
    rw [Subtype.ext_iff, Subtype.ext_iff] at h2
    exact and_congr h2 h1
  · exact ψ.edgeIndex_eq ⟨e.val, e.prop.1⟩

/-- Contracting keeps the full rank: a relation between the columns outside `Z`, extended by `0`,
is one between all columns. -/
private theorem hasFullRank_contractMorphism {α β α' β' : Type} {G : Graph α β}
    {T : Graph α' β'} [G.Loopless] [T.Loopless] [Finite V(G)] [Finite E(G)] [Finite V(T)]
    [Fintype E(T)] (φ : DTMorphism G T) {Z : Set β'} [(T.contract Z).Loopless]
    [Fintype E(T.contract Z)] (hG : G.Connected) (hg : 2 ≤ G.genus)
    (hgF : (G.contract (φ.edgesOver Z)).genus = G.genus) (hgT : (T.contract Z).genus = T.genus)
    (hfr : φ.HasFullRank) : (φ.contractMorphism hgF hgT).HasFullRank := by
  classical
  set F := φ.edgesOver Z with hF
  have hcl : G.CyclesLeave F := cyclesLeave_of_genus_contract_eq hgF
  have : (G.contract F).Loopless := by
    rw [hF]
    infer_instance
  set ψ := φ.contractMorphism hgF hgT with hψ
  have hli : LinearIndependent ℝ ψ.edgeLengthMatrix.col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    set c' : E(T) → ℝ := fun t ↦
      if h : t.val ∈ Z then 0 else c ⟨t.val, t.prop, h⟩ with hc'
    let ι : E(T.contract Z) → E(T) := fun t ↦ ⟨t.val, t.prop.1⟩
    have hι : Function.Injective ι := fun a b h ↦ Subtype.ext (congrArg Subtype.val h :)
    have hrow : ∀ h : E(combinatorialType G), ∑ t, c' t * φ.edgeLengthMatrix h t = 0 := by
      intro h
      -- the columns in `Z` do not count
      have hsum : ∑ t, c' t * φ.edgeLengthMatrix h t =
          ∑ t : E(T.contract Z), c t * φ.edgeLengthMatrix h (ι t) := by
        refine (Fintype.sum_of_injective ι hι _ _ (fun t ht ↦ ?_) fun t ↦ ?_).symm
        · have htZ : t.val ∈ Z := by
            by_contra h'
            exact ht ⟨⟨t.val, t.prop, h'⟩, rfl⟩
          simp only [hc', htZ, ↓reduceDIte, zero_mul]
        · have htZ : (ι t).val ∉ Z := t.prop.2
          simp only [hc', htZ, ↓reduceDIte]
          rfl
      rw [hsum]
      -- an edge of `h` over an edge outside `Z` is not contracted
      have hnot : ∀ (e : E(G)) (t : E(T.contract Z)), φ.edgeMap e = ι t → e.val ∉ F := by
        rintro e t he ⟨heE, h'⟩
        have he' : (φ.edgeMap e).val = t.val := congrArg Subtype.val he
        exact t.prop.2 (he' ▸ h')
      by_cases hsub : h.val ⊆ F
      · refine Finset.sum_eq_zero fun t _ ↦ ?_
        have : φ.edgeLengthMatrix h (ι t) = 0 := by
          rw [DTMorphism.edgeLengthMatrix]
          refine finsum_eq_zero_of_forall_eq_zero fun e ↦ ?_
          rw [finsum_eq_if]
          exact ite_eq_right fun (he : e.val ∈ h.val ∧ φ.edgeMap e = ι t) ↦
            hnot e t he.2 (hsub he.1)
        rw [this, mul_zero]
      obtain ⟨e₀, he₀h, he₀F⟩ := Set.not_subset.mp hsub
      obtain ⟨e₁, he₁, hch⟩ := exists_eq_chain_of_mem_edgeSet h.prop
      have he₀D : e₀ ∈ E(G.deleteDangling) := by
        rw [hch] at he₀h
        exact he₀h.1
      have hch₀ : h.val = chain G e₀ := val_eq_chain_of_mem he₀h
      have hchF : chain (G.contract F) e₀ = h.val \ F := by
        rw [hch₀]
        exact chain_contract hG hcl he₀D he₀F
      have hmem : chain (G.contract F) e₀ ∈ E(combinatorialType (G.contract F)) :=
        chain_mem_edgeSet_combinatorialType hG.contract (by omega)
          ((mem_edgeSet_deleteDangling_contract_iff hG hcl).mpr ⟨he₀D, he₀F⟩)
      set h' : E(combinatorialType (G.contract F)) := ⟨_, hmem⟩ with hh'
      have hentry : ∀ t : E(T.contract Z),
          ψ.edgeLengthMatrix h' t = φ.edgeLengthMatrix h (ι t) := by
        intro t
        rw [DTMorphism.edgeLengthMatrix, DTMorphism.edgeLengthMatrix]
        let j : E(G.contract F) → E(G) := fun e ↦ ⟨e.val, e.prop.1⟩
        have hj : Function.Injective j := fun a b h ↦ Subtype.ext (congrArg Subtype.val h :)
        have : Fintype E(G) := Fintype.ofFinite _
        have : Fintype E(G.contract F) := Fintype.ofFinite _
        rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
        refine Fintype.sum_of_injective j hj _ _ (fun e he ↦ ?_) fun e ↦ ?_
        · rw [finsum_eq_if]
          refine ite_eq_right fun (h1 : e.val ∈ h.val ∧ φ.edgeMap e = ι t) ↦ ?_
          have heF : e.val ∈ F := by
            by_contra h2
            exact he ⟨⟨e.val, e.prop, h2⟩, rfl⟩
          exact hnot e t h1.2 heF
        · refine finsum_congr_Prop (propext ?_) fun _ ↦ rfl
          have h1 : e.val ∈ h'.val ↔ e.val ∈ h.val := by
            change e.val ∈ chain (G.contract F) e₀ ↔ _
            rw [hchF]
            exact and_iff_left e.prop.2
          have h2 : ψ.edgeMap e = t ↔ φ.edgeMap (j e) = ι t := by
            rw [Subtype.ext_iff, Subtype.ext_iff]
            rfl
          exact and_congr h1 h2
      have := congrFun hc h'
      rw [Finset.sum_apply] at this
      simp only [Pi.smul_apply, Matrix.col_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [← this]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [hentry]
    have h0 := Fintype.linearIndependent_iff.mp hfr.linearIndependent c' (funext fun h ↦ by
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, Matrix.col_apply, smul_eq_mul, Pi.zero_apply]
      exact hrow h)
    intro t
    have h1 := h0 (ι t)
    have htZ : (ι t).val ∉ Z := t.prop.2
    simpa only [hc', htZ, ↓reduceDIte] using h1
  rw [DTMorphism.HasFullRank, ← Matrix.rank_transpose]
  have : Fintype E(combinatorialType (G.contract F)) := Fintype.ofFinite _
  exact LinearIndependent.rank_matrix (M := ψ.edgeLengthMatrix.transpose) hli

variable {α β α' β' : Type} {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless]

/-- Var26, §3.2: `φ` is one of **the morphisms whose cones make up the space `TM(d, g)`**: it is
obtained from an element `M` of `𝔽_{d,g}` by contracting a set `Z` of edges of the tree, and the
source keeps its genus. -/
def IsSpaceType (φ : DTMorphism G T) (d : ℕ) (g : ℤ) : Prop :=
  ∃ (α₁ β₁ : Type) (T₁ : Graph α₁ β₁) (_ : T₁.Loopless) (_ : Finite V(T₁)) (_ : Fintype E(T₁))
    (M : GluingDatum T₁ d) (Z : Set β₁) (_ : (T₁.contract Z).Loopless)
    (hG : (M.graph.contract (M.toDTMorphism.edgesOver Z)).genus = M.graph.genus)
    (hT : (T₁.contract Z).genus = T₁.genus),
    M.IsFullRankMinimal g ∧ Nonempty (φ.Iso (M.toDTMorphism.contractMorphism hG hT))

/-- Sanity check, failing: there is no morphism of degree 0. -/
example (φ : DTMorphism G T) (g : ℤ) : ¬ φ.IsSpaceType 0 g := by
  rintro ⟨_, _, _, _, _, _, M, -⟩
  exact absurd M.pos (lt_irrefl 0)

variable [Finite V(G)] [Finite E(G)] [Finite V(T)] [Fintype E(T)]

/-- What the lemmas use of these morphisms. The genus is then at least 2. -/
theorem IsSpaceType.properties {φ : DTMorphism G T} {d : ℕ} {g : ℤ} (h : φ.IsSpaceType d g) :
    G.Connected ∧ T.IsTree ∧ G.genus = g ∧ 2 ≤ g ∧ φ.HasDegree d ∧ φ.HasFullRank := by
  classical
  obtain ⟨α₁, β₁, T₁, i1, i2, i3, M, Z, i4, hGc, hTc, hM, ⟨χ⟩⟩ := h
  have hMG := M.connected_graph
  have : Finite V(M.graph) := by rw [M.vertexSet_graph]; infer_instance
  have : Finite E(M.graph) := by rw [M.edgeSet_graph]; infer_instance
  have : Finite E(T₁) := Finite.of_fintype _
  have h2 := hM.two_le
  have hg2 : 2 ≤ M.graph.genus := by have := hM.2.2; omega
  have hG : G.Connected := (Graph.Iso.connected_iff χ.source).mp hMG.contract
  have hTZ := M.isTree.contract Z
  have hT : T.IsTree := by
    rw [isTree_iff_connected_and_genus_eq_zero]
    refine ⟨(Graph.Iso.connected_iff χ.target).mp hTZ.connected, ?_⟩
    rw [← χ.target.genus_eq]
    exact ((isTree_iff_connected_and_genus_eq_zero _).mp hTZ).2
  have hgG : G.genus = g := by
    rw [← χ.source.genus_eq, hGc]
    exact hM.2.2
  have hdeg := M.toDTMorphism.hasDegree_contractMorphism (Z := Z) hGc hTc hMG M.isTree.1
    (by omega) M.hasDegree_toDTMorphism
  have : Fintype E(T₁.contract Z) := Fintype.ofFinite _
  have hfr := hasFullRank_contractMorphism M.toDTMorphism hMG hg2 hGc hTc hM.2.1
  refine ⟨hG, hT, hgG, h2, hasDegree_of_iso χ hdeg, ?_⟩
  rw [DTMorphism.HasFullRank, χ.rank_edgeLengthMatrix_eq hG, hfr]
  exact (Fintype.card_congr χ.target.edgeEquiv).symm

/-! Proof devices for Lemma 3.4. -/

section Fibre

/-- An isomorphism of graphs induces one of their stable models `H`, with the chains as edges. -/
private theorem exists_combinatorialTypeIso {α₂ β₂ : Type} {G₂ : Graph α₂ β₂} [G₂.Loopless]
    [Finite V(G₂)] [Finite E(G₂)] (γ : G.Iso G₂) (hG : G.Connected) (hg : 2 ≤ G.genus) :
    ∃ f : (combinatorialType G).Iso (combinatorialType G₂),
      ∀ h, f.edgeEquiv h = γ.combinatorialTypeEdgeEquiv hG h := by
  classical
  have hG₂ : G₂.Connected := (Graph.Iso.connected_iff γ).mpr hG
  have h0 : ∀ e ∈ (∅ : Set β), e ∉ E(G) := fun _ h ↦ absurd h (Set.notMem_empty _)
  have h0' : ∀ e ∈ (∅ : Set β₂), e ∉ E(G₂) := fun _ h ↦ absurd h (Set.notMem_empty _)
  have := (isoContract h0).symm.loopless
  have := (isoContract h0').symm.loopless
  have hS : ∀ c ∈ E(combinatorialType G), ¬ c ⊆ ∅ := fun c hc h ↦ by
    obtain ⟨e, he, rfl⟩ := exists_eq_chain_of_mem_edgeSet hc
    exact h (mem_chain_self he)
  have hS' : ∀ c ∈ E(combinatorialType G₂), ¬ c ⊆ ∅ := fun c hc h ↦ by
    obtain ⟨e, he, rfl⟩ := exists_eq_chain_of_mem_edgeSet hc
    exact h (mem_chain_self he)
  obtain ⟨f, hf⟩ := exists_iso_combinatorialType_of_iso_contract hG hg
    (isoContract h0).genus_eq hS hG₂ (isoContract h0').genus_eq hS'
    ((isoContract h0).symm.trans (γ.trans (isoContract h0'))) (Graph.Iso.refl _)
  refine ⟨f, fun h ↦ Subtype.ext ?_⟩
  obtain ⟨e, he, hh⟩ := exists_eq_chain_of_mem_edgeSet h.prop
  have heG : e ∈ E(G) := edgeSet_deleteDangling_subset he
  have hmem : e ∈ h.val := hh ▸ mem_chain_self he
  let e₀ : E(G.contract ∅) := ⟨e, by rw [edgeSet_contract]; exact ⟨heG, Set.notMem_empty _⟩⟩
  have h3 : (isoContract h0).symm.edgeEquiv e₀ = ⟨e, heG⟩ := by
    rw [Graph.Iso.symm_edgeEquiv, Equiv.symm_apply_eq]
    exact Subtype.ext (isoContract_edgeEquiv_val h0 ⟨e, heG⟩).symm
  have h1 := hf h e₀ (by rw [Graph.Iso.refl_edgeEquiv]; exact hmem)
  simp only [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply, isoContract_edgeEquiv_val, h3] at h1
  have h2 : (γ.edgeEquiv ⟨e, heG⟩).val ∈ (γ.combinatorialTypeEdgeEquiv hG h).val :=
    (mem_combinatorialTypeEdgeEquiv γ hG h ⟨e, heG⟩).mpr hmem
  rw [val_eq_chain_of_mem h2, val_eq_chain_of_mem h1]

omit [Finite V(T)] [Fintype E(T)] in
/-- `Aut_φ H(φ)` consists of automorphisms of the graph `H(φ)`. -/
private theorem exists_iso_of_mem_typeAut {φ : DTMorphism G T} {hG : G.Connected}
    (hg : 2 ≤ G.genus) {σ : Equiv.Perm E(combinatorialType G)} (hσ : σ ∈ φ.typeAut hG) :
    ∃ f : (combinatorialType G).Iso (combinatorialType G), f.edgeEquiv = σ := by
  obtain ⟨ψ, rfl⟩ := hσ
  obtain ⟨f, hf⟩ := exists_combinatorialTypeIso ψ.source hG hg
  exact ⟨f, Equiv.ext hf⟩

/-- `(φ, ℓ_T)` for `ℓ_T > 0` is `(φ, ℓ_T)` for `ℓ_T ≥ 0` with nothing contracted. -/
private theorem exists_realization_tropEquiv_realizationOfNonneg (φ : DTMorphism G T)
    (hT : T.IsTree) {ℓ : β' → ℝ} (hℓ : ∀ t ∈ E(T), 0 < ℓ t) :
    ∃ (h0 : ∀ t : E(T), 0 ≤ ℓ t.val)
      (hg : (G.contract (φ.edgesOver (zeroEdges T fun t : E(T) ↦ ℓ t.val))).genus = G.genus),
      (φ.realization ℓ hℓ).TropEquiv
        (φ.realizationOfNonneg hT (fun t : E(T) ↦ ℓ t.val) h0 hg) := by
  classical
  have hZ : zeroEdges T (fun t : E(T) ↦ ℓ t.val) = ∅ :=
    Set.eq_empty_of_forall_notMem fun t ⟨ht, h⟩ ↦ (hℓ _ ht).ne' h
  have hF : φ.edgesOver (zeroEdges T (fun t : E(T) ↦ ℓ t.val)) = ∅ := by
    rw [hZ]
    exact Set.eq_empty_of_forall_notMem fun e ⟨_, h⟩ ↦ h
  set γ := isoContract (G := G) (S := φ.edgesOver (zeroEdges T fun t : E(T) ↦ ℓ t.val))
    (fun e he ↦ by rw [hF] at he; exact he.elim) with hγ
  set γ' := isoContract (G := T) (S := zeroEdges T fun t : E(T) ↦ ℓ t.val)
    (fun e he ↦ by rw [hZ] at he; exact he.elim) with hγ'
  have hg := γ.genus_eq
  refine ⟨fun t ↦ (hℓ _ t.prop).le, hg, .rel _ _ (.isometry (.iso
    ⟨⟨γ, γ', fun A ↦ ?_, fun e ↦ ?_, fun A ↦ ?_, fun e ↦ rfl⟩, fun t ↦ ?_⟩))⟩
  · exact Subtype.ext (φ.contractVertexMap_eq (γ.vertexEquiv A) A.prop rfl).symm
  · exact Subtype.ext rfl
  · change φ.contractVertexIndex (γ.vertexEquiv A) = φ.vertexIndex A
    have : (T.contract (zeroEdges T fun t : E(T) ↦ ℓ t.val)).Loopless := (hT.contract _).loopless
    rw [φ.contractVertexIndex_eq (γ.vertexEquiv A) (a := (φ.vertexMap A).val)
      (φ.contractVertexMap_eq (γ.vertexEquiv A) A.prop rfl).symm, DTMorphism.classSum]
    refine (finsum_congr (g := fun B ↦ ∑ᶠ _ : B = A, φ.vertexIndex B) fun B ↦ ?_).trans
      finsum_cond_eq_left
    refine finsum_congr_Prop (propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩) fun _ ↦ rfl
    · exact γ.vertexEquiv.injective (Subtype.ext h.1)
    · subst h
      exact ⟨rfl, rfl⟩
  · change (if ht : t.val ∈ E(T) then ℓ t.val else 0) = ℓ t.val
    exact dite_eq_left t.prop

/-- The source of `(φ, ℓ_T)`, `ℓ_T > 0`, is the metric graph `(H(φ), A_φ ℓ_T)`. -/
theorem sourceRealization_realization_tropEquiv (φ : DTMorphism G T) (hG : G.Connected)
    (hg : 2 ≤ G.genus) (hT : T.IsTree) {ℓ : β' → ℝ} (hℓ : ∀ t ∈ E(T), 0 < ℓ t)
    {y : E(combinatorialType G) → ℝ} (hyℓ : ∀ x, ∑ t : E(T), φ.edgeLengthMatrix x t * ℓ t = y x)
    (hV : V(combinatorialType G).Finite) (hE : E(combinatorialType G).Finite)
    (hy : y ∈ DV19.closedCone (combinatorialType G)) :
    (φ.realization ℓ hℓ).sourceRealization.TropEquiv
      (Realization.ofClosedCone (combinatorialType G) hV hE hy) := by
  have : Finite E(T) := Finite.of_fintype _
  obtain ⟨h0, hg0, h⟩ := exists_realization_tropEquiv_realizationOfNonneg φ hT hℓ
  exact (MorphismRealization.TropEquiv.sourceRealization h).trans _ _ _
    (φ.sourceRealization_realizationOfNonneg_tropEquiv hG hT hg _ h0 hg0
      (funext fun x ↦ (hyℓ x).symm) hV hE hy)

/-- Positive lengths lie in the closed cone of `H`. -/
theorem mem_closedCone_of_pos {α₀ β₀ : Type} {H : Graph α₀ β₀} {y : E(H) → ℝ}
    (hy : ∀ e, 0 < y e) : y ∈ DV19.closedCone H := by
  have h0 : ∀ e ∈ zeroEdges H y, e ∉ E(H) := fun e ⟨he, h0⟩ _ ↦ (hy ⟨e, he⟩).ne' h0
  exact ⟨fun e ↦ (hy e).le, (isoContract h0).genus_eq⟩

omit [Finite V(G)] [Finite V(T)] in
/-- The points of `C_φ` are positive: every edge of `H(φ)` has an edge of `G`. -/
theorem pos_of_mem_cone {φ : DTMorphism G T} {y : E(combinatorialType G) → ℝ}
    (hy : y ∈ φ.cone) (h : E(combinatorialType G)) : 0 < y h := by
  classical
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨e₀, he₀, hch⟩ := exists_eq_chain_of_mem_edgeSet h.prop
  let e : E(G) := ⟨e₀, edgeSet_deleteDangling_subset he₀⟩
  have he : e.val ∈ h.val := hch ▸ mem_chain_self he₀
  have : Fintype E(G) := Fintype.ofFinite _
  have hpos : 0 < φ.edgeLengthMatrix h (φ.edgeMap e) := by
    rw [DTMorphism.edgeLengthMatrix, finsum_eq_sum_of_fintype]
    refine Finset.sum_pos' (fun a _ ↦ finsum_nonneg fun _ ↦ div_nonneg zero_le_one
      (Nat.cast_nonneg _)) ⟨e, Finset.mem_univ _, ?_⟩
    have hc : e.val ∈ h.val ∧ φ.edgeMap e = φ.edgeMap e := ⟨he, rfl⟩
    rw [finsum_eq_if, ite_eq_left hc]
    exact div_pos one_pos (by exact_mod_cast φ.edgeIndex_pos e)
  exact Finset.sum_pos' (fun t _ ↦ mul_nonneg (φ.edgeLengthMatrix_nonneg _ _) (hz t).le)
    ⟨_, Finset.mem_univ _, mul_pos hpos (hz _)⟩

/-- The tropical morphisms of a cell `C_φ` of the space are points of the space. -/
theorem IsSpaceType.isSpacePointOf_realization {φ : DTMorphism G T} {d : ℕ} {g : ℤ}
    (h : φ.IsSpaceType d g) {ℓ : β' → ℝ} (hℓ : ∀ t ∈ E(T), 0 < ℓ t) :
    (φ.realization ℓ hℓ).IsSpacePointOf d g := by
  classical
  obtain ⟨α₁, β₁, T₁, i1, i2, i3, M, Z, i4, hGc, hTc, hM, ⟨χ⟩⟩ := h
  have : Finite E(T₁) := Finite.of_fintype _
  have : Finite V(M.graph) := by rw [M.vertexSet_graph]; infer_instance
  have : Finite E(M.graph) := by rw [M.edgeSet_graph]; infer_instance
  have : Fintype E(T₁.contract Z) := Fintype.ofFinite _
  -- lengths `0` on `Z`, and those of `ℓ` on the other edges
  set ℓ₁ : E(T₁) → ℝ := fun t ↦ if ht : t.val ∈ Z then 0 else
    ℓ (χ.target.edgeEquiv.symm ⟨t.val, t.prop, ht⟩).val with hℓ₁
  have hpos : ∀ t : E(T₁), t.val ∉ Z → 0 < ℓ₁ t := fun t ht ↦ by
    simp only [hℓ₁, ht, ↓reduceDIte]
    exact hℓ _ (χ.target.edgeEquiv.symm _).prop
  have h0 : ∀ t, 0 ≤ ℓ₁ t := fun t ↦ by
    by_cases ht : t.val ∈ Z
    · simp [hℓ₁, ht]
    · exact (hpos t ht).le
  have hZ : ∀ t : E(T₁), t.val ∈ Z ↔ t.val ∈ zeroEdges T₁ ℓ₁ := by
    intro t
    constructor
    · exact fun ht ↦ ⟨t.prop, by simp [hℓ₁, ht]⟩
    · rintro ⟨_, h⟩
      by_contra ht
      exact (hpos t ht).ne' h
  have hF : M.toDTMorphism.edgesOver (zeroEdges T₁ ℓ₁) = M.toDTMorphism.edgesOver Z := by
    ext e
    exact ⟨fun ⟨he, h⟩ ↦ ⟨he, (hZ (M.toDTMorphism.edgeMap ⟨e, he⟩)).mpr h⟩,
      fun ⟨he, h⟩ ↦ ⟨he, (hZ (M.toDTMorphism.edgeMap ⟨e, he⟩)).mp h⟩⟩
  have hgG : (M.graph.contract (M.toDTMorphism.edgesOver (zeroEdges T₁ ℓ₁))).genus =
      M.graph.genus := by
    rw [hF]
    exact hGc
  have : (T₁.contract (zeroEdges T₁ ℓ₁)).Loopless := (M.isTree.contract _).loopless
  have : Fintype E(T₁.contract (zeroEdges T₁ ℓ₁)) := Fintype.ofFinite _
  have hgT : (T₁.contract (zeroEdges T₁ ℓ₁)).genus = T₁.genus := by
    rw [((isTree_iff_connected_and_genus_eq_zero _).mp (M.isTree.contract _)).2,
      ((isTree_iff_connected_and_genus_eq_zero _).mp M.isTree).2]
  obtain ⟨κ, hκ⟩ := nonempty_iso_contract (φ₁ := M.toDTMorphism) (φ₂ := M.toDTMorphism)
    (Iso.refl M.toDTMorphism) (Z₁ := Z) (Z₂ := zeroEdges T₁ ℓ₁)
    (fun t ↦ by
      change t.val ∈ Z ↔ ((Graph.Iso.refl T₁).edgeEquiv t).val ∈ zeroEdges T₁ ℓ₁
      rw [Graph.Iso.refl_edgeEquiv]
      exact hZ t) hGc hTc hgG hgT
  set ρ := isoTrans χ κ with hρ
  set L : β₁ → ℝ := fun t ↦ if ht : t ∈ E(T₁) then ℓ₁ ⟨t, ht⟩ else 0 with hL
  have hLpos : ∀ t ∈ E(T₁.contract (zeroEdges T₁ ℓ₁)), 0 < L t := fun t ht ↦ by
    obtain ⟨h1, h2⟩ := ht
    have h1' : t ∈ E(T₁) := h1
    simp only [hL, h1', ↓reduceDIte]
    exact lt_of_le_of_ne (h0 _) fun h ↦ h2 ⟨h1', h.symm⟩
  have hiso : (φ.realization ℓ hℓ).TropEquiv
      (M.toDTMorphism.realizationOfNonneg M.isTree ℓ₁ h0 hgG) := by
    change (φ.realization ℓ hℓ).TropEquiv
      ((M.toDTMorphism.contractMorphism hgG hgT).realization L hLpos)
    refine realization_tropEquiv_of_iso ρ fun t ↦ ?_
    have hρt : (ρ.target.edgeEquiv t).val = (χ.target.edgeEquiv t).val := by
      have h1 : ρ.target.edgeEquiv t = κ.target.edgeEquiv (χ.target.edgeEquiv t) := by
        rw [show ρ.target = χ.target.trans κ.target from rfl]
        erw [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply]
      rw [h1, hκ]
      change ((Graph.Iso.refl T₁).edgeEquiv ⟨_, (χ.target.edgeEquiv t).prop.1⟩).val = _
      erw [Graph.Iso.refl_edgeEquiv]
      rfl
    rw [hρt]
    have ht := (χ.target.edgeEquiv t).prop
    have h1 : (χ.target.edgeEquiv t).val ∈ E(T₁) := ht.1
    have h2 : (χ.target.edgeEquiv t).val ∉ Z := ht.2
    simp only [hL, hℓ₁, h1, h2, ↓reduceDIte]
    exact congrArg (fun s ↦ ℓ s.val) (χ.target.edgeEquiv.symm_apply_apply t)
  exact ⟨α₁, β₁, T₁, i1, i2, i3, M, ℓ₁, h0, hgG, hM, hiso⟩

/-- **The fibre over `(H(φ), y)` in the cell of `φ`:** it consists of the classes of the tropical
morphisms at the points of the orbit `Aut H(φ) · y` that lie in `C_φ`. -/
theorem IsSpaceType.exists_range_eq {φ : DTMorphism G T} {d : ℕ} {g : ℤ}
    (h : φ.IsSpaceType d g) (hG : G.Connected) {y : E(combinatorialType G) → ℝ}
    (hy : y ∈ DV19.closedCone (combinatorialType G)) (hyφ : y ∈ φ.cone) :
    ∃ (τ : ↥(Set.range (fun γ : (combinatorialType G).Iso (combinatorialType G) ↦
          y ∘ γ.edgeEquiv) ∩ φ.cone) → MorphismRealization),
      (∀ z, φ.Realizes z.val (τ z)) ∧
        spaceFibreOf (Realization.ofClosedCone (combinatorialType G) (Set.toFinite _)
          (Set.toFinite _) hy) d g ∩ φ.cell = Set.range fun z ↦ Quot.mk _ (τ z) := by
  classical
  obtain ⟨-, hT, hgG, h2, -, hfr⟩ := h.properties
  have hg : 2 ≤ G.genus := by omega
  choose τ hτ using fun z : ↥(Set.range (fun γ : (combinatorialType G).Iso (combinatorialType G) ↦
      y ∘ γ.edgeEquiv) ∩ φ.cone) ↦ φ.mem_cone_iff_exists_realizes.mp z.prop.2
  refine ⟨τ, hτ, Set.Subset.antisymm ?_ ?_⟩
  · rintro p ⟨⟨σ₀, rfl, -, hsrc⟩, w, τ₀, hq, ℓ, hℓ, hw, hτ₀⟩
    have htt : σ₀.TropEquiv τ₀ := tropEquiv_of_quot_eq hq.symm
    have hsrc' : (φ.realization ℓ hℓ).sourceRealization.TropEquiv
        (Realization.ofClosedCone (combinatorialType G) (Set.toFinite _) (Set.toFinite _) hy) :=
      (MorphismRealization.TropEquiv.sourceRealization
        ((Relation.EqvGen.symm _ _ hτ₀).trans _ _ _ (Relation.EqvGen.symm _ _ htt))).trans
        _ _ _ hsrc
    let : Fintype E((φ.realization ℓ hℓ).target) := inferInstanceAs (Fintype E(T))
    obtain ⟨f, hf⟩ := MorphismRealization.exists_iso_of_sourceRealization_tropEquiv
      (H := combinatorialType G) (φ.realization ℓ hℓ) hG hg
      (fun x hx ↦ three_le_degree_combinatorialType hG hg hx) hy (pos_of_mem_cone hyφ) hsrc'
    let f' : (combinatorialType G).Iso (combinatorialType G) := f
    have hf' : ∀ x, ∑ t : E(T), φ.edgeLengthMatrix (f'.edgeEquiv x) t * ℓ t = y x := hf
    have hwf : ∀ x, w (f'.edgeEquiv x) = y x := fun x ↦ by
      rw [← hw]
      exact hf' x
    have hwS : w ∈ Set.range (fun γ : (combinatorialType G).Iso (combinatorialType G) ↦
        y ∘ γ.edgeEquiv) ∩ φ.cone := by
      refine ⟨⟨f'.symm, funext fun x ↦ ?_⟩,
        φ.mem_cone_iff_exists_realizes.mpr ⟨τ₀, ℓ, hℓ, hw, hτ₀⟩⟩
      change y (f'.symm.edgeEquiv x) = w x
      rw [← hwf, Graph.Iso.symm_edgeEquiv, Equiv.apply_symm_apply]
    refine ⟨⟨w, hwS⟩, hq ▸ Quot.sound ?_⟩
    obtain ⟨ℓ', hℓ', hw', hτ'⟩ := hτ ⟨w, hwS⟩
    have h12 := (φ.realizes_tropEquiv_iff hG hg hT hfr (hτ ⟨w, hwS⟩)
      (show φ.Realizes w τ₀ from ⟨ℓ, hℓ, hw, hτ₀⟩)).mpr
      ⟨1, one_mem _, funext fun x ↦ rfl⟩
    exact h12
  · rintro p ⟨⟨z, hz⟩, rfl⟩
    refine ⟨⟨τ ⟨z, hz⟩, rfl, ?_⟩, z, τ ⟨z, hz⟩, rfl, hτ ⟨z, hz⟩⟩
    obtain ⟨ℓ, hℓ, hzℓ, hτz⟩ := hτ ⟨z, hz⟩
    obtain ⟨γ, hγ⟩ := hz.1
    have hzpos := pos_of_mem_cone hz.2
    have hzc := mem_closedCone_of_pos hzpos
    refine ⟨?_, ?_⟩
    · obtain ⟨α₁, β₁, T₁, i1, i2, i3, M, ℓ₁, h0, hg₁, hM, he⟩ :=
        h.isSpacePointOf_realization hℓ
      exact ⟨α₁, β₁, T₁, i1, i2, i3, M, ℓ₁, h0, hg₁, hM, hτz.trans _ _ _ he⟩
    · have h1 := (MorphismRealization.TropEquiv.sourceRealization hτz).trans _ _ _
        (sourceRealization_realization_tropEquiv φ hG hg hT hℓ hzℓ (Set.toFinite _)
          (Set.toFinite _) hzc)
      refine h1.trans _ _ _ ?_
      have hy' := closedCone_iso γ.symm hy
      have hyz : (fun h ↦ y (γ.symm.edgeEquiv.symm h)) = z := by
        funext x
        rw [← hγ]
        simp [Graph.Iso.symm_edgeEquiv]
      have hiso : (Realization.ofClosedCone (combinatorialType G) (Set.toFinite _)
          (Set.toFinite _) hy).TropEquiv (Realization.ofClosedCone (combinatorialType G)
            (Set.toFinite _) (Set.toFinite _) hy') :=
        .rel _ _ (.isometry (.iso (isLengthIso_ofClosedCone γ.symm _ _ _ _ hy)))
      subst hyz
      exact Relation.EqvGen.symm _ _ hiso

omit [Finite V(T)] [Fintype E(T)] in
/-- Two orbits of `Aut_φ H(φ)` are equal iff the second point lies in the first one. -/
private theorem orbit_eq_iff {φ : DTMorphism G T} {hG : G.Connected}
    (a b : E(combinatorialType G) → ℝ) :
    {z' | ∃ σ ∈ φ.typeAut hG, z' = a ∘ σ.symm} = {z' | ∃ σ ∈ φ.typeAut hG, z' = b ∘ σ.symm} ↔
      ∃ σ ∈ φ.typeAut hG, b = a ∘ σ.symm := by
  constructor
  · intro h
    have hb : b ∈ {z' | ∃ σ ∈ φ.typeAut hG, z' = b ∘ σ.symm} := ⟨1, one_mem _, rfl⟩
    rw [← h] at hb
    exact hb
  · rintro ⟨σ, hσ, rfl⟩
    ext w
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      refine ⟨ρ * σ⁻¹, mul_mem hρ (inv_mem hσ), funext fun x ↦ ?_⟩
      simp [Equiv.Perm.mul_def, Equiv.Perm.inv_def]
    · rintro ⟨ρ, hρ, rfl⟩
      refine ⟨ρ * σ, mul_mem hρ hσ, funext fun x ↦ ?_⟩
      simp [Equiv.Perm.mul_def]

end Fibre

/-- **Var26, Lemma 3.4.** Let `y ∈ C_φ`, for a cell of the space `TM(d, g)`, and let `(H(φ), y)` be
the metric graph that it defines. The number of points of the fibre of `Π` over it in the cell
`C_φ / ≅` is the number of orbits of `Aut_φ H(φ)` in the part of the orbit `Aut H(φ) · y` that lies
in `C_φ`. -/
theorem IsSpaceType.ncard_spaceFibreOf_inter_cell {φ : DTMorphism G T} {d : ℕ} {g : ℤ}
    (h : φ.IsSpaceType d g) (hG : G.Connected) {y : E(combinatorialType G) → ℝ}
    (hy : y ∈ DV19.closedCone (combinatorialType G)) (hyφ : y ∈ φ.cone) :
    (spaceFibreOf (Realization.ofClosedCone (combinatorialType G) (Set.toFinite _)
      (Set.toFinite _) hy) d g ∩ φ.cell).ncard =
      ((fun z : E(combinatorialType G) → ℝ ↦ {z' | ∃ σ ∈ φ.typeAut hG, z' = z ∘ σ.symm}) ''
        (Set.range (fun γ : (combinatorialType G).Iso (combinatorialType G) ↦ y ∘ γ.edgeEquiv) ∩
          φ.cone)).ncard := by
  classical
  obtain ⟨-, hT, hgG, h2, -, hfr⟩ := h.properties
  have hg : 2 ≤ G.genus := by omega
  set S := Set.range (fun γ : (combinatorialType G).Iso (combinatorialType G) ↦ y ∘ γ.edgeEquiv) ∩
    φ.cone with hS
  obtain ⟨τ, hτ, heq⟩ : ∃ τ : S → MorphismRealization, (∀ z, φ.Realizes z.val (τ z)) ∧
      spaceFibreOf (Realization.ofClosedCone (combinatorialType G) (Set.toFinite _)
        (Set.toFinite _) hy) d g ∩ φ.cell = Set.range fun z ↦ Quot.mk _ (τ z) :=
    h.exists_range_eq hG hy hyφ
  set O : (E(combinatorialType G) → ℝ) → Set (E(combinatorialType G) → ℝ) :=
    fun z ↦ {z' | ∃ σ ∈ φ.typeAut hG, z' = z ∘ σ.symm} with hO
  have hker : Setoid.ker (fun z : S ↦ Quot.mk MorphismRealization.TropEquiv (τ z)) =
      Setoid.ker (fun z : S ↦ O z.val) := by
    refine Setoid.ext fun a b ↦ ?_
    change Quot.mk MorphismRealization.TropEquiv (τ a) = Quot.mk _ (τ b) ↔ O a.val = O b.val
    rw [hO, orbit_eq_iff]
    constructor
    · intro h
      exact (φ.realizes_tropEquiv_iff hG hg hT hfr (hτ a) (hτ b)).mp (tropEquiv_of_quot_eq h)
    · intro h
      exact Quot.sound ((φ.realizes_tropEquiv_iff hG hg hT hfr (hτ a) (hτ b)).mpr h)
  have himage : O '' S = Set.range (fun z : S ↦ O z.val) := Set.image_eq_range _ _
  rw [heq, himage, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    ← Nat.card_congr (Setoid.quotientKerEquivRange
      (fun z : S ↦ Quot.mk MorphismRealization.TropEquiv (τ z))),
    ← Nat.card_congr (Setoid.quotientKerEquivRange (fun z : S ↦ O z.val)), hker]

/-- **Var26, Lemma 3.4, for general edge lengths** (`y` has trivial stabiliser in `Aut H(φ)`): that
number is `|Aut H(φ) · y ∩ C_φ| / |Aut_φ H(φ)|`. -/
theorem IsSpaceType.ncard_spaceFibreOf_inter_cell_mul {φ : DTMorphism G T} {d : ℕ} {g : ℤ}
    (h : φ.IsSpaceType d g) (hG : G.Connected) {y : E(combinatorialType G) → ℝ}
    (hy : y ∈ DV19.closedCone (combinatorialType G)) (hyφ : y ∈ φ.cone)
    (hst : HasTrivialStabilizer (combinatorialType G) y) :
    (spaceFibreOf (Realization.ofClosedCone (combinatorialType G) (Set.toFinite _)
      (Set.toFinite _) hy) d g ∩ φ.cell).ncard * Nat.card (φ.typeAut hG) =
      (Set.range (fun γ : (combinatorialType G).Iso (combinatorialType G) ↦ y ∘ γ.edgeEquiv) ∩
        φ.cone).ncard := by
  classical
  obtain ⟨-, hT, hgG, h2, -, hfr⟩ := h.properties
  have hg : 2 ≤ G.genus := by omega
  rw [h.ncard_spaceFibreOf_inter_cell hG hy hyφ]
  set S := Set.range (fun γ : (combinatorialType G).Iso (combinatorialType G) ↦ y ∘ γ.edgeEquiv) ∩
    φ.cone with hS
  set O : (E(combinatorialType G) → ℝ) → Set (E(combinatorialType G) → ℝ) :=
    fun z ↦ {z' | ∃ σ ∈ φ.typeAut hG, z' = z ∘ σ.symm} with hO
  have hclosed : ∀ z ∈ S, ∀ σ ∈ φ.typeAut hG, z ∘ σ.symm ∈ S := by
    rintro z ⟨⟨γ, hγ⟩, hz⟩ σ hσ
    obtain ⟨f, hf⟩ := exists_iso_of_mem_typeAut hg (inv_mem hσ)
    refine ⟨⟨f.trans γ, funext fun x ↦ ?_⟩, ?_⟩
    · rw [← hγ]
      simp [Graph.Iso.trans_edgeEquiv, hf, Equiv.Perm.inv_def]
    · obtain ⟨ψ, rfl⟩ := hσ
      obtain ⟨ℓ, hℓ, hzℓ⟩ : ∃ ℓ : β' → ℝ, (∀ t ∈ E(T), 0 < ℓ t) ∧
          ∀ x, ∑ t : E(T), φ.edgeLengthMatrix x t * ℓ t = z x := by
        obtain ⟨_, ℓ, hℓ, hzℓ, -⟩ := φ.mem_cone_iff_exists_realizes.mp hz
        exact ⟨ℓ, hℓ, hzℓ⟩
      obtain ⟨ℓ₂, hℓ₂, h12⟩ := exists_lengths_iso ψ.target hℓ
      refine φ.mem_cone_iff_exists_realizes.mpr ⟨_, ℓ₂, hℓ₂, fun x ↦ ?_, Relation.EqvGen.refl _⟩
      obtain ⟨x, rfl⟩ := (ψ.source.combinatorialTypeEdgeEquiv hG).surjective x
      rw [Function.comp_apply, Equiv.symm_apply_apply, ← hzℓ]
      exact sum_edgeLengthMatrix_iso ψ hG h12 x
  choose r hr using fun o : O '' S ↦ o.prop
  let Φ : (O '' S) × φ.typeAut hG → S := fun p ↦
    ⟨r p.1 ∘ (p.2 : Equiv.Perm E(combinatorialType G)).symm,
      hclosed _ (hr p.1).1 _ p.2.prop⟩
  have hOΦ : ∀ p, O (Φ p).val = p.1.val := fun p ↦ by
    rw [← (hr p.1).2]
    exact ((orbit_eq_iff (r p.1) (Φ p).val).mpr ⟨p.2, p.2.prop, rfl⟩).symm
  have hΦ : Function.Bijective Φ := by
    constructor
    · rintro ⟨o, σ⟩ ⟨o', σ'⟩ h
      have ho : o = o' := Subtype.ext (by rw [← hOΦ (o, σ), ← hOΦ (o', σ'), h])
      subst ho
      have h' : r o ∘ (σ : Equiv.Perm E(combinatorialType G)).symm =
          r o ∘ (σ' : Equiv.Perm E(combinatorialType G)).symm := congrArg Subtype.val h
      obtain ⟨γ, hγ⟩ := (hr o).1.1
      obtain ⟨f, hf⟩ := exists_iso_of_mem_typeAut hg (mul_mem (inv_mem σ.prop) σ'.prop)
      have hfix : ∀ x, r o (f.edgeEquiv x) = r o x := by
        intro x
        have h1 := congrFun h' ((σ' : Equiv.Perm E(combinatorialType G)) x)
        simp only [Function.comp_apply, Equiv.symm_apply_apply] at h1
        rw [hf]
        exact h1
      have htriv := hst (γ.symm.trans (f.trans γ)) fun x ↦ by
        have h1 := hfix (γ.edgeEquiv.symm x)
        rw [← hγ] at h1
        simpa [Graph.Iso.trans_edgeEquiv, Graph.Iso.symm_edgeEquiv] using h1
      have hfid : ∀ x, f.edgeEquiv x = x := fun x ↦ by
        have h1 := htriv (γ.edgeEquiv x)
        simp only [Graph.Iso.trans_edgeEquiv, Graph.Iso.symm_edgeEquiv, Equiv.trans_apply,
          Equiv.symm_apply_apply] at h1
        exact γ.edgeEquiv.injective h1
      have h1 : (σ : Equiv.Perm E(combinatorialType G))⁻¹ * σ' = 1 := by
        rw [← hf]
        exact Equiv.ext hfid
      exact Prod.ext rfl (Subtype.ext (inv_mul_eq_one.mp h1))
    · rintro ⟨z, hz⟩
      let o : O '' S := ⟨O z, z, hz, rfl⟩
      obtain ⟨σ, hσ, h⟩ := (orbit_eq_iff (r o) z).mp (hr o).2
      exact ⟨(o, ⟨σ, hσ⟩), Subtype.ext h.symm⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective Φ hΦ)

end DTMorphism

/-! ### The decomposition into cells, and the finite fibres -/

/-- The part of any fibre in a cell of the space is finite: it is empty, or a fibre over
`(H(φ), y)` with `y ∈ C_φ`. -/
private theorem DTMorphism.IsSpaceType.finite_spaceFibreOf_inter_cell {α β α' β' : Type}
    {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless] [Finite V(G)] [Finite E(G)]
    [Finite V(T)] [Fintype E(T)] {φ : DTMorphism G T} {d : ℕ} {g : ℤ} (h : φ.IsSpaceType d g)
    (Γ : Realization) : (spaceFibreOf Γ d g ∩ φ.cell).Finite := by
  classical
  rcases (spaceFibreOf Γ d g ∩ φ.cell).eq_empty_or_nonempty with
    he | ⟨p, ⟨σ₀, rfl, -, hsrc⟩, w, τ₀, hq, ℓ, hℓ, hw, hτ₀⟩
  · rw [he]
    exact Set.finite_empty
  obtain ⟨hG, hT, hgG, h2, -, -⟩ := h.properties
  have hg : 2 ≤ G.genus := by omega
  have hwφ : w ∈ φ.cone := φ.mem_cone_iff_exists_realizes.mpr ⟨τ₀, ℓ, hℓ, hw, hτ₀⟩
  have hwc := DTMorphism.mem_closedCone_of_pos (DTMorphism.pos_of_mem_cone hwφ)
  -- `Γ` is `(H(φ), w)`
  have htt : σ₀.TropEquiv τ₀ :=
    (Equivalence.eqvGen_iff (Relation.EqvGen.equivalence _)).mp (Quot.eqvGen_exact hq.symm)
  have hΓ : Γ.TropEquiv (Realization.ofClosedCone (combinatorialType G) (Set.toFinite _)
      (Set.toFinite _) hwc) :=
    (Relation.EqvGen.symm _ _ hsrc).trans _ _ _
      ((MorphismRealization.TropEquiv.sourceRealization (htt.trans _ _ _ hτ₀)).trans _ _ _
        (DTMorphism.sourceRealization_realization_tropEquiv φ hG hg hT hℓ hw (Set.toFinite _)
          (Set.toFinite _) hwc))
  have hfib : spaceFibreOf Γ d g = spaceFibreOf (Realization.ofClosedCone (combinatorialType G)
      (Set.toFinite _) (Set.toFinite _) hwc) d g := by
    ext q
    constructor
    · rintro ⟨τ, h1, h2, h3⟩
      exact ⟨τ, h1, h2, h3.trans _ _ _ hΓ⟩
    · rintro ⟨τ, h1, h2, h3⟩
      exact ⟨τ, h1, h2, h3.trans _ _ _ (Relation.EqvGen.symm _ _ hΓ)⟩
  obtain ⟨τ, -, heq⟩ := h.exists_range_eq hG hwc hwφ
  rw [hfib, heq]
  have : Finite ↥(Set.range (fun γ : (combinatorialType G).Iso (combinatorialType G) ↦
      w ∘ γ.edgeEquiv) ∩ φ.cone) :=
    ((Set.finite_range _).subset Set.inter_subset_left).to_subtype
  exact Set.finite_range _

/-- Var26, §3.2: **the cells of the space `TM(d, g)`**, as sets of points. Isomorphic morphisms give
the same cell. -/
def spaceCells (d : ℕ) (g : ℤ) : Set (Set (Quot MorphismRealization.TropEquiv)) :=
  {c | ∃ (α β α' β' : Type) (G : Graph α β) (T : Graph α' β') (_ : G.Loopless) (_ : T.Loopless)
    (_ : Finite V(G)) (_ : Finite E(G)) (_ : Finite V(T)) (_ : Fintype E(T)) (φ : DTMorphism G T),
    φ.IsSpaceType d g ∧ φ.cell = c}

/-- Var26, §3.2: every point of the space lies in the cell of a morphism of full rank obtained from
an element of `𝔽_{d,g}` by contractions, and these cells consist of points of the space. -/
theorem sUnion_spaceCells (d : ℕ) (g : ℤ) :
    ⋃₀ spaceCells d g = {p | ∃ τ, Quot.mk _ τ = p ∧ τ.IsSpacePointOf d g} := by
  classical
  ext p
  constructor
  · rintro ⟨c, ⟨α, β, α', β', G, T, i1, i2, i3, i4, i5, i6, φ, hφ, rfl⟩, y, τ, rfl, ℓ, hℓ, -, hτ⟩
    obtain ⟨α₁, β₁, T₁, j1, j2, j3, M, ℓ₁, h0, hg₁, hM, he⟩ :=
      DTMorphism.IsSpaceType.isSpacePointOf_realization hφ hℓ
    exact ⟨τ, rfl, α₁, β₁, T₁, j1, j2, j3, M, ℓ₁, h0, hg₁, hM, hτ.trans _ _ _ he⟩
  · rintro ⟨τ, rfl, α₁, β₁, T₁, i1, i2, i3, M, ℓ, h0, hg, hM, hτ⟩
    set Z := zeroEdges T₁ ℓ with hZ
    have : Finite E(T₁) := Finite.of_fintype _
    have : Finite V(M.graph) := by rw [M.vertexSet_graph]; infer_instance
    have : Finite E(M.graph) := by rw [M.edgeSet_graph]; infer_instance
    have hTZ := M.isTree.contract Z
    have hlZ : (T₁.contract Z).Loopless := hTZ.loopless
    have : Fintype E(T₁.contract Z) := Fintype.ofFinite _
    have hgT : (T₁.contract Z).genus = T₁.genus := by
      rw [((isTree_iff_connected_and_genus_eq_zero _).mp hTZ).2,
        ((isTree_iff_connected_and_genus_eq_zero _).mp M.isTree).2]
    set φ := M.toDTMorphism.contractMorphism hg hgT with hφdef
    have hφ : φ.IsSpaceType d g :=
      ⟨α₁, β₁, T₁, i1, i2, i3, M, Z, hlZ, hg, hgT, hM, ⟨DTMorphism.Iso.refl _⟩⟩
    set L : β₁ → ℝ := fun t ↦ if ht : t ∈ E(T₁) then ℓ ⟨t, ht⟩ else 0 with hL
    have hLpos : ∀ t ∈ E(T₁.contract Z), 0 < L t := fun t ht ↦ by
      obtain ⟨h1, h2⟩ := ht
      have h1' : t ∈ E(T₁) := h1
      simp only [hL, h1', ↓reduceDIte]
      exact lt_of_le_of_ne (h0 _) fun h ↦ h2 ⟨h1', h.symm⟩
    refine ⟨φ.cell, ⟨_, _, _, _, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, φ, hφ, rfl⟩, ?_⟩
    exact ⟨fun x ↦ ∑ t : E(T₁.contract Z), φ.edgeLengthMatrix x t * L t, τ, rfl, L, hLpos,
      fun _ ↦ rfl, hτ⟩

/-- Different cells are disjoint. -/
theorem pairwiseDisjoint_spaceCells (d : ℕ) (g : ℤ) : (spaceCells d g).PairwiseDisjoint id := by
  rintro c ⟨α, β, α', β', G, T, i1, i2, i3, i4, i5, i6, φ, hφ, rfl⟩
    c' ⟨γ, δ, γ', δ', G₂, T₂, j1, j2, j3, j4, j5, j6, φ₂, hφ₂, rfl⟩ hne
  obtain ⟨hG, hT, hgG, h2, -, hfr⟩ := hφ.properties
  obtain ⟨hG₂, hT₂, hgG₂, -, -, hfr₂⟩ := hφ₂.properties
  rcases DTMorphism.cell_eq_or_disjoint hG (by omega) hT hfr hG₂ (by omega) hT₂ hfr₂ with
    ⟨-, h⟩ | ⟨-, h⟩
  · exact (hne h).elim
  · exact h

/-- Var26, §3.2: there are finitely many cells, because the set `𝔽_{d,g}` of combinatorial types is
finite. -/
theorem finite_spaceCells (d : ℕ) (g : ℤ) : (spaceCells d g).Finite := by
  classical
  -- the trees of `𝔽_{d,g}` have `2g + 2d - 5` edges
  set N := (2 * g + 2 * (d : ℤ) - 5).toNat with hN
  set C : (Σ T₀ : {T₀ : Graph (Fin (N + 1)) (Fin N) // T₀.Loopless}, Σ _ : GluingDatum T₀.val d,
      Set (Fin N)) → Set (Set (Quot MorphismRealization.TropEquiv)) := fun i ↦
    {c | ∃ (α β α' β' : Type) (G : Graph α β) (T : Graph α' β') (_ : G.Loopless)
      (_ : T.Loopless) (_ : Finite V(G)) (_ : Finite E(G)) (_ : Finite V(T)) (_ : Fintype E(T))
      (φ : DTMorphism G T), φ.IsSpaceType d g ∧ φ.cell = c ∧
        haveI := i.1.prop
        ∃ (_ : (i.1.val.contract i.2.2).Loopless)
          (hG : (i.2.1.graph.contract (i.2.1.toDTMorphism.edgesOver i.2.2)).genus =
            i.2.1.graph.genus)
          (hT : (i.1.val.contract i.2.2).genus = i.1.val.genus),
          Nonempty (φ.Iso (i.2.1.toDTMorphism.contractMorphism hG hT))} with hC
  -- two morphisms with the same datum and the same contracted edges have the same cell
  have hsub : ∀ i, (C i).Subsingleton := by
    rintro i c ⟨α, β, α', β', G, T, i1, i2, i3, i4, i5, i6, φ, hφ, rfl, j1, hG₁, hT₁, ⟨χ⟩⟩
      c' ⟨γ, δ, γ', δ', G₂, T₂, k1, k2, k3, k4, k5, k6, φ₂, hφ₂, rfl, _, _, _, ⟨χ₂⟩⟩
    obtain ⟨hG, hT, hgG, h2, -, hfr⟩ := hφ.properties
    obtain ⟨hG₂, hT₂, hgG₂, -, -, hfr₂⟩ := hφ₂.properties
    rcases DTMorphism.cell_eq_or_disjoint hG (by omega) hT hfr hG₂ (by omega) hT₂ hfr₂ with
      ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact (h.false (DTMorphism.isoTrans χ χ₂.symm)).elim
  refine (Set.finite_iUnion fun i ↦ (hsub i).finite).subset ?_
  rintro c ⟨α, β, α', β', G, T, i1, i2, i3, i4, i5, i6, φ, hφ, rfl⟩
  have hφ' := hφ
  obtain ⟨α₁, β₁, T₁, j1, j2, j3, M, Z, j4, hGc, hTc, hM, ⟨χ⟩⟩ := hφ'
  have : Finite E(T₁) := Finite.of_fintype _
  have hMG := M.connected_graph
  have : Finite V(M.graph) := by rw [M.vertexSet_graph]; infer_instance
  have : Finite E(M.graph) := by rw [M.edgeSet_graph]; infer_instance
  have h2 := hM.two_le
  have hgM : M.graph.genus = g := hM.2.2
  have hcard := M.card_edgeSet_of_isChangeMinimal hM.1
  have hk : Fintype.card E(T₁) = N := by omega
  have hE : E(T₁).Nonempty := by
    have h0 : 0 < Fintype.card E(T₁) := by
      have := M.pos
      omega
    obtain ⟨e⟩ := Fintype.card_pos_iff.mp h0
    exact ⟨e.val, e.prop⟩
  -- put the datum on the standard tree types
  have hstd : ∀ k, Fintype.card E(T₁) = k → ∃ (T' : Graph (Fin (k + 1)) (Fin k))
      (_ : T'.Loopless) (M' : GluingDatum T' d), Nonempty (M.toDTMorphism.Iso M'.toDTMorphism) := by
    rintro k rfl
    exact M.toDTMorphism.exists_iso_fin hMG M.isTree hE M.hasDegree_toDTMorphism M.pos
  obtain ⟨T', hT', M', ⟨ψ⟩⟩ := hstd N hk
  have : Finite V(M'.graph) := by rw [M'.vertexSet_graph]; infer_instance
  have : Finite E(M'.graph) := by rw [M'.edgeSet_graph]; infer_instance
  obtain ⟨ψg, -⟩ := GluingDatum.exists_iso_tree_eq ψ
  have hM' : M'.IsFullRankMinimal g := by
    refine ⟨fun v' ↦ ?_, ?_, ψg.toGraphIso.genus_eq.trans hgM⟩
    · obtain ⟨v, rfl⟩ := ψg.tree.vertexEquiv.surjective v'
      have h1 := hM.1 v
      rw [DTMorphism.IsChangeMinimalAt] at h1 ⊢
      rw [ψg.change_vertexEquiv, ψg.tree.degree_vertexEquiv]
      exact h1
    · rw [DTMorphism.HasFullRank, ← ψ.rank_edgeLengthMatrix_eq hMG, hM.2.1]
      exact Fintype.card_congr ψ.target.edgeEquiv
  set Z' : Set (Fin N) := {t | ∃ e : E(T₁), e.val ∈ Z ∧ (ψ.target.edgeEquiv e).val = t} with hZ'
  have hZZ : ∀ t : E(T₁), t.val ∈ Z ↔ (ψ.target.edgeEquiv t).val ∈ Z' := by
    intro t
    refine ⟨fun ht ↦ ⟨t, ht, rfl⟩, fun ⟨e, he, h⟩ ↦ ?_⟩
    rwa [ψ.target.edgeEquiv.injective (Subtype.ext h)] at he
  have hTZ' := M'.isTree.contract Z'
  have : (T'.contract Z').Loopless := hTZ'.loopless
  have hF : ∀ e : E(M.graph), e.val ∈ M.toDTMorphism.edgesOver Z ↔
      (ψ.source.edgeEquiv e).val ∈ M'.toDTMorphism.edgesOver Z' := by
    intro e
    have h1 : (ψ.target.edgeEquiv (M.toDTMorphism.edgeMap e)).val ∈ Z' ↔
        (M'.toDTMorphism.edgeMap (ψ.source.edgeEquiv e)).val ∈ Z' := by rw [ψ.comm_edge]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨(ψ.source.edgeEquiv e).prop, h1.mp ((hZZ _).mp h)⟩,
      fun ⟨_, h⟩ ↦ ⟨e.prop, (hZZ _).mpr (h1.mpr h)⟩⟩
  have hGc' : (M'.graph.contract (M'.toDTMorphism.edgesOver Z')).genus = M'.graph.genus := by
    rw [(ψ.source.contract hF).genus_eq, hGc]
    exact ψ.source.genus_eq.symm
  have hTc' : (T'.contract Z').genus = T'.genus := by
    rw [((isTree_iff_connected_and_genus_eq_zero _).mp hTZ').2,
      ((isTree_iff_connected_and_genus_eq_zero _).mp M'.isTree).2]
  obtain ⟨κ, -⟩ := DTMorphism.nonempty_iso_contract ψ hZZ hGc hTc hGc' hTc'
  refine Set.mem_iUnion.mpr ⟨⟨⟨T', hT'⟩, M', Z'⟩, α, β, α', β', G, T, i1, i2, i3, i4, i5, i6, φ,
    hφ, rfl, this, hGc', hTc', ⟨DTMorphism.isoTrans χ κ⟩⟩

/-- **Var26, §3.2: every fibre of `Π : TM(d, g) → M_g^trop` is finite**, over every metric graph
`Γ`, trivalent or not. If `Γ` has another genus, the fibre is empty. -/
theorem finite_spaceFibreOf (Γ : Realization) (d : ℕ) (g : ℤ) : (spaceFibreOf Γ d g).Finite := by
  have hsub : spaceFibreOf Γ d g ⊆ ⋃ c ∈ spaceCells d g, spaceFibreOf Γ d g ∩ c := by
    intro p hp
    have hp' : p ∈ ⋃₀ spaceCells d g := by
      rw [sUnion_spaceCells]
      obtain ⟨τ, hτ, hs, -⟩ := hp
      exact ⟨τ, hτ, hs⟩
    obtain ⟨c, hc, hpc⟩ := hp'
    exact Set.mem_biUnion hc ⟨hp, hpc⟩
  refine ((finite_spaceCells d g).biUnion fun c hc ↦ ?_).subset hsub
  obtain ⟨α, β, α', β', G, T, i1, i2, i3, i4, i5, i6, φ, hφ, rfl⟩ := hc
  exact DTMorphism.IsSpaceType.finite_spaceFibreOf_inter_cell hφ Γ

/-- **Var26, equation (S).** The fibre of `Π` over `Γ` has as many points as its parts in the cells
of the space together. -/
theorem ncard_spaceFibreOf_eq_finsum (Γ : Realization) (d : ℕ) (g : ℤ) :
    (spaceFibreOf Γ d g).ncard = ∑ᶠ c ∈ spaceCells d g, (spaceFibreOf Γ d g ∩ c).ncard := by
  have hcover : spaceFibreOf Γ d g = ⋃ c : spaceCells d g, spaceFibreOf Γ d g ∩ c.val := by
    refine Set.Subset.antisymm (fun p hp ↦ ?_) (Set.iUnion_subset fun _ ↦ Set.inter_subset_left)
    have hp' : p ∈ ⋃₀ spaceCells d g := by
      rw [sUnion_spaceCells]
      obtain ⟨τ, hτ, hs, -⟩ := hp
      exact ⟨τ, hτ, hs⟩
    obtain ⟨c, hc, hpc⟩ := hp'
    exact Set.mem_iUnion.mpr ⟨⟨c, hc⟩, hp, hpc⟩
  have : Finite (spaceCells d g) := (finite_spaceCells d g).to_subtype
  have hdisj : Pairwise (Function.onFun Disjoint fun c : spaceCells d g ↦
      spaceFibreOf Γ d g ∩ c.val) := fun c c' h ↦
    (pairwiseDisjoint_spaceCells d g c.prop c'.prop fun h' ↦ h (Subtype.ext h')).mono
      Set.inter_subset_right Set.inter_subset_right
  conv_lhs => rw [hcover]
  rw [Set.ncard_iUnion_of_finite
    (fun c ↦ (finite_spaceFibreOf Γ d g).subset Set.inter_subset_left) hdisj]
  exact finsum_set_coe_eq_finsum_mem (f := fun c ↦ (spaceFibreOf Γ d g ∩ c).ncard)
    (spaceCells d g)

/-- The fibres in the case of Var26, Theorem 1 (`d = n + 1`, `g = 2n`) are finite. -/
theorem finite_spaceFibre (Γ : Realization) (n : ℕ) : (spaceFibre Γ n).Finite :=
  spaceFibreOf_eq_spaceFibre Γ n ▸ finite_spaceFibreOf Γ (n + 1) (2 * n)

end DV19
