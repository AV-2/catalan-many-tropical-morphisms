/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Morphism.Cone
public import DV19.Morphism.Iso
public import DV19.Background.ChainContract

/-!
# The cone of sources under isomorphism

DV19, §2.4: the cone of sources "is an invariant under isomorphism". An isomorphism of finite
connected loopless graphs carries chains onto chains (`Graph.Iso.imageEdges_chain`), hence induces
a bijection of the edges of the combinatorial types (`Graph.Iso.combinatorialTypeEdgeEquiv`); an
isomorphism of DT-morphisms carries `A_{φ₁}` to `A_{φ₂}` along it and along the isomorphism of
targets (`DV19.DTMorphism.Iso.edgeLengthMatrix_apply_eq`), so `dim C_{φ₁} = dim C_{φ₂}`
(`DV19.DTMorphism.Iso.dimCone_eq`). `DV19.GluingDatum.Iso.typeEdgeEquiv` (Deformation/NextCone) is
the case of gluing datums.

## Main statements

* `Graph.Iso.combinatorialTypeEdgeEquiv`, `DV19.DTMorphism.Iso.dimCone_eq`.
-/

@[expose] public section

open Graph

namespace Graph.Iso

variable {α β α' β' : Type*} {G : Graph α β} {H : Graph α' β'}

/-- The image of a set of edges of `G` under an isomorphism. -/
def imageEdges (f : G.Iso H) (c : Set β) : Set β' :=
  {y | ∃ x : E(G), x.val ∈ c ∧ (f.edgeEquiv x).val = y}

/-- An isomorphism carries the chain of `e` onto the chain of `f(e)`. -/
theorem imageEdges_chain [Finite V(G)] [G.Loopless] [H.Loopless] (f : G.Iso H)
    (hG : G.Connected) (e : E(G)) :
    f.imageEdges (DV19.chain G e.val) = DV19.chain H (f.edgeEquiv e).val := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (f.mem_chain_iff hG e x).mpr hx
  · intro hy
    have hyE : y ∈ E(H) := DV19.chain_subset_edgeSet _ hy
    refine ⟨f.edgeEquiv.symm ⟨y, hyE⟩, ?_, by simp⟩
    have := (f.mem_chain_iff hG e (f.edgeEquiv.symm ⟨y, hyE⟩)).mp (by simpa using hy)
    exact this

/-- An isomorphism of finite connected loopless graphs carries the edges of `H(G)` to edges of
`H(H)`. -/
theorem imageEdges_mem_edgeSet_combinatorialType [Finite V(G)] [Finite E(G)] [G.Loopless]
    [H.Loopless] (f : G.Iso H) (hG : G.Connected) {c : Set β}
    (hc : c ∈ E(DV19.combinatorialType G)) :
    f.imageEdges c ∈ E(DV19.combinatorialType H) := by
  have : Finite V(H) := Finite.of_equiv _ f.vertexEquiv
  have : Finite E(H) := Finite.of_equiv _ f.edgeEquiv
  obtain ⟨e, he, rfl⟩ := DV19.exists_eq_chain_of_mem_edgeSet hc
  have hg := DV19.two_le_genus_of_mem_edgeSet_combinatorialType hG hc
  have heE : e ∈ E(G) := DV19.edgeSet_deleteDangling_subset he
  rw [show e = (⟨e, heE⟩ : E(G)).val from rfl, f.imageEdges_chain hG]
  refine DV19.chain_mem_edgeSet_combinatorialType (f.connected_iff.mpr hG)
    (by have := f.genus_eq; omega) ?_
  exact ((f.mem_chain_iff hG ⟨e, heE⟩ ⟨e, heE⟩).mpr (DV19.mem_chain_self he)).1

/-- The bijection between the edges of the combinatorial types induced by an isomorphism: a
chain goes to its image. -/
noncomputable def combinatorialTypeEdgeEquiv [Finite V(G)] [Finite E(G)] [G.Loopless]
    [H.Loopless] (f : G.Iso H) (hG : G.Connected) :
    E(DV19.combinatorialType G) ≃ E(DV19.combinatorialType H) :=
  Equiv.ofBijective (fun c ↦ ⟨f.imageEdges c.val,
      f.imageEdges_mem_edgeSet_combinatorialType hG c.prop⟩)
    ⟨fun c₁ c₂ h ↦ by
      have h' : f.imageEdges c₁.val = f.imageEdges c₂.val := congrArg Subtype.val h
      obtain ⟨e₁, he₁, hc₁⟩ := DV19.exists_eq_chain_of_mem_edgeSet c₁.prop
      obtain ⟨e₂, he₂, hc₂⟩ := DV19.exists_eq_chain_of_mem_edgeSet c₂.prop
      have he₁E := DV19.edgeSet_deleteDangling_subset he₁
      have he₂E := DV19.edgeSet_deleteDangling_subset he₂
      rw [hc₁, hc₂, show e₁ = (⟨e₁, he₁E⟩ : E(G)).val from rfl,
        show e₂ = (⟨e₂, he₂E⟩ : E(G)).val from rfl, f.imageEdges_chain hG,
        f.imageEdges_chain hG] at h'
      apply Subtype.ext
      rw [hc₁, hc₂]
      have hmem : (f.edgeEquiv ⟨e₂, he₂E⟩).val ∈ DV19.chain H (f.edgeEquiv ⟨e₁, he₁E⟩).val := by
        rw [h']
        exact DV19.mem_chain_self ((f.mem_chain_iff hG ⟨e₂, he₂E⟩ ⟨e₂, he₂E⟩).mpr
          (DV19.mem_chain_self he₂)).1
      exact (DV19.chain_eq_of_mem ((f.mem_chain_iff hG _ _).mp hmem)).symm, fun c' ↦ by
      have : Finite V(H) := Finite.of_equiv _ f.vertexEquiv
      have : Finite E(H) := Finite.of_equiv _ f.edgeEquiv
      obtain ⟨y, hy, hc'⟩ := DV19.exists_eq_chain_of_mem_edgeSet c'.prop
      have hyE := DV19.edgeSet_deleteDangling_subset hy
      set x := f.edgeEquiv.symm ⟨y, hyE⟩
      have hfx : f.edgeEquiv x = ⟨y, hyE⟩ := f.edgeEquiv.apply_symm_apply _
      have hx : x.val ∈ E(G.deleteDangling) := by
        have := (f.mem_chain_iff hG x x).mp (by rw [hfx]; exact DV19.mem_chain_self hy)
        exact this.1
      refine ⟨⟨DV19.chain G x.val, DV19.chain_mem_edgeSet_combinatorialType hG
        (DV19.two_le_genus_of_mem_edgeSet_combinatorialType hG (by
          have hg := DV19.two_le_genus_of_mem_edgeSet_combinatorialType
            (f.connected_iff.mpr hG) c'.prop
          exact DV19.chain_mem_edgeSet_combinatorialType hG (by
            have := f.genus_eq; omega) hx)) hx⟩, Subtype.ext ?_⟩
      change f.imageEdges (DV19.chain G x.val) = c'.val
      rw [f.imageEdges_chain hG, hfx, hc']⟩

end Graph.Iso

namespace DV19

namespace DTMorphism.Iso

variable {α₁ β₁ α₁' β₁' α₂ β₂ α₂' β₂' : Type*} {G₁ : Graph α₁ β₁} {T₁ : Graph α₁' β₁'}
  {G₂ : Graph α₂ β₂} {T₂ : Graph α₂' β₂'} [G₁.Loopless] [T₁.Loopless] [G₂.Loopless]
  [T₂.Loopless] {φ₁ : DTMorphism G₁ T₁} {φ₂ : DTMorphism G₂ T₂}

/-- An isomorphism of DT-morphisms carries `A_{φ₁}` to `A_{φ₂}`: rows by the chains, columns by
the isomorphism of targets. -/
theorem edgeLengthMatrix_apply_eq [Finite V(G₁)] [Finite E(G₁)] (f : φ₁.Iso φ₂)
    (hG : G₁.Connected) (h : E(combinatorialType G₁)) (s : E(T₁)) :
    φ₁.edgeLengthMatrix h s = φ₂.edgeLengthMatrix (f.source.combinatorialTypeEdgeEquiv hG h)
      (f.target.edgeEquiv s) := by
  simp only [DTMorphism.edgeLengthMatrix]
  rw [← finsum_comp_equiv f.source.edgeEquiv]
  refine finsum_congr fun x ↦ ?_
  have hmem : (f.source.edgeEquiv x).val ∈ (f.source.combinatorialTypeEdgeEquiv hG h).val ↔
      x.val ∈ h.val := by
    change (f.source.edgeEquiv x).val ∈ f.source.imageEdges h.val ↔ _
    constructor
    · rintro ⟨x', hx', hxx'⟩
      rwa [f.source.edgeEquiv.injective (Subtype.ext hxx')] at hx'
    · exact fun hx ↦ ⟨x, hx, rfl⟩
  have hmap : φ₂.edgeMap (f.source.edgeEquiv x) = f.target.edgeEquiv s ↔ φ₁.edgeMap x = s := by
    rw [← f.comm_edge, f.target.edgeEquiv.apply_eq_iff_eq]
  rw [hmem, hmap, f.edgeIndex_eq]

/-- Isomorphic DT-morphisms have edge-length matrices of the same rank. -/
theorem rank_edgeLengthMatrix_eq [Finite V(G₁)] [Finite E(G₁)] [Finite E(T₁)] [Finite E(T₂)]
    (f : φ₁.Iso φ₂) (hG : G₁.Connected) :
    φ₁.edgeLengthMatrix.rank = φ₂.edgeLengthMatrix.rank := by
  have h : φ₁.edgeLengthMatrix = φ₂.edgeLengthMatrix.submatrix
      (f.source.combinatorialTypeEdgeEquiv hG) f.target.edgeEquiv := by
    ext h s
    exact f.edgeLengthMatrix_apply_eq hG h s
  rw [h, Matrix.rank_submatrix]

/-- DV19, §2.4: the dimension of the cone of sources is an invariant of the isomorphism class. -/
theorem dimCone_eq [Finite V(G₁)] [Finite E(G₁)] [Fintype E(T₁)] [Fintype E(T₂)]
    (f : φ₁.Iso φ₂) (hG : G₁.Connected) : φ₁.dimCone = φ₂.dimCone := by
  rw [φ₁.finrank_span_cone_eq_rank, φ₂.finrank_span_cone_eq_rank,
    f.rank_edgeLengthMatrix_eq hG]

end DTMorphism.Iso

end DV19
