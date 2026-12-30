/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.Unmarked
public import DV19.Morphism.Dimension
public import DV19.Morphism.IsoCone
public import DV19.Constructions.RegrowDatum

/-!
# Finitely many combinatorial types of bounded degree and genus

For Var26 L95 (PartII/VeryGeneral): up to isomorphism, finitely many combinatorial types of
DT-morphisms onto trees (DV19, Def. 22) have degree at most `d` and genus `g`. So the linear
spans of their cones form a finite set of subspaces.

* `DV19.DTMorphism.HasDegree.pos`: a DT-morphism from a nonempty graph has positive degree.
* `DV19.DTMorphism.IsCombinatorialType.card_edgeSet_le`: DV19, Prop. 29 with Lemma 27. A
  combinatorial type onto a tree has at most `2g + 2d - 5` tree edges.
* `DV19.DTMorphism.exists_iso_fin`: DV19, Lemma 46 on standard types. A DT-morphism onto a tree
  with `b` edges is isomorphic to `φ_M` for a gluing datum over a tree on `Fin (b + 1)`, `Fin b`.
* `DV19.DTMorphism.Iso.mem_span_cone_iff`: an isomorphism carries the span of one cone onto the
  other's (DV19, §2.4, "the cone is an invariant under isomorphism").
* `DV19.finite_setOf_comap_span_cone`: the spans of the cones of the combinatorial types of degree
  at most `d` and genus `g`, read through any edge bijection `E(H) ≃ E(H(φ))`, are finitely many.
-/

@[expose] public section

open Graph

namespace DV19

namespace DTMorphism

section Bounds

variable {α β α' β' : Type*} {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless]
  {φ : DTMorphism G T}

/-- A DT-morphism from a graph with a vertex has positive degree: the fibre of the image of that
vertex has index sum at least its index, which is positive. -/
theorem HasDegree.pos [Finite V(G)] (hG : V(G).Nonempty) {d : ℕ} (hd : φ.HasDegree d) : 0 < d := by
  classical
  have := Fintype.ofFinite V(G)
  obtain ⟨A₀, hA₀⟩ := hG
  rw [← hd (φ.vertexMap ⟨A₀, hA₀⟩), degreeAt, finsum_cond_eq_sum_of_cond_iff _
    (t := ({A | φ.vertexMap A = φ.vertexMap ⟨A₀, hA₀⟩} : Finset V(G))) (by simp)]
  exact (φ.vertexIndex_pos ⟨A₀, hA₀⟩).trans_le (Finset.single_le_sum
    (f := φ.vertexIndex) (fun _ _ ↦ Nat.zero_le _) (by simp))

/-- DV19, Prop. 29 with Lemma 27: a combinatorial type onto a tree has at most `2g + 2d - 5` tree
edges. Prop. 29 with `g(T) = 0` gives `|E(T)| + ∑_v (ch v + val v - 3) = 2g + 2d - 5`, and each
summand is non-negative (Lemma 27). -/
theorem IsCombinatorialType.card_edgeSet_le [Finite V(G)] [Finite E(G)] [Finite V(T)]
    [Fintype E(T)] (hφ : φ.IsCombinatorialType) (hG : G.Connected) (hT : T.IsTree) {d : ℕ}
    (hd : φ.HasDegree d) : (Fintype.card E(T) : ℤ) ≤ 2 * G.genus + 2 * d - 5 := by
  have hdf := φ.dimension_formula hd
  have hsum : 0 ≤ ∑ᶠ v : V(T), (φ.change v + T.degree v.val - 3) :=
    finsum_nonneg fun v ↦ by
      have := IsCombinatorialType.three_le_change_add_degree φ hG hφ v
      omega
  have hT0 : T.genus = 0 := ((isTree_iff_connected_and_genus_eq_zero T).mp hT).2
  rw [hT0, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hdf
  omega

end Bounds

section Fin

variable {α β α' β' : Type} {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless]

/-- DV19, Lemma 46 on standard types: a DT-morphism of degree `d > 0` from a finite connected
graph onto a finite tree with `b ≥ 1` edges is isomorphic to `φ_M` for a gluing datum `M` over a
tree on `Fin (b + 1)`, `Fin b`. Construction 43 gives a datum over `T`; relabel `T`
(`Graph.Iso.relabel`) and pull the datum back (`DV19.GluingDatum.isoComap`), as in
`DV19.GluingDatum.IsFD.exists_markedRep_equiv`. -/
theorem exists_iso_fin [Finite V(G)] [Finite E(G)] [Finite V(T)] [Fintype E(T)]
    (φ : DTMorphism G T) (hG : G.Connected) (hT : T.IsTree) (hE : E(T).Nonempty) {d : ℕ}
    (hd : φ.HasDegree d) (hd0 : 0 < d) :
    ∃ (T' : Graph (Fin (Fintype.card E(T) + 1)) (Fin (Fintype.card E(T)))) (_ : T'.Loopless)
      (M : GluingDatum T' d), Nonempty (φ.Iso M.toDTMorphism) := by
  classical
  obtain ⟨M, ⟨f₁⟩⟩ := φ.exists_gluingDatum_iso hG hT hd hd0
  set b := Fintype.card E(T) with hb
  have hb0 : 0 < b := Fintype.card_pos_iff.mpr (Set.nonempty_coe_sort.mpr hE)
  have hgen : T.genus = 0 := ((isTree_iff_connected_and_genus_eq_zero T).mp hT).2
  have hV : Nat.card V(T) = b + 1 := by
    have hE' : E(T).ncard = b := by rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    rw [genus_def, hE'] at hgen
    rw [Nat.card_coe_set_eq]
    omega
  let eV : V(T) ≃ Fin (b + 1) := Finite.equivFinOfCardEq hV
  let eE : E(T) ≃ Fin b := Fintype.equivFin E(T)
  let fV : α' → Fin (b + 1) := fun x ↦ if hx : x ∈ V(T) then eV ⟨x, hx⟩ else 0
  let fE : β' → Fin b := fun e ↦ if he : e ∈ E(T) then eE ⟨e, he⟩ else ⟨0, hb0⟩
  have hfV : Set.InjOn fV V(T) := fun x hx y hy h ↦ by
    simp only [fV, hx, hy, ↓reduceDIte] at h
    exact congrArg Subtype.val (eV.injective h)
  have hfE : Set.InjOn fE E(T) := fun x hx y hy h ↦ by
    simp only [fE, hx, hy, ↓reduceDIte] at h
    exact congrArg Subtype.val (eE.injective h)
  let τ : T.Iso (T.relabel fV fE) := Graph.Iso.relabel hfV hfE
  have hT₁ : (T.relabel fV fE).IsTree := by
    rw [isTree_iff_connected_and_genus_eq_zero]
    exact ⟨(Graph.Iso.connected_iff τ).mpr hT.1, τ.genus_eq.trans hgen⟩
  have := hT₁.loopless
  set ψ := M.isoComap τ.symm hT₁
  let f₂ : M.toDTMorphism.Iso (M.comap τ.symm hT₁).toDTMorphism :=
    ⟨ψ.toGraphIso, ψ.tree, fun _ ↦ rfl, fun _ ↦ rfl, ψ.vertexIndex_toGraphIso,
      ψ.edgeIndex_toGraphIso⟩
  exact ⟨T.relabel fV fE, inferInstance, M.comap τ.symm hT₁, ⟨f₁.trans f₂⟩⟩

end Fin

section Span

variable {α₁ β₁ α₁' β₁' α₂ β₂ α₂' β₂' : Type*} {G₁ : Graph α₁ β₁} {T₁ : Graph α₁' β₁'}
  {G₂ : Graph α₂ β₂} {T₂ : Graph α₂' β₂'} [G₁.Loopless] [T₁.Loopless] [G₂.Loopless]
  [T₂.Loopless] {φ₁ : DTMorphism G₁ T₁} {φ₂ : DTMorphism G₂ T₂}

/-- DV19, §2.4 ("an invariant under isomorphism"): an isomorphism `f : φ₁ ≅ φ₂` carries the span
of `C_{φ₂}` onto that of `C_{φ₁}` along the bijection of chains it induces. -/
theorem Iso.mem_span_cone_iff [Finite V(G₁)] [Finite E(G₁)] [Fintype E(T₁)] [Fintype E(T₂)]
    (f : φ₁.Iso φ₂) (hG : G₁.Connected) (v : E(combinatorialType G₂) → ℝ) :
    v ∈ Submodule.span ℝ φ₂.cone ↔
      (fun c ↦ v (f.source.combinatorialTypeEdgeEquiv hG c)) ∈ Submodule.span ℝ φ₁.cone := by
  classical
  set κ := f.source.combinatorialTypeEdgeEquiv hG
  let Φ : (E(combinatorialType G₂) → ℝ) ≃ₗ[ℝ] (E(combinatorialType G₁) → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ κ
  have hΦ : ∀ w, Φ w = fun c ↦ w (κ c) := fun _ ↦ rfl
  -- the matrix in the two frames
  have hA : ∀ (ℓ : E(T₂) → ℝ) (c : E(combinatorialType G₁)),
      φ₂.edgeLengthMatrix.mulVec ℓ (κ c) =
        φ₁.edgeLengthMatrix.mulVec (fun t ↦ ℓ (f.target.edgeEquiv t)) c := by
    intro ℓ c
    simp only [Matrix.mulVec, dotProduct]
    refine (Fintype.sum_equiv f.target.edgeEquiv _ _ fun t ↦ ?_).symm
    rw [f.edgeLengthMatrix_apply_eq hG]
  have hcone : Φ '' φ₂.cone = φ₁.cone := by
    ext w
    constructor
    · rintro ⟨_, ⟨ℓ, hℓ, rfl⟩, rfl⟩
      exact ⟨fun t ↦ ℓ (f.target.edgeEquiv t), fun t ↦ hℓ _, funext fun c ↦ hA ℓ c⟩
    · rintro ⟨ℓ, hℓ, rfl⟩
      refine ⟨φ₂.edgeLengthMatrix.mulVec (fun t ↦ ℓ (f.target.edgeEquiv.symm t)),
        ⟨_, fun t ↦ hℓ _, rfl⟩, funext fun c ↦ ?_⟩
      rw [hΦ]
      dsimp only
      rw [hA]
      simp
  have hmap : (Submodule.span ℝ φ₂.cone).map (Φ : _ →ₗ[ℝ] _) = Submodule.span ℝ φ₁.cone := by
    rw [Submodule.map_span, ← hcone]
    rfl
  rw [← hmap, Submodule.mem_map_equiv]
  change _ ↔ Φ.symm (Φ v) ∈ _
  rw [LinearEquiv.symm_apply_apply]

end Span

end DTMorphism

variable {α β : Type}

/-- DV19, Prop. 29, Lemma 27 and Lemma 46: up to isomorphism, finitely many combinatorial types
onto trees have degree at most `d` and genus `g ≥ 1`. In the form L95 needs: the linear spans of
their cones, read through any edge bijection `E(H) ≃ E(H(φ))`, form a finite set of subspaces.
Each type is isomorphic to `φ_M` for a datum over a tree on `Fin (b + 1)`, `Fin b` with
`b ≤ 2g + 2d - 5`, and isomorphisms keep the span (`DV19.DTMorphism.Iso.mem_span_cone_iff`). -/
theorem finite_setOf_comap_span_cone (H : Graph α β) [Finite E(H)] {g : ℤ} (hg : 1 ≤ g)
    (d : ℕ) :
    {W : Submodule ℝ (E(H) → ℝ) | ∃ (α' β' γ δ : Type) (G : Graph α' β') (T : Graph γ δ)
      (_ : G.Loopless) (_ : T.Loopless) (_ : Finite V(G)) (_ : Finite E(G)) (_ : Fintype E(T))
      (φ : DTMorphism G T) (σ : E(H) ≃ E(combinatorialType G)), G.Connected ∧ T.IsTree ∧
      φ.IsCombinatorialType ∧ (∃ k ≤ d, φ.HasDegree k) ∧ G.genus = g ∧
      W = (Submodule.span ℝ φ.cone).comap (LinearMap.funLeft ℝ ℝ σ.symm)}.Finite := by
  classical
  set N := (2 * g + 2 * d - 5).toNat with hN
  -- the finite superset: datums over standard trees of bounded size
  let F : Set (Submodule ℝ (E(H) → ℝ)) :=
    ⋃ (b : Fin (N + 1)) (k : Fin (d + 1)) (T' : Graph (Fin (b + 1)) (Fin b)) (_ : T'.Loopless)
      (M : GluingDatum T' k),
      Set.range fun σ : E(H) ≃ E(combinatorialType M.graph) ↦
        (Submodule.span ℝ M.toDTMorphism.cone).comap (LinearMap.funLeft ℝ ℝ σ.symm)
  have hF : F.Finite := by
    refine Set.finite_iUnion fun b ↦ Set.finite_iUnion fun k ↦ Set.finite_iUnion fun T' ↦
      Set.finite_iUnion fun hT' ↦ Set.finite_iUnion fun M ↦ Set.finite_range _
  refine hF.subset ?_
  rintro W ⟨α', β', γ, δ, G, T, _, _, _, _, _, φ, σ, hG, hT, hφ, ⟨k, hk, hφk⟩, hgG, rfl⟩
  have : Finite V(T) := (φ.finite_vertexSet_of_hasDegree hG.nonempty hφk).to_subtype
  have hk0 : 0 < k := hφk.pos hG.nonempty
  have hE : E(T).Nonempty := by
    by_contra hE
    rw [Set.not_nonempty_iff_eq_empty] at hE
    -- no tree edge, so no edge of `G`, so genus `0`
    have hEG : E(G) = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦ by
      simpa [hE] using (φ.edgeMap ⟨e, he⟩).prop
    have hV : V(G).ncard = 1 := by
      have := hG.genus_nonneg
      rw [genus_def, hEG, Set.ncard_empty] at this
      have := Set.ncard_pos (Set.toFinite _) |>.2 hG.nonempty
      omega
    rw [genus_def, hEG, Set.ncard_empty, hV] at hgG
    omega
  have hb := hφ.card_edgeSet_le hG hT hφk
  rw [hgG] at hb
  obtain ⟨T', _, M, ⟨e⟩⟩ := φ.exists_iso_fin hG hT hE hφk hk0
  set κ := e.source.combinatorialTypeEdgeEquiv hG
  refine Set.mem_iUnion.mpr ⟨⟨Fintype.card E(T), by omega⟩, Set.mem_iUnion.mpr ⟨⟨k, by omega⟩,
    Set.mem_iUnion.mpr ⟨T', Set.mem_iUnion.mpr ⟨inferInstance, Set.mem_iUnion.mpr ⟨M,
      σ.trans κ, ?_⟩⟩⟩⟩⟩
  ext y
  simp only [Submodule.mem_comap]
  rw [e.mem_span_cone_iff hG]
  simp only [Equiv.symm_trans, Equiv.coe_trans, LinearMap.funLeft_apply, Function.comp_apply, κ,
    Equiv.symm_apply_apply]
  exact Iff.rfl

end DV19
