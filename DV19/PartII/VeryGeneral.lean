/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.Unmarked
public import DV19.PartII.UnmarkedWitness
public import DV19.Morphism.Dimension
public import DV19.PartII.TypeFinite

/-!
# Var26 L95: on a dense open locus the fibres capture all morphisms

Var26 L95: "Furthermore, on a dense open locus of `M_g^trop`, these fibers capture all degree-`d`
tropical morphisms to metric trees."

* `DV19.IsVeryGeneral`: the lengths `y` avoid the linear span of the cone of every combinatorial
  type of degree at most `n + 1` whose cone has dimension below `6n - 3`, read through every
  isomorphism `H ≅ H(φ)`.
* `DV19.fullFibre`: the whole fibre of `Π` over `(H, y)`: the classes of tropical morphisms of
  degree `n + 1` to metric trees whose source is a tropical modification of `(H, y)`.
* `DV19.generalLocus`: the locus of L95 in the top cell of `H`.

The locus is the set of lengths that are positive, general (`DV19.IsGeneral`), pairwise distinct
and very general. In each top cell of `M_g^trop` (a trivalent `H`) it is open and dense in the
open orthant. The top cells are dense in `M_g^trop`, and the lower cells are not in the locus.

## Main statements

* `DV19.isTopCell_of_isVeryGeneral`: at very general `y`, every degree-`(n + 1)` morphism over
  `(H, y)` lies in a top cell of `TM(n + 1, 2n)`.
* `DV19.fullFibre_eq_fibre`, `DV19.sum_fullFibre_absMult_eq_catalan`: the whole fibre is the
  top-cell fibre, and counts `C_n`.
* `DV19.isOpen_generalLocus`, `DV19.subset_closure_generalLocus`: the locus is open and dense.
  The excluded subspaces (`DV19.veryGeneralWalls`) are finitely many
  (`DV19.finite_veryGeneralWalls`, from PartII/TypeFinite) and proper
  (`DV19.ne_top_of_mem_veryGeneralWalls`).
-/

@[expose] public section

open Graph

namespace DV19

variable {α β : Type} {n : ℕ}

/-- Var26 L95: `y` is *very general*. Take any combinatorial type `φ : G → T` (DV19, Def. 22) of
degree at most `n + 1` onto a tree whose cone has dimension below `6n - 3`, and any
`f : H ≅ H(φ)`. Then `y`, read through `f`, lies off the linear span of the cone `C_φ`. Lower
degrees count too: the combinatorial type of a degree-`(n + 1)` morphism can have smaller
degree (`DV19.MorphismRealization.IsCombinatorialTypeOf.exists_hasDegree_le`). -/
def IsVeryGeneral (H : Graph α β) (n : ℕ) (y : E(H) → ℝ) : Prop :=
  ∀ (α' β' γ δ : Type) (G : Graph α' β') (T : Graph γ δ) (_ : G.Loopless) (_ : T.Loopless)
    (_ : Finite V(G)) (_ : Finite E(G)) (_ : Fintype E(T)) (φ : DTMorphism G T),
    G.Connected → T.IsTree → φ.IsCombinatorialType → (∃ d ≤ n + 1, φ.HasDegree d) →
    φ.dimCone < 6 * n - 3 → ∀ f : H.Iso (combinatorialType G),
    (fun h ↦ y (f.edgeEquiv.symm h)) ∉ Submodule.span ℝ φ.cone

/-- Var26, Theorem 1 and L80–95: the whole fibre of `Π` over `(H, y)`. Its points are the classes,
under isomorphism and tropical modification, of the tropical morphisms of degree `n + 1` to metric
trees whose source is equivalent to `(H, y)` under isometry and tropical modification. The degree
is asked of one representative: dangling deletion can lower it. -/
def fullFibre (H : Graph α β) [Finite V(H)] [Finite E(H)] (n : ℕ) {y : E(H) → ℝ}
    (hy : y ∈ closedCone H) : Set (Quot MorphismRealization.TropEquiv) :=
  {p | ∃ τ : MorphismRealization, Quot.mk _ τ = p ∧ τ.source.Connected ∧ τ.target.IsTree ∧
    τ.morphism.HasDegree (n + 1) ∧
    τ.sourceRealization.TropEquiv
      (Realization.ofClosedCone H (Set.toFinite _) (Set.toFinite _) hy)}

/-- Var26 L95, the locus in the top cell of `H`: the lengths that are positive, general in the
labels `λ` (`DV19.IsGeneral`), pairwise distinct and very general (`DV19.IsVeryGeneral`). -/
def generalLocus (H : Graph α β) [Finite V(H)] [Finite E(H)] (n : ℕ)
    (lam : E(H) ≃ Fin (6 * n - 3)) : Set (E(H) → ℝ) :=
  {y | (∀ e, 0 < y e) ∧ IsGeneral H n lam (y ∘ lam.symm) ∧ Function.Injective y ∧
    IsVeryGeneral H n y}

/-- The subspaces that `DV19.IsVeryGeneral` excludes: for each combinatorial type `φ` of degree at
most `n + 1` onto a tree with `dim C_φ < 6n - 3` and each `f : H ≅ H(φ)`, the lengths `y` with
`y ∘ f⁻¹` in the span of `C_φ`. -/
def veryGeneralWalls (H : Graph α β) (n : ℕ) : Set (Submodule ℝ (E(H) → ℝ)) :=
  {W | ∃ (α' β' γ δ : Type) (G : Graph α' β') (T : Graph γ δ) (_ : G.Loopless) (_ : T.Loopless)
    (_ : Finite V(G)) (_ : Finite E(G)) (_ : Fintype E(T)) (φ : DTMorphism G T)
    (f : H.Iso (combinatorialType G)), G.Connected ∧ T.IsTree ∧ φ.IsCombinatorialType ∧
    (∃ d ≤ n + 1, φ.HasDegree d) ∧ φ.dimCone < 6 * n - 3 ∧
    W = (Submodule.span ℝ φ.cone).comap (LinearMap.funLeft ℝ ℝ f.edgeEquiv.symm)}

theorem isVeryGeneral_iff {H : Graph α β} {y : E(H) → ℝ} :
    IsVeryGeneral H n y ↔ ∀ W ∈ veryGeneralWalls H n, y ∉ W := by
  constructor
  · rintro hvg W ⟨α', β', γ, δ, G, T, i₁, i₂, i₃, i₄, i₅, φ, f, hG, hT, hφ, hd, hdim, rfl⟩
    exact hvg α' β' γ δ G T i₁ i₂ i₃ i₄ i₅ φ hG hT hφ hd hdim f
  · intro h α' β' γ δ G T i₁ i₂ i₃ i₄ i₅ φ hG hT hφ hd hdim f hmem
    exact h _ ⟨α', β', γ, δ, G, T, i₁, i₂, i₃, i₄, i₅, φ, f, hG, hT, hφ, hd, hdim, rfl⟩ hmem

/-- The excluded subspaces are finitely many (`DV19.finite_setOf_comap_span_cone`): their types
have genus `2n`, since `H(φ) ≅ H`. -/
theorem finite_veryGeneralWalls (H : Graph α β) [Finite V(H)] [Finite E(H)] (hn : 1 ≤ n)
    (hg : H.genus = 2 * n) (lam : E(H) ≃ Fin (6 * n - 3)) :
    (veryGeneralWalls H n).Finite := by
  refine (finite_setOf_comap_span_cone H (g := 2 * n) (by omega) (n + 1)).subset ?_
  rintro W ⟨α', β', γ, δ, G, T, i₁, i₂, i₃, i₄, i₅, φ, f, hG, hT, hφ, hd, -, rfl⟩
  have h2 : 2 ≤ G.genus :=
    two_le_genus_of_mem_edgeSet_combinatorialType hG (f.edgeEquiv (lam.symm ⟨0, by omega⟩)).prop
  have hGg : G.genus = 2 * n := by
    rw [← genus_combinatorialType hG (by omega), f.genus_eq, hg]
  exact ⟨α', β', γ, δ, G, T, i₁, i₂, i₃, i₄, i₅, φ, f.edgeEquiv, hG, hT, hφ, hd, hGg, rfl⟩

/-- Each excluded subspace is proper: it has the dimension of `C_φ`, below `6n - 3 = |E(H)|`. -/
theorem ne_top_of_mem_veryGeneralWalls {H : Graph α β} [Finite E(H)]
    (lam : E(H) ≃ Fin (6 * n - 3)) {W : Submodule ℝ (E(H) → ℝ)}
    (hW : W ∈ veryGeneralWalls H n) : W ≠ ⊤ := by
  classical
  obtain ⟨α', β', γ, δ, G, T, _, _, _, _, _, φ, f, -, -, -, -, hdim, rfl⟩ := hW
  intro htop
  have : Fintype E(H) := Fintype.ofFinite _
  have : Fintype E(combinatorialType G) := Fintype.ofEquiv _ f.edgeEquiv
  have hspan : Submodule.span ℝ φ.cone = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : (fun x ↦ v (f.edgeEquiv x)) ∈ (⊤ : Submodule ℝ (E(H) → ℝ)) := trivial
    rw [← htop, Submodule.mem_comap] at hv
    convert hv using 1
    ext c
    simp
  have hcard : Fintype.card E(combinatorialType G) = 6 * n - 3 := by
    rw [← Fintype.card_congr f.edgeEquiv, Fintype.card_congr lam, Fintype.card_fin]
  rw [DTMorphism.dimCone, hspan, finrank_top, Module.finrank_fintype_fun_eq_card, hcard] at hdim
  exact lt_irrefl _ hdim

variable (H : Graph α β) [Finite V(H)] [Finite E(H)]

/-- Var26 L95, the capture: at very general lengths, every tropical morphism of degree `n + 1` to
a metric tree whose source is a tropical modification of `(H, y)` lies in a top cell of
`TM(n + 1, 2n)`. Its combinatorial type is full-dimensional: `y` lies in its cone, and
otherwise in the span of a lower-dimensional cone. -/
theorem isTopCell_of_isVeryGeneral (hH : H.Connected) (h3 : ∀ x ∈ V(H), H.degree x = 3)
    (hn : 1 ≤ n) (hg : H.genus = 2 * n) {y : E(H) → ℝ} (hy : y ∈ closedCone H)
    (hpos : ∀ e, 0 < y e) (hvg : IsVeryGeneral H n y) (τ : MorphismRealization)
    (hG : τ.source.Connected) (hT : τ.target.IsTree) (hd : τ.morphism.HasDegree (n + 1))
    (hsrc : τ.sourceRealization.TropEquiv
      (Realization.ofClosedCone H (Set.toFinite _) (Set.toFinite _) hy)) :
    τ.IsTopCell n := by
  classical
  set Γ₀ := Realization.ofClosedCone H (Set.toFinite _) (Set.toFinite _) hy with hΓ₀
  have hS : ∀ e ∈ zeroEdges H y, e ∉ E(H) := fun e ⟨he, h0⟩ _ ↦ (hpos ⟨e, he⟩).ne' h0
  have hΓ₀c : Γ₀.graph.Connected := (Graph.Iso.connected_iff (isoContract hS)).mpr hH
  have hΓ₀g : Γ₀.genus = 2 * n := by
    change (H.contract (zeroEdges H y)).genus = _
    rw [hy.2, hg]
  have hτg : τ.source.genus = 2 * n :=
    ((Realization.TropEquiv.connected_iff_and_genus_eq hsrc).2.symm.trans hΓ₀g)
  -- the combinatorial type `σ` of `τ`
  obtain ⟨σ, hσ⟩ := MorphismRealization.exists_isCombinatorialTypeOf τ hG hT (by omega)
  have hστ := hσ.tropEquiv hG
  have hσT := hσ.isTree hG hT
  have hσc := hσ.isCombinatorialType hG
  obtain ⟨k, hk, hσk⟩ := hσ.exists_hasDegree_le hG hd
  have hσsrc : σ.sourceRealization.TropEquiv Γ₀ :=
    Relation.EqvGen.trans _ _ _ (MorphismRealization.TropEquiv.sourceRealization hστ) hsrc
  have hσcg := Realization.TropEquiv.connected_iff_and_genus_eq hσsrc
  have hσG : σ.source.Connected := hσcg.1.mpr hΓ₀c
  have hσg : σ.source.genus = 2 * n := hσcg.2.symm.trans hΓ₀g
  have : Finite V(σ.source) := σ.finite_vertexSet_source.to_subtype
  have : Finite E(σ.source) := σ.finite_edgeSet_source.to_subtype
  have : Finite V(σ.target) := σ.finite_vertexSet_target.to_subtype
  have : Finite E(σ.target) := σ.finite_edgeSet_target.to_subtype
  have : Fintype E(σ.target) := Fintype.ofFinite _
  -- Lemma 5: `y` is in the cone of `σ`
  obtain ⟨f, hf⟩ := σ.exists_iso_of_sourceRealization_tropEquiv hσG (by omega)
    (fun x hx ↦ (h3 x hx).ge) hy hpos hσsrc
  have hmem : (fun h ↦ y (f.edgeEquiv.symm h)) ∈ σ.morphism.cone := by
    refine ⟨fun t ↦ σ.morphism.targetLength t, fun t ↦ σ.morphism.targetLength_pos _ t.prop, ?_⟩
    ext h
    obtain ⟨x, rfl⟩ := f.edgeEquiv.surjective h
    simp only [Equiv.symm_apply_apply, Matrix.mulVec, dotProduct]
    exact (hf x).symm
  -- so its cone is not lower-dimensional
  have hdim : ¬ σ.morphism.dimCone < 6 * n - 3 := fun hlt ↦
    hvg _ _ _ _ σ.source σ.target inferInstance inferInstance inferInstance inferInstance
      inferInstance σ.morphism.toDTMorphism hσG hσT hσc ⟨k, hk, hσk⟩ hlt f
      (Submodule.subset_span hmem)
  -- Cor. 30 forces the degree `n + 1` and the dimension `6n - 3`
  have hT0 : σ.target.genus = 0 := ((isTree_iff_connected_and_genus_eq_zero _).mp hσT).2
  have hle := σ.morphism.dimCone_le hσk hσG hσT (by omega)
  rw [hT0, hσg] at hle
  have hkn : k = n + 1 := by omega
  subst hkn
  have hdimeq : (σ.morphism.dimCone : ℤ) = 6 * n - 3 := by omega
  have hHσ : (combinatorialType σ.source).genus = 2 * n := by
    rw [genus_combinatorialType hσG (by omega), hσg]
  have hfdσ : σ.morphism.IsFullDimensional :=
    ⟨n + 1, hσk, by rw [hdimeq, hHσ]; ring, by rw [hHσ]; push_cast; ring⟩
  obtain ⟨-, -, hET, hrankσ⟩ :=
    (σ.morphism.isFullDimensional_iff hσk hσc hσG (by omega) hσT).mp hfdσ
  -- a gluing datum (Lemma 46), full-dimensional
  obtain ⟨M, ⟨e⟩⟩ := σ.morphism.toDTMorphism.exists_gluingDatum_iso hσG hσT hσk (by omega)
  have hMg : M.graph.genus = 2 * n := by
    have := e.source.genus_eq
    omega
  have hHM : (combinatorialType M.graph).genus = 2 * n := by
    rw [genus_combinatorialType M.connected_graph (by omega), hMg]
  have hrankM : M.toDTMorphism.edgeLengthMatrix.rank = Fintype.card E(σ.target) := by
    have h1 := e.rank_edgeLengthMatrix_eq hσG
    rw [hHσ] at hrankσ hET
    omega
  have hEne : E(σ.target).Nonempty := by
    rw [← Set.nonempty_coe_sort, ← Fintype.card_pos_iff]
    rw [hHσ] at hET
    omega
  have hdimM : (M.toDTMorphism.dimCone : ℤ) = 6 * n - 3 := by
    rw [← e.dimCone_eq hσG]
    exact hdimeq
  have hMFD : M.IsFD (2 * n) :=
    ⟨DTMorphism.HasFullRank.isCombinatorialType M.toDTMorphism M.connected_graph hσT.1 hEne
      hrankM, ⟨n + 1, M.hasDegree_toDTMorphism, by rw [hdimM, hHM]; ring,
        by rw [hHM]; push_cast; ring⟩, hMg⟩
  -- the target lengths, carried along `e`
  let ℓ : σ.E' → ℝ := fun t ↦
    if ht : t ∈ E(σ.target) then σ.morphism.targetLength (e.target.edgeEquiv.symm ⟨t, ht⟩)
    else 1
  have hℓ : ∀ t ∈ E(σ.target), 0 < ℓ t := fun t ht ↦ by
    simp only [ℓ, ht, ↓reduceDIte]
    exact σ.morphism.targetLength_pos _ (e.target.edgeEquiv.symm ⟨t, ht⟩).prop
  have hiso : σ.morphism.IsIso (M.toTropicalMorphism ℓ hℓ) := ⟨e, fun t ↦ by
    change ℓ (e.target.edgeEquiv t).val = _
    simp [ℓ]⟩
  exact ⟨_, _, σ.target, inferInstance, inferInstance, inferInstance, M, ℓ, hℓ, hMFD,
    (Relation.EqvGen.symm _ _ hστ).trans _ _ _
      (Relation.EqvGen.rel _ _ (MorphismRealization.TropMove.isometry (.iso hiso)))⟩

/-- At very general lengths the whole fibre is the fibre in the top cells. -/
theorem fullFibre_eq_fibre (hH : H.Connected) (h3 : ∀ x ∈ V(H), H.degree x = 3) (hn : 1 ≤ n)
    (hg : H.genus = 2 * n) {y : E(H) → ℝ} (hy : y ∈ closedCone H) (hpos : ∀ e, 0 < y e)
    (hvg : IsVeryGeneral H n y) : fullFibre H n hy = fibre H n hy := by
  ext p
  constructor
  · rintro ⟨τ, rfl, hG, hT, hd, hsrc⟩
    exact ⟨τ, rfl, isTopCell_of_isVeryGeneral H hH h3 hn hg hy hpos hvg τ hG hT hd hsrc, hsrc⟩
  · rintro ⟨τ, rfl, ⟨α', β', T, _, _, _, M, ℓ, hℓ, -, hτ⟩, hsrc⟩
    exact ⟨M.realization ℓ hℓ, (Quot.sound hτ).symm, M.connected_graph, M.isTree,
      M.hasDegree_toDTMorphism, Relation.EqvGen.trans _ _ _
        (MorphismRealization.TropEquiv.sourceRealization (Relation.EqvGen.symm _ _ hτ)) hsrc⟩

/-- Var26 L95, the locus: the lengths that are positive, general in the labels `λ`, pairwise
distinct and very general form an open set. -/
theorem isOpen_generalLocus (hn : 1 ≤ n) (hg : H.genus = 2 * n)
    (lam : E(H) ≃ Fin (6 * n - 3)) :
    IsOpen (generalLocus H n lam) := by
  classical
  have : Finite (veryGeneralWalls H n) := (finite_veryGeneralWalls H hn hg lam).to_subtype
  have hpos : IsOpen {y : E(H) → ℝ | ∀ e, 0 < y e} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun e ↦ isOpen_lt continuous_const (continuous_apply e)
  have hgen : IsOpen {y : E(H) → ℝ | IsGeneral H n lam (y ∘ lam.symm)} := by
    have hc : Continuous fun y : E(H) → ℝ ↦ y ∘ lam.symm :=
      continuous_pi fun i ↦ continuous_apply _
    have hset : {z : Fin (6 * n - 3) → ℝ | IsGeneral H n lam z} =
        {z | ∀ i, 0 < z i} ∩ ⋂ (P : MarkedRep H n) (j : Fin (6 * n - 3)),
          {z | P.wall lam j z ≠ 0} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact Iff.rfl
    have hopen : IsOpen {z : Fin (6 * n - 3) → ℝ | IsGeneral H n lam z} := by
      rw [hset]
      exact isOpen_setOf_forall_pos.inter (isOpen_iInter_of_finite fun P ↦
        isOpen_iInter_of_finite fun j ↦
          isOpen_ne_fun (LinearMap.continuous_of_finiteDimensional _) continuous_const)
    exact hopen.preimage hc
  have hinj : IsOpen {y : E(H) → ℝ | Function.Injective y} := by
    have hset : {y : E(H) → ℝ | Function.Injective y} =
        ⋂ p : {p : E(H) × E(H) // p.1 ≠ p.2}, {y | y p.val.1 ≠ y p.val.2} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h p hp ↦ p.prop (h hp), fun h a b hab ↦ by_contra fun hne ↦ h ⟨(a, b), hne⟩ hab⟩
    rw [hset]
    exact isOpen_iInter_of_finite fun p ↦ isOpen_ne_fun (continuous_apply _) (continuous_apply _)
  have hvg : IsOpen {y : E(H) → ℝ | IsVeryGeneral H n y} := by
    have hset : {y : E(H) → ℝ | IsVeryGeneral H n y} =
        ⋂ W : veryGeneralWalls H n, ((W.val : Set (E(H) → ℝ)))ᶜ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, SetLike.mem_coe,
        isVeryGeneral_iff, Subtype.forall]
    rw [hset]
    exact isOpen_iInter_of_finite fun W ↦
      (Submodule.isClosed_of_finiteDimensional W.val).isOpen_compl
  exact hpos.inter (hgen.inter (hinj.inter hvg))

/-- Var26 L95, the locus is dense in the open orthant of lengths. -/
theorem subset_closure_generalLocus (hn : 1 ≤ n) (hg : H.genus = 2 * n)
    (lam : E(H) ≃ Fin (6 * n - 3)) :
    {y : E(H) → ℝ | ∀ e, 0 < y e} ⊆ closure (generalLocus H n lam) := by
  classical
  intro y₀ hy₀
  have : Fintype E(H) := Fintype.ofFinite _
  refine (Metric.mem_closure_iff (α := E(H) → ℝ)).mpr fun ε hε ↦ ?_
  have : Finite (veryGeneralWalls H n) := (finite_veryGeneralWalls H hn hg lam).to_subtype
  -- a nonzero functional vanishing on each excluded subspace
  have hker : ∀ W : veryGeneralWalls H n, ∃ g : Module.Dual ℝ (E(H) → ℝ),
      g ≠ 0 ∧ W.val ≤ LinearMap.ker g := fun W ↦ by
    obtain ⟨g, hg0, hgW⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
      (lt_top_iff_ne_top.mpr (ne_top_of_mem_veryGeneralWalls lam W.prop)) inferInstance
    refine ⟨g, hg0, fun x hx ↦ ?_⟩
    have hmem : g x ∈ W.val.map g := Submodule.mem_map_of_mem hx
    rw [hgW, Submodule.mem_bot] at hmem
    exact hmem
  choose gW hgW0 hgWker using hker
  -- the walls, the diagonals, and the excluded subspaces, in the labels `λ`
  let ℓ : (MarkedRep H n × Fin (6 * n - 3)) ⊕
      ({p : Fin (6 * n - 3) × Fin (6 * n - 3) // p.1 ≠ p.2} ⊕ veryGeneralWalls H n) →
      Module.Dual ℝ (Fin (6 * n - 3) → ℝ) :=
    Sum.elim (fun q ↦ q.1.wall lam q.2)
      (Sum.elim (fun p ↦ (LinearMap.proj p.val.1 : Module.Dual ℝ (Fin (6 * n - 3) → ℝ)) -
        LinearMap.proj p.val.2) fun W ↦ (gW W).comp (LinearMap.funLeft ℝ ℝ lam))
  have hℓ : ∀ i, ℓ i ≠ 0 := by
    rintro (q | ⟨⟨i, j⟩, hij⟩ | W)
    · exact q.1.wall_ne_zero lam q.2
    · intro h
      have := congrArg (fun f : Module.Dual ℝ (Fin (6 * n - 3) → ℝ) ↦ f (Pi.single i 1)) h
      simp [ℓ, Ne.symm hij] at this
    · intro h
      refine hgW0 W (LinearMap.ext fun y ↦ ?_)
      have hy : LinearMap.funLeft ℝ ℝ lam (fun x ↦ y (lam.symm x)) = y := by
        ext e
        simp [LinearMap.funLeft]
      have := congrArg
        (fun f : Module.Dual ℝ (Fin (6 * n - 3) → ℝ) ↦ f (fun x ↦ y (lam.symm x))) h
      simp only [ℓ, Sum.elim_inr, LinearMap.comp_apply, LinearMap.zero_apply] at this
      rw [hy] at this
      exact this
  obtain ⟨z, ⟨hzball, hzpos⟩, hz⟩ :=
    (Module.Dual.dense_setOf_forall_ne_zero ℓ hℓ).inter_open_nonempty
    (Metric.ball (y₀ ∘ lam.symm) ε ∩ {z | ∀ i, 0 < z i})
    (Metric.isOpen_ball.inter isOpen_setOf_forall_pos)
    ⟨y₀ ∘ lam.symm, Metric.mem_ball_self hε, fun i ↦ hy₀ _⟩
  have hcomp : (z ∘ lam) ∘ lam.symm = z := funext fun i ↦ by simp
  refine ⟨z ∘ lam, ⟨fun e ↦ hzpos _, by rw [hcomp]; exact ⟨hzpos, fun P j ↦ hz (.inl (P, j))⟩,
    fun a b hab ↦ lam.injective ?_, isVeryGeneral_iff.mpr fun W hW hmem ↦ ?_⟩, ?_⟩
  · by_contra hne
    have := hz (.inr (.inl ⟨(lam a, lam b), hne⟩))
    simp only [ℓ, Sum.elim_inr, Sum.elim_inl, LinearMap.sub_apply, LinearMap.proj_apply, ne_eq,
      sub_eq_zero] at this
    exact this hab
  · exact hz (.inr (.inr ⟨W, hW⟩)) (hgWker ⟨W, hW⟩ hmem)
  · rw [dist_comm, dist_pi_lt_iff hε]
    intro e
    have := (dist_pi_lt_iff hε).mp (Metric.mem_ball.mp hzball) (lam e)
    simpa using this

/-- Var26, (eq:fiber-count) with L95: on the locus, the whole fibre over `(H, y)` is finite and
`∑_{τ ∈ Π⁻¹(H, y)} |Mult τ| = C_n`, now over all tropical morphisms of degree `n + 1` to metric
trees from a tropical modification of `(H, y)`. -/
theorem sum_fullFibre_absMult_eq_catalan (hH : H.Connected) (h3 : ∀ x ∈ V(H), H.degree x = 3)
    (hn : 2 ≤ n) (hg : H.genus = 2 * n) {y : E(H) → ℝ} (hy : y ∈ closedCone H)
    (lam : E(H) ≃ Fin (6 * n - 3)) (hgen : IsGeneral H n lam (y ∘ lam.symm))
    (hinj : Function.Injective y) (hvg : IsVeryGeneral H n y) :
    (fullFibre H n hy).Finite ∧ ∑ᶠ p ∈ fullFibre H n hy, fibreAbsMult n p = catalan n := by
  have hpos : ∀ e, 0 < y e := fun e ↦ by simpa using hgen.1 (lam e)
  rw [fullFibre_eq_fibre H hH h3 (by omega) hg hy hpos hvg]
  exact sum_fibre_absMult_eq_catalan H hH h3 hn hg hy lam hgen hinj

/-- Sanity check, degenerate: at `n = 0` no cone has dimension below `6n - 3 = 0`, so every `y` is
very general. -/
example (y : E(H) → ℝ) : IsVeryGeneral H 0 y :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdim ↦ absurd hdim (Nat.not_lt_zero _)

/-- Sanity check: `y = 0` lies in every excluded subspace, so it is very general only when none is
excluded. -/
example (h : IsVeryGeneral H n 0) : veryGeneralWalls H n = ∅ :=
  Set.eq_empty_of_forall_notMem fun W hW ↦ isVeryGeneral_iff.mp h W hW W.zero_mem

/-- Sanity check: the locus is nonempty (it is dense in the nonempty open orthant). -/
example (hn : 1 ≤ n) (hg : H.genus = 2 * n) (lam : E(H) ≃ Fin (6 * n - 3)) :
    (generalLocus H n lam).Nonempty :=
  closure_nonempty_iff.mp ⟨fun _ ↦ 1, subset_closure_generalLocus H hn hg lam
    (show (fun _ ↦ (1 : ℝ)) ∈ {y : E(H) → ℝ | ∀ e, 0 < y e} from fun _ ↦ one_pos)⟩

/-- Sanity check: the top-cell fibre lies in the whole fibre, for any lengths. -/
example {y : E(H) → ℝ} (hy : y ∈ closedCone H) : fibre H n hy ⊆ fullFibre H n hy := by
  rintro _ ⟨τ, rfl, ⟨α', β', T, _, _, _, M, ℓ, hℓ, -, hτ⟩, hsrc⟩
  exact ⟨M.realization ℓ hℓ, (Quot.sound hτ).symm, M.connected_graph, M.isTree,
    M.hasDegree_toDTMorphism, Relation.EqvGen.trans _ _ _
      (MorphismRealization.TropEquiv.sourceRealization (Relation.EqvGen.symm _ _ hτ)) hsrc⟩

end DV19
