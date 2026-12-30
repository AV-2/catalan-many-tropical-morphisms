/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Morphism.Gonality
public import DV19.Deformation.Walk
public import DV19.Deformation.ClosedCone
public import DV19.Deformation.LoopBridge
public import DV19.CoolsDraisma.Glue
public import DV19.Deformation.FDNonempty
public import DV19.Deformation.Segment
public import DV19.Deformation.Lollipop
public import DV19.Morphism.GenusOne

/-!
# The proof of Theorem 2

DV19, §5.4. For even `g`, the cones `C̄_M` of the gluing datums `M ∈ FD_H` cover `C̄_H` for every
trivalent combinatorial type `H` of genus `g` (`DV19.exists_isFD_mem_closedCone`): one `M` over
`H` comes from the count (`DV19.exists_isFD_of_trivalent`; DV19 takes it from its Theorem 33),
and the walk along a segment from a general point of `C_M` (Lemma 81), applying
deformation I (Prop. 75) at its finitely many crossings with limits, reaches every point. A metric
graph of genus `g` is a point of some `C̄_H` up to tropical modification (§1.4), so it has tree
gonality at most `g/2 + 1`.

For odd `g`, attach a loop by a bridge at a point of `𝐆`; the result has even genus `g + 1` and
tree gonality at most `⌈g/2⌉ + 1`, through some `M ∈ FD_H`. By Lemma 79 the bridge and the loop
are the only edges above a path `t, t'` to a leaf; deleting `t`, `t'` and everything above them
gives a morphism from `𝐆` of the same degree.

Genus 0 is treated separately: a metric tree maps to itself with degree 1. In genus
1 the formal lollipop route lacks a trivalent model to start from; a metric loop of length `L`
is, up to subdivision, the banana graph with both edges of length `L/2`, which folds onto one
edge with degree 2 (Morphism/GenusOne).

## Main statements

* `DV19.Realization.hasTreeGonalityLE_genus` (Theorem 2), `.treeGonality_le_genus`.
* `DV19.exists_isFD_mem_closedCone` (§5.4, the even case).
* `DV19.Realization.hasTreeGonalityLE_of_even`, `.hasTreeGonalityLE_of_odd`,
  `.hasTreeGonalityLE_of_genus_eq_zero`.
-/

@[expose] public section

open Graph

namespace DV19

/-- DV19, §5.4, proof of Theorem 2 for even `g`: "it is possible to cover `C̄_H` with the cones
`C̄_M` of the `M` in `FD_H`". For a connected trivalent graph `H` of even genus `g ≥ 2` and
`y ∈ C̄_H` there is a gluing datum `M` of degree `g/2 + 1` in `𝔽𝔻_g`, with an isomorphism
`f : H → H(M)`, such that `y` (carried along `f`) lies in `C̄_M`. -/
theorem exists_isFD_mem_closedCone {α β : Type} (H : Graph α β) [Finite V(H)] [Finite E(H)]
    (hH : H.Connected) (h3 : ∀ x ∈ V(H), H.degree x = 3) (hg : 2 ≤ H.genus) (he : Even H.genus)
    {y : E(H) → ℝ} (hy : y ∈ closedCone H) :
    ∃ (α' β' : Type) (T : Graph α' β') (_ : T.Loopless) (_ : Fintype E(T))
      (M : GluingDatum T (H.genus.toNat / 2 + 1)) (f : H.Iso (combinatorialType M.graph)),
      M.IsFD H.genus ∧ (fun h ↦ y (f.edgeEquiv.symm h)) ∈ M.toDTMorphism.closedCone := by
  obtain ⟨α', β', T, _, _, M, hM, ⟨f⟩⟩ := exists_isFD_of_trivalent H hH h3 hg he
  exact GluingDatum.exists_isFD_mem_closedCone_of_isFD H hM f hy

namespace Realization

/-- DV19, Theorem 2 for even genus: a metric graph of even genus `g ≥ 2` has tree gonality at
most `g/2 + 1`. -/
theorem hasTreeGonalityLE_of_even (Γ : Realization) (hΓ : Γ.graph.Connected) (hg : 2 ≤ Γ.genus)
    (he : Even Γ.genus) : HasTreeGonalityLE Γ (Γ.genus.toNat / 2 + 1) := by
  obtain ⟨α, β, H, hV, hE, y, hy, hH, h3, hgH, hΓH⟩ := Γ.exists_trivalent_tropEquiv hΓ hg
  have : Finite V(H) := hV.to_subtype
  have : Finite E(H) := hE.to_subtype
  obtain ⟨α', β', T, _, _, M, f, hM, hmem⟩ :=
    exists_isFD_mem_closedCone H hH h3 (hgH ▸ hg) (hgH ▸ he) hy
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have hgM : 2 ≤ M.graph.genus := by rw [hM.2.2, hgH]; exact hg
  have hgon := M.toDTMorphism.hasTreeGonalityLE_of_mem_closedCone M.connected_graph M.isTree hgM
    M.hasDegree_toDTMorphism hmem (Set.toFinite _) (Set.toFinite _) (closedCone_iso f hy)
  have hiso : (Realization.ofClosedCone H hV hE hy).TropEquiv
      (Realization.ofClosedCone (DV19.combinatorialType M.graph) (Set.toFinite _) (Set.toFinite _)
        (closedCone_iso f hy)) :=
    .rel _ _ (.isometry (.iso (isLengthIso_ofClosedCone f hV hE _ _ hy)))
  rw [← hgH]
  exact hgon.of_tropEquiv ((hΓH.trans _ _ _ hiso).symm _ _)

/-- DV19, Theorem 2 for odd genus (the lollipop trick): a metric graph of odd genus `g` has tree
gonality at most `⌈g/2⌉ + 1 = (g + 1)/2 + 1`. -/
theorem hasTreeGonalityLE_of_odd (Γ : Realization) (hΓ : Γ.graph.Connected)
    (ho : Odd Γ.genus) : HasTreeGonalityLE Γ ((Γ.genus.toNat + 1) / 2 + 1) := by
  by_cases h1 : Γ.genus = 1
  · -- Case: genus 1, an explicit fold of degree 2 onto one edge.
    exact (Γ.hasTreeGonalityLE_of_genus_eq_one hΓ h1).mono (by rw [h1]; decide)
  -- Case: odd genus at least 3, the lollipop trick.
  have : Finite V(Γ.graph) := Γ.finite_vertexSet.to_subtype
  have : Finite E(Γ.graph) := Γ.finite_edgeSet.to_subtype
  have hg0 : 0 ≤ Γ.genus := hΓ.genus_nonneg
  have hg2 : 2 ≤ Γ.genus := by
    obtain ⟨k, hk⟩ := ho
    omega
  exact Γ.hasTreeGonalityLE_of_odd_of_two_le hΓ ho hg2

/-- Theorem 2 in genus 0: a metric tree has tree gonality 1, by its identity morphism
(`DV19.DTMorphism.id`, all indices 1). -/
theorem hasTreeGonalityLE_of_genus_eq_zero (Γ : Realization) (hΓ : Γ.graph.Connected)
    (hg : Γ.genus = 0) : HasTreeGonalityLE Γ 1 := by
  have : Finite V(Γ.graph) := Γ.finite_vertexSet.to_subtype
  have : Finite E(Γ.graph) := Γ.finite_edgeSet.to_subtype
  have hT : Γ.graph.IsTree := (isTree_iff_connected_and_genus_eq_zero _).mpr ⟨hΓ, hg⟩
  have hl := hT.loopless
  let τ : TropicalMorphism Γ.graph Γ.graph :=
    { DTMorphism.id Γ.graph with
      targetLength := Γ.length
      targetLength_pos := Γ.length_pos }
  refine ⟨Γ.V, Γ.E, Γ.V, Γ.E, Γ.graph, Γ.graph, hl, hl, τ, Γ.finite_vertexSet, Γ.finite_edgeSet,
    1, hT, Γ.finite_vertexSet, Γ.finite_edgeSet, le_rfl, DTMorphism.id_hasDegree _,
    .rel _ _ (.isometry (.iso ⟨Iso.refl _, fun e ↦ ?_⟩))⟩
  change Γ.length ((Iso.refl Γ.graph).edgeEquiv e).val = τ.sourceLength e.val
  rw [τ.sourceLength_of_mem e.prop]
  simp [Iso.refl_edgeEquiv, τ, DTMorphism.id]
  rfl

/-- DV19, Theorem 2. A metric graph of genus `g` has tree gonality at most `⌈g/2⌉ + 1`: genus 0
(`DV19.Realization.hasTreeGonalityLE_of_genus_eq_zero`), even genus at least 2
(`DV19.Realization.hasTreeGonalityLE_of_even`, degree `g/2 + 1`), odd genus
(`DV19.Realization.hasTreeGonalityLE_of_odd`). -/
theorem hasTreeGonalityLE_genus (Γ : Realization) (hΓ : Γ.graph.Connected) :
    HasTreeGonalityLE Γ ((Γ.genus.toNat + 1) / 2 + 1) := by
  have : Finite V(Γ.graph) := Γ.finite_vertexSet.to_subtype
  have : Finite E(Γ.graph) := Γ.finite_edgeSet.to_subtype
  have hg0 : 0 ≤ Γ.genus := hΓ.genus_nonneg
  rcases Int.even_or_odd Γ.genus with he | ho
  · by_cases h0 : Γ.genus = 0
    -- Case: genus 0.
    · refine (hasTreeGonalityLE_of_genus_eq_zero Γ hΓ h0).mono ?_
      omega
    -- Case: even genus at least 2.
    · have hg2 : 2 ≤ Γ.genus := by
        obtain ⟨k, hk⟩ := he
        omega
      refine (hasTreeGonalityLE_of_even Γ hΓ hg2 he).mono ?_
      omega
  -- Case: odd genus.
  · exact hasTreeGonalityLE_of_odd Γ hΓ ho

/-- DV19, Theorem 2, with the minimum: `treeGonality Γ ≤ ⌈g/2⌉ + 1`. -/
theorem treeGonality_le_genus (Γ : Realization) (hΓ : Γ.graph.Connected) :
    treeGonality Γ ≤ (Γ.genus.toNat + 1) / 2 + 1 :=
  treeGonality_le (hasTreeGonalityLE_genus Γ hΓ)

end Realization

end DV19
