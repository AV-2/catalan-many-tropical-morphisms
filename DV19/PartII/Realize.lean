/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Deformation.ClosedCone
public import DV19.Background.Essential
public import DV19.Morphism.Modification
public import DV19.Gluing.Quotient

/-!
# The tropical morphism of a gluing datum at given target lengths

DV19, Def. 16 and §2.4, for Var26's unmarked count (PartII/Unmarked). A gluing datum `M` with
target lengths `ℓ_T > 0` gives the tropical morphism `(φ_M, ℓ_T)`
(`DV19.GluingDatum.realization`). Its source is the metric graph `(H(M), A_M ℓ_T)` up to isometry
and tropical modification: the length of a chain is the sum of `ℓ_T(φ(e)) / m(e)` over its edges,
which is the row of `A_M ℓ_T`.

* `DV19.GluingDatum.sourceRealization_tropEquiv`: that statement, carried to `H` along `H ≅ H(M)`.
* `DV19.MorphismRealization.exists_iso_of_sourceRealization_tropEquiv` (DV19, Lemma 5, for any
  realization with connected source of genus at least 2), and its case
  `DV19.GluingDatum.exists_iso_of_sourceRealization_tropEquiv`: the converse.
  If the source is equivalent to `(H, y)`, with `H` of minimum valency 3 and `y > 0`, then some
  `H ≅ H(M)` carries `y` to `A_M ℓ_T`.
-/

@[expose] public section

open Graph

namespace DV19

variable {α β : Type} {H : Graph α β} [Finite V(H)] [Finite E(H)]

/-- DV19, Lemma 5, for the source of a realization `σ = (φ, ℓ_T)` with connected source of genus
at least 2: if it is equivalent under isometry and tropical modification to `(H, y)`, with `H` of
minimum valency at least 3 and `y > 0`, then an isomorphism `f : H ≅ H(φ)` carries `y` to the
chain lengths `A_φ ℓ_T`. -/
theorem MorphismRealization.exists_iso_of_sourceRealization_tropEquiv (σ : MorphismRealization)
    [Fintype E(σ.target)] (hG : σ.source.Connected) (hg : 2 ≤ σ.source.genus)
    (h3 : ∀ x ∈ V(H), 3 ≤ H.degree x) {y : E(H) → ℝ} (hy : y ∈ closedCone H)
    (hpos : ∀ e, 0 < y e)
    (h : σ.sourceRealization.TropEquiv
      (Realization.ofClosedCone H (Set.toFinite _) (Set.toFinite _) hy)) :
    ∃ f : H.Iso (combinatorialType σ.source), ∀ x, ∑ t : E(σ.target),
      σ.morphism.edgeLengthMatrix (f.edgeEquiv x) t * σ.morphism.targetLength t = y x := by
  classical
  have : Finite E(σ.source) := σ.finite_edgeSet_source.to_subtype
  let Γ := σ.sourceRealization
  have hS : ∀ e ∈ zeroEdges H y, e ∉ E(H) := fun e ⟨he, h0⟩ _ ↦ (hpos ⟨e, he⟩).ne' h0
  have h3' : ∀ x ∈ V((Realization.ofClosedCone H (Set.toFinite _) (Set.toFinite _) hy).graph),
      3 ≤ (Realization.ofClosedCone H (Set.toFinite _) (Set.toFinite _) hy).graph.degree x := by
    intro x hx
    obtain ⟨x', hx'⟩ := (isoContract hS).vertexEquiv.surjective ⟨x, hx⟩
    have hxv : x = ((isoContract hS).vertexEquiv x').val := congrArg Subtype.val hx'.symm
    change 3 ≤ (H.contract (zeroEdges H y)).degree x
    rw [hxv, (isoContract hS).degree_vertexEquiv]
    exact h3 _ x'.prop
  obtain ⟨g, hg'⟩ := Realization.isLengthIso_combinatorialType (Γ := Γ) hG hg
    (Relation.EqvGen.symm _ _ h) h3'
  refine ⟨(isoContract hS).trans g, fun x ↦ ?_⟩
  have hx := hg' ((isoContract hS).edgeEquiv x)
  rw [isoContract_edgeEquiv_val, Realization.length_ofClosedCone H _ _ hy x] at hx
  erw [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply]
  rw [← hx]
  have hm := σ.morphism.toDTMorphism.mulVec_edgeLengthMatrix (fun t ↦ σ.morphism.targetLength t)
    (g.edgeEquiv ((isoContract hS).edgeEquiv x))
  simp only [Matrix.mulVec, dotProduct] at hm
  exact hm.trans rfl

namespace GluingDatum

variable {α' β' : Type} {T : Graph α' β'} [T.Loopless] {d : ℕ}

/-- DV19, Def. 16: the tropical morphism `(φ_M, ℓ_T)` of a gluing datum `M` at target lengths
`ℓ_T`, positive on the edges of the tree. -/
noncomputable def toTropicalMorphism (M : GluingDatum T d) (ℓ : β' → ℝ)
    (hℓ : ∀ t ∈ E(T), 0 < ℓ t) : TropicalMorphism M.graph T where
  toDTMorphism := M.toDTMorphism
  targetLength := ℓ
  targetLength_pos := hℓ

/-- DV19, Def. 16: the tropical morphism `(φ_M, ℓ_T)` of a gluing datum, as a realization. -/
noncomputable def realization [Finite V(T)] [Finite E(T)] (M : GluingDatum T d) (ℓ : β' → ℝ)
    (hℓ : ∀ t ∈ E(T), 0 < ℓ t) : MorphismRealization :=
  (M.toTropicalMorphism ℓ hℓ).toMorphismRealization (Set.toFinite _) (Set.toFinite _)
    (Set.toFinite _) (Set.toFinite _)

/-- Sanity check: the source of the realization is the graph `W/∼` of the datum. -/
example [Finite V(T)] [Finite E(T)] (M : GluingDatum T d) (ℓ : β' → ℝ)
    (hℓ : ∀ t ∈ E(T), 0 < ℓ t) : (M.realization ℓ hℓ).source = M.graph :=
  rfl

/-- Sanity check: the target lengths of the realization are `ℓ_T`. -/
example [Finite V(T)] [Finite E(T)] (M : GluingDatum T d) (ℓ : β' → ℝ)
    (hℓ : ∀ t ∈ E(T), 0 < ℓ t) : (M.realization ℓ hℓ).morphism.targetLength = ℓ :=
  rfl


/-- DV19, Def. 16 and §2.4: the source of `(φ_M, ℓ_T)` is, up to isometry and tropical
modification, the metric graph `(H(M), A_M ℓ_T)`. Here it is carried to `(H, y)` along
`f : H ≅ H(M)`, where `y` is `A_M ℓ_T` read through `f`. -/
theorem sourceRealization_tropEquiv [Finite V(T)] [Fintype E(T)] (M : GluingDatum T d)
    (hg : 2 ≤ M.graph.genus) {ℓ : β' → ℝ} (hℓ : ∀ t ∈ E(T), 0 < ℓ t)
    (f : H.Iso (combinatorialType M.graph)) {y : E(H) → ℝ} (hy : y ∈ closedCone H)
    (hpos : ∀ e, 0 < y e)
    (hyℓ : ∀ x, ∑ t : E(T), M.toDTMorphism.edgeLengthMatrix (f.edgeEquiv x) t * ℓ t = y x) :
    (M.realization ℓ hℓ).sourceRealization.TropEquiv
      (Realization.ofClosedCone H (Set.toFinite _) (Set.toFinite _) hy) := by
  classical
  let Γ := (M.realization ℓ hℓ).sourceRealization
  have hS : ∀ e ∈ zeroEdges H y, e ∉ E(H) := fun e ⟨he, h0⟩ _ ↦ (hpos ⟨e, he⟩).ne' h0
  have hlen : IsLengthIso (Realization.ofClosedCone H (Set.toFinite _) (Set.toFinite _) hy).graph
      (Realization.ofClosedCone H (Set.toFinite _) (Set.toFinite _) hy).length
      Γ.combinatorialType.graph Γ.combinatorialType.length := by
    refine ⟨(isoContract hS).symm.trans f, fun e ↦ ?_⟩
    obtain ⟨x, rfl⟩ := (isoContract hS).edgeEquiv.surjective e
    have hfx : ((isoContract hS).symm.trans f).edgeEquiv ((isoContract hS).edgeEquiv x) =
        f.edgeEquiv x := by
      erw [Graph.Iso.trans_edgeEquiv, Graph.Iso.symm_edgeEquiv, Equiv.trans_apply,
        Equiv.symm_apply_apply]
    change chainLength Γ.length (((isoContract hS).symm.trans f).edgeEquiv
      ((isoContract hS).edgeEquiv x)).val = _
    rw [hfx, isoContract_edgeEquiv_val, Realization.length_ofClosedCone H _ _ hy x, ← hyℓ x]
    have hm := M.toDTMorphism.mulVec_edgeLengthMatrix (fun t ↦ ℓ t) (f.edgeEquiv x)
    simp only [Matrix.mulVec, dotProduct] at hm
    rw [hm]
    rfl
  exact (Realization.tropEquiv_combinatorialType Γ M.connected_graph hg).trans _ _ _
    (.rel _ _ (.isometry (.iso hlen.symm)))

/-- DV19, Lemma 5, for the source of `(φ_M, ℓ_T)`: if it is equivalent under isometry and
tropical modification to `(H, y)`, with `H` of minimum valency at least 3 and `y > 0`, then an
isomorphism `f : H ≅ H(M)` carries `y` to the chain lengths `A_M ℓ_T`. -/
theorem exists_iso_of_sourceRealization_tropEquiv [Finite V(T)] [Fintype E(T)]
    (M : GluingDatum T d) (hg : 2 ≤ M.graph.genus) {ℓ : β' → ℝ} (hℓ : ∀ t ∈ E(T), 0 < ℓ t)
    (h3 : ∀ x ∈ V(H), 3 ≤ H.degree x) {y : E(H) → ℝ} (hy : y ∈ closedCone H)
    (hpos : ∀ e, 0 < y e)
    (h : (M.realization ℓ hℓ).sourceRealization.TropEquiv
      (Realization.ofClosedCone H (Set.toFinite _) (Set.toFinite _) hy)) :
    ∃ f : H.Iso (combinatorialType M.graph),
      ∀ x, ∑ t : E(T), M.toDTMorphism.edgeLengthMatrix (f.edgeEquiv x) t * ℓ t = y x := by
  let : Fintype E((M.realization ℓ hℓ).target) := ‹Fintype E(T)›
  exact (M.realization ℓ hℓ).exists_iso_of_sourceRealization_tropEquiv M.connected_graph hg h3
    hy hpos h
end GluingDatum

end DV19
