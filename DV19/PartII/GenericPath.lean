/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.Unmarked
public import DV19.PartII.MarkedWalk

/-!
# General paths (Var26, Prop. 4.1), by the argument of the paper

Var26, §4.1. A path `ω` in `M_g^trop ∖ Π(𝕃₁ 𝔽𝔻_g)` whose ends have general edge lengths has
fibres of equal size over its two ends. We state it for a path of trivalent graphs of one
combinatorial type `H`, already lifted to the open cone `C_H = ℝ_{>0}^{E(H)}`: the first paragraph
of the paper's proof. The space `M_g^trop` is not built here, so the lift of a path is not
stated, and neither is the paragraph on paths through graphs that are not trivalent.
-/

@[expose] public section

open Graph Matrix

namespace DV19

variable {α β : Type} {n : ℕ}

/-- Var26, §4.1: the lengths `y` on `H` with `(H, y) ∈ Π(𝕃₁ 𝔽𝔻_{2n})`, for `y` in the open cone of
`H`: `y = A_M z` for a full-dimensional `M` with a marking `H ≅ H(M)` and target lengths `z ≥ 0`
of which at least one is `0`. (A limit of `M` whose `H(M₀)` has fewer edges than `H` gives no point
with all lengths positive.) -/
def wallLocus (H : Graph α β) (n : ℕ) : Set (E(H) → ℝ) :=
  {y | ∃ (P : MarkedRep H n) (z : E(P.tree) → ℝ), (∀ t, 0 ≤ z t) ∧ (∃ t, z t = 0) ∧
    ∀ x, y x = ∑ t, P.datum.toDTMorphism.edgeLengthMatrix (P.marking.edgeEquiv x) t * z t}

/-- Var26, §1.5 and Lemma 3.4: `y` has trivial stabiliser in `Aut H`, the group of the permutations
of `E(H)` induced by the automorphisms of `H`. This is what the paper uses of "general edge
lengths". It holds when the lengths are pairwise distinct. -/
def HasTrivialStabilizer (H : Graph α β) (y : E(H) → ℝ) : Prop :=
  ∀ γ : H.Iso H, (∀ x, y (γ.edgeEquiv x) = y x) → ∀ x, γ.edgeEquiv x = x

/-- The sum over the edges of the base tree as the matrix of a labelling. -/
private theorem sum_eq_mulVec {H : Graph α β} (P : MarkedRep H n)
    (lam : E(H) ≃ Fin (6 * n - 3)) (z : E(P.tree) → ℝ) (x : E(H)) :
    ∑ t, P.datum.toDTMorphism.edgeLengthMatrix (P.marking.edgeEquiv x) t * z t =
      ((P.labelling lam).matrix *ᵥ fun j ↦ z ((P.labelling lam).tree.symm j)) (lam x) := by
  simp only [Matrix.mulVec, dotProduct]
  refine Fintype.sum_equiv (P.labelling lam).tree _ _ fun t ↦ ?_
  simp [MarkedRep.labelling, GluingDatum.Labelling.matrix, Matrix.reindex_apply]

/-- A marked branch has `6n - 3` edges in `H`, so they can be labelled. -/
private noncomputable def labelsOf {H : Graph α β} [Finite E(H)] (P : MarkedRep H n) :
    E(H) ≃ Fin (6 * n - 3) :=
  Finite.equivFinOfCardEq (by
    rw [Nat.card_congr P.marking.edgeEquiv, ← P.isFD.card_edgeSet_eq, P.card_edgeSet_tree])

/-- The cone `C_M` of a marked branch, read on `E(H)` through its marking. -/
def MarkedRep.openCone {H : Graph α β} (P : MarkedRep H n) : Set (E(H) → ℝ) :=
  {y | ∃ z : E(P.tree) → ℝ, (∀ t, 0 < z t) ∧
    ∀ x, y x = ∑ t, P.datum.toDTMorphism.edgeLengthMatrix (P.marking.edgeEquiv x) t * z t}

/-- Var26, proof of Prop. 4.1: a path in the open cone of `H` that avoids `Π(𝕃₁ 𝔽𝔻_g)` and starts
in `C_φ` stays in `C_φ`. -/
theorem MarkedRep.mem_openCone_of_path {H : Graph α β} [Finite E(H)] (P : MarkedRep H n)
    {ω : unitInterval → E(H) → ℝ} (hω : Continuous ω) (hwall : ∀ s, ω s ∉ wallLocus H n)
    (h0 : ω 0 ∈ P.openCone) (s : unitInterval) : ω s ∈ P.openCone := by
  set lam := labelsOf P with hlam
  set L := P.labelling lam with hL
  have hdet := L.det_matrix_ne_zero P.isFD
  -- the coordinates of `ω s` in the cone
  set c : unitInterval → Fin (6 * n - 3) → ℝ := fun s ↦ L.matrix⁻¹ *ᵥ (ω s ∘ lam.symm) with hc
  have hcont : Continuous c := continuous_const.matrix_mulVec
    (continuous_pi fun j ↦ (continuous_apply (lam.symm j)).comp hω)
  have hrep : ∀ (s : unitInterval) (x : E(H)),
      ∑ t, P.datum.toDTMorphism.edgeLengthMatrix (P.marking.edgeEquiv x) t * c s (L.tree t) =
        ω s x := by
    intro s x
    rw [sum_eq_mulVec P lam]
    have h1 : (fun j ↦ c s (L.tree (L.tree.symm j))) = c s := by
      funext j
      rw [Equiv.apply_symm_apply]
    rw [← hL, h1, hc, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet.isUnit,
      Matrix.one_mulVec, Function.comp_apply, Equiv.symm_apply_apply]
  have hmem : ∀ s, ω s ∈ P.openCone ↔ ∀ j, 0 < c s j := by
    intro s
    constructor
    · rintro ⟨z, hz, hzω⟩ j
      have h1 : ω s ∘ lam.symm = L.matrix *ᵥ fun j ↦ z (L.tree.symm j) := by
        funext i
        rw [Function.comp_apply, hzω, sum_eq_mulVec P lam, ← hL, Equiv.apply_symm_apply]
      have h2 : c s = fun j ↦ z (L.tree.symm j) := by
        rw [hc]
        dsimp only
        rw [h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet.isUnit, Matrix.one_mulVec]
      rw [h2]
      exact hz _
    · intro h
      exact ⟨fun t ↦ c s (L.tree t), fun t ↦ h _, fun x ↦ (hrep s x).symm⟩
  set S : Set unitInterval := {s | ω s ∈ P.openCone} with hS
  have hSeq : S = {s | ∀ j, 0 < c s j} := by
    ext s
    exact hmem s
  have hopen : IsOpen S := by
    rw [hSeq, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const
      ((continuous_apply j).comp hcont)
  have hclosed : IsClosed S := by
    refine isClosed_of_closure_subset fun s hs ↦ ?_
    have hle : ∀ j, 0 ≤ c s j := by
      have : closure S ⊆ {s | ∀ j, 0 ≤ c s j} := by
        refine closure_minimal (fun s hs j ↦ ((hmem s).mp hs j).le) ?_
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun j ↦ isClosed_le continuous_const
          ((continuous_apply j).comp hcont)
      exact this hs
    refine (hmem s).mpr fun j ↦ (hle j).lt_of_ne fun h0j ↦ hwall s ?_
    refine ⟨P, fun t ↦ c s (L.tree t), fun t ↦ hle _, ⟨L.tree.symm j, ?_⟩,
      fun x ↦ (hrep s x).symm⟩
    change c s (L.tree (L.tree.symm j)) = 0
    rw [Equiv.apply_symm_apply, ← h0j]
  have huniv : S = Set.univ := (show IsClopen S from ⟨hclosed, hopen⟩).eq_univ ⟨0, h0⟩
  exact (huniv ▸ Set.mem_univ s : s ∈ S)

/-- The wall locus is stable under `Aut H`. -/
private theorem comp_mem_wallLocus {H : Graph α β} {y : E(H) → ℝ} (hy : y ∈ wallLocus H n)
    (f : H.Iso H) : y ∘ f.edgeEquiv ∈ wallLocus H n := by
  obtain ⟨P, z, hz, h0, hzy⟩ := hy
  refine ⟨{ P with marking := f.trans P.marking }, z, hz, h0, fun x ↦ ?_⟩
  change y (f.edgeEquiv x) = ∑ t : E(P.tree), P.datum.toDTMorphism.edgeLengthMatrix
    ((f.trans P.marking).edgeEquiv x) t * z t
  rw [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply]
  exact hzy _

/-- With a trivial stabiliser, the automorphisms of `H` move `y` to distinct points. -/
private theorem comp_injective_of_hasTrivialStabilizer {H : Graph α β} {y : E(H) → ℝ}
    (hy : HasTrivialStabilizer H y) {f g : H.Iso H} (h : y ∘ f.edgeEquiv = y ∘ g.edgeEquiv) :
    ∀ x, f.edgeEquiv x = g.edgeEquiv x := by
  intro x
  have h1 := hy (f.symm.trans g) fun w ↦ by
    have h2 := congrFun h (f.edgeEquiv.symm w)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h2
    rw [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply, Graph.Iso.symm_edgeEquiv]
    exact h2.symm
  have h3 := h1 (f.edgeEquiv x)
  rw [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply, Graph.Iso.symm_edgeEquiv,
    Equiv.symm_apply_apply] at h3
  exact h3.symm

/-- Var26, proof of Prop. 4.1, the claim: for each `φ` with `H(φ) ≅ H`, the orbits of the two ends
of the path under `Aut H` meet `C_φ` in equally many points. -/
theorem MarkedRep.ncard_orbit_inter_openCone_eq {H : Graph α β} [Finite V(H)] [Finite E(H)]
    (P : MarkedRep H n) {ω : unitInterval → E(H) → ℝ} (hω : Continuous ω)
    (hwall : ∀ s, ω s ∉ wallLocus H n) (h0 : HasTrivialStabilizer H (ω 0))
    (h1 : HasTrivialStabilizer H (ω 1)) :
    (Set.range (fun γ : H.Iso H ↦ ω 0 ∘ γ.edgeEquiv) ∩ P.openCone).ncard =
      (Set.range (fun γ : H.Iso H ↦ ω 1 ∘ γ.edgeEquiv) ∩ P.openCone).ncard := by
  classical
  -- along the path, an element of `Aut H` that puts one end into `C_φ` puts the other there
  have key : ∀ (ω' : unitInterval → E(H) → ℝ), Continuous ω' →
      (∀ s, ω' s ∉ wallLocus H n) → ∀ γ : H.Iso H, ω' 0 ∘ γ.edgeEquiv ∈ P.openCone →
      ω' 1 ∘ γ.edgeEquiv ∈ P.openCone := by
    intro ω' hω' hwall' γ h
    refine P.mem_openCone_of_path (ω := fun s ↦ ω' s ∘ γ.edgeEquiv)
      (continuous_pi fun x ↦ (continuous_apply (γ.edgeEquiv x)).comp hω') (fun s hs ↦ ?_) h 1
    have h1 := comp_mem_wallLocus hs γ.symm
    have h2 : (ω' s ∘ γ.edgeEquiv) ∘ γ.symm.edgeEquiv = ω' s := by
      funext x
      simp [Graph.Iso.symm_edgeEquiv]
    rw [h2] at h1
    exact hwall' s h1
  have hiff : ∀ γ : H.Iso H, ω 0 ∘ γ.edgeEquiv ∈ P.openCone ↔
      ω 1 ∘ γ.edgeEquiv ∈ P.openCone := by
    intro γ
    refine ⟨key ω hω hwall γ, fun h ↦ ?_⟩
    have := key (fun s ↦ ω (unitInterval.symm s)) (hω.comp unitInterval.continuous_symm)
      (fun s ↦ hwall _) γ (by simpa using h)
    simpa using this
  choose γ hγ using fun z : ↥(Set.range (fun γ : H.Iso H ↦ ω 0 ∘ γ.edgeEquiv) ∩ P.openCone) ↦
    z.prop.1
  refine Set.ncard_congr (fun z hz ↦ ω 1 ∘ (γ ⟨z, hz⟩).edgeEquiv) (fun z hz ↦ ?_)
    (fun a b ha hb hab ↦ ?_) (fun w hw ↦ ?_)
  · refine ⟨⟨γ ⟨z, hz⟩, rfl⟩, (hiff _).mp ?_⟩
    change (fun γ : H.Iso H ↦ ω 0 ∘ γ.edgeEquiv) (γ ⟨z, hz⟩) ∈ P.openCone
    rw [hγ ⟨z, hz⟩]
    exact hz.2
  · have h1 := comp_injective_of_hasTrivialStabilizer h1 hab
    refine (hγ ⟨a, ha⟩).symm.trans (Eq.trans ?_ (hγ ⟨b, hb⟩))
    funext x
    change ω 0 _ = ω 0 _
    rw [h1 x]
  · obtain ⟨⟨δ, rfl⟩, hw'⟩ := hw
    have hz : ω 0 ∘ δ.edgeEquiv ∈
        Set.range (fun γ : H.Iso H ↦ ω 0 ∘ γ.edgeEquiv) ∩ P.openCone :=
      ⟨⟨δ, rfl⟩, (hiff δ).mpr hw'⟩
    refine ⟨_, hz, ?_⟩
    have h2 := comp_injective_of_hasTrivialStabilizer h0
      (show ω 0 ∘ (γ ⟨_, hz⟩).edgeEquiv = ω 0 ∘ δ.edgeEquiv from hγ ⟨_, hz⟩)
    funext x
    change ω 1 _ = ω 1 _
    rw [h2 x]

/-! Var26, Prop. 4.1 itself (`DV19.ncard_fibre_eq_of_path`) stands in `DV19/PartII/PathFibre`,
since its proof counts the fibre with Lemma 3.4 (`DV19/PartII/OrbitCount`, which imports this
file). -/

end DV19
