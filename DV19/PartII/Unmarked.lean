/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.Theorem1
public import DV19.Morphism.Smoothing
public import DV19.Morphism.DeletionMoves
public import DV19.PartII.Realize

/-!
# The unmarked count over a general metric graph (Var26, (eq:fiber-count))

Var26, Theorem 1 and (eq:fiber-count) (L86–95): over a metric graph `𝐇 = (H, y)` of genus
`g = 2n`, the tropical morphisms of degree `n + 1` to metric trees in `TM(n + 1, 2n)`, counted
with `|Mult|`, number `C_n`. We prove it at a general `y` with distinct lengths, as the corollary
of the marked form (`DV19.markedCount_eq_catalan`) . Distinct lengths make the stabiliser of
`y` in `Aut H` act trivially on the edges, the paper's condition (Var26, Lemma 3.4, L733–745);
that weaker hypothesis would need the isomorphism of combinatorial types induced by an isomorphism
of datums as a graph isomorphism, which DV19 has only on edges. No space is built:
a point of `TM(n + 1, 2n)` is a class of `DV19.MorphismRealization`s under isomorphism and
tropical modification (`DV19.MorphismRealization.TropEquiv`, DV19 §2.3), and the fibre is cut
out by the source (`DV19.Realization.TropEquiv` to `(H, y)`).

* `DV19.GluingDatum.realization` (PartII/Realize): the tropical morphism `(φ_M, ℓ_T)` of a
  gluing datum `M` at target lengths `ℓ_T > 0` (DV19, Def. 16).
* `DV19.MorphismRealization.IsTopCell`: `τ` lies in an open top cell `C_M / ≅` of
  `TM(n + 1, 2n)`, `M ∈ 𝔽𝔻_{2n}` (Var26, §3, L691–699).
* `DV19.fibre`: the points of the top cells over `(H, y)`.
* `DV19.MorphismRealization.HasAbsMult`, `DV19.fibreAbsMult`: `|Mult|` of such a point, the
  `|Mult M|` of its datum (Var26, Def. 4.2).

At a general `y` the lower cells of `TM` miss the fibre (their points lie on facet hyperplanes of
the marked cones, which `DV19.IsGeneral` excludes), so the top cells are the whole fibre there.
We do not prove this here (Q-a).

## Main statements

* `DV19.sum_fibre_absMult_eq_markedCount`: for positive distinct lengths the fibre is finite and
  its sum of `|Mult|` is the marked count (no genus bound).
* `DV19.sum_fibre_absMult_eq_catalan`: (eq:fiber-count) at a general `y` with distinct
  lengths.
* `DV19.MorphismRealization.HasAbsMult.eq`: `|Mult|` is well defined on the points.
-/

@[expose] public section

open Graph

namespace DV19

section IsoTrans

variable {α₁ β₁ α₁' β₁' α₂ β₂ α₂' β₂' α₃ β₃ α₃' β₃' : Type} {G₁ : Graph α₁ β₁}
  {T₁ : Graph α₁' β₁'} {G₂ : Graph α₂ β₂} {T₂ : Graph α₂' β₂'} {G₃ : Graph α₃ β₃}
  {T₃ : Graph α₃' β₃'} [G₁.Loopless] [T₁.Loopless] [G₂.Loopless] [T₂.Loopless] [G₃.Loopless]
  [T₃.Loopless]

/-- The composite of two isomorphisms of DT-morphisms. -/
def DTMorphism.Iso.trans {φ₁ : DTMorphism G₁ T₁} {φ₂ : DTMorphism G₂ T₂}
    {φ₃ : DTMorphism G₃ T₃} (f : φ₁.Iso φ₂) (g : φ₂.Iso φ₃) : φ₁.Iso φ₃ where
  source := f.source.trans g.source
  target := f.target.trans g.target
  comm_vertex A := by
    rw [Graph.Iso.trans_vertexEquiv, Graph.Iso.trans_vertexEquiv, Equiv.trans_apply,
      Equiv.trans_apply, f.comm_vertex, g.comm_vertex]
  comm_edge e := by
    rw [Graph.Iso.trans_edgeEquiv, Graph.Iso.trans_edgeEquiv, Equiv.trans_apply,
      Equiv.trans_apply, f.comm_edge, g.comm_edge]
  vertexIndex_eq A := by
    rw [Graph.Iso.trans_vertexEquiv, Equiv.trans_apply, g.vertexIndex_eq, f.vertexIndex_eq]
  edgeIndex_eq e := by
    rw [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply, g.edgeIndex_eq, f.edgeIndex_eq]

/-- Isomorphism of realizations is transitive. -/
theorem TropicalMorphism.IsIso.trans {σ : TropicalMorphism G₁ T₁} {τ : TropicalMorphism G₂ T₂}
    {ρ : TropicalMorphism G₃ T₃} (h : σ.IsIso τ) (h' : τ.IsIso ρ) : σ.IsIso ρ := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  refine ⟨f.trans g, fun t ↦ ?_⟩
  change ρ.targetLength ((f.target.trans g.target).edgeEquiv t).val = _
  rw [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply, hg, hf]

end IsoTrans

namespace GluingDatum

namespace Labelling

variable {α' β' : Type*} {T : Graph α' β'} [T.Loopless] {d m : ℕ} {M : GluingDatum T d}

/-- Var26, Rem. 4.4: `|Mult M|` does not depend on the labelling. Another labelling permutes the
rows and the columns of `A_M`, which changes `det A_M` by a sign and permutes the row
denominators. -/
theorem abs_signedMult_eq (L L' : M.Labelling m m) : |L.signedMult| = |L'.signedMult| := by
  classical
  set σ : Equiv.Perm (Fin m) := L'.source.symm.trans L.source with hσ
  set π : Equiv.Perm (Fin m) := L'.tree.symm.trans L.tree with hπ
  have hA : L'.matrixRat = L.matrixRat.submatrix σ π := by
    ext i j
    simp [matrixRat, hσ, hπ, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hA' : L'.matrix = (L.matrix.submatrix σ id).submatrix id π := by
    rw [matrix_eq_map, matrix_eq_map, hA]
    rfl
  have hden : ∀ i, L'.rowDen i = L.rowDen (σ i) := by
    intro i
    unfold rowDen
    rw [hA]
    simp only [Matrix.submatrix_apply]
    have h := Finset.lcm_image (s := Finset.univ) (g := π)
      (f := fun j ↦ (L.matrixRat (σ i) j).den)
    rw [Finset.image_univ_equiv] at h
    exact h.symm
  unfold signedMult
  rw [hA', Matrix.det_permute', Matrix.det_permute]
  simp only [hden]
  rw [Equiv.prod_comp σ (fun i ↦ (L.rowDen i : ℝ))]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h' | h' <;> simp [h, h', abs_mul]

end Labelling

variable {α' β' : Type} {T : Graph α' β'} [T.Loopless] {d : ℕ}

/-- Two datums in `𝔽𝔻_g` whose realizations are equivalent under isomorphism and
tropical modification have isomorphic realizations: DV19, Lemma 24
(`DV19.MorphismRealization.isIso_of_isCombinatorialType`), applied to both against the
combinatorial type of the second, since `𝔽𝔻_g` consists of combinatorial types. -/
theorem isIso_of_tropEquiv {α'' β'' : Type} {T' : Graph α'' β''} [T'.Loopless] [Finite V(T)]
    [Fintype E(T)] [Finite V(T')] [Fintype E(T')] {M : GluingDatum T d}
    {M' : GluingDatum T' d} {g : ℤ} (hM : M.IsFD g) (hM' : M'.IsFD g)
    {ℓ : β' → ℝ} {hℓ : ∀ t ∈ E(T), 0 < ℓ t} {ℓ' : β'' → ℝ} {hℓ' : ∀ t ∈ E(T'), 0 < ℓ' t}
    (h : (M.realization ℓ hℓ).TropEquiv (M'.realization ℓ' hℓ')) :
    (M.toTropicalMorphism ℓ hℓ).IsIso (M'.toTropicalMorphism ℓ' hℓ') := by
  have hg' : 1 ≤ M'.graph.genus := by have := hM'.two_le_genus; omega
  obtain ⟨σ, hσ⟩ := MorphismRealization.exists_isCombinatorialTypeOf (M'.realization ℓ' hℓ')
    M'.connected_graph M'.isTree hg'
  have h1 := MorphismRealization.isIso_of_isCombinatorialType M'.connected_graph h hM.1 hσ
  have h2 := MorphismRealization.isIso_of_isCombinatorialType M'.connected_graph
    (Relation.EqvGen.refl _) hM'.1 hσ
  exact h1.trans h2.symm

end GluingDatum

namespace MorphismRealization

/-- Var26, §3 (L691–699): `τ` lies in an open top cell `C_M / ≅` of `TM(n + 1, 2n)`. Up to
isomorphism and tropical modification it is `(φ_M, ℓ_T)` for a gluing datum `M ∈ 𝔽𝔻_{2n}` of
degree `n + 1` and target lengths `ℓ_T > 0`. -/
def IsTopCell (τ : MorphismRealization) (n : ℕ) : Prop :=
  ∃ (α' β' : Type) (T : Graph α' β') (_ : T.Loopless) (_ : Finite V(T)) (_ : Fintype E(T))
    (M : GluingDatum T (n + 1)) (ℓ : β' → ℝ) (hℓ : ∀ t ∈ E(T), 0 < ℓ t),
    M.IsFD (2 * n) ∧ τ.TropEquiv (M.realization ℓ hℓ)

/-- Var26, Def. 4.2: `μ` is `|Mult τ|` for a `τ` in a top cell: `τ` is equivalent to
`(φ_M, ℓ_T)` with `M ∈ 𝔽𝔻_{2n}`, and `μ = |Mult M|`, read in any labelling of `M`. -/
def HasAbsMult (τ : MorphismRealization) (n : ℕ) (μ : ℝ) : Prop :=
  ∃ (α' β' : Type) (T : Graph α' β') (_ : T.Loopless) (_ : Finite V(T)) (_ : Fintype E(T))
    (M : GluingDatum T (n + 1)) (ℓ : β' → ℝ) (hℓ : ∀ t ∈ E(T), 0 < ℓ t)
    (L : M.Labelling (6 * n - 3) (6 * n - 3)),
    M.IsFD (2 * n) ∧ τ.TropEquiv (M.realization ℓ hℓ) ∧ μ = |L.signedMult|

end MorphismRealization

variable {α β : Type} {n : ℕ}

/-- Var26, Theorem 1 (L86–95): the fibre of `Π` over the metric graph `(H, y)`, in the open top
cells of `TM(n + 1, 2n)`. Its points are the classes, under isomorphism and tropical
modification, of the `τ` in a top cell whose source is equivalent to `(H, y)` under isometry and
tropical modification. -/
def fibre (H : Graph α β) [Finite V(H)] [Finite E(H)] (n : ℕ) {y : E(H) → ℝ}
    (hy : y ∈ closedCone H) : Set (Quot MorphismRealization.TropEquiv) :=
  {p | ∃ τ, Quot.mk _ τ = p ∧ τ.IsTopCell n ∧
    τ.sourceRealization.TropEquiv
      (Realization.ofClosedCone H (Set.toFinite _) (Set.toFinite _) hy)}

open Classical in
/-- Var26, Def. 4.2: `|Mult p|` of a point `p` of a top cell, the `|Mult M|` of its datum
(`DV19.MorphismRealization.HasAbsMult`; the value does not depend on the choices, by
`DV19.MorphismRealization.HasAbsMult.eq`). It is `0` off the top cells. -/
noncomputable def fibreAbsMult (n : ℕ) (p : Quot MorphismRealization.TropEquiv) : ℝ :=
  if h : ∃ μ : ℝ, ∃ τ, Quot.mk _ τ = p ∧ τ.HasAbsMult n μ then h.choose else 0

/-- `|Mult|` is well defined on the classes: two equivalent realizations of datums in
`𝔽𝔻_{2n}` have isomorphic datums (DV19, Lemmas 24 and 46). -/
theorem MorphismRealization.HasAbsMult.eq {τ τ' : MorphismRealization} {μ μ' : ℝ}
    (h : τ.HasAbsMult n μ) (h' : τ'.HasAbsMult n μ') (hτ : τ.TropEquiv τ') : μ = μ' := by
  obtain ⟨α₁, β₁, T₁, _, _, _, M₁, ℓ₁, hℓ₁, L₁, hM₁, h₁, rfl⟩ := h
  obtain ⟨α₂, β₂, T₂, _, _, _, M₂, ℓ₂, hℓ₂, L₂, hM₂, h₂, rfl⟩ := h'
  have hR : (M₁.realization ℓ₁ hℓ₁).TropEquiv (M₂.realization ℓ₂ hℓ₂) :=
    (Relation.EqvGen.symm _ _ h₁).trans _ _ _ (hτ.trans _ _ _ h₂)
  obtain ⟨f, -⟩ := GluingDatum.isIso_of_tropEquiv hM₁ hM₂ hR
  obtain ⟨ψ⟩ := (GluingDatum.nonempty_iso_iff M₁ M₂).mpr ⟨f⟩
  let L : M₂.Labelling (6 * n - 3) (6 * n - 3) :=
    ⟨L₂.tree, ψ.typeEdgeEquiv.symm.trans L₁.source⟩
  rw [GluingDatum.Labelling.abs_signedMult_eq_of_iso ψ (L' := L) fun c ↦ by simp [L],
    GluingDatum.Labelling.abs_signedMult_eq L L₂]

namespace MarkedRep

variable {H : Graph α β}

/-- The realization `τ` represents the marked branch `P` over the lengths `y` of `H`: `τ` is
equivalent to `(φ_M, ℓ_T)` for target lengths `ℓ_T > 0` whose chain lengths `A_M ℓ_T` are `y`,
read through the marking. -/
def Realizes (P : MarkedRep H n) (y : E(H) → ℝ) (τ : MorphismRealization) : Prop :=
  ∃ (ℓ : Fin (6 * n - 3) → ℝ) (hℓ : ∀ t ∈ E(P.tree), 0 < ℓ t),
    (∀ x, ∑ t : E(P.tree),
      P.datum.toDTMorphism.edgeLengthMatrix (P.marking.edgeEquiv x) t * ℓ t = y x) ∧
    τ.TropEquiv (P.datum.realization ℓ hℓ)

/-- Var26, Lemma 3.3 at distinct lengths: two marked branches over `(H, y)` whose realizations
are equivalent under isomorphism and tropical modification are equivalent. The realizations are
isomorphic (DV19, Lemma 24), so the datums are, by an isomorphism `ψ` that keeps the target
lengths (Lemma 46); `ψ` keeps the chain lengths, and distinct lengths force it to carry one
marking to the other. -/
theorem Realizes.equiv {P Q : MarkedRep H n} {y : E(H) → ℝ} (hinj : Function.Injective y)
    {τ τ' : MorphismRealization} (hP : P.Realizes y τ) (hQ : Q.Realizes y τ')
    (h : τ.TropEquiv τ') : P.Equiv Q := by
  classical
  obtain ⟨ℓ, hℓ, hy, hτ⟩ := hP
  obtain ⟨ℓ', hℓ', hy', hτ'⟩ := hQ
  have hR : (P.datum.realization ℓ hℓ).TropEquiv (Q.datum.realization ℓ' hℓ') :=
    (Relation.EqvGen.symm _ _ hτ).trans _ _ _ (h.trans _ _ _ hτ')
  obtain ⟨f, hf⟩ := GluingDatum.isIso_of_tropEquiv P.isFD Q.isFD hR
  obtain ⟨ψ, hψ⟩ := GluingDatum.exists_iso_tree_eq f
  refine ⟨ψ, fun x ↦ ?_⟩
  set c := ψ.typeEdgeEquiv (P.marking.edgeEquiv x) with hc
  suffices hx : Q.marking.edgeEquiv.symm c = x by rw [← hx, Equiv.apply_symm_apply]
  apply hinj
  rw [← hy' (Q.marking.edgeEquiv.symm c), Equiv.apply_symm_apply, ← hy x]
  refine (Fintype.sum_equiv ψ.tree.edgeEquiv _ _ fun s ↦ ?_).symm
  rw [ψ.edgeLengthMatrix_apply_eq, ← hc, hψ]
  congr 1
  exact (hf s).symm

/-- Every marked branch `P` with `y` in its cone is realized: the target lengths are the
positive solution `ℓ_T = A_M⁻¹ y` that cone membership provides. -/
theorem exists_realizes (P : MarkedRep H n) (lam : E(H) ≃ Fin (6 * n - 3)) {y : E(H) → ℝ}
    (hy : y ∘ lam.symm ∈ (P.labelling lam).cone) : ∃ τ, P.Realizes y τ := by
  classical
  obtain ⟨z, hz, hzy⟩ := hy
  let ℓ : Fin (6 * n - 3) → ℝ := fun t ↦
    if ht : t ∈ E(P.tree) then z ((P.labelling lam).tree ⟨t, ht⟩) else 1
  have hℓ : ∀ t ∈ E(P.tree), 0 < ℓ t := fun t ht ↦ by
    simp only [ℓ, ht, ↓reduceDIte]
    exact hz _
  refine ⟨P.datum.realization ℓ hℓ, ℓ, hℓ, fun x ↦ ?_, Relation.EqvGen.refl _⟩
  have hx := congrFun hzy (lam x)
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at hx
  rw [hx, Matrix.mulVec, dotProduct]
  refine Fintype.sum_equiv (P.labelling lam).tree _ _ fun t ↦ ?_
  simp [ℓ, labelling, GluingDatum.Labelling.matrix, Matrix.reindex_apply, Matrix.submatrix_apply]

/-- A realization of `P` has `|Mult|` that of `P`. -/
theorem Realizes.hasAbsMult {P : MarkedRep H n} {y : E(H) → ℝ} {τ : MorphismRealization}
    (lam : E(H) ≃ Fin (6 * n - 3)) (h : P.Realizes y τ) :
    τ.HasAbsMult n |(P.labelling lam).signedMult| := by
  obtain ⟨ℓ, hℓ, -, hτ⟩ := h
  exact ⟨_, _, P.tree, inferInstance, inferInstance, inferInstance, P.datum, ℓ, hℓ,
    P.labelling lam, P.isFD, hτ, rfl⟩

/-- Realizations of equivalent marked branches over the same lengths are equivalent: the
equivalence `ψ` of datums carries the target lengths of one to those of the other, since both
solve `A ℓ_T = y` and `A_M` is invertible (`M ∈ 𝔽𝔻_{2n}`). -/
theorem Realizes.tropEquiv {P Q : MarkedRep H n} {y : E(H) → ℝ} (lam : E(H) ≃ Fin (6 * n - 3))
    (hPQ : P.Equiv Q) {τ τ' : MorphismRealization} (hP : P.Realizes y τ)
    (hQ : Q.Realizes y τ') : τ.TropEquiv τ' := by
  classical
  obtain ⟨ψ, hψ⟩ := hPQ
  obtain ⟨ℓ, hℓ, hy, hτ⟩ := hP
  obtain ⟨ℓ', hℓ', hy', hτ'⟩ := hQ
  -- `ℓ ∘ ψ⁻¹` and `ℓ'` have the same chain lengths in `Q`
  have hA : ∀ c, ∑ t : E(Q.tree), Q.datum.toDTMorphism.edgeLengthMatrix c t *
      (ℓ (ψ.tree.edgeEquiv.symm t) - ℓ' t) = 0 := by
    intro c
    obtain ⟨x, rfl⟩ := Q.marking.edgeEquiv.surjective c
    simp only [mul_sub, Finset.sum_sub_distrib, hy']
    rw [sub_eq_zero, ← hy x, ← hψ x]
    refine Fintype.sum_equiv ψ.tree.edgeEquiv.symm _ _ fun t ↦ ?_
    rw [ψ.edgeLengthMatrix_apply_eq, Equiv.apply_symm_apply]
  set L := Q.labelling lam
  have hz : L.matrix.mulVec
      (fun j ↦ ℓ (ψ.tree.edgeEquiv.symm (L.tree.symm j)) - ℓ' (L.tree.symm j)) = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [← hA (L.source.symm i)]
    exact Fintype.sum_equiv L.tree.symm _ _ fun j ↦ by
      simp [L, labelling, GluingDatum.Labelling.matrix, Matrix.reindex_apply]
  have hℓℓ := Matrix.eq_zero_of_mulVec_eq_zero (L.det_matrix_ne_zero Q.isFD) hz
  have hlen : ∀ t, ℓ' (ψ.tree.edgeEquiv t) = ℓ t := fun t ↦ by
    have := congrFun hℓℓ (L.tree (ψ.tree.edgeEquiv t))
    simp only [Equiv.symm_apply_apply, Pi.zero_apply, sub_eq_zero] at this
    exact this.symm
  have hiso : (P.datum.toTropicalMorphism ℓ hℓ).IsIso (Q.datum.toTropicalMorphism ℓ' hℓ') :=
    ⟨⟨ψ.toGraphIso, ψ.tree, fun _ ↦ rfl, fun _ ↦ rfl, ψ.vertexIndex_toGraphIso,
      ψ.edgeIndex_toGraphIso⟩, hlen⟩
  exact hτ.trans _ _ _ ((Relation.EqvGen.rel _ _
    (MorphismRealization.TropMove.isometry (.iso hiso))).trans _ _ _ (Relation.EqvGen.symm _ _ hτ'))

/-- A realization of `P` puts `y` in the cone of `P`: its target lengths are positive and solve
`A_M ℓ_T = y`. -/
theorem Realizes.mem_cone {P : MarkedRep H n} {y : E(H) → ℝ} {τ : MorphismRealization}
    (lam : E(H) ≃ Fin (6 * n - 3)) (h : P.Realizes y τ) :
    y ∘ lam.symm ∈ (P.labelling lam).cone := by
  classical
  obtain ⟨ℓ, hℓ, hy, -⟩ := h
  refine ⟨fun j ↦ ℓ ((P.labelling lam).tree.symm j),
    fun j ↦ hℓ _ ((P.labelling lam).tree.symm j).prop, ?_⟩
  ext i
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct]
  rw [← hy (lam.symm i)]
  exact Fintype.sum_equiv (P.labelling lam).tree _ _ fun t ↦ by
    simp [labelling, GluingDatum.Labelling.matrix, Matrix.reindex_apply]

/-- A realization of `P` over `y` is a point of the fibre over `(H, y)` (`DV19.fibre`). -/
theorem Realizes.mem_fibre [Finite V(H)] [Finite E(H)] {P : MarkedRep H n} {y : E(H) → ℝ}
    (hy : y ∈ closedCone H) (hpos : ∀ e, 0 < y e) {τ : MorphismRealization}
    (h : P.Realizes y τ) : Quot.mk _ τ ∈ fibre H n hy := by
  obtain ⟨ℓ, hℓ, hyℓ, hτ⟩ := h
  exact ⟨P.datum.realization ℓ hℓ, (Quot.sound hτ).symm,
    ⟨_, _, P.tree, inferInstance, inferInstance, inferInstance, P.datum, ℓ, hℓ, P.isFD,
      Relation.EqvGen.refl _⟩,
    P.datum.sourceRealization_tropEquiv P.isFD.two_le_genus hℓ P.marking hy hpos hyℓ⟩

/-- Every point of the fibre over `(H, y)`, `H` trivalent and `y > 0`, realizes a marked
branch: DV19, Lemma 5 gives the marking `H ≅ H(M)`, and the datum is moved onto the standard
tree types (`DV19.GluingDatum.IsFD.exists_markedRep_equiv`) with its target lengths. -/
theorem exists_realizes_of_mem_fibre [Finite V(H)] [Finite E(H)]
    (h3 : ∀ x ∈ V(H), H.degree x = 3) {y : E(H) → ℝ} (hy : y ∈ closedCone H)
    (hpos : ∀ e, 0 < y e) {p : Quot MorphismRealization.TropEquiv} (hp : p ∈ fibre H n hy) :
    ∃ (P : MarkedRep H n) (τ : MorphismRealization), Quot.mk _ τ = p ∧ P.Realizes y τ := by
  classical
  obtain ⟨τ, rfl, ⟨α', β', T, _, _, _, M, ℓ, hℓ, hM, hτ⟩, hsrc⟩ := hp
  have hsrc' := Relation.EqvGen.trans _ _ _
    (MorphismRealization.TropEquiv.sourceRealization (Relation.EqvGen.symm _ _ hτ)) hsrc
  obtain ⟨f, hf⟩ := M.exists_iso_of_sourceRealization_tropEquiv hM.two_le_genus hℓ
    (fun x hx ↦ (h3 x hx).ge) hy hpos hsrc'
  obtain ⟨P, ψ, hψ⟩ := hM.exists_markedRep_equiv f
  let ℓ' : Fin (6 * n - 3) → ℝ := fun t ↦
    if ht : t ∈ E(P.tree) then ℓ (ψ.tree.edgeEquiv.symm ⟨t, ht⟩) else 1
  have hℓ' : ∀ t ∈ E(P.tree), 0 < ℓ' t := fun t ht ↦ by
    simp only [ℓ', ht, ↓reduceDIte]
    exact hℓ _ (ψ.tree.edgeEquiv.symm ⟨t, ht⟩).prop
  have hlen : ∀ t, ℓ' (ψ.tree.edgeEquiv t) = ℓ t := fun t ↦ by simp [ℓ']
  have hiso : (M.toTropicalMorphism ℓ hℓ).IsIso (P.datum.toTropicalMorphism ℓ' hℓ') :=
    ⟨⟨ψ.toGraphIso, ψ.tree, fun _ ↦ rfl, fun _ ↦ rfl, ψ.vertexIndex_toGraphIso,
      ψ.edgeIndex_toGraphIso⟩, hlen⟩
  refine ⟨P, τ, rfl, ℓ', hℓ', fun x ↦ ?_, hτ.trans _ _ _ (Relation.EqvGen.rel _ _
    (MorphismRealization.TropMove.isometry (.iso hiso)))⟩
  rw [← hf x, ← hψ x]
  refine (Fintype.sum_equiv ψ.tree.edgeEquiv _ _ fun s ↦ ?_).symm
  rw [ψ.edgeLengthMatrix_apply_eq, hlen]

end MarkedRep

/-- The fibre over `(H, y)`, for positive and pairwise distinct lengths, is finite and its sum of
`|Mult|` is the marked count (`DV19.markedCount`) at `y` in the labels `λ`: its points are in
bijection with the marked classes whose cone contains `y`. No genus bound is needed here; Var26's
count follows from Theorem 1 (`DV19.sum_fibre_absMult_eq_catalan`). -/
theorem sum_fibre_absMult_eq_markedCount (H : Graph α β) [Finite V(H)] [Finite E(H)]
    (h3 : ∀ x ∈ V(H), H.degree x = 3) {y : E(H) → ℝ} (hy : y ∈ closedCone H)
    (hpos : ∀ e, 0 < y e) (lam : E(H) ≃ Fin (6 * n - 3)) (hinj : Function.Injective y) :
    (fibre H n hy).Finite ∧
      ∑ᶠ p ∈ fibre H n hy, fibreAbsMult n p = markedCount H n lam (y ∘ lam.symm) := by
  classical
  set y' := y ∘ lam.symm with hy'
  have hq : ∀ {τ τ' : MorphismRealization}, Quot.mk MorphismRealization.TropEquiv τ =
      Quot.mk _ τ' → τ.TropEquiv τ' := fun h ↦
    (Equivalence.eqvGen_iff (Relation.EqvGen.equivalence _)).mp (Quot.eqvGen_exact h)
  set S : Set (MarkedClass H n) := {c | y' ∈ c.cone lam} with hS
  -- `c` and `p` are related when a representative of `c` is realized by one of `p`
  let R : MarkedClass H n → Quot MorphismRealization.TropEquiv → Prop := fun c p ↦
    ∃ (P : MarkedRep H n) (τ : MorphismRealization),
      (⟦P⟧ : MarkedClass H n) = c ∧ Quot.mk _ τ = p ∧ P.Realizes y τ
  have hfun : ∀ c p p', R c p → R c p' → p = p' := by
    rintro c p p' ⟨P, τ, rfl, rfl, hP⟩ ⟨P', τ', hPP', rfl, hP'⟩
    exact Quot.sound (MarkedRep.Realizes.tropEquiv lam
      (MarkedRep.Equiv.symm (Quotient.exact hPP')) hP hP')
  have hinj' : ∀ c c' p, R c p → R c' p → c = c' := by
    rintro c c' p ⟨P, τ, rfl, rfl, hP⟩ ⟨P', τ', rfl, hτ', hP'⟩
    exact Quotient.sound (hP.equiv hinj hP' (hq hτ'.symm))
  have hex : ∀ c ∈ S, ∃ p ∈ fibre H n hy, R c p := by
    intro c hc
    induction c using Quotient.inductionOn with | h P => ?_
    obtain ⟨τ, hτ⟩ := P.exists_realizes lam hc
    exact ⟨_, hτ.mem_fibre hy hpos, P, τ, rfl, rfl, hτ⟩
  have hex' : ∀ p ∈ fibre H n hy, ∃ c ∈ S, R c p := by
    intro p hp
    obtain ⟨P, τ, rfl, hτ⟩ := MarkedRep.exists_realizes_of_mem_fibre h3 hy hpos hp
    exact ⟨⟦P⟧, hτ.mem_cone lam, P, τ, rfl, rfl, hτ⟩
  have hSfin : S.Finite := Set.toFinite S
  have hB : (fibre H n hy).Finite := by
    refine (hSfin.biUnion fun c _ ↦ (show {p | R c p}.Subsingleton from
      fun p hp p' hp' ↦ hfun c p p' hp hp').finite).subset fun p hp ↦ ?_
    obtain ⟨c, hc, hcp⟩ := hex' p hp
    exact Set.mem_biUnion hc hcp
  refine ⟨hB, ?_⟩
  have hsum := finsum_mem_eq_of_rel hSfin hB R (fun c ↦ c.absMult lam) (fibreAbsMult n)
    (fun _ ↦ 1) (fun _ ↦ 1) (fun c hc ↦ ?_) (fun p hp ↦ ?_) ?_
  · rw [← hsum, markedCount, finsum_mem_def]
    refine finsum_congr fun c ↦ ?_
    simp [Set.indicator_apply, hS]
  · obtain ⟨p, hp, hcp⟩ := hex c hc
    refine ⟨(Set.ncard_eq_one.mpr ⟨p, Set.ext fun q ↦ ⟨fun hq' ↦ ?_, fun hq' ↦ ?_⟩⟩), one_pos⟩
    · exact hfun c q p hq'.2 hcp
    · rw [Set.mem_singleton_iff.mp hq']
      exact ⟨hp, hcp⟩
  · obtain ⟨c, hc, hcp⟩ := hex' p hp
    refine ⟨(Set.ncard_eq_one.mpr ⟨c, Set.ext fun c' ↦ ⟨fun hc' ↦ ?_, fun hc' ↦ ?_⟩⟩), one_pos⟩
    · exact hinj' c' c p hc'.2 hcp
    · rw [Set.mem_singleton_iff.mp hc']
      exact ⟨hc, hcp⟩
  · rintro c - p - ⟨P, τ, rfl, rfl, hP⟩
    refine ⟨?_, rfl⟩
    have hh : ∃ μ : ℝ, ∃ τ', Quot.mk MorphismRealization.TropEquiv τ' = Quot.mk _ τ ∧
        τ'.HasAbsMult n μ := ⟨_, τ, rfl, hP.hasAbsMult lam⟩
    rw [fibreAbsMult, dite_eq_left hh]
    obtain ⟨τ', hτ', hμ⟩ := hh.choose_spec
    exact (hP.hasAbsMult lam).eq hμ (hq hτ'.symm)

/-- Var26, (eq:fiber-count) (L93), at a general point: over a connected trivalent `H` of genus
`2n ≥ 4` with lengths `y`, general (`DV19.IsGeneral`, in the edge labels `λ`) and distinct (so
that the stabiliser of `y` in `Aut H` fixes every edge, Var26, Lemma 3.4), the fibre is finite and
`∑_{τ ∈ Π⁻¹(H, y)} |Mult τ| = C_n`. -/
theorem sum_fibre_absMult_eq_catalan (H : Graph α β) [Finite V(H)] [Finite E(H)]
    (hH : H.Connected) (h3 : ∀ x ∈ V(H), H.degree x = 3) (hn : 2 ≤ n) (hg : H.genus = 2 * n)
    {y : E(H) → ℝ} (hy : y ∈ closedCone H) (lam : E(H) ≃ Fin (6 * n - 3))
    (hgen : IsGeneral H n lam (y ∘ lam.symm)) (hinj : Function.Injective y) :
    (fibre H n hy).Finite ∧ ∑ᶠ p ∈ fibre H n hy, fibreAbsMult n p = catalan n := by
  have hpos : ∀ e, 0 < y e := fun e ↦ by simpa using hgen.1 (lam e)
  obtain ⟨hfin, hsum⟩ := sum_fibre_absMult_eq_markedCount H h3 hy hpos lam hinj
  exact ⟨hfin, hsum.trans (markedCount_eq_catalan H hH h3 hn hg lam hgen)⟩

end DV19
