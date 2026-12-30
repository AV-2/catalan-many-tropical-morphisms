/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Deformation.Walk
public import DV19.PartII.RowDen
public import DV19.Constructions.PossiblyFull
public import DV19.Constructions.RegrowFD
public import DV19.ForMathlib.Graph.Finite
public import DV19.ForMathlib.Graph.Relabel
public import DV19.Deformation.WallIso
public import DV19.Constructions.RegrowDatum
public import DV19.Constructions.Branch

/-!
# Marked branches over a trivalent graph: finiteness and invariance

Var26, Theorem 1 in the marked form (steps 4a and 4c). This first part collects what the count
needs from isomorphisms of gluing datums:

* `DV19.GluingDatum.instFinite`: on finite trees there are finitely many gluing datums.
* `DV19.GluingDatum.Labelling.matrix_eq_submatrix_of_iso`: an isomorphism `ψ : M ≅ M'` that
  carries the row labels of `L` to those of `L'` permutes the columns of the labelled matrix.
* `DV19.GluingDatum.Labelling.cone_eq_of_iso`, `.abs_signedMult_eq_of_iso`: so the cone and
  `|Mult|` (Var26, Def. 4.2) depend only on the row labels, not on the tree labels or the
  representative.
* `DV19.GluingDatum.IsFD.isPossiblyFullDim` (DV19, §6.1: `𝔽𝔻_g ⊆ P*`) and
  `DV19.GluingDatum.Iso.isFD`: being full-dimensional is invariant under isomorphism.
-/

@[expose] public section

open Graph

open scoped Matrix

namespace DV19

namespace GluingDatum

section Finite

variable {α β : Type*} {T : Graph α β} {d : ℕ}

/-- On a tree with finitely many vertices and edges there are finitely many gluing datums of
degree `d`: a datum is determined by its families of setoids on `Fin d`. -/
instance instFinite [Finite V(T)] [Finite E(T)] : Finite (GluingDatum T d) :=
  Finite.of_injective (fun M : GluingDatum T d ↦ (M.vertexRel, M.edgeRel)) fun M M' h ↦ by
    obtain ⟨_, _, _, _, _, _, _, _, _⟩ := M
    obtain ⟨_, _, _, _, _, _, _, _, _⟩ := M'
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

/-- Sanity check: gluing datums of degree `3` over a graph on `Fin 2`, `Fin 1`. -/
example {T : Graph (Fin 2) (Fin 1)} : Finite (GluingDatum T 3) := inferInstance

/-- Sanity check, degenerate: degree `0` (there are none, since `0 < d` is a field). -/
example {T : Graph (Fin 1) Empty} : Finite (GluingDatum T 0) := inferInstance

end Finite

section Iso

variable {α β α' β' : Type*} {T : Graph α β} {T' : Graph α' β'} {d m n : ℕ}
  {M : GluingDatum T d} {M' : GluingDatum T' d}

namespace Labelling

/-- The permutation of column labels that an isomorphism `ψ : M ≅ M'` induces between a labelling
`L` of `M` and a labelling `L'` of `M'`: the label of `t` goes to the label of `ψ(t)`. -/
def colPerm (ψ : M.Iso M') (L : M.Labelling m n) (L' : M'.Labelling m n) : Equiv.Perm (Fin n) :=
  L.tree.symm.trans (ψ.tree.edgeEquiv.trans L'.tree)

variable [T.Loopless] [T'.Loopless]

/-- An isomorphism `ψ : M ≅ M'` that carries the row labels of `L` to those of `L'` permutes the
columns of the labelled matrix (`DV19.GluingDatum.Iso.edgeLengthMatrix_apply_eq`). -/
theorem matrix_eq_submatrix_of_iso (ψ : M.Iso M') {L : M.Labelling m n} {L' : M'.Labelling m n}
    (hs : ∀ h, L'.source (ψ.typeEdgeEquiv h) = L.source h) :
    L.matrix = L'.matrix.submatrix id (colPerm ψ L L') := by
  ext i j
  have hi : L'.source.symm i = ψ.typeEdgeEquiv (L.source.symm i) :=
    L'.source.injective (by rw [hs, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  simp only [matrix, Matrix.reindex_apply, Matrix.submatrix_apply, id, colPerm,
    Equiv.trans_apply, Equiv.symm_apply_apply, hi]
  exact Iso.edgeLengthMatrix_apply_eq ψ _ _

/-- The open cone `A(ℝ_{>0}^n)` does not change when the columns of `A` are permuted. -/
theorem setOf_mulVec_submatrix (A : Matrix (Fin m) (Fin n) ℝ) (π : Equiv.Perm (Fin n)) :
    {y | ∃ z : Fin n → ℝ, (∀ j, 0 < z j) ∧ y = (A.submatrix id π) *ᵥ z} =
      {y | ∃ z : Fin n → ℝ, (∀ j, 0 < z j) ∧ y = A *ᵥ z} := by
  ext y
  simp only [Set.mem_ofPred_eq, Matrix.submatrix_mulVec_equiv]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z ∘ π.symm, fun j ↦ hz _, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z ∘ π, fun j ↦ hz _, ?_⟩
    simp only [Function.comp_def, Equiv.apply_symm_apply, id]

/-- The cone of a labelled datum depends only on the row labels: an isomorphism carrying the row
labels of `L` to those of `L'` gives the same cone (the tree labels only reorder the columns). -/
theorem cone_eq_of_iso (ψ : M.Iso M') {L : M.Labelling m n} {L' : M'.Labelling m n}
    (hs : ∀ h, L'.source (ψ.typeEdgeEquiv h) = L.source h) : L.cone = L'.cone := by
  unfold cone
  rw [matrix_eq_submatrix_of_iso ψ hs, setOf_mulVec_submatrix]

/-- The rational matrix is permuted in the same way. -/
theorem matrixRat_eq_submatrix_of_iso (ψ : M.Iso M') {L : M.Labelling m n}
    {L' : M'.Labelling m n} (hs : ∀ h, L'.source (ψ.typeEdgeEquiv h) = L.source h) :
    L.matrixRat = L'.matrixRat.submatrix id (colPerm ψ L L') := by
  ext i j
  have h := congrFun (congrFun (matrix_eq_submatrix_of_iso ψ hs) i) j
  rw [matrix_eq_map, matrix_eq_map] at h
  simp only [Matrix.map_apply, Matrix.submatrix_apply] at h ⊢
  exact_mod_cast h

/-- The row denominators depend only on the row labels. -/
theorem rowDen_eq_of_iso (ψ : M.Iso M') {L : M.Labelling m n} {L' : M'.Labelling m n}
    (hs : ∀ h, L'.source (ψ.typeEdgeEquiv h) = L.source h) (i : Fin m) :
    L.rowDen i = L'.rowDen i := by
  classical
  unfold rowDen
  rw [matrixRat_eq_submatrix_of_iso ψ hs]
  simp only [Matrix.submatrix_apply, id]
  have h := Finset.lcm_image (s := Finset.univ) (g := colPerm ψ L L')
    (f := fun j ↦ (L'.matrixRat i j).den)
  rw [Finset.image_univ_equiv] at h
  exact h.symm

end Labelling

namespace Labelling

variable [T.Loopless] [T'.Loopless]

/-- Var26, Def. 4.2 and Rem. 4.4: `|Mult M|` depends only on the row labels. The tree labels and
the representative change `det A_M` by the sign of a column permutation (`Matrix.det_permute'`),
and keep the row denominators and the number of leaves. -/
theorem abs_signedMult_eq_of_iso (ψ : M.Iso M') {L : M.Labelling m m} {L' : M'.Labelling m m}
    (hs : ∀ h, L'.source (ψ.typeEdgeEquiv h) = L.source h) :
    |L.signedMult| = |L'.signedMult| := by
  unfold signedMult
  rw [matrix_eq_submatrix_of_iso ψ hs, Matrix.det_permute', ← ψ.tree.ncard_setOf_degree_eq_one]
  simp only [rowDen_eq_of_iso ψ hs]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (colPerm ψ L L')) with h | h <;> simp [h]

end Labelling

end Iso


section FD

variable {α β α' β' : Type*} {T : Graph α β} {T' : Graph α' β'} [T.Loopless] [T'.Loopless]
  [Fintype E(T)] [Fintype E(T')] {d : ℕ} {M : GluingDatum T d} {M' : GluingDatum T' d}

/-- DV19, §6.1, L2729 (`𝔽𝔻_g ⊆ P*`, without the limit): a full-dimensional `M ∈ 𝔽𝔻_g` is
possibly full-dimensional. This is the argument of `DV19.GluingDatum.InCStar.inPStar`: full rank
and change-minimal (Lemma 35, Prop. 29, Lemma 27), hence dangling-no-glue and no-return
(Lemmas 53 and 55), and the matrix is square (Lemma 35). -/
theorem IsFD.isPossiblyFullDim {g : ℤ} (hM : M.IsFD g) : M.IsPossiblyFullDim g := by
  classical
  obtain ⟨hφ, hFD, hgen⟩ := hM
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have := Fintype.ofFinite V(T)
  set φ := M.toDTMorphism
  have hG := M.connected_graph
  have hg2 := IsFD.two_le_genus ⟨hφ, hFD, hgen⟩
  have hgH := genus_combinatorialType hG (by omega)
  have hFD' := hFD
  obtain ⟨d', hd, -, -⟩ := hFD'
  obtain ⟨h2d, hEH, hET, -⟩ :=
    (DTMorphism.isFullDimensional_iff φ hd hφ hG hg2 M.isTree).mp hFD
  rw [hgH, hgen] at h2d hEH hET
  have hcm : φ.IsChangeMinimal := IsFD.isChangeMinimal ⟨hφ, hFD, hgen⟩
  have hfr : φ.HasFullRank := IsFD.hasFullRank ⟨hφ, hFD, hgen⟩
  have hdng := DTMorphism.IsChangeMinimal.danglingNoGlue φ hG hcm hfr
  exact ⟨⟨d' - 1, by omega⟩, hgen, hcm, hdng, DTMorphism.IsChangeMinimal.noReturn φ hG hcm hdng,
    hET, hEH⟩

/-- Being possibly full-dimensional (DV19, Def. 82) is invariant under isomorphism: each condition
is (`Iso.change_vertexEquiv`, `Iso.danglingNoGlue`, `Iso.noReturn`, and the bijections of edges). -/
theorem Iso.isPossiblyFullDim (ψ : M.Iso M') {g : ℤ} (hM : M.IsPossiblyFullDim g) :
    M'.IsPossiblyFullDim g := by
  obtain ⟨hev, hgen, hcm, hdng, hnr, hET, hEH⟩ := hM
  refine ⟨hev, ψ.toGraphIso.genus_eq.trans hgen, fun v' ↦ ?_, ψ.danglingNoGlue hdng,
    ψ.noReturn hnr, ?_, ?_⟩
  · obtain ⟨v, rfl⟩ := ψ.tree.vertexEquiv.surjective v'
    have := hcm v
    unfold DTMorphism.IsChangeMinimalAt at this ⊢
    rw [ψ.change_vertexEquiv, ψ.tree.degree_vertexEquiv]
    exact this
  · rw [← hET, Fintype.card_congr ψ.tree.edgeEquiv]
  · rw [← hEH, Nat.card_congr ψ.typeEdgeEquiv]

/-- Being full-dimensional is invariant under isomorphism of gluing datums. With
`DV19.GluingDatum.IsPossiblyFullDim.isFD_iff_det_ne_zero`: the possibly-full-dimensional
conditions carry over, and `det A_{M'} = ± det A_M ≠ 0` in matching labellings
(`DV19.GluingDatum.Labelling.matrix_eq_submatrix_of_iso`, Lemma 35). -/
theorem Iso.isFD (ψ : M.Iso M') {g : ℤ} (hM : M.IsFD g) : M'.IsFD g := by
  classical
  have hP := hM.isPossiblyFullDim
  have hd := hM.two_mul_degree_eq
  obtain ⟨-, hgen, -, -, -, hET, hEH⟩ := hP
  have hg2 := hM.two_le_genus
  have hcard : Nat.card E(combinatorialType M.graph) = Fintype.card E(T) := by omega
  have : Finite E(combinatorialType M.graph) := Nat.finite_of_card_ne_zero (by omega)
  let L : M.Labelling (Fintype.card E(T)) (Fintype.card E(T)) :=
    ⟨Fintype.equivFin _, Finite.equivFinOfCardEq hcard⟩
  let L' : M'.Labelling (Fintype.card E(T)) (Fintype.card E(T)) :=
    ⟨ψ.tree.edgeEquiv.symm.trans L.tree, ψ.typeEdgeEquiv.symm.trans L.source⟩
  have hs : ∀ h, L'.source (ψ.typeEdgeEquiv h) = L.source h := fun h ↦ by
    simp only [L', Equiv.trans_apply, Equiv.symm_apply_apply]
  refine ((ψ.isPossiblyFullDim hM.isPossiblyFullDim).isFD_iff_det_ne_zero hd L').mpr ?_
  have hdet := L.det_matrix_ne_zero hM
  rw [Labelling.matrix_eq_submatrix_of_iso ψ hs, Matrix.det_permute'] at hdet
  exact right_ne_zero_of_mul hdet

end FD


section Transport

variable {α β α' β' α₀ β₀ : Type*} {T : Graph α β} {T' : Graph α' β'} [T.Loopless]
  [T'.Loopless] {d : ℕ} {M : GluingDatum T d} {M' : GluingDatum T' d}

omit [T.Loopless] [T'.Loopless] in
/-- An isomorphism `ψ : M ≅ M'` of gluing datums carries an identification `f : K ≅ H(M)` to one
`f' : K ≅ H(M')`, along `DV19.GluingDatum.Iso.typeEdgeEquiv` on edges: this is
`DV19.exists_iso_combinatorialType_of_iso_contract` with nothing contracted. -/
theorem Iso.exists_marking (ψ : M.Iso M') (hg : 2 ≤ M.graph.genus) {K : Graph α₀ β₀}
    (f : K.Iso (combinatorialType M.graph)) :
    ∃ f' : K.Iso (combinatorialType M'.graph),
      ∀ x, ψ.typeEdgeEquiv (f.edgeEquiv x) = f'.edgeEquiv x := by
  classical
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have : Finite E(T) := M.finite_edgeSet.to_subtype
  have : Finite V(T') := M'.finite_vertexSet.to_subtype
  have : Finite E(T') := M'.finite_edgeSet.to_subtype
  have : Finite V(M.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(M.graph) := by rw [edgeSet_graph]; infer_instance
  have : Finite V(M'.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(M'.graph) := by rw [edgeSet_graph]; infer_instance
  have h0 : ∀ e ∈ (∅ : Set (Σ t : E(T), Quotient (M.edgeRel t))), e ∉ E(M.graph) :=
    fun _ h ↦ absurd h (Set.notMem_empty _)
  have h0' : ∀ e ∈ (∅ : Set (Σ t : E(T'), Quotient (M'.edgeRel t))), e ∉ E(M'.graph) :=
    fun _ h ↦ absurd h (Set.notMem_empty _)
  have := (isoContract h0).symm.loopless
  have := (isoContract h0').symm.loopless
  have hS : ∀ c ∈ E(combinatorialType M.graph), ¬ c ⊆ ∅ := fun c hc h ↦ by
    obtain ⟨e, he, rfl⟩ := exists_eq_chain_of_mem_edgeSet hc
    exact h (mem_chain_self he)
  have hS' : ∀ c ∈ E(combinatorialType M'.graph), ¬ c ⊆ ∅ := fun c hc h ↦ by
    obtain ⟨e, he, rfl⟩ := exists_eq_chain_of_mem_edgeSet hc
    exact h (mem_chain_self he)
  obtain ⟨f', hf'⟩ := exists_iso_combinatorialType_of_iso_contract M.connected_graph hg
    (isoContract h0).genus_eq hS M'.connected_graph (isoContract h0').genus_eq hS'
    ((isoContract h0).symm.trans (ψ.toGraphIso.trans (isoContract h0'))) f
  refine ⟨f', fun x ↦ Subtype.ext ?_⟩
  obtain ⟨e, he, hx⟩ := exists_eq_chain_of_mem_edgeSet (f.edgeEquiv x).prop
  have heG : e ∈ E(M.graph) := edgeSet_deleteDangling_subset he
  have hmem : e ∈ (f.edgeEquiv x).val := hx ▸ mem_chain_self he
  let e₀ : E(M.graph.contract ∅) := ⟨e, by rw [edgeSet_contract]; exact ⟨heG, Set.notMem_empty _⟩⟩
  have h3 : (isoContract h0).symm.edgeEquiv e₀ = ⟨e, heG⟩ := by
    rw [Graph.Iso.symm_edgeEquiv, Equiv.symm_apply_eq]
    exact Subtype.ext (isoContract_edgeEquiv_val h0 ⟨e, heG⟩).symm
  have h1 := hf' x e₀ hmem
  simp only [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply, isoContract_edgeEquiv_val, h3] at h1
  have h2 : ψ.graphEdge e ∈ (ψ.typeEdgeEquiv (f.edgeEquiv x)).val := by
    rw [typeEdgeEquiv_apply]
    exact ⟨e, hmem, rfl⟩
  rw [val_eq_chain_of_mem h2, val_eq_chain_of_mem h1]
  rfl

end Transport


section TreeLabels

/-- A column permutation that fixes an invertible matrix off one column is trivial: if
`A = A'·P_π`, the two agree outside column `k`, and both are invertible, then `π = 1`. A moved
column `j` with `j, π j ≠ k` would make two columns of `A'` equal; otherwise `π` moves `k`, and
either `π` swaps `k` with some `a` (then `A` has equal columns `k` and `a`) or such a `j` exists
further along the cycle of `k`. -/
theorem _root_.Matrix.perm_eq_one_of_submatrix_of_det_ne_zero {m : ℕ}
    {A A' : Matrix (Fin m) (Fin m) ℝ} (π : Equiv.Perm (Fin m)) (k : Fin m)
    (hA : A = A'.submatrix id π) (hoff : ∀ i j, j ≠ k → A i j = A' i j) (hdet : A.det ≠ 0)
    (hdet' : A'.det ≠ 0) : π = 1 := by
  have hcol : ∀ i j, A i j = A' i (π j) := fun i j ↦ by rw [hA]; rfl
  -- a moved column away from `k` whose image is away from `k` is impossible
  have h1 : ∀ j, j ≠ k → π j ≠ k → π j = j := by
    intro j hj hπj
    by_contra hne
    exact hdet' (Matrix.det_zero_of_column_eq hne fun i ↦ by
      rw [← hcol, hoff i j hj])
  -- a moved column `j ≠ k` is sent to `k`, and then `π k = j` is impossible too
  have h2 : ∀ j, j ≠ k → π j = j := by
    intro j hj
    by_contra hne
    have hπj : π j = k := by
      by_contra h
      exact hne (h1 j hj h)
    by_cases hk : π k = j
    · exact hdet (Matrix.det_zero_of_column_eq hj.symm fun i ↦ by
        rw [hcol i k, hk, hoff i j hj])
    · have hkk : π k ≠ k := fun h ↦ hj (π.injective (hπj.trans h.symm))
      have hπ2 : π (π k) ≠ k := fun h ↦ hk (π.injective (h.trans hπj.symm))
      exact hkk (π.injective (h1 (π k) hkk hπ2))
  refine Equiv.ext fun j ↦ ?_
  rw [Equiv.Perm.one_apply]
  by_cases hj : j = k
  · subst hj
    by_contra hne
    exact hne (π.injective (h2 (π j) hne))
  · exact h2 j hj

end TreeLabels


section SameBranch

variable {α β : Type*} {T : Graph α β} [T.Loopless] [Fintype E(T)] {d m : ℕ} {t : E(T)}
  {M : GluingDatum T d} {L : M.Labelling m m}
  {M₀ : GluingDatum (T.contract {t.val}) d} {g : ℤ}

/-- For full-dimensional members of one star, an
isomorphism of datums that keeps the row labels keeps the tree labels too, so the two members
carry the same labelled datum (`SameBranch`). Both labelled matrices agree with that of `M`
outside the column of `t` (Lemma 69, `CompatibleAt.matrix_apply_of_ne`), the isomorphism permutes
the columns (`DV19.GluingDatum.Labelling.matrix_eq_submatrix_of_iso`), and both matrices are
invertible (Lemma 35, `det_matrix_ne_zero`). -/
theorem CompatibleMember.sameBranch_of_source_iso (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus) {N N' : CompatibleMember L M₀} (hN : N.datum.IsFD g)
    (hN' : N'.datum.IsFD g) (ψ : N.datum.Iso N'.datum)
    (hψ : ∀ h, N'.labelling.source (ψ.typeEdgeEquiv h) = N.labelling.source h) :
    N.SameBranch N' := by
  have hgN : N.limit.graph.genus = N.datum.graph.genus := by
    obtain ⟨f, -⟩ := N.compatibleAt.2.2.2.2.2
    rw [f.toGraphIso.genus_eq, hg, hM.2.2, hN.2.2]
  have hgN' : N'.limit.graph.genus = N'.datum.graph.genus := by
    obtain ⟨f, -⟩ := N'.compatibleAt.2.2.2.2.2
    rw [f.toGraphIso.genus_eq, hg, hM.2.2, hN'.2.2]
  have hπ := Matrix.perm_eq_one_of_submatrix_of_det_ne_zero
    (Labelling.colPerm ψ N.labelling N'.labelling) (L.tree t)
    (Labelling.matrix_eq_submatrix_of_iso ψ hψ)
    (fun i j hj ↦ (N.compatibleAt.matrix_apply_of_ne hg hgN i hj).symm.trans
      (N'.compatibleAt.matrix_apply_of_ne hg hgN' i hj))
    (N.labelling.det_matrix_ne_zero hN) (N'.labelling.det_matrix_ne_zero hN')
  refine ⟨ψ, fun s ↦ ?_, hψ⟩
  have h := congrArg (fun π : Equiv.Perm _ ↦ π (N.labelling.tree s)) hπ
  simpa [Labelling.colPerm] using h

end SameBranch

end GluingDatum

section Marked

variable {α β : Type*} (H : Graph α β) (n : ℕ)

/-- Var26, Theorem 1, marked form: a *marked branch* over the graph `H`, a full-dimensional
gluing datum of genus `2n` and degree `n + 1` with an identification `marking : H ≅ H(M)`. The
base tree lives on `Fin (6n - 2)` and `Fin (6n - 3)` so that the marked branches form a finite
type (`DV19.MarkedRep.instFinite`): a full-dimensional base tree has `3g - 3 = 6n - 3` edges and
one vertex more. As in `DV19.MarkedCaterpillar`, which fixes `H = H^CL_{2n}` and the tree
`T^CL_{2n}`. -/
structure MarkedRep where
  /-- The base tree. -/
  tree : Graph (Fin (6 * n - 2)) (Fin (6 * n - 3))
  /-- The base tree has no loops. -/
  [loopless : tree.Loopless]
  /-- The edges of the base tree, as a `Fintype`. -/
  [fintypeEdge : Fintype E(tree)]
  /-- The gluing datum. -/
  datum : GluingDatum tree (n + 1)
  /-- It is full-dimensional of genus `2n`. -/
  isFD : datum.IsFD (2 * n)
  /-- The marking `H ≅ H(M)`. -/
  marking : H.Iso (combinatorialType datum.graph)

namespace MarkedRep

attribute [instance] loopless fintypeEdge

variable {H n}

/-- Two marked branches are *equivalent* when an isomorphism `ψ` of their gluing datums carries
one marking to the other: `ψ` sends the edge `ι(x)` of `H(M)` to `ι'(x)`, for every edge `x` of
`H` (Var26, Lemma 3.3 in the marked form; `DV19.MarkedCaterpillar.Equiv` over a general `H`). -/
def Equiv (P Q : MarkedRep H n) : Prop :=
  ∃ ψ : P.datum.Iso Q.datum, ∀ x, ψ.typeEdgeEquiv (P.marking.edgeEquiv x) = Q.marking.edgeEquiv x

theorem Equiv.refl (P : MarkedRep H n) : P.Equiv P :=
  ⟨GluingDatum.Iso.refl _, fun _ ↦ GluingDatum.Iso.typeEdgeEquiv_refl _ _⟩

theorem Equiv.symm {P Q : MarkedRep H n} (h : P.Equiv Q) : Q.Equiv P := by
  obtain ⟨ψ, hψ⟩ := h
  refine ⟨ψ.symm, fun x ↦ ?_⟩
  rw [← hψ x, GluingDatum.Iso.typeEdgeEquiv_symm_apply]

theorem Equiv.trans {P Q R : MarkedRep H n} (h : P.Equiv Q) (h' : Q.Equiv R) : P.Equiv R := by
  obtain ⟨ψ, hψ⟩ := h
  obtain ⟨χ, hχ⟩ := h'
  refine ⟨ψ.trans χ, fun x ↦ ?_⟩
  rw [GluingDatum.Iso.typeEdgeEquiv_trans, hψ x, hχ x]

variable (H n) in
/-- The equivalence of marked branches. -/
instance setoid : Setoid (MarkedRep H n) where
  r := Equiv
  iseqv := ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

/-- There are finitely many marked branches over a finite `H`: a marked branch is a graph on
fixed finite types, a gluing datum over it and an isomorphism of finite graphs
(`Graph.instFinite`, `DV19.GluingDatum.instFinite`, `Graph.Iso.instFinite`). -/
instance instFinite [Finite V(H)] [Finite E(H)] : Finite (MarkedRep H n) := by
  refine Finite.of_injective (fun P : MarkedRep H n ↦ (⟨P.tree, P.datum, P.marking⟩ :
    Σ T : Graph (Fin (6 * n - 2)) (Fin (6 * n - 3)), Σ M : GluingDatum T (n + 1),
      H.Iso (combinatorialType M.graph))) ?_
  intro P Q h
  cases P
  cases Q
  simp only [Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simp only [heq_eq_eq, Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  obtain rfl := eq_of_heq h
  congr
  all_goals first | exact Subsingleton.elim _ _ | exact proof_irrel_heq _ _

/-- A full-dimensional base tree has `3g - 3 = 6n - 3` edges. -/
theorem card_edgeSet_tree (P : MarkedRep H n) : Fintype.card E(P.tree) = 6 * n - 3 := by
  have := P.isFD.isPossiblyFullDim.2.2.2.2.2.1
  omega

/-- The labelling of a marked branch, given labels `λ : E(H) ≃ [6n - 3]` of the edges of `H`:
the edge `h` of `H(M)` gets the label of `ι⁻¹(h)`; the tree edges are labelled by any bijection
(the cone and `|Mult|` do not depend on it: `DV19.MarkedRep.Equiv.cone_eq`). -/
noncomputable def labelling (P : MarkedRep H n) (lam : E(H) ≃ Fin (6 * n - 3)) :
    P.datum.Labelling (6 * n - 3) (6 * n - 3) :=
  ⟨Fintype.equivFinOfCardEq P.card_edgeSet_tree, P.marking.edgeEquiv.symm.trans lam⟩

theorem labelling_source_iso {P Q : MarkedRep H n} {ψ : P.datum.Iso Q.datum}
    (hψ : ∀ x, ψ.typeEdgeEquiv (P.marking.edgeEquiv x) = Q.marking.edgeEquiv x)
    (lam : E(H) ≃ Fin (6 * n - 3)) (h : E(combinatorialType P.datum.graph)) :
    (Q.labelling lam).source (ψ.typeEdgeEquiv h) = (P.labelling lam).source h := by
  obtain ⟨x, rfl⟩ := P.marking.edgeEquiv.surjective h
  simp only [labelling, Equiv.trans_apply, hψ x, Equiv.symm_apply_apply]

/-- Equivalent marked branches have the same cone. -/
theorem Equiv.cone_eq {P Q : MarkedRep H n} (h : P.Equiv Q) (lam : E(H) ≃ Fin (6 * n - 3)) :
    (P.labelling lam).cone = (Q.labelling lam).cone := by
  obtain ⟨ψ, hψ⟩ := h
  exact GluingDatum.Labelling.cone_eq_of_iso ψ (labelling_source_iso hψ lam)

/-- Equivalent marked branches have the same `|Mult|`. -/
theorem Equiv.abs_signedMult_eq {P Q : MarkedRep H n} (h : P.Equiv Q)
    (lam : E(H) ≃ Fin (6 * n - 3)) :
    |(P.labelling lam).signedMult| = |(Q.labelling lam).signedMult| := by
  obtain ⟨ψ, hψ⟩ := h
  exact GluingDatum.Labelling.abs_signedMult_eq_of_iso ψ (labelling_source_iso hψ lam)

end MarkedRep

/-- Var26, Theorem 1, marked form: the *marked classes* over `H`, marked branches up to
equivalence (`DV19.MarkedRep.Equiv`). -/
def MarkedClass : Type _ := Quotient (MarkedRep.setoid H n)

namespace MarkedClass

variable {H n}

instance instFinite [Finite V(H)] [Finite E(H)] : Finite (MarkedClass H n) :=
  Quotient.finite _

/-- The cone `ι_* C_M ⊆ ℝ^{6n-3}` of a marked class, in the labels `λ` of the edges of `H`. -/
noncomputable def cone (lam : E(H) ≃ Fin (6 * n - 3)) (P : MarkedClass H n) :
    Set (Fin (6 * n - 3) → ℝ) :=
  Quotient.lift (fun P : MarkedRep H n ↦ (P.labelling lam).cone)
    (fun _ _ h ↦ MarkedRep.Equiv.cone_eq h lam) P

/-- `|Mult M|` of a marked class (Var26, Def. 4.2). -/
noncomputable def absMult (lam : E(H) ≃ Fin (6 * n - 3)) (P : MarkedClass H n) : ℝ :=
  Quotient.lift (fun P : MarkedRep H n ↦ |(P.labelling lam).signedMult|)
    (fun _ _ h ↦ MarkedRep.Equiv.abs_signedMult_eq h lam) P

end MarkedClass

open scoped Classical in
/-- Var26, Theorem 1, marked form: the number of marked branches over `(H, y)`, counted with
`|Mult|`: the sum over the marked classes whose cone contains `y`. A finite sum
(`DV19.MarkedClass.instFinite`). -/
noncomputable def markedCount (lam : E(H) ≃ Fin (6 * n - 3)) (y : Fin (6 * n - 3) → ℝ) : ℝ :=
  ∑ᶠ P : MarkedClass H n, if y ∈ P.cone lam then P.absMult lam else 0

/-- Var26, Theorem 1: a *general* point `y` of the open orthant `ℝ_{>0}^{E(H)}` (in the labels
`λ`), off the finitely many hyperplanes spanned by the facets of the marked cones: for each marked
branch `P` and each `j`, the `j`-th coordinate of `A_P⁻¹ y` is not `0`. -/
def IsGeneral (lam : E(H) ≃ Fin (6 * n - 3)) (y : Fin (6 * n - 3) → ℝ) : Prop :=
  (∀ i, 0 < y i) ∧ ∀ (P : MarkedRep H n) (j : Fin (6 * n - 3)),
    ((P.labelling lam).matrix⁻¹ *ᵥ y) j ≠ 0


variable {H n} in
/-- Nothing is lost by putting marked branches on the standard tree types: a full-dimensional `M`
of genus `2n` and degree `n + 1` over any tree, marked by `f : H ≅ H(M)`, is equivalent to a
`DV19.MarkedRep`. Relabel the tree onto `Fin (6n - 2)`, `Fin (6n - 3)` (`Graph.Iso.relabel`; a
tree with `6n - 3` edges has `6n - 2` vertices), pull the datum back (`DV19.GluingDatum.comap`),
and carry `f` along (`DV19.GluingDatum.Iso.exists_marking`). -/
theorem GluingDatum.IsFD.exists_markedRep_equiv {α' β' : Type*} {T : Graph α' β'} [T.Loopless]
    [Fintype E(T)] {M : GluingDatum T (n + 1)} (hM : M.IsFD (2 * n))
    (f : H.Iso (combinatorialType M.graph)) :
    ∃ (P : MarkedRep H n) (ψ : M.Iso P.datum),
      ∀ x, ψ.typeEdgeEquiv (f.edgeEquiv x) = P.marking.edgeEquiv x := by
  classical
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have hE := hM.isPossiblyFullDim.2.2.2.2.2.1
  have hET : Fintype.card E(T) = 6 * n - 3 := by omega
  have hn : 1 ≤ n := by omega
  have hT := M.isTree
  have hgen : T.genus = 0 := ((isTree_iff_connected_and_genus_eq_zero T).mp hT).2
  have hV : Nat.card V(T) = 6 * n - 2 := by
    have hE' : E(T).ncard = 6 * n - 3 := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, hET]
    rw [genus_def, hE'] at hgen
    rw [Nat.card_coe_set_eq]
    omega
  let eV : V(T) ≃ Fin (6 * n - 2) := Finite.equivFinOfCardEq hV
  let eE : E(T) ≃ Fin (6 * n - 3) := Fintype.equivFinOfCardEq hET
  let fV : α' → Fin (6 * n - 2) := fun x ↦ if hx : x ∈ V(T) then eV ⟨x, hx⟩ else ⟨0, by omega⟩
  let fE : β' → Fin (6 * n - 3) := fun e ↦ if he : e ∈ E(T) then eE ⟨e, he⟩ else ⟨0, by omega⟩
  have hfV : Set.InjOn fV V(T) := fun x hx y hy h ↦ by
    simp only [fV, hx, hy, ↓reduceDIte] at h
    exact congrArg Subtype.val (eV.injective h)
  have hfE : Set.InjOn fE E(T) := fun x hx y hy h ↦ by
    simp only [fE, hx, hy, ↓reduceDIte] at h
    exact congrArg Subtype.val (eE.injective h)
  let τ : T.Iso (T.relabel fV fE) := Graph.Iso.relabel hfV hfE
  have : Finite V(T.relabel fV fE) := Finite.of_equiv _ τ.vertexEquiv
  have : Finite E(T.relabel fV fE) := Finite.of_equiv _ τ.edgeEquiv
  have hT₁ : (T.relabel fV fE).IsTree := by
    rw [isTree_iff_connected_and_genus_eq_zero]
    exact ⟨(Graph.Iso.connected_iff τ).mpr hT.1, τ.genus_eq.trans hgen⟩
  have := hT₁.loopless
  have := Fintype.ofFinite E(T.relabel fV fE)
  set ψ := M.isoComap τ.symm hT₁
  obtain ⟨f₁, hf₁⟩ := ψ.exists_marking hM.two_le_genus f
  let P : MarkedRep H n :=
    { tree := T.relabel fV fE
      datum := M.comap τ.symm hT₁
      isFD := ψ.isFD hM
      marking := f₁ }
  exact ⟨P, ψ, hf₁⟩

end Marked

end DV19
