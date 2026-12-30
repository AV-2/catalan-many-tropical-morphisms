/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.GenusTwo
public import DV19.Morphism.FullRank
public import DV19.ForMathlib.Matrix.Monomial
public import Mathlib.GroupTheory.Perm.Fin

/-!
# The two normal forms of genus two: matrices, multiplicities, loops, automorphisms

Var26, Ex. 3.4 (L638–706): the two members of `𝔽𝔻₂` have diagonal edge-length matrices,
`A₁ = diag(2, 2, 2)` over the star (`H = θ`) and `A₂ = diag(2, 1/2, 2)` over the path (`H` the
dumbbell); so both cones are the open orthant and both multiplicities are `±1`. For the two normal
forms `DV19.CoreSanity.thetaDatum` and `DV19.GenusTwo.dumbbellDatum` we prove:
* both are full-dimensional of genus 2 (`DV19.GenusTwo.isFD_thetaDatum`,
  `DV19.GenusTwo.isFD_dumbbellDatum`);
* in every square labelling the cone is the open orthant and `|Mult| = 1`
  (`DV19.GenusTwo.cone_thetaDatum`, `DV19.GenusTwo.abs_signedMult_thetaDatum` and the same for the
  dumbbell);
* `H(θ-datum)` has no loop, the chains above the end edges of the path are loops of `H` and the
  chain above the middle edge is not;
* every permutation of the edges of `H(θ-datum)` and the swap of the two loops of `H(dumbbell)`
  come from automorphisms of the datums (permuting the leaves of the star, reversing the path).

The matrix facts rest on a general remark: if the chains of `H(M)` and the edges of `T` are matched
by a bijection `τ` off which `A_M` vanishes, with positive entries on it, then `A_M` has full rank,
every labelled cone is the open orthant, and `|Mult|` is the product of the numerators of the
entries over `2^{l(T)}` (`DV19.GluingDatum.Labelling.abs_signedMult_of_monomial`).
-/

@[expose] public section

open Graph

open scoped Matrix

namespace DV19

namespace GluingDatum

variable {α β : Type} {T : Graph α β} [T.Loopless] {d : ℕ} {M : GluingDatum T d}

/-- If `A_M` vanishes off a bijection `τ` between the chains and the tree edges and not on it, it
has full rank. -/
theorem hasFullRank_of_monomial [Fintype E(T)] (τ : E(combinatorialType M.graph) ≃ E(T))
    (hz : ∀ h t, t ≠ τ h → M.toDTMorphism.edgeLengthMatrixRat h t = 0)
    (hp : ∀ h, M.toDTMorphism.edgeLengthMatrixRat h (τ h) ≠ 0) :
    M.toDTMorphism.HasFullRank := by
  classical
  have : Fintype E(combinatorialType M.graph) := Fintype.ofFinite _
  have hA : ∀ h t, M.toDTMorphism.edgeLengthMatrix h t =
      (M.toDTMorphism.edgeLengthMatrixRat h t : ℝ) := fun h t ↦ by
    rw [M.toDTMorphism.edgeLengthMatrix_eq_map]
    rfl
  set A := M.toDTMorphism.edgeLengthMatrix
  set B := A.submatrix τ.symm (Equiv.refl _)
  have hB : B = Matrix.diagonal fun t ↦ A (τ.symm t) t := by
    ext s t
    simp only [B, Matrix.submatrix_apply, Equiv.refl_apply, Matrix.diagonal_apply]
    split_ifs with hst
    · rw [hst]
    · rw [hA, hz _ _ (by rw [Equiv.apply_symm_apply]; exact Ne.symm hst), Rat.cast_zero]
  have hdet : B.det ≠ 0 := by
    rw [hB, Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr fun t _ ↦ ?_
    have := hp (τ.symm t)
    rw [Equiv.apply_symm_apply] at this
    rw [hA]
    exact_mod_cast this
  have hrk : B.rank = Fintype.card E(T) :=
    Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit)
  unfold DTMorphism.HasFullRank
  rw [← hrk, Matrix.rank_submatrix]

namespace Labelling

variable {m : ℕ}

theorem matrixRat_apply (L : M.Labelling m m) (i j : Fin m) :
    L.matrixRat i j =
      M.toDTMorphism.edgeLengthMatrixRat (L.source.symm i) (L.tree.symm j) := by
  simp [matrixRat, Matrix.reindex_apply]

/-- Var26, Ex. 3.4: if `A_M` is monomial along `τ` with positive entries, every labelled cone is
the open orthant. -/
theorem cone_eq_of_monomial (L : M.Labelling m m) (τ : E(combinatorialType M.graph) ≃ E(T))
    (hz : ∀ h t, t ≠ τ h → M.toDTMorphism.edgeLengthMatrixRat h t = 0)
    (hp : ∀ h, 0 < M.toDTMorphism.edgeLengthMatrixRat h (τ h)) :
    L.cone = {y | ∀ i, 0 < y i} := by
  classical
  set σ : Fin m ≃ Fin m := L.source.symm.trans (τ.trans L.tree)
  have happ : ∀ i j, L.matrix i j = (L.matrixRat i j : ℝ) := fun i j ↦ by
    rw [L.matrix_eq_map]
    rfl
  have hzero : ∀ i j, j ≠ σ i → L.matrix i j = 0 := fun i j hj ↦ by
    rw [happ, matrixRat_apply, hz, Rat.cast_zero]
    intro h
    apply hj
    simp [σ, ← h]
  have hpos : ∀ i, 0 < L.matrix i (σ i) := fun i ↦ by
    rw [happ, matrixRat_apply]
    have := hp (L.source.symm i)
    simp only [σ, Equiv.trans_apply, Equiv.symm_apply_apply]
    exact_mod_cast this
  have hmul : ∀ z i, (L.matrix *ᵥ z) i = L.matrix i (σ i) * z (σ i) := fun z i ↦ by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (σ i) (fun j _ hj ↦ by
      rw [hzero i j hj, zero_mul]) (by simp)]
  ext y
  simp only [cone, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, hz, rfl⟩ i
    rw [hmul]
    exact mul_pos (hpos i) (hz _)
  · intro hy
    refine ⟨fun j ↦ y (σ.symm j) / L.matrix (σ.symm j) j, fun j ↦ ?_, funext fun i ↦ ?_⟩
    · have := hpos (σ.symm j)
      rw [Equiv.apply_symm_apply] at this
      exact div_pos (hy _) this
    · rw [hmul, Equiv.symm_apply_apply, mul_div_cancel₀ _ (hpos i).ne']

/-- Var26, Def. 4.2 for a matrix monomial along `τ`: `|Mult|` is the product of the absolute
numerators of the entries on `τ` over `2^{l(T)}` (`D_M |det A_M|` is that product). -/
theorem abs_signedMult_of_monomial (L : M.Labelling m m) (τ : E(combinatorialType M.graph) ≃ E(T))
    (hz : ∀ h t, t ≠ τ h → M.toDTMorphism.edgeLengthMatrixRat h t = 0)
    (c : E(combinatorialType M.graph) → ℚ)
    (hc : ∀ h, |((M.toDTMorphism.edgeLengthMatrixRat h (τ h)).num : ℚ)| = c h) :
    |L.signedMult| = (∏ i, (c (L.source.symm i) : ℝ)) / 2 ^ {x | T.degree x = 1}.ncard := by
  classical
  set σ : Equiv.Perm (Fin m) := L.source.symm.trans (τ.trans L.tree)
  have hmono : ∀ i j, L.matrixRat i j ≠ 0 → j = σ i := by
    intro i j hij
    by_contra hj
    apply hij
    rw [matrixRat_apply, hz]
    intro h
    apply hj
    simp [σ, ← h]
  have hnum : ∀ i, |((L.matrixRat i (σ i)).num : ℚ)| = c (L.source.symm i) := fun i ↦ by
    rw [matrixRat_apply, ← hc]
    simp [σ]
  have hkey := Matrix.prod_lcm_den_mul_abs_det_of_monomial L.matrixRat σ hmono
  simp only [hnum] at hkey
  have hkeyR : (∏ i, (L.rowDen i : ℝ)) * |(L.matrixRat.det : ℝ)| =
      ∏ i, (c (L.source.symm i) : ℝ) := by
    have : ((∏ i, (L.rowDen i : ℚ)) * |L.matrixRat.det| : ℚ) = ∏ i, c (L.source.symm i) :=
      hkey
    exact_mod_cast this
  have hdet : L.matrix.det = (L.matrixRat.det : ℝ) := by
    rw [L.matrix_eq_map, ← Rat.coe_castHom, RingHom.map_det, RingHom.mapMatrix_apply]
  rw [signedMult, hdet, abs_mul,
    abs_of_nonneg (div_nonneg (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _) (by positivity)),
    div_mul_eq_mul_div, hkeyR]

end Labelling

omit [T.Loopless] in
/-- An isomorphism of gluing datums sends the chain of an edge `e` of `W/∼` to the chain of its
image. -/
theorem Iso.typeEdgeEquiv_val_chain {α' β' : Type} {T' : Graph α' β'} [T'.Loopless]
    {M' : GluingDatum T' d} (ψ : M.Iso M') {h : E(combinatorialType M.graph)}
    {e : Σ t : E(T), Quotient (M.edgeRel t)} (he : h.val = chain M.graph e) :
    (ψ.typeEdgeEquiv h).val = chain M'.graph (ψ.graphEdge e) := by
  rw [Iso.typeEdgeEquiv_apply, he, ψ.image_chain]

end GluingDatum

namespace GenusTwo

open CoreSanity MultSanity GluingDatum

/-! ### The theta datum -/

noncomputable instance : Fintype E(tripod) := Fintype.ofFinite _

/-- The bijection between the edges of `H(θ-datum)` and of the tripod: the chain above `t` goes to
`t`. -/
noncomputable def thetaTau : E(combinatorialType thetaDatum.graph) ≃ E(tripod) :=
  (Equiv.ofBijective thetaChain thetaChain_bijective).symm.trans tripodLabel.symm

theorem thetaTau_thetaChain (s : Fin 3) : thetaTau (thetaChain s) = tripodEdge s := by
  rw [thetaTau, Equiv.trans_apply, Equiv.ofBijective_symm_apply_apply, tripodLabel_symm_apply]

theorem theta_monomial_zero (h : E(combinatorialType thetaDatum.graph)) (t : E(tripod))
    (ht : t ≠ thetaTau h) : thetaDatum.toDTMorphism.edgeLengthMatrixRat h t = 0 := by
  obtain ⟨s, rfl⟩ := thetaChain_bijective.2 h
  rw [thetaTau_thetaChain] at ht
  exact (theta_edgeLengthMatrixRat s t).trans (by simp [ht])

theorem theta_monomial_entry (h : E(combinatorialType thetaDatum.graph)) :
    thetaDatum.toDTMorphism.edgeLengthMatrixRat h (thetaTau h) = 2 := by
  obtain ⟨s, rfl⟩ := thetaChain_bijective.2 h
  rw [thetaTau_thetaChain]
  exact (theta_edgeLengthMatrixRat s _).trans (by simp)

/-- Var26, Ex. 3.4: the theta datum is full-dimensional of genus 2. -/
theorem isFD_thetaDatum : thetaDatum.IsFD 2 := by
  have hFR := hasFullRank_of_monomial thetaTau theta_monomial_zero
    fun h ↦ by rw [theta_monomial_entry]; norm_num
  have hct := DTMorphism.HasFullRank.isCombinatorialType thetaDatum.toDTMorphism
    thetaDatum.connected_graph tripod_isTree.1 ⟨0, by simp⟩ hFR
  have hgH : (combinatorialType thetaDatum.graph).genus = 2 := by
    rw [genus_combinatorialType thetaDatum.connected_graph (by rw [theta_genus]; norm_num),
      theta_genus]
  have hcard : (Fintype.card E(tripod) : ℤ) = 3 * 2 - 3 := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, edgeSet_tripod, Set.ncard_univ]
    simp
  refine ⟨hct, ⟨2, thetaDatum.hasDegree_toDTMorphism, ?_, ?_⟩, theta_genus⟩
  · rw [DTMorphism.finrank_span_cone_eq_rank, hFR, hgH, hcard]
  · rw [hgH]
    norm_num

/-- Var26, Ex. 3.4: every labelled cone of the theta datum is the open orthant. -/
theorem cone_thetaDatum {m : ℕ} (L : thetaDatum.Labelling m m) : L.cone = {y | ∀ i, 0 < y i} :=
  L.cone_eq_of_monomial thetaTau theta_monomial_zero fun h ↦ by
    rw [theta_monomial_entry]
    norm_num

/-- Var26, Ex. 3.4: the theta datum has `|Mult| = 2³ / 2³ = 1` in every labelling. -/
theorem abs_signedMult_thetaDatum (L : thetaDatum.Labelling 3 3) : |L.signedMult| = 1 := by
  rw [L.abs_signedMult_of_monomial thetaTau theta_monomial_zero (fun _ ↦ 2) fun h ↦ by
    rw [theta_monomial_entry]; rfl, ncard_leaves_tripod]
  simp

/-- `H(θ-datum)` has no loop: a loop of `H(M)` lies over a divalent vertex of the tree
(`DV19.GluingDatum.IsFD.degree_eq_two_of_isLoopAt`), and the tripod has none. -/
theorem theta_not_isLoopAt (h : Set (Σ t : E(tripod), Quotient (thetaDatum.edgeRel t)))
    (x : Σ v : V(tripod), Quotient (thetaDatum.vertexRel v)) :
    ¬ (combinatorialType thetaDatum.graph).IsLoopAt h x := by
  intro hh
  have h2 := isFD_thetaDatum.degree_eq_two_of_isLoopAt (h := ⟨h, hh.edge_mem⟩) hh
  obtain ⟨⟨v, hv'⟩, q⟩ := x
  change tripod.degree v = 2 at h2
  by_cases hv : v = 0
  · subst hv
    rw [tripod_degree_zero] at h2
    exact absurd h2 (by decide)
  · obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.mpr hv
    rw [tripod_degree_succ] at h2
    exact absurd h2 (by decide)

/-- An automorphism of the theta datum moves the chain above `s` to the chain above its image. -/
theorem typeEdgeEquiv_thetaChain (ψ : thetaDatum.Iso thetaDatum) (s : Fin 3) :
    ψ.typeEdgeEquiv (thetaChain s) = thetaChain (ψ.tree.edgeEquiv (tripodEdge s)).val := by
  refine Subtype.ext ?_
  rw [ψ.typeEdgeEquiv_val_chain (e := thetaEdge s 0) rfl]
  change chain thetaDatum.graph (ψ.graphEdge (thetaEdge s 0)) = chain thetaDatum.graph _
  rw [theta_chain, theta_chain]
  rfl

/-- The automorphism of the tripod that fixes the centre and permutes the leaves by `σ`. -/
noncomputable def tripodPerm (σ : Equiv.Perm (Fin 3)) : tripod.Iso tripod where
  vertexEquiv := (Equiv.Perm.decomposeFin.symm (0, σ)).subtypeEquiv fun _ ↦ by simp
  edgeEquiv := σ.subtypeEquiv fun _ ↦ by simp
  map_isLink_iff e x y := by
    set π := Equiv.Perm.decomposeFin.symm ((0 : Fin 4), σ)
    have h0 : π 0 = 0 := by simp [π]
    have hs : ∀ i, π i.succ = (σ i).succ := fun i ↦ by simp [π]
    have k1 : ∀ a, π a = 0 ↔ a = 0 := fun a ↦ by
      conv_lhs => rw [← h0]
      exact π.injective.eq_iff
    have k2 : ∀ a, π a = (σ e.val).succ ↔ a = e.val.succ := fun a ↦ by
      rw [← hs, π.injective.eq_iff]
    change tripod.IsLink (σ e.val) (π x.val) (π y.val) ↔ tripod.IsLink e.val x.val y.val
    simp only [tripod_isLink, k1, k2]

/-- The automorphism of the theta datum that permutes the leaves of the tripod by `σ`. -/
noncomputable def thetaAut (σ : Equiv.Perm (Fin 3)) : thetaDatum.Iso thetaDatum :=
  GenusTwoInternal.isoOfFinTwo (tripodPerm σ)
    (fun v ↦ by
      obtain ⟨x, -⟩ := v
      change thetaV x 0 1 ↔ thetaV (Equiv.Perm.decomposeFin.symm ((0 : Fin 4), σ) x) 0 1
      simp only [thetaV_apply]
      refine or_congr_left (not_congr ?_)
      rw [← (Equiv.Perm.decomposeFin.symm ((0 : Fin 4), σ)).injective.eq_iff]
      simp)
    (fun _ ↦ Iff.rfl)

theorem typeEdgeEquiv_thetaAut (σ : Equiv.Perm (Fin 3)) (s : Fin 3) :
    (thetaAut σ).typeEdgeEquiv (thetaChain s) = thetaChain (σ s) :=
  typeEdgeEquiv_thetaChain _ s

/-- Every permutation of the edges of `H(θ-datum)` comes from an automorphism of the datum. -/
theorem exists_typeEdgeEquiv_eq_theta (ρ : Equiv.Perm E(combinatorialType thetaDatum.graph)) :
    ∃ ψ : thetaDatum.Iso thetaDatum, ∀ h, ψ.typeEdgeEquiv h = ρ h := by
  set c := Equiv.ofBijective thetaChain thetaChain_bijective
  refine ⟨thetaAut ((c.trans ρ).trans c.symm), fun h ↦ ?_⟩
  obtain ⟨s, rfl⟩ := thetaChain_bijective.2 h
  rw [typeEdgeEquiv_thetaAut]
  change c _ = _
  rw [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.trans_apply]
  rfl

/-! ### The dumbbell datum -/

noncomputable instance : Fintype E(pathTree) := Fintype.ofFinite _

/-- The edge `t` of the path, as an element of `E(pathTree)`. -/
abbrev pathEdge (t : Fin 3) : E(pathTree) := ⟨t, by simp⟩

/-- The vertex of `W/∼` above the vertex `x` of the path (both sheets are glued there). -/
abbrev dumbVertex (x : Fin 4) : Σ v : V(pathTree), Quotient (dumbbellDatum.vertexRel v) :=
  ⟨⟨x, Set.mem_univ x⟩, Quotient.mk _ 0⟩

/-- The edge of `W/∼` above the edge `t` of the path on sheet `i`. -/
abbrev dumbEdge (t : Fin 3) (i : Fin 2) : Σ s : E(pathTree), Quotient (dumbbellDatum.edgeRel s) :=
  ⟨pathEdge t, Quotient.mk _ i⟩

theorem dumbVertex_eq (v : Σ v : V(pathTree), Quotient (dumbbellDatum.vertexRel v)) :
    v = dumbVertex v.1.val := by
  obtain ⟨⟨x, hx⟩, q⟩ := v
  obtain ⟨i, rfl⟩ := Quotient.exists_rep q
  exact Sigma.ext rfl (heq_of_eq (Quotient.sound trivial))

theorem dumbEdge_eq_of_one (e : Σ s : E(pathTree), Quotient (dumbbellDatum.edgeRel s))
    (he : e.1 = pathEdge 1) : e = dumbEdge 1 0 := by
  obtain ⟨t, q⟩ := e
  obtain ⟨i, rfl⟩ := Quotient.exists_rep q
  dsimp only at he
  subst he
  exact Sigma.ext rfl (heq_of_eq (Quotient.sound (dumbbellEdgeRel_apply.mpr (.inl rfl))))

theorem dumb_mk_injective {t : E(pathTree)} (ht : t.val ≠ 1) :
    Function.Injective (Quotient.mk (dumbbellDatum.edgeRel t)) := fun _ _ h ↦
  (dumbbellEdgeRel_apply.mp (Quotient.exact h)).resolve_left ht

/-- The edges of `W/∼` above the middle edge have index 2, the others index 1. -/
theorem dumb_edgeIndex (e : E(dumbbellDatum.graph)) :
    dumbbellDatum.toDTMorphism.edgeIndex e = if e.val.1.val = 1 then 2 else 1 := by
  obtain ⟨⟨t, b⟩, he⟩ := e
  obtain ⟨j, rfl⟩ := Quotient.exists_rep b
  change {i | Quotient.mk (dumbbellDatum.edgeRel t) i = Quotient.mk _ j}.ncard = _
  split_ifs with ht
  · have : {i | Quotient.mk (dumbbellDatum.edgeRel t) i = Quotient.mk _ j} = Set.univ :=
      Set.eq_univ_of_forall fun i ↦ Quotient.sound (dumbbellEdgeRel_apply.mpr (.inl ht))
    rw [this, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  · have : {i | Quotient.mk (dumbbellDatum.edgeRel t) i = Quotient.mk _ j} = {j} := by
      ext i
      exact ⟨fun h ↦ dumb_mk_injective ht h, fun h ↦ h ▸ rfl⟩
    rw [this, Set.ncard_singleton]

/-- The valency of the vertex of `W/∼` above `x`: the edges of the path at `x`, counted with
their number of classes. -/
theorem dumb_degree (x : Fin 4) :
    dumbbellDatum.graph.degree (dumbVertex x) =
      ∑ t : Fin 3, if x = t.castSucc ∨ x = t.succ then (if t = 1 then 1 else 2) else 0 := by
  classical
  rw [degree_graph_mk]
  have hA : {j | dumbbellDatum.vertexRel ⟨x, Set.mem_univ x⟩ 0 j} = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ trivial
  have hk : ∀ t : E(pathTree), (Quotient.mk (dumbbellDatum.edgeRel t) '' Set.univ).ncard =
      if t.val = 1 then 1 else 2 := fun t ↦ ncard_image_dumbbellEdgeRel t.val
  rw [hA, finsum_congr fun t ↦ finsum_eq_if, finsum_eq_sum_of_fintype]
  simp only [hk, ofEnds_inc]
  exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun t ↦ by simp) _ _ fun _ ↦ rfl

theorem dumb_degree_end : dumbbellDatum.graph.degree (dumbVertex 0) = 2 ∧
    dumbbellDatum.graph.degree (dumbVertex 3) = 2 := by
  simp only [dumb_degree]
  decide

theorem dumb_degree_mid : dumbbellDatum.graph.degree (dumbVertex 1) = 3 ∧
    dumbbellDatum.graph.degree (dumbVertex 2) = 3 := by
  simp only [dumb_degree]
  decide

theorem two_le_dumb_degree (v : Σ v : V(pathTree), Quotient (dumbbellDatum.vertexRel v)) :
    2 ≤ dumbbellDatum.graph.degree v := by
  rw [dumbVertex_eq v, dumb_degree]
  generalize v.1.val = x
  revert x
  decide

/-- `W/∼` has no dangling part. -/
theorem dumb_deleteDangling : dumbbellDatum.graph.deleteDangling = dumbbellDatum.graph :=
  deleteDangling_eq_self dumbbellDatum.connected_graph fun x _ ↦ two_le_dumb_degree x

theorem dumb_inc {e : Σ s : E(pathTree), Quotient (dumbbellDatum.edgeRel s)} {x : Fin 4} :
    dumbbellDatum.graph.Inc e (dumbVertex x) ↔ x = e.1.val.castSucc ∨ x = e.1.val.succ := by
  rw [graph_inc]
  constructor
  · rintro ⟨h, -⟩
    exact ofEnds_inc.mp h
  · intro h
    obtain ⟨i, hi⟩ := Quotient.exists_rep e.2
    exact ⟨ofEnds_inc.mpr h, i, hi, Quotient.sound trivial⟩

/-- Two edges of `W/∼` meet at a divalent vertex exactly when they lie above the same end edge of
the path: the divalent vertices are those above the ends. -/
theorem dumb_chainStep_iff {e f : Σ t : E(pathTree), Quotient (dumbbellDatum.edgeRel t)} :
    ChainStep dumbbellDatum.graph e f ↔ e.1 = f.1 ∧ e.1.val ≠ 1 := by
  simp only [ChainStep, dumb_deleteDangling]
  have key : ∀ (x : Fin 4) (t u : Fin 3), (∑ t' : Fin 3, if x = t'.castSucc ∨ x = t'.succ
      then (if t' = 1 then 1 else 2) else 0) = 2 → (x = t.castSucc ∨ x = t.succ) →
      (x = u.castSucc ∨ x = u.succ) → t = u ∧ t ≠ 1 := by decide
  have key' : ∀ t : Fin 3, t ≠ 1 → ∃ x : Fin 4, (∑ t' : Fin 3, if x = t'.castSucc ∨
      x = t'.succ then (if t' = 1 then 1 else 2) else 0) = 2 ∧ (x = t.castSucc ∨ x = t.succ) := by
    decide
  constructor
  · rintro ⟨v, h2, he, hf⟩
    rw [dumbVertex_eq v] at h2 he hf
    rw [dumb_inc] at he hf
    rw [dumb_degree] at h2
    obtain ⟨h, h1⟩ := key _ _ _ h2 he hf
    exact ⟨Subtype.ext h, h1⟩
  · rintro ⟨h, h1⟩
    obtain ⟨x, hx2, hxt⟩ := key' _ h1
    rw [← dumb_degree] at hx2
    exact ⟨dumbVertex x, hx2, dumb_inc.mpr hxt, dumb_inc.mpr (h ▸ hxt)⟩

theorem dumb_eqvGen_chainStep_iff {e f : Σ t : E(pathTree), Quotient (dumbbellDatum.edgeRel t)} :
    Relation.EqvGen (ChainStep dumbbellDatum.graph) e f ↔ e.1 = f.1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | rel _ _ h => exact (dumb_chainStep_iff.mp h).1
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · by_cases h1 : e.1.val = 1
    · have he : e = dumbEdge 1 0 := dumbEdge_eq_of_one e (Subtype.ext h1)
      have hf : f = dumbEdge 1 0 := dumbEdge_eq_of_one f (Subtype.ext (h ▸ h1))
      rw [he, hf]
      exact .refl _
    · exact .rel _ _ (dumb_chainStep_iff.mpr ⟨h, h1⟩)

/-- The chain of an edge of `W/∼` is the set of the edges above its edge of the path. -/
theorem dumb_chain (e : Σ t : E(pathTree), Quotient (dumbbellDatum.edgeRel t)) :
    chain dumbbellDatum.graph e = {f | f.1 = e.1} := by
  ext f
  simp only [chain, dumb_deleteDangling, edgeSet_graph, Set.mem_univ, true_and,
    dumb_eqvGen_chainStep_iff, Set.mem_ofPred_eq]
  exact eq_comm

open GenusTwoInternal in
/-- `W/∼` has genus `5 - 4 + 1 = 2`. -/
theorem dumb_genus : dumbbellDatum.graph.genus = 2 := by
  classical
  have eE : (Σ t : E(pathTree), Quotient (dumbbellDatum.edgeRel t)) ≃
      Σ t : Fin 3, Quotient (dumbbellEdgeRel t) :=
    Equiv.sigmaCongrLeft (β := fun t : Fin 3 ↦ Quotient (dumbbellEdgeRel t))
      (Equiv.subtypeUnivEquiv fun t ↦ by simp)
  have eV : (Σ v : V(pathTree), Quotient (dumbbellDatum.vertexRel v)) ≃
      Σ x : Fin 4, Quotient (⊤ : Setoid (Fin 2)) :=
    Equiv.sigmaCongrLeft (β := fun _ : Fin 4 ↦ Quotient (⊤ : Setoid (Fin 2)))
      (Equiv.Set.univ (Fin 4))
  rw [genus_def, edgeSet_graph, vertexSet_graph, Set.ncard_univ, Set.ncard_univ, Nat.card_congr eE,
    Nat.card_congr eV, Nat.card_sigma, Nat.card_sigma]
  simp only [natCard_quotient, dumbbellEdgeRel_apply, Fin.sum_univ_three, Fin.sum_univ_four]
  simp [Setoid.top_def]

theorem dumbEdge_mem (s : Fin 3) (i : Fin 2) :
    dumbEdge s i ∈ E(dumbbellDatum.graph.deleteDangling) := by
  rw [dumb_deleteDangling]
  simp

/-- The edge of `H(dumbbell datum)` above the edge `s` of the path. -/
def dumbChain (s : Fin 3) : E(combinatorialType dumbbellDatum.graph) :=
  ⟨_, chain_mem_edgeSet_combinatorialType dumbbellDatum.connected_graph
    (by rw [dumb_genus]) (dumbEdge_mem s 0)⟩

theorem dumbChain_val (s : Fin 3) : (dumbChain s).val = {f | f.1 = pathEdge s} :=
  dumb_chain (dumbEdge s 0)

theorem dumbChain_bijective : Function.Bijective dumbChain := by
  constructor
  · intro s s' h
    have hm : dumbEdge s 0 ∈ (dumbChain s').val := by
      rw [← h, dumbChain_val]
      rfl
    rw [dumbChain_val] at hm
    exact congrArg Subtype.val hm
  · intro h
    obtain ⟨e, -, he⟩ := exists_eq_chain_of_mem_edgeSet h.prop
    refine ⟨e.1.val, Subtype.ext ?_⟩
    rw [dumbChain_val, he, dumb_chain]

/-- DV19, §2.4: the entry of `A_M` at the chain above `s` and the edge `t` is `2` above an end
edge (two edges of index 1), `1/2` above the middle edge (one edge of index 2), `0` off `s`. -/
theorem dumb_edgeLengthMatrixRat (s : Fin 3) (t : E(pathTree)) :
    dumbbellDatum.toDTMorphism.edgeLengthMatrixRat (dumbChain s) t =
      if t = pathEdge s then (if s = 1 then 1 / 2 else 2) else 0 := by
  classical
  simp only [DTMorphism.edgeLengthMatrixRat, dumbChain_val, Set.mem_ofPred_eq]
  split_ifs with ht hs
  · subst ht
    set g : Fin 2 → E(dumbbellDatum.graph) := fun i ↦ ⟨dumbEdge s i, by simp⟩ with hg
    rw [finsum_cond_eq_sum_of_cond_iff _ (t := Finset.univ.image g) fun {e} _ ↦ ?_]
    · have hidx : ∀ e ∈ Finset.univ.image g, (1 : ℚ) /
          (dumbbellDatum.toDTMorphism.edgeIndex e : ℚ) = 1 / 2 := by
        intro e he
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
        rw [dumb_edgeIndex]
        simp [g, hs]
      rw [Finset.sum_congr rfl hidx, Finset.sum_const]
      have hcard : (Finset.univ.image g).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨g 0, Finset.eq_singleton_iff_unique_mem.mpr ⟨by simp, fun e he ↦ ?_⟩⟩
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
        exact Subtype.ext ((dumbEdge_eq_of_one _ (by subst hs; rfl)).trans
          (dumbEdge_eq_of_one _ (by subst hs; rfl)).symm)
      rw [hcard]
      norm_num
    · obtain ⟨⟨u, b⟩, he⟩ := e
      obtain ⟨i, rfl⟩ := Quotient.exists_rep b
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨(rfl : u = pathEdge s), -⟩
        exact ⟨i, rfl⟩
      · rintro ⟨j, hj⟩
        have := congrArg (fun e : E(dumbbellDatum.graph) ↦ e.val.1) hj
        exact ⟨this.symm, this.symm⟩
  · subst ht
    set g : Fin 2 → E(dumbbellDatum.graph) := fun i ↦ ⟨dumbEdge s i, by simp⟩ with hg
    have hginj : Function.Injective g := fun i j h ↦
      dumb_mk_injective (t := pathEdge s) hs (eq_of_heq (Sigma.ext_iff.mp (Subtype.ext_iff.mp h)).2)
    rw [finsum_cond_eq_sum_of_cond_iff _ (t := Finset.univ.image g) fun {e} _ ↦ ?_]
    · have hidx : ∀ e ∈ Finset.univ.image g, (1 : ℚ) /
          (dumbbellDatum.toDTMorphism.edgeIndex e : ℚ) = 1 := by
        intro e he
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
        rw [dumb_edgeIndex]
        simp [g, hs]
      rw [Finset.sum_congr rfl hidx, Finset.sum_const, Finset.card_image_of_injective _ hginj,
        Finset.card_univ, Fintype.card_fin]
      norm_num
    · obtain ⟨⟨u, b⟩, he⟩ := e
      obtain ⟨i, rfl⟩ := Quotient.exists_rep b
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨(rfl : u = pathEdge s), -⟩
        exact ⟨i, rfl⟩
      · rintro ⟨j, hj⟩
        have := congrArg (fun e : E(dumbbellDatum.graph) ↦ e.val.1) hj
        exact ⟨this.symm, this.symm⟩
  · refine (finsum_congr fun e ↦ ?_).trans finsum_zero
    rw [finsum_eq_if, ite_eq_right]
    rintro ⟨h₁, h₂⟩
    exact ht (h₂.symm.trans h₁)

/-- The bijection between the edges of `H(dumbbell datum)` and of the path. -/
noncomputable def dumbTau : E(combinatorialType dumbbellDatum.graph) ≃ E(pathTree) :=
  (Equiv.ofBijective dumbChain dumbChain_bijective).symm.trans
    (Equiv.subtypeUnivEquiv fun t ↦ by simp).symm

theorem dumbTau_dumbChain (s : Fin 3) : dumbTau (dumbChain s) = pathEdge s := by
  rw [dumbTau, Equiv.trans_apply, Equiv.ofBijective_symm_apply_apply]
  rfl

theorem dumb_monomial_zero (h : E(combinatorialType dumbbellDatum.graph)) (t : E(pathTree))
    (ht : t ≠ dumbTau h) : dumbbellDatum.toDTMorphism.edgeLengthMatrixRat h t = 0 := by
  obtain ⟨s, rfl⟩ := dumbChain_bijective.2 h
  rw [dumbTau_dumbChain] at ht
  rw [dumb_edgeLengthMatrixRat]
  simp [ht]

theorem dumb_monomial_entry (s : Fin 3) :
    dumbbellDatum.toDTMorphism.edgeLengthMatrixRat (dumbChain s) (dumbTau (dumbChain s)) =
      if s = 1 then 1 / 2 else 2 := by
  rw [dumbTau_dumbChain, dumb_edgeLengthMatrixRat]
  simp

theorem dumb_monomial_pos (h : E(combinatorialType dumbbellDatum.graph)) :
    0 < dumbbellDatum.toDTMorphism.edgeLengthMatrixRat h (dumbTau h) := by
  obtain ⟨s, rfl⟩ := dumbChain_bijective.2 h
  rw [dumb_monomial_entry]
  split_ifs <;> norm_num

/-- Var26, Ex. 3.4: the dumbbell datum is full-dimensional of genus 2. -/
theorem isFD_dumbbellDatum : dumbbellDatum.IsFD 2 := by
  have hFR := hasFullRank_of_monomial dumbTau dumb_monomial_zero fun h ↦ (dumb_monomial_pos h).ne'
  have hct := DTMorphism.HasFullRank.isCombinatorialType dumbbellDatum.toDTMorphism
    dumbbellDatum.connected_graph pathTree_isTree.1 ⟨0, by simp⟩ hFR
  have hgH : (combinatorialType dumbbellDatum.graph).genus = 2 := by
    rw [genus_combinatorialType dumbbellDatum.connected_graph (by rw [dumb_genus]; norm_num),
      dumb_genus]
  have hcard : (Fintype.card E(pathTree) : ℤ) = 3 * 2 - 3 := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, edgeSet_ofEnds, Set.ncard_univ]
    simp
  refine ⟨hct, ⟨2, dumbbellDatum.hasDegree_toDTMorphism, ?_, ?_⟩, dumb_genus⟩
  · rw [DTMorphism.finrank_span_cone_eq_rank, hFR, hgH, hcard]
  · rw [hgH]
    norm_num

/-- Var26, Ex. 3.4: every labelled cone of the dumbbell datum is the open orthant. -/
theorem cone_dumbbellDatum {m : ℕ} (L : dumbbellDatum.Labelling m m) :
    L.cone = {y | ∀ i, 0 < y i} :=
  L.cone_eq_of_monomial dumbTau dumb_monomial_zero dumb_monomial_pos

theorem ncard_leaves_pathTree : {x | pathTree.degree x = 1}.ncard = 2 := by
  have : {x | pathTree.degree x = 1} = (({0, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, degree_ofEnds]
    revert x
    decide
  rw [this, Set.ncard_coe_finset]
  rfl

/-- Var26, Ex. 3.4: the dumbbell datum has `|Mult| = (2 · 1 · 2) / 2² = 1` in every labelling. -/
theorem abs_signedMult_dumbbellDatum (L : dumbbellDatum.Labelling 3 3) : |L.signedMult| = 1 := by
  have hc0 : ∀ s, (Equiv.ofBijective dumbChain dumbChain_bijective).symm (dumbChain s) = s :=
    fun s ↦ (Equiv.ofBijective dumbChain dumbChain_bijective).symm_apply_apply s
  set c : E(combinatorialType dumbbellDatum.graph) → ℚ :=
    fun h ↦ if (Equiv.ofBijective dumbChain dumbChain_bijective).symm h = 1 then 1 else 2
  rw [L.abs_signedMult_of_monomial dumbTau dumb_monomial_zero c fun h ↦ ?_, ncard_leaves_pathTree]
  · have hprod : ∏ i, (c (L.source.symm i) : ℝ) = ∏ s : Fin 3, (c (dumbChain s) : ℝ) := by
      rw [← Equiv.prod_comp ((Equiv.ofBijective dumbChain dumbChain_bijective).trans L.source)]
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      rw [Equiv.trans_apply, Equiv.symm_apply_apply]
      rfl
    rw [hprod, Fin.prod_univ_three]
    simp only [c, hc0]
    norm_num
  · obtain ⟨s, rfl⟩ := dumbChain_bijective.2 h
    rw [dumb_monomial_entry]
    simp only [c, hc0]
    split_ifs <;> norm_num

/-- The chains above the end edges `0` and `2` of the path are loops of `H`, at the vertices above
`1` and `2`; the chain above the middle edge is not a loop. -/
theorem dumb_mem_chainEnds {s : Fin 3} {u : Σ v : V(pathTree), Quotient (dumbbellDatum.vertexRel v)}
    (hu : u ∈ chainEnds dumbbellDatum.graph (dumbChain s).val) :
    (u.1.val = s.castSucc ∨ u.1.val = s.succ) ∧ u.1.val ≠ 0 ∧ u.1.val ≠ 3 := by
  obtain ⟨f, hf, hi⟩ := exists_inc_of_mem_chainEnds hu
  have hd : dumbbellDatum.graph.deleteDangling.degree u ≠ 2 :=
    (mem_essentialVertices_of_mem_chainEnds hu).2
  rw [dumb_deleteDangling] at hi hd
  rw [dumbChain_val] at hf
  rw [dumbVertex_eq u] at hi hd
  rw [dumb_inc] at hi
  rw [hf] at hi
  refine ⟨hi, fun h ↦ hd ?_, fun h ↦ hd ?_⟩
  · rw [h]; exact dumb_degree_end.1
  · rw [h]; exact dumb_degree_end.2

theorem dumb_isLoopAt (s : Fin 3) (hs : s ≠ 1) :
    ∃ x, (combinatorialType dumbbellDatum.graph).IsLoopAt (dumbChain s).val x := by
  obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet (dumbChain s).prop
  have hends := (combinatorialType_isLink.mp huv).2.2.2
  have hu := dumb_mem_chainEnds (u := u) (s := s)
    (by rw [hends]; exact Multiset.mem_cons_self _ _)
  have hv := dumb_mem_chainEnds (u := v) (s := s)
    (by rw [hends]; exact Multiset.mem_cons.mpr (.inr (Multiset.mem_singleton_self _)))
  have key : ∀ (s : Fin 3) (a b : Fin 4), s ≠ 1 → ((a = s.castSucc ∨ a = s.succ) ∧ a ≠ 0 ∧
      a ≠ 3) → ((b = s.castSucc ∨ b = s.succ) ∧ b ≠ 0 ∧ b ≠ 3) → a = b := by decide
  have huv' : u = v := by
    rw [dumbVertex_eq u, dumbVertex_eq v, key s _ _ hs hu hv]
  subst huv'
  exact ⟨u, huv⟩

theorem dumb_not_isLoopAt_one (x) :
    ¬ (combinatorialType dumbbellDatum.graph).IsLoopAt (dumbChain 1).val x := by
  intro hx
  have hends := (combinatorialType_isLink.mp hx).2.2.2
  have hfin : (dumbChain 1).val.Finite := Set.toFinite _
  have hess : (essentialVertices dumbbellDatum.graph).Finite := Set.toFinite _
  have hmem : ∀ y : Fin 4, y = 1 ∨ y = 2 → dumbVertex y ∈ chainEnds dumbbellDatum.graph
      (dumbChain 1).val := by
    intro y hy
    refine mem_chainEnds_of_inc hfin hess (e := dumbEdge 1 0) (by rw [dumbChain_val]; rfl)
      ⟨by rw [dumb_deleteDangling, vertexSet_graph]; exact Set.mem_univ _, ?_⟩ ?_
    · rw [dumb_deleteDangling]
      rcases hy with rfl | rfl
      · rw [dumb_degree_mid.1]; decide
      · rw [dumb_degree_mid.2]; decide
    · rw [dumb_deleteDangling, dumb_inc]
      rcases hy with rfl | rfl
      exacts [.inl rfl, .inr rfl]
  have h1 := hmem 1 (.inl rfl)
  have h2 := hmem 2 (.inr rfl)
  rw [hends] at h1 h2
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self] at h1 h2
  have := congrArg (fun v : Σ v : V(pathTree), Quotient (dumbbellDatum.vertexRel v) ↦ v.1.val)
    (h1.trans h2.symm)
  exact absurd this (by decide)

/-- An automorphism of the dumbbell datum moves the chain above `s` to the chain above its
image. -/
theorem typeEdgeEquiv_dumbChain (ψ : dumbbellDatum.Iso dumbbellDatum) (s : Fin 3) :
    ψ.typeEdgeEquiv (dumbChain s) = dumbChain (ψ.tree.edgeEquiv (pathEdge s)).val := by
  refine Subtype.ext ?_
  rw [ψ.typeEdgeEquiv_val_chain (e := dumbEdge s 0) rfl]
  rw [dumb_chain, dumbChain_val]
  rfl

/-- The reversal of the path. -/
def pathRev : pathTree.Iso pathTree where
  vertexEquiv := Fin.revPerm.subtypeEquiv fun _ ↦ by simp
  edgeEquiv := Fin.revPerm.subtypeEquiv fun _ ↦ by simp
  map_isLink_iff e x y := by
    have key : ∀ (t : Fin 3) (a b : Fin 4),
        pathTree.IsLink t.rev a.rev b.rev ↔ pathTree.IsLink t a b := by decide
    exact key e.val x.val y.val

/-- The automorphism of the dumbbell datum that reverses the path: it swaps the two loops of `H`. -/
noncomputable def dumbRev : dumbbellDatum.Iso dumbbellDatum :=
  GenusTwoInternal.isoOfFinTwo pathRev (fun _ ↦ Iff.rfl) fun t ↦ by
    have key : ∀ t : Fin 3, (t = 1 ∨ (0 : Fin 2) = 1) ↔ (t.rev = 1 ∨ (0 : Fin 2) = 1) := by
      decide
    exact key t.val

theorem typeEdgeEquiv_dumbRev (s : Fin 3) :
    dumbRev.typeEdgeEquiv (dumbChain s) = dumbChain s.rev :=
  typeEdgeEquiv_dumbChain _ s

/-- Every permutation of the edges of `H(dumbbell datum)` that keeps the loops comes from an
automorphism of the datum: the identity, or the reversal of the path. -/
theorem exists_typeEdgeEquiv_eq_dumbbell (ρ : Equiv.Perm E(combinatorialType dumbbellDatum.graph))
    (hρ : ∀ h, (∃ x, (combinatorialType dumbbellDatum.graph).IsLoopAt h.val x) →
      ∃ x, (combinatorialType dumbbellDatum.graph).IsLoopAt (ρ h).val x) :
    ∃ ψ : dumbbellDatum.Iso dumbbellDatum, ∀ h, ψ.typeEdgeEquiv h = ρ h := by
  set c := Equiv.ofBijective dumbChain dumbChain_bijective
  have hc : ∀ s, c s = dumbChain s := fun _ ↦ rfl
  -- `ρ` fixes the middle chain: the other two are loops, and so are their images
  have h1 : ρ (dumbChain 1) = dumbChain 1 := by
    obtain ⟨s, hs⟩ := dumbChain_bijective.2 (ρ (dumbChain 1))
    by_contra hne
    have hs1 : s ≠ 1 := fun h ↦ hne (h ▸ hs).symm
    obtain ⟨t, ht⟩ := dumbChain_bijective.2 (ρ.symm (dumbChain 1))
    have ht1 : t ≠ 1 := by
      rintro rfl
      have := congrArg ρ ht
      rw [Equiv.apply_symm_apply] at this
      exact hne this
    obtain ⟨x, hx⟩ := hρ (dumbChain t) (dumb_isLoopAt t ht1)
    rw [ht, Equiv.apply_symm_apply] at hx
    exact dumb_not_isLoopAt_one x hx
  have h02 : ∀ s, s ≠ 1 → ρ (dumbChain s) = dumbChain 0 ∨ ρ (dumbChain s) = dumbChain 2 := by
    intro s hs
    obtain ⟨t, ht⟩ := dumbChain_bijective.2 (ρ (dumbChain s))
    have ht1 : t ≠ 1 := by
      rintro rfl
      exact hs (dumbChain_bijective.1 (ρ.injective (ht.symm.trans h1.symm)))
    rw [← ht]
    obtain rfl | rfl : t = 0 ∨ t = 2 := by omega
    exacts [.inl rfl, .inr rfl]
  rcases h02 0 (by decide) with h0 | h0
  · have h2 : ρ (dumbChain 2) = dumbChain 2 := by
      rcases h02 2 (by decide) with h2 | h2
      · exact absurd (dumbChain_bijective.1 (ρ.injective (h2.trans h0.symm))) (by decide)
      · exact h2
    refine ⟨Iso.refl _, fun h ↦ ?_⟩
    obtain ⟨s, rfl⟩ := dumbChain_bijective.2 h
    rw [Iso.typeEdgeEquiv_refl]
    fin_cases s
    exacts [h0.symm, h1.symm, h2.symm]
  · have h2 : ρ (dumbChain 2) = dumbChain 0 := by
      rcases h02 2 (by decide) with h2 | h2
      · exact h2
      · exact absurd (dumbChain_bijective.1 (ρ.injective (h2.trans h0.symm))) (by decide)
    refine ⟨dumbRev, fun h ↦ ?_⟩
    obtain ⟨s, rfl⟩ := dumbChain_bijective.2 h
    rw [typeEdgeEquiv_dumbRev]
    fin_cases s
    exacts [h0.symm, h1.symm, h2.symm]

end GenusTwo

end DV19
