/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.Mult
public import DV19.Background.DanglingCount
public import DV19.Examples.Quotient

/-!
# Sanity examples for the signed multiplicity (Var26, Def. 4.2)

* The degenerate datum `DV19.QuotientSanity.pointDatum` (degree 2 over the one-vertex tree): the
  tree and `H` have no edges, the tree no leaves, so `Mult = 1 / 2^0 · det () = 1`.
* `DV19.CoreSanity.thetaDatum` (DV19, Figure `fig-gluing`, left): `W/∼` is `K_{2,3}`, the theta
  graph with each edge subdivided once, of genus 2. The vertices above the leaves are divalent,
  so the chains are the pairs of edges above one edge of the tripod, and `H` has three edges. Each
  chain crosses its tree edge twice with index 1, so in the labelling sending the chain above `t`
  to `t` the matrix is `2 · I₃`, every row denominator is 1, the tripod has 3 leaves and
  `Mult = 1 / 2^3 · 8 = 1`. Swapping two rows of the labelling gives `Mult = -1` (Var26, Rem. 4.4:
  the sign depends on the labelling).
-/

@[expose] public section

open Graph

namespace DV19.MultSanity

open CoreSanity QuotientSanity GluingDatum

/-! ### The degenerate datum over the one-vertex tree -/

/-- `H` of `pointDatum` has no edges: an edge of `H` is a chain of edges of `W/∼`, and `W/∼` has
none. -/
instance : IsEmpty E(combinatorialType pointDatum.graph) :=
  ⟨fun h ↦ by
    obtain ⟨e, -, -⟩ := exists_eq_chain_of_mem_edgeSet h.prop
    exact isEmptyElim e.1⟩

/-- The only labelling of `pointDatum`: both edge sets are empty. -/
noncomputable def pointLabelling : pointDatum.Labelling 0 0 where
  tree := Equiv.equivOfIsEmpty _ _
  source := Equiv.equivOfIsEmpty _ _

/-- The one-vertex tree has no leaves. -/
theorem leaves_point : {x | point.degree x = 1} = ∅ := by
  ext x
  simp [point_degree]

/-- Var26, Def. 4.2, degenerate case: no rows, no columns and no leaves, so
`Mult = 1 / 2^0 · det () = 1`. -/
example : pointLabelling.signedMult = 1 := by
  simp [Labelling.signedMult, leaves_point]

/-! ### The theta datum over the tripod -/

/-- The edge `t` of the tripod, as an element of `E(tripod)`. -/
abbrev tripodEdge (t : Fin 3) : E(tripod) :=
  ⟨t, edgeSet_tripod ▸ Set.mem_univ t⟩

/-- The labelling `λ_T` of the tripod: the edge `t` gets the label `t`. -/
def tripodLabel : E(tripod) ≃ Fin 3 where
  toFun t := t.val
  invFun := tripodEdge
  left_inv _ := rfl
  right_inv _ := rfl

/-- The edge of the tripod with label `j` is the edge `j`. -/
theorem tripodLabel_symm_apply (j : Fin 3) : tripodLabel.symm j = tripodEdge j := rfl

/-- An edge of the tripod meets the leaf `s.succ` exactly when it is the edge `s`. -/
theorem tripod_inc_succ {t : E(tripod)} {s : Fin 3} :
    tripod.Inc t.val s.succ ↔ t = tripodEdge s := by
  rw [tripod_inc, Subtype.ext_iff]
  simp only [Fin.succ_ne_zero, false_or, Fin.succ_inj]
  exact eq_comm

/-- The edge of `W/∼` above the edge `t` of the tripod on sheet `i`. -/
abbrev thetaEdge (t : Fin 3) (i : Fin 2) : Σ s : E(tripod), Quotient (thetaDatum.edgeRel s) :=
  ⟨tripodEdge t, Quotient.mk _ i⟩

/-- Above an edge nothing is glued: the classes of `∼_t = ⊥` are singletons. -/
theorem mk_edgeRel_injective (t : E(tripod)) :
    Function.Injective (Quotient.mk (thetaDatum.edgeRel t)) := fun i j h ↦ by
  have h' : (⊥ : Setoid (Fin 2)) i j := Quotient.exact h
  rwa [Setoid.bot_def] at h'

/-- Every edge of `W/∼` has index 1. -/
theorem theta_edgeIndex (e : E(thetaDatum.graph)) :
    thetaDatum.toDTMorphism.edgeIndex e = 1 := by
  obtain ⟨⟨t, b⟩, he⟩ := e
  obtain ⟨j, rfl⟩ := Quotient.exists_rep b
  change {i | Quotient.mk (thetaDatum.edgeRel t) i = Quotient.mk _ j}.ncard = 1
  have : {i | Quotient.mk (thetaDatum.edgeRel t) i = Quotient.mk _ j} = {j} := by
    ext i
    exact ⟨fun h ↦ mk_edgeRel_injective t h, fun h ↦ h ▸ rfl⟩
  rw [this, Set.ncard_singleton]

/-- `φ_M` sends an edge `⟨t, b⟩` of `W/∼` to `t`. -/
theorem theta_edgeMap (e : E(thetaDatum.graph)) :
    thetaDatum.toDTMorphism.edgeMap e = e.val.1 := rfl

/-- The vertices of `W/∼` above the centre of the tripod are trivalent. -/
theorem theta_degree_centre (i : Fin 2) :
    thetaDatum.graph.degree ⟨⟨0, Set.mem_univ _⟩, Quotient.mk _ i⟩ = 3 := by
  rw [degree_graph_mk]
  change ∑ᶠ (t : E(tripod)) (_ : tripod.Inc t.val 0),
    (Quotient.mk (thetaDatum.edgeRel t) '' {j | thetaV 0 i j}).ncard = 3
  have hA : {j | thetaV 0 i j} = {i} := by
    ext j
    simp [thetaV_apply, eq_comm]
  rw [hA]
  exact tripod_rhSum_zero fun _ ↦ by simp

/-- The vertex of `W/∼` above a leaf of the tripod is divalent. -/
theorem theta_degree_leaf (s : Fin 3) (i : Fin 2) :
    thetaDatum.graph.degree ⟨⟨s.succ, Set.mem_univ _⟩, Quotient.mk _ i⟩ = 2 := by
  classical
  rw [degree_graph_mk]
  change ∑ᶠ (t : E(tripod)) (_ : tripod.Inc t.val s.succ),
    (Quotient.mk (thetaDatum.edgeRel t) '' {j | thetaV s.succ i j}).ncard = 2
  have hA : {j | thetaV s.succ i j} = Set.univ := by
    ext j
    simp [thetaV_apply, Fin.succ_ne_zero]
  have h2 (t : E(tripod)) : (Quotient.mk (thetaDatum.edgeRel t) '' Set.univ).ncard = 2 := by
    rw [Set.ncard_image_of_injective _ (mk_edgeRel_injective t), Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hA, finsum_eq_single _ (tripodEdge s) fun t ht ↦ ?_]
  · rw [finsum_eq_if, ite_eq_left (tripod_inc_succ.mpr rfl), h2]
  · rw [finsum_eq_if, ite_eq_right (fun h ↦ ht (tripod_inc_succ.mp h))]

/-- Every vertex of `W/∼` has valency at least 2. -/
theorem two_le_theta_degree (x : Σ v : V(tripod), Quotient (thetaDatum.vertexRel v)) :
    2 ≤ thetaDatum.graph.degree x := by
  obtain ⟨⟨v, hv⟩, a⟩ := x
  obtain ⟨i, rfl⟩ := Quotient.exists_rep a
  by_cases h : v = 0
  · subst h
    exact (theta_degree_centre i).symm ▸ by decide
  · obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.mpr h
    exact (theta_degree_leaf s i).ge

/-- `W/∼` has no dangling part: all its valencies are at least 2. -/
theorem theta_deleteDangling : thetaDatum.graph.deleteDangling = thetaDatum.graph :=
  deleteDangling_eq_self thetaDatum.connected_graph fun x _ ↦ two_le_theta_degree x

/-- Two edges of `W/∼` meet at a divalent vertex exactly when they lie above the same edge of the
tripod: the divalent vertices are those above the leaves. -/
theorem theta_chainStep_iff {e f : Σ t : E(tripod), Quotient (thetaDatum.edgeRel t)} :
    ChainStep thetaDatum.graph e f ↔ e.1 = f.1 := by
  simp only [ChainStep, theta_deleteDangling]
  constructor
  · rintro ⟨⟨⟨v, hv⟩, a⟩, h2, he, hf⟩
    obtain ⟨i, rfl⟩ := Quotient.exists_rep a
    have hv0 : v ≠ 0 := by
      rintro rfl
      rw [theta_degree_centre] at h2
      exact absurd h2 (by decide)
    obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.mpr hv0
    have he' := tripod_inc_succ.mp (thetaDatum.graph_inc.mp he).1
    have hf' := tripod_inc_succ.mp (thetaDatum.graph_inc.mp hf).1
    exact he'.trans hf'.symm
  · intro h
    obtain ⟨t, b⟩ := e
    obtain ⟨u, c⟩ := f
    dsimp only at h
    subst h
    obtain ⟨i, rfl⟩ := Quotient.exists_rep b
    obtain ⟨j, rfl⟩ := Quotient.exists_rep c
    have hglue (k : Fin 2) : Quotient.mk (thetaDatum.vertexRel ⟨t.val.succ, Set.mem_univ _⟩) k =
        Quotient.mk _ 0 := Quotient.sound (thetaV_apply.mpr (Or.inl (Fin.succ_ne_zero _)))
    have hinc : tripod.Inc t.val t.val.succ := tripod_inc.mpr (Or.inr rfl)
    refine ⟨⟨⟨t.val.succ, Set.mem_univ _⟩, Quotient.mk _ 0⟩, theta_degree_leaf _ _,
      thetaDatum.graph_inc.mpr ⟨hinc, i, rfl, hglue i⟩,
      thetaDatum.graph_inc.mpr ⟨hinc, j, rfl, hglue j⟩⟩

/-- The chains of `W/∼` are the classes of "above the same edge of the tripod". -/
theorem theta_eqvGen_chainStep_iff {e f : Σ t : E(tripod), Quotient (thetaDatum.edgeRel t)} :
    Relation.EqvGen (ChainStep thetaDatum.graph) e f ↔ e.1 = f.1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ .rel _ _ (theta_chainStep_iff.mpr h)⟩
  induction h with
  | rel _ _ h => exact theta_chainStep_iff.mp h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The chain of an edge of `W/∼` is the set of the two edges above its edge of the tripod. -/
theorem theta_chain (e : Σ t : E(tripod), Quotient (thetaDatum.edgeRel t)) :
    chain thetaDatum.graph e = {f | f.1 = e.1} := by
  ext f
  simp only [chain, theta_deleteDangling, edgeSet_graph, Set.mem_univ, true_and,
    theta_eqvGen_chainStep_iff, Set.mem_ofPred_eq]
  exact eq_comm

/-- The quotient of `[2]` by `∼_x` has two classes above the centre and one above a leaf. -/
theorem card_quotient_thetaV (x : Fin 4) :
    Nat.card (Quotient (thetaV x)) = if x = 0 then 2 else 1 := by
  split_ifs with hx
  · subst hx
    rw [← Nat.card_eq_of_bijective (Quotient.mk (thetaV 0))
      ⟨fun i j h ↦ ?_, Quotient.mk_surjective⟩, Nat.card_eq_fintype_card, Fintype.card_fin]
    have h' : thetaV 0 i j := Quotient.exact h
    exact (thetaV_apply.mp h').resolve_left (by simp)
  · have : Subsingleton (Quotient (thetaV x)) :=
      ⟨fun a b ↦ Quotient.inductionOn₂ a b fun i j ↦ Quotient.sound (thetaV_apply.mpr (Or.inl hx))⟩
    have : Nonempty (Quotient (thetaV x)) := ⟨Quotient.mk _ 0⟩
    exact Nat.card_unique

/-- `W/∼` has six edges: two above each edge of the tripod. -/
theorem theta_ncard_edgeSet : E(thetaDatum.graph).ncard = 6 := by
  classical
  have := Fintype.ofFinite E(tripod)
  rw [edgeSet_graph, Set.ncard_univ, Nat.card_sigma]
  have h2 (t : E(tripod)) : Nat.card (Quotient (thetaDatum.edgeRel t)) = 2 := by
    rw [← Nat.card_eq_of_bijective _ ⟨mk_edgeRel_injective t, Quotient.mk_surjective⟩,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [Finset.sum_congr rfl fun t _ ↦ h2 t, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, edgeSet_tripod, Set.ncard_univ]
  simp

/-- `W/∼` has five vertices: two above the centre and one above each leaf. -/
theorem theta_ncard_vertexSet : V(thetaDatum.graph).ncard = 5 := by
  have e : (Σ v : V(tripod), Quotient (thetaDatum.vertexRel v)) ≃
      Σ x : Fin 4, Quotient (thetaV x) :=
    Equiv.sigmaCongrLeft (β := fun x : Fin 4 ↦ Quotient (thetaV x)) (Equiv.Set.univ (Fin 4))
  rw [vertexSet_graph, Set.ncard_univ, Nat.card_congr e, Nat.card_sigma]
  simp [Fin.sum_univ_four, card_quotient_thetaV]

/-- `W/∼` has genus `6 - 5 + 1 = 2`. -/
theorem theta_genus : thetaDatum.graph.genus = 2 := by
  rw [genus_def, theta_ncard_edgeSet, theta_ncard_vertexSet]
  norm_num

/-- The chain above the edge `t` of the tripod is an edge of `H`. -/
theorem theta_chain_mem (t : Fin 3) :
    chain thetaDatum.graph (thetaEdge t 0) ∈ E(combinatorialType thetaDatum.graph) :=
  chain_mem_edgeSet_combinatorialType thetaDatum.connected_graph (by rw [theta_genus])
    (by rw [theta_deleteDangling]; simp)

/-- The edge of `H` above the edge `t` of the tripod. -/
def thetaChain (t : Fin 3) : E(combinatorialType thetaDatum.graph) :=
  ⟨_, theta_chain_mem t⟩

/-- `H` has exactly the three edges `thetaChain t`. -/
theorem thetaChain_bijective : Function.Bijective thetaChain := by
  constructor
  · intro s s' h
    have hm : thetaEdge s 0 ∈ chain thetaDatum.graph (thetaEdge s' 0) := by
      have h' : chain thetaDatum.graph (thetaEdge s 0) = chain thetaDatum.graph (thetaEdge s' 0) :=
        congrArg Subtype.val h
      rw [← h']
      exact mem_chain_self (by rw [theta_deleteDangling]; simp)
    rw [theta_chain] at hm
    exact congrArg Subtype.val hm
  · intro h
    obtain ⟨e, -, he⟩ := exists_eq_chain_of_mem_edgeSet h.prop
    refine ⟨e.1.val, Subtype.ext ?_⟩
    simp only [thetaChain, he, theta_chain]

/-- `H` has three edges. -/
example : Nat.card E(combinatorialType thetaDatum.graph) = 3 := by
  rw [← Nat.card_eq_of_bijective _ thetaChain_bijective, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- DV19, §2.4: the entry of `A_M` at the chain above `s` and the edge `t` is `2` if `t = s`
(two edges of index 1) and `0` otherwise. -/
theorem theta_edgeLengthMatrixRat (s : Fin 3) (t : E(tripod)) :
    thetaDatum.toDTMorphism.edgeLengthMatrixRat (thetaChain s) t =
      if t = tripodEdge s then 2 else 0 := by
  classical
  simp only [DTMorphism.edgeLengthMatrixRat, thetaChain, theta_chain, theta_edgeIndex,
    theta_edgeMap, Nat.cast_one, div_one, Set.mem_ofPred_eq]
  split_ifs with ht
  · subst ht
    simp only [and_self]
    set g : Fin 2 → E(thetaDatum.graph) := fun i ↦ ⟨thetaEdge s i, by simp⟩ with hg
    have hginj : Function.Injective g := fun i j h ↦
      mk_edgeRel_injective _ (eq_of_heq (Sigma.ext_iff.mp (Subtype.ext_iff.mp h)).2)
    rw [finsum_cond_eq_sum_of_cond_iff _ (t := Finset.univ.image g) fun {e} _ ↦ ?_]
    · rw [Finset.sum_const, Finset.card_image_of_injective _ hginj, Finset.card_univ,
        Fintype.card_fin]
      norm_num
    · obtain ⟨⟨u, b⟩, he⟩ := e
      obtain ⟨i, rfl⟩ := Quotient.exists_rep b
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl : u = tripodEdge s)
        exact ⟨i, rfl⟩
      · rintro ⟨j, hj⟩
        exact (congrArg (fun e : E(thetaDatum.graph) ↦ e.val.1) hj).symm
  · refine (finsum_congr fun e ↦ ?_).trans finsum_zero
    rw [finsum_eq_if, ite_eq_right]
    rintro ⟨h₁, h₂⟩
    exact ht (h₂.symm.trans h₁)

/-- The labelling of `thetaDatum` that gives the edge `t` of the tripod and the chain above it
the label `t`. -/
noncomputable def thetaLabelling : thetaDatum.Labelling 3 3 where
  tree := tripodLabel
  source := (Equiv.ofBijective thetaChain thetaChain_bijective).symm

/-- In `thetaLabelling`, `A_M = 2 · I₃` over `ℚ`. -/
theorem thetaLabelling_matrixRat : thetaLabelling.matrixRat = Matrix.diagonal fun _ ↦ 2 := by
  ext i j
  rw [Labelling.matrixRat, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply]
  simp only [thetaLabelling, Equiv.symm_symm, Equiv.ofBijective_apply, tripodLabel_symm_apply,
    theta_edgeLengthMatrixRat, Subtype.ext_iff, eq_comm]

/-- An entry on the diagonal. -/
example : thetaLabelling.matrixRat 0 0 = 2 := by
  rw [thetaLabelling_matrixRat, Matrix.diagonal_apply_eq]

/-- An entry off the diagonal: the chain above the edge `0` does not cross the edge `1`. -/
example : thetaLabelling.matrixRat 0 1 = 0 := by
  rw [thetaLabelling_matrixRat, Matrix.diagonal_apply_ne _ (by decide)]

/-- Var26, Def. 4.2: every row of `2 · I₃` has least common denominator 1. -/
theorem thetaLabelling_rowDen (i : Fin 3) : thetaLabelling.rowDen i = 1 := by
  have h (j : Fin 3) : (thetaLabelling.matrixRat i j).den = 1 := by
    rw [thetaLabelling_matrixRat, Matrix.diagonal_apply]
    split_ifs <;> rfl
  exact Nat.dvd_one.mp (Finset.lcm_dvd_iff.mpr fun j _ ↦ by rw [h j])

/-- In `thetaLabelling`, `A_M = 2 · I₃` over `ℝ`. -/
theorem thetaLabelling_matrix : thetaLabelling.matrix = Matrix.diagonal fun _ ↦ 2 := by
  rw [Labelling.matrix_eq_map, thetaLabelling_matrixRat, Matrix.diagonal_map (by simp)]
  simp

/-- The tripod has three leaves. -/
theorem ncard_leaves_tripod : {x | tripod.degree x = 1}.ncard = 3 := by
  have : {x | tripod.degree x = 1} = (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    by_cases hx : x = 0
    · subst hx
      rw [tripod_degree_zero]
      decide
    · obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.mpr hx
      rw [tripod_degree_succ]
      fin_cases s <;> decide
  rw [this, Set.ncard_coe_finset]
  rfl

/-- Var26, Def. 4.2 on the theta datum: `D = 1`, `l(T) = 3` and `det A = det (2 · I₃) = 8`, so
`Mult = 1 / 2^3 · 8 = 1`. -/
theorem thetaLabelling_signedMult : thetaLabelling.signedMult = 1 := by
  rw [Labelling.signedMult, thetaLabelling_matrix, Matrix.det_diagonal, ncard_leaves_tripod]
  simp [thetaLabelling_rowDen]

/-! ### The sign depends on the labelling (Var26, Rem. 4.4) -/

/-- `thetaLabelling` with the labels of the chains above the edges `0` and `1` swapped. -/
noncomputable def thetaLabellingSwap : thetaDatum.Labelling 3 3 where
  tree := tripodLabel
  source := thetaLabelling.source.trans (Equiv.swap 0 1)

/-- Swapping two labels of `H` swaps two rows of `A_M`. -/
theorem thetaLabellingSwap_matrixRat :
    thetaLabellingSwap.matrixRat = thetaLabelling.matrixRat.submatrix (Equiv.swap 0 1) id := by
  ext i j
  rw [Matrix.submatrix_apply, Labelling.matrixRat, Labelling.matrixRat, Matrix.reindex_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.submatrix_apply]
  rfl

/-- Var26, Rem. 4.4: swapping two rows changes the sign, `Mult = -1`. -/
example : thetaLabellingSwap.signedMult = -1 := by
  have hR : thetaLabellingSwap.matrixRat = (Matrix.diagonal fun _ ↦ (2 : ℚ)).submatrix
      (Equiv.swap 0 1) id := by
    rw [thetaLabellingSwap_matrixRat, thetaLabelling_matrixRat]
  have hden (i : Fin 3) : thetaLabellingSwap.rowDen i = 1 := by
    have h (j : Fin 3) : (thetaLabellingSwap.matrixRat i j).den = 1 := by
      rw [hR, Matrix.submatrix_apply, Matrix.diagonal_apply]
      split_ifs <;> rfl
    exact Nat.dvd_one.mp (Finset.lcm_dvd_iff.mpr fun j _ ↦ by rw [h j])
  have hM : thetaLabellingSwap.matrix = (Matrix.diagonal fun _ ↦ (2 : ℝ)).submatrix
      (Equiv.swap 0 1) id := by
    rw [Labelling.matrix_eq_map, hR, ← Matrix.submatrix_map, Matrix.diagonal_map (by simp)]
    simp
  rw [Labelling.signedMult, hM, Matrix.det_permute, Matrix.det_diagonal, ncard_leaves_tripod,
    Equiv.Perm.sign_swap (by decide)]
  simp [hden]

end DV19.MultSanity
