/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.GenusTwoCount
public import DV19.ForMathlib.MeasureTheory.SimplicialCone
public import DV19.ForMathlib.Graph.EdgeAut

/-!
# The volume identity per type (Var26, Lemma 6.1)

Var26, Lemma 6.1: for a
connected trivalent graph `H` of genus `g = 2n`, `∑_c |Mult c| · n_c · |det A_c| / ∏_j s_j(A_c) =
C_n`, summed over the chambers `c` of type `H`, where `s_j(A_c)` is the `j`-th column sum of the
edge-length matrix and `n_c` the number of labelled versions of `c`.

We integrate the fibre count `f(y) = ∑_{(c, [β])} |Mult c| 1_{K_{c,β}}(y)` against
`e^{-⟨1, y⟩} dy` over the orthant. The labelled chambers `(c, [β])` are the marked classes
(`DV19.MarkedClass`), their cones `K_{c,β}` are `DV19.MarkedClass.cone`, and `f` is
`DV19.markedCount`. So the identity rests on Theorem 1 in the marked form
(`DV19.markedCount_eq_catalan_of_one_le`), off the finitely many hyperplanes of
`DV19.IsGeneral`.

* `DV19.volume_setOf_not_isGeneral`, `DV19.ae_markedCount_eq_catalan`: `f = C_n` almost
  everywhere on the orthant.
* `DV19.sum_absMult_mul_weight_eq_catalan`: the identity summed over the marked classes, each with
  weight `|det A| / ∏ s_j` (`DV19.MarkedClass.weight`;
  `Matrix.integral_exp_neg_sum_image_mulVec`).
* `DV19.Chamber.card_markedClass_mul_card_edgeAut`: a chamber `c` has `n_c` marked classes,
  `n_c · |Aut_E(φ_c)| = |Aut_E(H)|`.
* `DV19.sum_chamber_eq_catalan`: the lemma as written, over the chambers.
-/

@[expose] public section

open Graph MeasureTheory

namespace DV19

/-! ### The automorphisms of a gluing datum, acting on `E(H(M))` -/

namespace GluingDatum

variable {α' β' : Type*} {T : Graph α' β'} {d : ℕ}

/-- `Aut_E(φ_M)` (`CompletenessByVolume`, §2): the permutations of the edges of `H(M)` induced by
automorphisms of the gluing datum `M`, which are those of the combinatorial type `φ_M` (DV19,
Lemma 46). `DV19.GluingDatum.autX` records the action on the edges of `T` and of the 2-core
instead. -/
def edgeAut (M : GluingDatum T d) : Subgroup (Equiv.Perm E(combinatorialType M.graph)) where
  carrier := {σ | ∃ ψ : M.Iso M, ψ.typeEdgeEquiv = σ}
  mul_mem' := by
    rintro _ _ ⟨ψ, rfl⟩ ⟨χ, rfl⟩
    exact ⟨χ.trans ψ, Equiv.ext fun h ↦ Iso.typeEdgeEquiv_trans χ ψ h⟩
  one_mem' := ⟨Iso.refl M, Equiv.ext fun h ↦ Iso.typeEdgeEquiv_refl M h⟩
  inv_mem' := by
    rintro _ ⟨ψ, rfl⟩
    refine ⟨ψ.symm, Equiv.ext fun h ↦ ?_⟩
    obtain ⟨h, rfl⟩ := ψ.typeEdgeEquiv.surjective h
    rw [Iso.typeEdgeEquiv_symm_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]

/-- Sanity check: every permutation of the three edges of `H(θ-datum)` comes from an automorphism
of the datum (`DV19.GenusTwo.exists_typeEdgeEquiv_eq_theta`), so its `Aut_E` is all of `S_3`. -/
example : CoreSanity.thetaDatum.edgeAut = ⊤ :=
  eq_top_iff.mpr fun ρ _ ↦
    let ⟨ψ, hψ⟩ := GenusTwo.exists_typeEdgeEquiv_eq_theta ρ
    ⟨ψ, Equiv.ext hψ⟩

/-- Sanity check, degenerate: the identity of a datum gives the identity permutation. -/
example (M : GluingDatum T d) : (1 : Equiv.Perm E(combinatorialType M.graph)) ∈ M.edgeAut :=
  ⟨Iso.refl M, Equiv.ext fun h ↦ Iso.typeEdgeEquiv_refl M h⟩

namespace Iso

variable {α₂ β₂ : Type*} {T₂ : Graph α₂ β₂} {M : GluingDatum T d}
  {M₂ : GluingDatum T₂ d}

/-- The inverse isomorphism acts on the edges of `H` by the inverse bijection. -/
theorem symm_typeEdgeEquiv (ψ : M.Iso M₂) : ψ.symm.typeEdgeEquiv = ψ.typeEdgeEquiv.symm :=
  Equiv.ext fun h ↦ (Equiv.eq_symm_apply _).mpr (typeEdgeEquiv_apply_symm ψ h)

/-- Conjugation by an isomorphism `ψ : M ≅ M₂` carries `Aut_E(φ_M)` into `Aut_E(φ_{M₂})`. -/
theorem permCongr_mem_edgeAut (ψ : M.Iso M₂) {σ : Equiv.Perm E(combinatorialType M.graph)}
    (hσ : σ ∈ M.edgeAut) : ψ.typeEdgeEquiv.permCongr σ ∈ M₂.edgeAut := by
  obtain ⟨χ, rfl⟩ := hσ
  refine ⟨(ψ.symm.trans χ).trans ψ, Equiv.ext fun h ↦ ?_⟩
  rw [typeEdgeEquiv_trans, typeEdgeEquiv_trans, Equiv.permCongr_apply, symm_typeEdgeEquiv]

/-- Isomorphic gluing datums have automorphism groups of the same order on the edges of `H`. -/
theorem card_edgeAut_eq (ψ : M.Iso M₂) : Nat.card M.edgeAut = Nat.card M₂.edgeAut :=
  Nat.card_congr (ψ.typeEdgeEquiv.permCongr.subtypeEquiv fun _ ↦
    ⟨ψ.permCongr_mem_edgeAut, fun h ↦ by
      have := ψ.symm.permCongr_mem_edgeAut h
      rwa [symm_typeEdgeEquiv, ← Equiv.permCongr_symm, Equiv.symm_apply_apply] at this⟩)

end Iso

end GluingDatum

/-! ### The edge-length matrix is nonnegative, with positive column sums -/

namespace GluingDatum.Labelling

variable {α' β' : Type*} {T : Graph α' β'} [T.Loopless] {d : ℕ} {M : GluingDatum T d}

/-- The entries of the edge-length matrix are nonnegative: each is a sum of `1 / m(e)`. -/
theorem matrix_nonneg {m n : ℕ} (L : M.Labelling m n) (i : Fin m) (j : Fin n) :
    0 ≤ L.matrix i j := by
  simp only [matrix, Matrix.reindex_apply, Matrix.submatrix_apply, DTMorphism.edgeLengthMatrix]
  exact finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _)

/-- For `M ∈ 𝔽𝔻_g` every column of the edge-length matrix has a positive sum: the entries are
nonnegative and no column vanishes, since `det A_M ≠ 0` (Lemma 35). -/
theorem sum_matrix_pos [Fintype E(T)] {g : ℤ} {m : ℕ} (L : M.Labelling m m) (hM : M.IsFD g)
    (j : Fin m) : 0 < ∑ i, L.matrix i j := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ L.matrix_nonneg i j) fun h0 ↦ ?_
  rw [eq_comm, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ L.matrix_nonneg i j] at h0
  exact L.det_matrix_ne_zero hM
    (Matrix.det_eq_zero_of_column_eq_zero j fun i ↦ h0 i (Finset.mem_univ i))

/-- Two labellings of one datum have the same edge-length matrix up to permuting rows and
columns. -/
theorem matrix_eq_submatrix {m n : ℕ} (L L' : M.Labelling m n) :
    L'.matrix = L.matrix.submatrix (L'.source.symm.trans L.source) (L'.tree.symm.trans L.tree) := by
  ext i j
  simp [matrix, Matrix.reindex_apply, Matrix.submatrix_apply]

end GluingDatum.Labelling

variable {α β : Type*} {H : Graph α β} {n : ℕ}

/-! ### The weight of a marked class -/

namespace MarkedRep

/-- `CompletenessByVolume`, Lemma `lem:cone`: the weight `|det A| / ∏_j s_j(A)` of a marked branch,
where `A` is its edge-length matrix and `s_j(A) = ∑_i A i j` is the total length of `H` over the
`j`-th edge of the tree, per unit length of that edge. -/
noncomputable def weight (P : MarkedRep H n) (lam : E(H) ≃ Fin (6 * n - 3)) : ℝ :=
  |(P.labelling lam).matrix.det| / ∏ j, ∑ i, (P.labelling lam).matrix i j

/-- The weight of a marked branch is positive: `det A ≠ 0` (Lemma 35) and every column sum is
positive. -/
theorem weight_pos (P : MarkedRep H n) (lam : E(H) ≃ Fin (6 * n - 3)) : 0 < P.weight lam :=
  div_pos (abs_pos.mpr ((P.labelling lam).det_matrix_ne_zero P.isFD))
    (Finset.prod_pos fun j _ ↦ (P.labelling lam).sum_matrix_pos P.isFD j)

/-- Sanity check, `CompletenessByVolume` at genus 2: the θ-datum over the tripod has
`A = diag(2, 2, 2)`, so its weight `|det A| / ∏_j s_j` is `8 / 8 = 1`. -/
example : |MultSanity.thetaLabelling.matrix.det| /
    ∏ j, ∑ i, MultSanity.thetaLabelling.matrix i j = 1 := by
  rw [MultSanity.thetaLabelling_matrix]
  simp [Matrix.det_diagonal, Matrix.diagonal_apply]

/-- `CompletenessByVolume`, Lemma `lem:cone`: the weight of a marked branch is the integral of
`e^{-⟨1, y⟩}` over its cone. -/
theorem weight_eq_integral (P : MarkedRep H n) (lam : E(H) ≃ Fin (6 * n - 3)) :
    P.weight lam = ∫ y in (P.labelling lam).cone, Real.exp (-∑ i, y i) := by
  have hcone : (P.labelling lam).cone = (P.labelling lam).matrix.mulVec '' {x | ∀ j, 0 < x j} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, rfl⟩
  rw [hcone, Matrix.integral_exp_neg_sum_image_mulVec _
    ((P.labelling lam).sum_matrix_pos P.isFD)]
  rfl

/-- Equivalent marked branches have the same weight. -/
theorem Equiv.weight_eq {P Q : MarkedRep H n} (h : P.Equiv Q) (lam : E(H) ≃ Fin (6 * n - 3)) :
    P.weight lam = Q.weight lam := by
  rw [P.weight_eq_integral, Q.weight_eq_integral, h.cone_eq lam]

end MarkedRep

/-- The weight `|det A| / ∏_j s_j(A)` of a marked class (`DV19.MarkedRep.weight`). -/
noncomputable def MarkedClass.weight (lam : E(H) ≃ Fin (6 * n - 3)) (P : MarkedClass H n) : ℝ :=
  Quotient.lift (fun P : MarkedRep H n ↦ P.weight lam) (fun _ _ h ↦ MarkedRep.Equiv.weight_eq h lam)
    P

/-- The weight of a marked class is the integral of `e^{-⟨1, y⟩}` over its cone. -/
theorem MarkedClass.weight_eq_integral (lam : E(H) ≃ Fin (6 * n - 3)) (c : MarkedClass H n) :
    c.weight lam = ∫ y in c.cone lam, Real.exp (-∑ i, y i) :=
  Quotient.inductionOn c fun P ↦ P.weight_eq_integral lam

/-! ### The marked form of the identity -/

/-- `CompletenessByVolume`, Lemma `lem:fibre` (measure zero): the points of the open orthant that
are not general (`DV19.IsGeneral`) form a Lebesgue null set. They lie on finitely many hyperplanes
`(A_P⁻¹ y)_j = 0`. -/
theorem volume_setOf_not_isGeneral (H : Graph α β) [Finite V(H)] [Finite E(H)] (n : ℕ)
    (lam : E(H) ≃ Fin (6 * n - 3)) :
    volume {y : Fin (6 * n - 3) → ℝ | (∀ i, 0 < y i) ∧ ¬ IsGeneral H n lam y} = 0 := by
  refine measure_mono_null (t := ⋃ (P : MarkedRep H n) (j : Fin (6 * n - 3)),
    (LinearMap.ker (P.wall lam j) : Set (Fin (6 * n - 3) → ℝ))) ?_ ?_
  · rintro y ⟨hpos, hng⟩
    simp only [IsGeneral, not_and, not_forall, not_not] at hng
    obtain ⟨P, j, hPj⟩ := hng hpos
    exact Set.mem_iUnion₂.mpr ⟨P, j, hPj⟩
  · refine measure_iUnion_null fun P ↦ measure_iUnion_null fun j ↦ ?_
    exact Measure.addHaar_submodule volume _ fun htop ↦
      P.wall_ne_zero lam j (LinearMap.ker_eq_top.mp htop)

/-- `CompletenessByVolume`, Lemma `lem:fibre` and the degree theorem, in the marked form: the fibre
function `f = DV19.markedCount` is `C_n` at almost every point of the open orthant. -/
theorem ae_markedCount_eq_catalan {α β : Type} (H : Graph α β) [Finite V(H)] [Finite E(H)]
    (hH : H.Connected) (h3 : ∀ x ∈ V(H), H.degree x = 3) (hn : 1 ≤ n) (hg : H.genus = 2 * n)
    (lam : E(H) ≃ Fin (6 * n - 3)) :
    ∀ᵐ y ∂(volume.restrict {y : Fin (6 * n - 3) → ℝ | ∀ i, 0 < y i}),
      markedCount H n lam y = catalan n := by
  rw [ae_restrict_iff' isOpen_setOf_forall_pos.measurableSet, ae_iff]
  refine measure_mono_null (fun y hy ↦ ?_) (volume_setOf_not_isGeneral H n lam)
  simp only [Set.mem_ofPred_eq, Classical.not_imp] at hy
  exact ⟨hy.1, fun hgen ↦ hy.2 (markedCount_eq_catalan_of_one_le H hH h3 hn hg lam hgen)⟩

/-- Var26, Lemma 6.1, over the labelled chambers: summed
over the marked classes `c` of `H`, `|Mult c| · |det A_c| / ∏_j s_j(A_c) = C_n`. -/
theorem sum_absMult_mul_weight_eq_catalan {α β : Type} (H : Graph α β) [Finite V(H)] [Finite E(H)]
    (hH : H.Connected) (h3 : ∀ x ∈ V(H), H.degree x = 3) (hn : 1 ≤ n) (hg : H.genus = 2 * n)
    (lam : E(H) ≃ Fin (6 * n - 3)) :
    ∑ᶠ c : MarkedClass H n, c.absMult lam * c.weight lam = catalan n := by
  classical
  have : Fintype (MarkedClass H n) := Fintype.ofFinite _
  have hKm : MeasurableSet {y : Fin (6 * n - 3) → ℝ | ∀ i, 0 < y i} :=
    isOpen_setOf_forall_pos.measurableSet
  have hw1 : ∫ y in {y : Fin (6 * n - 3) → ℝ | ∀ i, 0 < y i}, Real.exp (-∑ i, y i) = 1 :=
    Matrix.integral_exp_neg_sum_orthant
  have hwint : IntegrableOn (fun y : Fin (6 * n - 3) → ℝ ↦ Real.exp (-∑ i, y i))
      {y | ∀ i, 0 < y i} :=
    Integrable.of_integral_ne_zero (by rw [hw1]; exact one_ne_zero)
  have hconem : ∀ c : MarkedClass H n, MeasurableSet (c.cone lam) := fun c ↦
    (MarkedClass.isOpen_cone lam c).measurableSet
  have hcone : ∀ c : MarkedClass H n, c.cone lam ⊆ {y | ∀ i, 0 < y i} := fun c ↦
    Quotient.inductionOn c fun P _ hy i ↦ (P.labelling lam).pos_of_mem_cone hy i
  have hpt : ∀ y, markedCount H n lam y * Real.exp (-∑ i, y i) =
      ∑ c : MarkedClass H n,
        (c.cone lam).indicator (fun y ↦ c.absMult lam * Real.exp (-∑ i, y i)) y := by
    intro y
    rw [markedCount, finsum_eq_sum_of_fintype, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hy : y ∈ c.cone lam <;> simp [hy]
  have h1 : ∫ y in {y : Fin (6 * n - 3) → ℝ | ∀ i, 0 < y i},
      markedCount H n lam y * Real.exp (-∑ i, y i) = catalan n := by
    rw [integral_congr_ae (g := fun y ↦ (catalan n : ℝ) * Real.exp (-∑ i, y i))
      ((ae_markedCount_eq_catalan H hH h3 hn hg lam).mono fun y hy ↦ by simp only [hy]),
      integral_const_mul, hw1, mul_one]
  rw [← h1, finsum_eq_sum_of_fintype]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun c _ ↦ (hwint.const_mul _).indicator (hconem c)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [integral_indicator (hconem c), Measure.restrict_restrict (hconem c),
    Set.inter_eq_left.mpr (hcone c), integral_const_mul, MarkedClass.weight_eq_integral]

/-! ### Chambers -/

namespace MarkedRep

/-- Two marked branches lie in the same *chamber* when their gluing datums are isomorphic, the
markings forgotten. -/
def SameChamber (P Q : MarkedRep H n) : Prop :=
  Nonempty (P.datum.Iso Q.datum)

variable (H n) in
/-- Lying in the same chamber is an equivalence (a `def`: `DV19.MarkedRep.setoid` is the
instance). -/
def chamberSetoid : Setoid (MarkedRep H n) where
  r := SameChamber
  iseqv := ⟨fun P ↦ ⟨GluingDatum.Iso.refl P.datum⟩, fun ⟨ψ⟩ ↦ ⟨ψ.symm⟩,
    fun ⟨ψ⟩ ⟨χ⟩ ↦ ⟨ψ.trans χ⟩⟩

/-- The labelling of `Q` whose row labels are carried from `P` along `ψ : P.datum ≅ Q.datum`. -/
private noncomputable def carriedLabelling {P Q : MarkedRep H n} (ψ : P.datum.Iso Q.datum)
    (lam : E(H) ≃ Fin (6 * n - 3)) : Q.datum.Labelling (6 * n - 3) (6 * n - 3) :=
  ⟨(Q.labelling lam).tree, ψ.typeEdgeEquiv.symm.trans (P.labelling lam).source⟩

private theorem carriedLabelling_source {P Q : MarkedRep H n} (ψ : P.datum.Iso Q.datum)
    (lam : E(H) ≃ Fin (6 * n - 3)) (h : E(combinatorialType P.datum.graph)) :
    (carriedLabelling ψ lam).source (ψ.typeEdgeEquiv h) = (P.labelling lam).source h := by
  simp [carriedLabelling]

/-- Marked branches in the same chamber have the same `|Mult|`. -/
theorem SameChamber.abs_signedMult_eq {P Q : MarkedRep H n} (h : P.SameChamber Q)
    (lam : E(H) ≃ Fin (6 * n - 3)) :
    |(P.labelling lam).signedMult| = |(Q.labelling lam).signedMult| := by
  obtain ⟨ψ⟩ := h
  rw [GluingDatum.Labelling.abs_signedMult_eq_of_iso ψ (carriedLabelling_source ψ lam),
    GluingDatum.Labelling.abs_signedMult_eq]

/-- Marked branches in the same chamber have the same weight. -/
theorem SameChamber.weight_eq {P Q : MarkedRep H n} (h : P.SameChamber Q)
    (lam : E(H) ≃ Fin (6 * n - 3)) : P.weight lam = Q.weight lam := by
  classical
  obtain ⟨ψ⟩ := h
  have h1 := GluingDatum.Labelling.matrix_eq_submatrix_of_iso ψ (carriedLabelling_source ψ lam)
  have h2 := GluingDatum.Labelling.matrix_eq_submatrix (carriedLabelling ψ lam) (Q.labelling lam)
  unfold weight
  rw [h1, h2]
  exact (Matrix.abs_det_div_prod_sum_submatrix _ (_root_.Equiv.refl _) _).trans
    (Matrix.abs_det_div_prod_sum_submatrix _ _ _).symm

/-- Marked branches in the same chamber have automorphism groups of the same order. -/
theorem SameChamber.card_edgeAut_eq {P Q : MarkedRep H n} (h : P.SameChamber Q) :
    Nat.card P.datum.edgeAut = Nat.card Q.datum.edgeAut :=
  h.elim fun ψ ↦ ψ.card_edgeAut_eq

/-- The marked branch `P` with its marking replaced by `κ`. -/
def withMarking (P : MarkedRep H n) (κ : H.Iso (combinatorialType P.datum.graph)) :
    MarkedRep H n :=
  { P with marking := κ }

/-- Sanity check: remarking a branch with its own marking changes nothing. -/
example (P : MarkedRep H n) : P.withMarking P.marking = P := rfl

/-- Two markings of one datum give equivalent marked branches exactly when they differ on the
edges by an element of `Aut_E(φ_M)`. -/
theorem withMarking_equiv_iff (P : MarkedRep H n)
    (κ κ' : H.Iso (combinatorialType P.datum.graph)) :
    (P.withMarking κ).Equiv (P.withMarking κ') ↔
      κ.edgeEquiv.symm.trans κ'.edgeEquiv ∈ P.datum.edgeAut := by
  constructor
  · rintro ⟨ψ, hψ⟩
    refine ⟨ψ, Equiv.ext fun y ↦ ?_⟩
    obtain ⟨x, rfl⟩ := κ.edgeEquiv.surjective y
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact hψ x
  · rintro ⟨ψ, hψ⟩
    refine ⟨ψ, fun x ↦ ?_⟩
    change ψ.typeEdgeEquiv (κ.edgeEquiv x) = κ'.edgeEquiv x
    rw [hψ, Equiv.trans_apply, Equiv.symm_apply_apply]

/-- A marked branch whose datum is isomorphic to that of `R` is equivalent to `R` with another
marking (`DV19.GluingDatum.Iso.exists_marking`). -/
theorem exists_equiv_withMarking (P R : MarkedRep H n) (ψ : P.datum.Iso R.datum) :
    ∃ κ, P.Equiv (R.withMarking κ) := by
  obtain ⟨κ, hκ⟩ := ψ.exists_marking P.isFD.two_le_genus P.marking
  exact ⟨κ, ψ, hκ⟩

end MarkedRep

variable (H n) in
/-- `CompletenessByVolume`, §1: the *chambers of type `H`*, the full-dimensional combinatorial
types of tropical morphisms of degree `n + 1` to trees whose source has stable model `H`, up to
isomorphism. Each is the type of a marked branch (`DV19.GluingDatum.IsFD.exists_markedRep_equiv`,
with DV19, Lemma 46), so they are the marked branches up to isomorphism of their datums. -/
def Chamber : Type _ := Quotient (MarkedRep.chamberSetoid H n)

/-- Sanity check, degenerate: there are no chambers for `n = 0`, since a full-dimensional datum
has genus at least `2`. -/
example (c : Chamber H 0) : False := by
  obtain ⟨P, -⟩ := Quot.exists_rep c
  have h1 := P.isFD.two_le_genus
  have h2 := P.isFD.2.2
  simp only [mul_zero, Nat.cast_zero] at h2
  omega

/-- Sanity check: remarking a branch keeps it in its chamber. -/
example (P : MarkedRep H n) (κ : H.Iso (combinatorialType P.datum.graph)) :
    P.SameChamber (P.withMarking κ) :=
  ⟨GluingDatum.Iso.refl P.datum⟩

/-- The chamber of a marked class: forget the marking. -/
def MarkedClass.chamber (c : MarkedClass H n) : Chamber H n :=
  Quotient.lift (fun P : MarkedRep H n ↦ (Quot.mk _ P : Chamber H n))
    (fun P Q (h : P.Equiv Q) ↦ Quot.sound (h.elim fun ψ _ ↦ ⟨ψ⟩)) c

namespace Chamber

/-- `|Mult c|` of a chamber (Var26, Def. 4.2); it does not depend on the labels. -/
noncomputable def absMult (lam : E(H) ≃ Fin (6 * n - 3)) (c : Chamber H n) : ℝ :=
  Quotient.lift (s := MarkedRep.chamberSetoid H n)
    (fun P : MarkedRep H n ↦ |(P.labelling lam).signedMult|)
    (fun _ _ (h : MarkedRep.SameChamber _ _) ↦ h.abs_signedMult_eq lam) c

/-- The weight `|det A_c| / ∏_j s_j(A_c)` of a chamber; it does not depend on the labels. -/
noncomputable def weight (lam : E(H) ≃ Fin (6 * n - 3)) (c : Chamber H n) : ℝ :=
  Quotient.lift (s := MarkedRep.chamberSetoid H n)
    (fun P : MarkedRep H n ↦ P.weight lam)
    (fun _ _ (h : MarkedRep.SameChamber _ _) ↦ h.weight_eq lam) c

/-- `|Aut_E(φ_c)|`, the order of `DV19.GluingDatum.edgeAut` of a chamber's datum. -/
noncomputable def cardEdgeAut (c : Chamber H n) : ℕ :=
  Quotient.lift (s := MarkedRep.chamberSetoid H n)
    (fun P : MarkedRep H n ↦ Nat.card P.datum.edgeAut)
    (fun _ _ (h : MarkedRep.SameChamber _ _) ↦ h.card_edgeAut_eq) c

/-- `CompletenessByVolume`, (eq:nc): a chamber `c` of type `H` has `n_c` labelled versions (marked
classes), `n_c · |Aut_E(φ_c)| = |Aut_E(H)|`. The markings of `c` form an `Aut_E(H)`-torsor on
which `Aut_E(φ_c)` acts freely. -/
theorem card_markedClass_mul_card_edgeAut (H : Graph α β) [Finite V(H)] [Finite E(H)]
    (c : Chamber H n) :
    Nat.card {P : MarkedClass H n // P.chamber = c} * c.cardEdgeAut = Nat.card H.edgeAut := by
  classical
  obtain ⟨R, rfl⟩ := Quot.exists_rep c
  change _ * Nat.card R.datum.edgeAut = _
  -- `X`: the edge maps of the markings `H ≅ H(M)` of the datum `M` of `R`
  let X := {f : E(H) ≃ E(combinatorialType R.datum.graph) //
    ∃ κ : H.Iso (combinatorialType R.datum.graph), κ.edgeEquiv = f}
  -- `X` is an `Aut_E(H)`-torsor
  have hXA : Nat.card X = Nat.card H.edgeAut := Nat.card_congr
    { toFun := fun f ↦ ⟨f.val.trans R.marking.edgeEquiv.symm, by
        obtain ⟨κ, hκ⟩ := f.property
        exact ⟨κ.trans R.marking.symm, by
          rw [Graph.Iso.trans_edgeEquiv, Graph.Iso.symm_edgeEquiv, hκ]⟩⟩
      invFun := fun σ ↦ ⟨σ.val.trans R.marking.edgeEquiv, by
        obtain ⟨g, hg⟩ := σ.property
        exact ⟨g.trans R.marking, by rw [Graph.Iso.trans_edgeEquiv, hg]⟩⟩
      left_inv := fun f ↦ Subtype.ext (Equiv.ext fun x ↦ by simp)
      right_inv := fun σ ↦ Subtype.ext (Equiv.ext fun x ↦ by simp) }
  -- the marked class of `R` remarked by `f`
  let q : X → MarkedClass H n := fun f ↦ Quotient.mk _ (R.withMarking f.property.choose)
  have hq_ch : ∀ f, (q f).chamber = Quot.mk _ R := fun _ ↦
    Quot.sound ⟨GluingDatum.Iso.refl R.datum⟩
  have hq_eq : ∀ f f' : X, q f = q f' ↔ f.val.symm.trans f'.val ∈ R.datum.edgeAut := by
    intro f f'
    have h1 := f.property.choose_spec
    have h2 := f'.property.choose_spec
    refine Quotient.eq.trans ((R.withMarking_equiv_iff _ _).trans ?_)
    rw [h1, h2]
  have hq_surj : ∀ P : MarkedClass H n, P.chamber = Quot.mk _ R → ∃ f : X, q f = P := by
    intro P hP
    obtain ⟨Q, rfl⟩ := Quot.exists_rep P
    obtain ⟨ψ⟩ : Q.SameChamber R := Quotient.exact (s := MarkedRep.chamberSetoid H n) hP
    obtain ⟨κ, hκ⟩ := Q.exists_equiv_withMarking R ψ
    have hc := (⟨κ.edgeEquiv, κ, rfl⟩ : X).property.choose_spec
    refine ⟨⟨κ.edgeEquiv, κ, rfl⟩,
      (Quotient.sound ((R.withMarking_equiv_iff _ _).mpr ?_)).trans (Quotient.sound hκ).symm⟩
    rw [hc, Equiv.symm_trans_self]
    exact R.datum.edgeAut.one_mem
  choose s hs using fun P : {P : MarkedClass H n // P.chamber = Quot.mk _ R} ↦
    hq_surj P.val P.property
  -- `Aut_E(φ_M)` acts freely on `X`, with the marked classes over the chamber as orbits
  have hmem : ∀ (P : {P : MarkedClass H n // P.chamber = Quot.mk _ R}) (g : R.datum.edgeAut),
      ∃ κ : H.Iso (combinatorialType R.datum.graph), κ.edgeEquiv = (s P).val.trans g.val := by
    intro P g
    obtain ⟨κ, hκ⟩ := (s P).property
    obtain ⟨χ, hχ⟩ := g.property
    obtain ⟨κ', hκ'⟩ := χ.exists_marking R.isFD.two_le_genus κ
    refine ⟨κ', Equiv.ext fun x ↦ ?_⟩
    rw [Equiv.trans_apply, ← hκ, ← hχ]
    exact (hκ' x).symm
  let t : {P : MarkedClass H n // P.chamber = Quot.mk _ R} → R.datum.edgeAut → X :=
    fun P g ↦ ⟨(s P).val.trans g.val, hmem P g⟩
  have hqt : ∀ P g, q (t P g) = P.val := fun P g ↦
    ((hq_eq (s P) (t P g)).mpr (by
      convert g.property using 1
      exact Equiv.ext fun x ↦ by simp [t])).symm.trans (hs P)
  have hXP : Nat.card X =
      Nat.card {P : MarkedClass H n // P.chamber = Quot.mk _ R} * Nat.card R.datum.edgeAut := by
    rw [← Nat.card_prod]
    refine Nat.card_congr
      { toFun := fun f ↦ (⟨q f, hq_ch f⟩,
          ⟨(s ⟨q f, hq_ch f⟩).val.symm.trans f.val, (hq_eq _ _).mp (hs _)⟩)
        invFun := fun Pg ↦ t Pg.fst Pg.snd
        left_inv := fun f ↦ Subtype.ext (Equiv.ext fun x ↦ by simp [t])
        right_inv := ?_ }
    rintro ⟨P, g⟩
    have hP : (⟨q (t P g), hq_ch _⟩ : {P : MarkedClass H n // P.chamber = Quot.mk _ R}) = P :=
      Subtype.ext (hqt P g)
    refine Prod.ext hP (Subtype.ext ?_)
    change ((s ⟨q (t P g), hq_ch _⟩).val.symm.trans (t P g).val) = g.val
    rw [hP]
    exact Equiv.ext fun x ↦ by simp [t]
  rw [← hXP, hXA]

end Chamber

/-- Var26, Lemma 6.1: summed over the chambers `c` of
type `H`, `|Mult c| · n_c · |det A_c| / ∏_j s_j(A_c) = C_n`, with
`n_c = |Aut_E(H)| / |Aut_E(φ_c)|`. -/
theorem sum_chamber_eq_catalan {α β : Type} (H : Graph α β) [Finite V(H)] [Finite E(H)]
    (hH : H.Connected) (h3 : ∀ x ∈ V(H), H.degree x = 3) (hn : 1 ≤ n) (hg : H.genus = 2 * n)
    (lam : E(H) ≃ Fin (6 * n - 3)) :
    ∑ᶠ c : Chamber H n,
      c.absMult lam * ((Nat.card H.edgeAut : ℝ) / c.cardEdgeAut) * c.weight lam = catalan n := by
  classical
  have : Fintype (MarkedClass H n) := Fintype.ofFinite _
  have : Finite (Chamber H n) := Quotient.finite _
  have : Fintype (Chamber H n) := Fintype.ofFinite _
  have hA : 0 < Nat.card H.edgeAut := Nat.card_pos
  have hfib := Finset.sum_fiberwise Finset.univ (fun P : MarkedClass H n ↦ P.chamber)
    (fun P ↦ P.absMult lam * P.weight lam)
  rw [← sum_absMult_mul_weight_eq_catalan H hH h3 hn hg lam, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, ← hfib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hf : ∀ P ∈ Finset.univ.filter (fun P : MarkedClass H n ↦ P.chamber = c),
      P.absMult lam * P.weight lam = c.absMult lam * c.weight lam := by
    intro P hP
    rw [← (Finset.mem_filter.mp hP).2]
    obtain ⟨Q, rfl⟩ := Quot.exists_rep P
    rfl
  rw [Finset.sum_congr rfl hf, Finset.sum_const, nsmul_eq_mul]
  have hcard := Chamber.card_markedClass_mul_card_edgeAut H c
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
  have hc : 0 < c.cardEdgeAut := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hcard
    omega
  rw [← hcard]
  push_cast
  field_simp

end DV19
