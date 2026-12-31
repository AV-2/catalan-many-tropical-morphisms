/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.EdgeDen
public import Mathlib.GroupTheory.Index
public import DV19.PartII.StarHalf
public import DV19.Deformation.Labelling
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The multiplicity is a lattice index (Var26, Lemma 4.3)

Var26, Lemma 4.3 (toric multiplicity). Let `φ` be full-dimensional and let `Λ ⊂ ℤ^{E(T)}` be the
lattice of the integer vectors whose entries at the edges incident to a leaf are even
(`DV19.GluingDatum.Labelling.leafLattice`). Then `|Mult φ|` is the index in `Λ` of the sublattice
spanned by the primitive generators of the rays of the cone that the rows of `A_φ` generate
(`DV19.GluingDatum.IsFD.abs_signedMult_eq_relIndex`). In particular it is a positive integer.

The rows are linearly independent (`DV19.GluingDatum.IsFD.linearIndependent_row_matrix`), so each
spans a ray. The primitive generator of row `i` is the row times its denominator `d_i`
(`DV19.GluingDatum.Labelling.intRow`): it lies in `Λ`
(`DV19.GluingDatum.IsFD.intRow_mem_leafLattice`) and is not a proper multiple of a vector of `Λ`
(`DV19.GluingDatum.IsFD.eq_one_of_intRow_eq_smul`).

Proof (Var26): by the edge denominators (Lemma 4.5, `DV19.GluingDatum.IsFD.rowDen_cases`) and
pass-once. If `h_i` passes above a leaf, `d_i = 1`, the entries are whole numbers, `2` at the edges
incident to the leaves below `h_i` and `0` at those incident to other leaves. If not, the entries at
the edges incident to leaves are `0` and the other non-zero entries of `d_i` times the row are all
`1`, or take both values `k` and `k + 1`. So the index is `|det A_φ| ∏ d_i` divided by
`[ℤ^{E(T)} : Λ] = 2^{l(T)}`.

In Lean the case list of Lemma 4.5 is not needed for primitivity: `d_i` is the least common
denominator of the row, so it is enough that a common divisor `k` divides `d_i`, which one entry
shows (`2` at a leaf below `h_i`, or `1 / |e|` at the image of an edge `e` of `h_i`).

As `DV19.GluingDatum.Labelling.signedMult`, everything is read in a labelling, which orders the
edges. -/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] {M : GluingDatum T d} {m n : ℕ}

namespace Labelling

/-- Var26, Lemma 4.3: **the lattice `Λ`** of the integer vectors on the edges of `T` whose entries
at the edges incident to a leaf are even. -/
def leafLattice (L : M.Labelling m n) : AddSubgroup (Fin n → ℤ) where
  carrier := {v | ∀ j, (∃ x, T.degree x = 1 ∧ T.Inc (L.tree.symm j).val x) → Even (v j)}
  zero_mem' := fun _ _ ↦ Even.zero
  add_mem' := fun hv hw j hj ↦ (hv j hj).add (hw j hj)
  neg_mem' := fun hv j hj ↦ (hv j hj).neg

/-- **The primitive generator of the ray of row `i`:** the row times its denominator `d_i`, which is
an integer vector (`DV19.GluingDatum.Labelling.cast_intRow`). -/
noncomputable def intRow (L : M.Labelling m n) (i : Fin m) : Fin n → ℤ :=
  fun j ↦ (L.rowDen i * L.matrixRat i j).num

/-- `intRow` is `d_i` times the row: `d_i` is a common multiple of the denominators. -/
theorem cast_intRow (L : M.Labelling m n) (i : Fin m) (j : Fin n) :
    (L.intRow i j : ℚ) = L.rowDen i * L.matrixRat i j := by
  obtain ⟨k, hk⟩ : (L.matrixRat i j).den ∣ L.rowDen i := Finset.dvd_lcm (Finset.mem_univ j)
  have h : (L.rowDen i : ℚ) * L.matrixRat i j = ((k * (L.matrixRat i j).num : ℤ) : ℚ) := by
    rw [hk]
    push_cast
    rw [← Rat.den_mul_eq_num]
    ring
  rw [intRow, h, Rat.num_intCast]

end Labelling

variable [Fintype E(T)] {g : ℤ}

/-- The rows of `A_φ` are linearly independent, so the cone that they generate is simplicial and its
rays are spanned by the rows. -/
theorem IsFD.linearIndependent_row_matrix (hM : M.IsFD g) (L : M.Labelling m m) :
    LinearIndependent ℝ L.matrix.row :=
  Matrix.linearIndependent_rows_of_det_ne_zero (L.det_matrix_ne_zero hM)

omit [Fintype E(T)] in
/-- The entry of `A_M` at `(i, j)` is that of the edge-length matrix of `φ_M`. -/
private theorem cast_matrixRat_apply (L : M.Labelling m n) (i : Fin m) (j : Fin n) :
    (L.matrixRat i j : ℝ) =
      M.toDTMorphism.edgeLengthMatrix (L.source.symm i) (L.tree.symm j) := by
  have h := congrFun (congrFun L.matrix_eq_map i) j
  rw [Matrix.map_apply] at h
  exact h.symm

/-- The entries of `A_M` in full dimension (Var26, proof of Lemma 4.3; DV19, Prop. 61 under
pass-once): at an edge `t` of `T` at a leaf `x` the entry at `h` is `2` if `h` passes above `x` and
`0` if not; at another edge `t`, it is `1 / |e|` for an edge `e` of `h` above `t`. -/
private theorem IsFD.entry_leaf (hM : M.IsFD g) (L : M.Labelling m n) (i : Fin m) (j : Fin n)
    {x : V(T)} (hx : T.degree x.val = 1) (hxj : T.Inc (L.tree.symm j).val x.val) :
    (M.toDTMorphism.PassesAbove (L.source.symm i) x → L.matrixRat i j = 2) ∧
      (¬ M.toDTMorphism.PassesAbove (L.source.symm i) x → L.matrixRat i j = 0) := by
  have hG := M.connected_graph
  have hcm := hM.isChangeMinimal
  have hpo := DTMorphism.IsChangeMinimal.passOnce M.toDTMorphism hG M.isTree hcm hM.hasFullRank
  have H := (M.toDTMorphism.passOnce_iff hG fun w _ ↦ hcm w).mp hpo
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 := (H (L.source.symm i) (L.tree.symm j)).1 x hx hxj h
    rw [← cast_matrixRat_apply] at h2
    exact_mod_cast h2
  · have h0 := (H (L.source.symm i) (L.tree.symm j)).2.2 fun ⟨e, he, het⟩ ↦ h (by
      obtain ⟨A, hA, hAe⟩ := M.toDTMorphism.exists_vertexMap_eq_of_inc
        (show T.Inc (M.toDTMorphism.edgeMap e).val x.val from het ▸ hxj)
      exact ⟨e, he, A, hA, hAe⟩)
    rw [← cast_matrixRat_apply] at h0
    exact_mod_cast h0

/-- The entry at an edge `e` of `h` and its image, if `h` passes above no leaf. -/
private theorem IsFD.entry_edge (hM : M.IsFD g) (L : M.Labelling m n) (i : Fin m)
    (hleaf : ∀ v : V(T), T.degree v.val = 1 →
      ¬ M.toDTMorphism.PassesAbove (L.source.symm i) v)
    {e : E(M.graph)} (he : e.val ∈ (L.source.symm i).val) :
    L.matrixRat i (L.tree (M.toDTMorphism.edgeMap e)) =
      1 / (M.toDTMorphism.edgeIndex e : ℚ) := by
  have hG := M.connected_graph
  have hcm := hM.isChangeMinimal
  have hpo := DTMorphism.IsChangeMinimal.passOnce M.toDTMorphism hG M.isTree hcm hM.hasFullRank
  have H := (M.toDTMorphism.passOnce_iff hG fun w _ ↦ hcm w).mp hpo
  have h := (H (L.source.symm i) (M.toDTMorphism.edgeMap e)).2.1 (fun w hw hw1 ↦ by
    obtain ⟨A, hA, hAe⟩ := M.toDTMorphism.exists_vertexMap_eq_of_inc hw
    exact hleaf w hw1 ⟨e, he, A, hA, hAe⟩) e he rfl
  have h' := cast_matrixRat_apply L i (L.tree (M.toDTMorphism.edgeMap e))
  rw [Equiv.symm_apply_apply, h] at h'
  exact Rat.cast_injective (α := ℝ) (by rw [h']; push_cast; rfl)

/-- The primitive generators lie in `Λ`. -/
theorem IsFD.intRow_mem_leafLattice (hM : M.IsFD g) (L : M.Labelling m n) (i : Fin m) :
    L.intRow i ∈ L.leafLattice := by
  classical
  intro j ⟨x, hx, hxj⟩
  have hxV : x ∈ V(T) := hxj.vertex_mem
  have h := hM.entry_leaf L i j (x := ⟨x, hxV⟩) hx hxj
  have hc := L.cast_intRow i j
  by_cases hpa : M.toDTMorphism.PassesAbove (L.source.symm i) ⟨x, hxV⟩
  · rw [h.1 hpa] at hc
    have : L.intRow i j = (L.rowDen i : ℤ) * 2 := by exact_mod_cast hc
    rw [this]
    exact even_two.mul_left _
  · rw [h.2 hpa, mul_zero] at hc
    have : L.intRow i j = 0 := by exact_mod_cast hc
    rw [this]
    exact Even.zero

/-- They are primitive in `Λ`: not `0` and not a proper multiple of a vector of `Λ`. -/
theorem IsFD.eq_one_of_intRow_eq_smul (hM : M.IsFD g) (L : M.Labelling m n) (i : Fin m) {k : ℕ}
    {w : Fin n → ℤ} (hw : w ∈ L.leafLattice) (h : L.intRow i = k • w) : k = 1 := by
  classical
  have hentry : ∀ j, L.intRow i j = (k : ℤ) * w j := fun j ↦ by
    rw [h, Pi.smul_apply, nsmul_eq_mul]
  have hdpos := L.rowDen_pos i
  -- it is enough that `k` divides `d_i`: then `d_i / k` is already a common denominator
  have key : k ∣ L.rowDen i → k = 1 := by
    rintro ⟨c, hc⟩
    have hk0 : k ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hc
      omega
    have hc0 : 0 < c := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at hc
      omega
    have hden : L.rowDen i ∣ c := by
      refine Finset.lcm_dvd fun j _ ↦ ?_
      have hq : L.matrixRat i j = Rat.divInt (w j) c := by
        have h1 := L.cast_intRow i j
        rw [hentry j, hc] at h1
        push_cast at h1
        rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast hc0.ne')]
        refine mul_left_cancel₀ (show (k : ℚ) ≠ 0 by exact_mod_cast hk0) ?_
        push_cast
        rw [h1]
        ring
      rw [hq]
      exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
    rw [hc] at hden
    have h1 := Nat.le_of_dvd hc0 hden
    have : k ≤ 1 := by
      by_contra h2
      have : 2 * c ≤ k * c := Nat.mul_le_mul_right c (by omega)
      omega
    omega
  refine key ?_
  by_cases hpa : ∃ v : V(T), T.degree v.val = 1 ∧
      M.toDTMorphism.PassesAbove (L.source.symm i) v
  · -- the entry at the edge of the leaf is `2`, and `w` is even there
    obtain ⟨v, hv, hh⟩ := hpa
    obtain ⟨t, ht⟩ : ∃ t, T.incidenceSet v.val = {t} := by
      refine Set.ncard_eq_one.mp ?_
      rw [← incidenceCount_def, ← degree_eq_incidenceCount]
      exact hv
    have htv : T.Inc t v.val := by
      have : t ∈ T.incidenceSet v.val := by rw [ht]; rfl
      exact this
    set j := L.tree ⟨t, htv.edge_mem⟩ with hj
    have htj : T.Inc (L.tree.symm j).val v.val := by
      rw [hj, Equiv.symm_apply_apply]
      exact htv
    have h2 := (hM.entry_leaf L i j hv htj).1 hh
    have hc := L.cast_intRow i j
    rw [h2] at hc
    have h3 : L.intRow i j = (L.rowDen i : ℤ) * 2 := by exact_mod_cast hc
    obtain ⟨m', hm'⟩ := hw j ⟨v.val, hv, htj⟩
    have h4 := hentry j
    rw [h3, hm'] at h4
    refine Int.natCast_dvd_natCast.mp ⟨m', ?_⟩
    have : (k : ℤ) * (m' + m') = 2 * ((k : ℤ) * m') := by ring
    omega
  · -- an edge `e` of `h` gives the entry `d_i / |e|`
    push Not at hpa
    obtain ⟨e₀, he₀, hch⟩ := exists_eq_chain_of_mem_edgeSet (L.source.symm i).prop
    let e : E(M.graph) := ⟨e₀, edgeSet_deleteDangling_subset he₀⟩
    have he : e.val ∈ (L.source.symm i).val := hch ▸ mem_chain_self he₀
    set j := L.tree (M.toDTMorphism.edgeMap e) with hj
    have hq : L.matrixRat i j = 1 / (M.toDTMorphism.edgeIndex e : ℚ) := by
      rw [hj]
      exact hM.entry_edge L i hpa he
    have hipos := M.toDTMorphism.edgeIndex_pos e
    obtain ⟨a, ha⟩ : M.toDTMorphism.edgeIndex e ∣ L.rowDen i := by
      have h1 : (L.matrixRat i j).den = M.toDTMorphism.edgeIndex e := by
        rw [hq, one_div, Rat.inv_natCast_den_of_pos hipos]
      exact h1 ▸ Finset.dvd_lcm (Finset.mem_univ j)
    have hc := L.cast_intRow i j
    rw [hq, ha] at hc
    have h1 : (L.intRow i j : ℚ) = a := by
      rw [hc]
      have : (M.toDTMorphism.edgeIndex e : ℚ) ≠ 0 := by exact_mod_cast hipos.ne'
      push_cast
      field_simp
    have h2 : L.intRow i j = a := by exact_mod_cast h1
    have h3 : k ∣ a := Int.natCast_dvd_natCast.mp ⟨w j, h2 ▸ hentry j⟩
    rw [ha]
    exact Dvd.dvd.mul_left h3 _

/-- `[ℤ^{E(T)} : Λ] = 2^{l(T)}`: each leaf has its own edge. -/
theorem IsFD.index_leafLattice (hM : M.IsFD g) (L : M.Labelling m n) :
    L.leafLattice.index = 2 ^ {x | T.degree x = 1}.ncard := by
  classical
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  -- the columns of the edges at the leaves
  set J : Set (Fin n) := {j | ∃ x, T.degree x = 1 ∧ T.Inc (L.tree.symm j).val x} with hJ
  let f : (Fin n → ℤ) →+ (J → ZMod 2) :=
    { toFun := fun v j ↦ (v j.val : ZMod 2)
      map_zero' := by ext; simp
      map_add' := fun a b ↦ by ext; simp }
  have hker : L.leafLattice = f.ker := by
    ext v
    have h2 : ∀ z : ℤ, (z : ZMod 2) = 0 ↔ Even z := fun z ↦ by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]
      rfl
    constructor
    · intro hv
      exact funext fun j ↦ (h2 _).mpr (hv j.val j.prop)
    · intro hv j hj
      exact (h2 _).mp (congrFun (show f v = 0 from hv) ⟨j, hj⟩)
  have hsurj : Function.Surjective f := fun w ↦ by
    refine ⟨fun j ↦ if h : j ∈ J then ((w ⟨j, h⟩).val : ℤ) else 0, funext fun j ↦ ?_⟩
    change (((if h : j.val ∈ J then ((w ⟨j.val, h⟩).val : ℤ) else 0 : ℤ)) : ZMod 2) = w j
    rw [dite_eq_left j.prop, Int.cast_natCast, ZMod.natCast_zmod_val]
  -- every leaf has an edge, and no edge has two leaves
  have hedge : ∀ x : {x | T.degree x = 1}, ∃ t, T.incidenceSet x.val = {t} := fun x ↦ by
    refine Set.ncard_eq_one.mp ?_
    rw [← incidenceCount_def, ← degree_eq_incidenceCount]
    exact x.prop
  choose t ht using hedge
  have hinc : ∀ x, T.Inc (t x) x.val := fun x ↦ by
    have : t x ∈ T.incidenceSet x.val := by rw [ht]; rfl
    exact this
  have honly : ∀ (x : {x | T.degree x = 1}) (e : β), T.Inc e x.val → e = t x := by
    intro x e he
    have : e ∈ T.incidenceSet x.val := he
    rwa [ht] at this
  have h3 : 3 ≤ Fintype.card E(T) := by
    have h2 := hM.two_le_genus
    obtain ⟨-, -, hET, -⟩ := (M.toDTMorphism.isFullDimensional_iff M.hasDegree_toDTMorphism hM.1
      M.connected_graph h2 M.isTree).mp hM.2.1
    rw [genus_combinatorialType M.connected_graph (by omega)] at hET
    omega
  have hinj : ∀ x y : {x | T.degree x = 1}, t x = t y → x = y := by
    intro x y hxy
    by_contra hne
    have hne' : x.val ≠ y.val := fun h ↦ hne (Subtype.ext h)
    have hxV : x.val ∈ V(T) := (hinc x).vertex_mem
    have hl : T.IsLink (t x) x.val y.val := by
      obtain ⟨z, hz⟩ := hinc x
      have hy : T.Inc (t x) y.val := hxy ▸ hinc y
      rcases hy.eq_or_eq_of_isLink hz with h | h
      · exact (hne' h.symm).elim
      · exact h ▸ hz
    have hclosed : ∀ (u v : α), T.Walk u v → u = x.val ∨ u = y.val → v = x.val ∨ v = y.val := by
      intro u v W
      induction W with
      | nil => exact id
      | cons e he p ih =>
        intro hu
        refine ih ?_
        rcases hu with rfl | rfl
        · have he' := honly x e he.inc_left
          rcases (he' ▸ he).right_unique hl with h
          exact .inr h
        · have he' := honly y e he.inc_left
          rcases (he' ▸ he).right_unique (hxy ▸ hl.symm) with h
          exact .inl h
    have hall : ∀ e : E(T), e.val = t x := by
      rintro ⟨e, he⟩
      obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet he
      obtain ⟨-, ⟨W⟩⟩ := reachable_def.mp (M.isTree.1.reachable hxV hab.left_mem)
      rcases hclosed _ _ W (.inl rfl) with h | h
      · exact honly x e (h ▸ hab.inc_left)
      · rw [hxy]
        exact honly y e (h ▸ hab.inc_left)
    have : Fintype.card E(T) ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun a b ↦ Subtype.ext ((hall a).trans (hall b).symm)
    omega
  have hcard : Nat.card J = {x | T.degree x = 1}.ncard := by
    let φ : {x | T.degree x = 1} → J := fun x ↦
      ⟨L.tree ⟨t x, (hinc x).edge_mem⟩, x.val, x.prop, by
        rw [Equiv.symm_apply_apply]
        exact hinc x⟩
    have hφ : Function.Bijective φ := by
      constructor
      · intro x y hxy
        exact hinj x y (congrArg Subtype.val (L.tree.injective (congrArg Subtype.val hxy)))
      · rintro ⟨j, x, hx, hxj⟩
        refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
        have := honly ⟨x, hx⟩ _ hxj
        change L.tree _ = j
        rw [← Equiv.eq_symm_apply]
        exact Subtype.ext this.symm
    rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective φ hφ)]
  rw [hker, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hsurj, AddSubgroup.card_top,
    Nat.card_fun, Nat.card_zmod, hcard]

/-- **Var26, Lemma 4.3.** `|Mult φ|` is the index in `Λ` of the sublattice spanned by the primitive
generators of the rays of the cone generated by the rows of `A_φ`. -/
theorem IsFD.abs_signedMult_eq_relIndex (hM : M.IsFD g) (L : M.Labelling m m) :
    |L.signedMult| = ((AddSubgroup.closure (Set.range L.intRow)).relIndex L.leafLattice : ℝ) := by
  classical
  set B : Matrix (Fin m) (Fin m) ℤ := Matrix.of L.intRow with hB
  -- `B` is the matrix `A` with its rows scaled by the denominators
  have hBA : B.map (Int.cast : ℤ → ℝ) =
      Matrix.diagonal (fun i ↦ (L.rowDen i : ℝ)) * L.matrix := by
    ext i j
    rw [Matrix.map_apply, Matrix.diagonal_mul, L.matrix_eq_map, Matrix.map_apply, hB,
      Matrix.of_apply]
    exact_mod_cast L.cast_intRow i j
  have hdet : (B.det : ℝ) = (∏ i, (L.rowDen i : ℝ)) * L.matrix.det := by
    have h := (Int.castRingHom ℝ).map_det B
    rw [RingHom.mapMatrix_apply, Int.coe_castRingHom, hBA, Matrix.det_mul,
      Matrix.det_diagonal] at h
    simpa using h
  have hdet0 : B.det ≠ 0 := fun h ↦ by
    have h1 : (B.det : ℝ) = 0 := by rw [h]; simp
    rw [hdet] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h2
      exact (L.rowDen_pos i).ne' (by exact_mod_cast hi)
    · exact L.det_matrix_ne_zero hM h2
  -- the index of the lattice of the rows is `|det B|`
  have hli : LinearIndependent ℤ B.row := Matrix.linearIndependent_rows_of_det_ne_zero hdet0
  set N : AddSubgroup (Fin m → ℤ) := (Submodule.span ℤ (Set.range B.row)).toAddSubgroup with hN
  have hNc : AddSubgroup.closure (Set.range L.intRow) = N := by
    rw [hN, Submodule.span_int_eq_addSubgroupClosure]
    rfl
  have hindex : N.index = B.det.natAbs := by
    rw [AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin m)) N (Module.Basis.span hli),
      Pi.basisFun_det_apply]
    congr 2
    ext i j
    change ((Module.Basis.span hli) i).val j = B i j
    rw [Module.Basis.span_apply]
    rfl
  have hle : N ≤ L.leafLattice := by
    rw [← hNc, AddSubgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact hM.intRow_mem_leafLattice L i
  have hmul := AddSubgroup.relIndex_mul_index hle
  rw [hM.index_leafLattice L, hindex] at hmul
  rw [hNc]
  have h2 : (N.relIndex L.leafLattice : ℝ) * 2 ^ {x | T.degree x = 1}.ncard =
      |(B.det : ℝ)| := by
    have h3 : ((N.relIndex L.leafLattice * 2 ^ {x | T.degree x = 1}.ncard : ℕ) : ℝ) =
        (B.det.natAbs : ℝ) := by rw [hmul]
    push_cast at h3
    rw [h3, Nat.cast_natAbs, Int.cast_abs]
  have hpos : (0 : ℝ) < 2 ^ {x | T.degree x = 1}.ncard := by positivity
  have hprod : (0 : ℝ) ≤ ∏ i, (L.rowDen i : ℝ) := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  rw [Labelling.signedMult, abs_mul, abs_div, abs_of_nonneg hprod, abs_of_pos hpos,
    div_mul_eq_mul_div,
    div_eq_iff hpos.ne', h2, hdet, abs_mul, abs_of_nonneg hprod]

/-- **In particular, `|Mult φ|` is a positive integer.** -/
theorem IsFD.exists_pos_abs_signedMult_eq (hM : M.IsFD g) (L : M.Labelling m m) :
    ∃ k : ℕ, 0 < k ∧ |L.signedMult| = k := by
  refine ⟨_, Nat.pos_of_ne_zero fun h ↦ ?_, hM.abs_signedMult_eq_relIndex L⟩
  have h1 := hM.abs_signedMult_eq_relIndex L
  rw [h, Nat.cast_zero, abs_eq_zero, Labelling.signedMult, mul_eq_zero, div_eq_zero_iff] at h1
  rcases h1 with (h1 | h1) | h1
  · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h1
    exact (L.rowDen_pos i).ne' (by exact_mod_cast hi)
  · exact (pow_ne_zero _ two_ne_zero) h1
  · exact L.det_matrix_ne_zero hM h1

end GluingDatum

end DV19
