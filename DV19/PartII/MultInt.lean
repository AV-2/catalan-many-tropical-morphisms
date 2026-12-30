/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.EdgeDen
public import DV19.PartII.MarkedCount
public import DV19.ForMathlib.Matrix.DetEven
public import DV19.ForMathlib.Graph.EdgeFixing
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Group.Even

/-!
# `Mult` is an integer (Var26, Def. 4.2 and Lemma 4.3)

The row denominators clear the edge-length matrix, and the columns of the leaf edges of the base
tree are even, so `2^{l(T)}` divides the determinant of the integer matrix.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type} {T : Graph α β} [T.Loopless] {d : ℕ}

/-- Clearing the denominators of a row: `d_i · A_{ij}` is an integer. -/
theorem Labelling.exists_int_eq_rowDen_mul {M : GluingDatum T d} {m n : ℕ} (L : M.Labelling m n)
    (i : Fin m) (j : Fin n) : ∃ z : ℤ, (z : ℝ) = L.rowDen i * L.matrix i j := by
  have hd : (L.matrixRat i j).den ∣ L.rowDen i := Finset.dvd_lcm (Finset.mem_univ j)
  obtain ⟨q, hq⟩ := hd
  refine ⟨(q : ℤ) * (L.matrixRat i j).num, ?_⟩
  rw [L.matrix_eq_map, Matrix.map_apply, Rat.cast_def, hq]
  have : ((L.matrixRat i j).den : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- Two leaves of the base tree of a full-dimensional datum share no edge: otherwise the tree would
be a single edge, while it has `3g − 3 ≥ 3` edges. -/
theorem IsFD.eq_of_inc_leaf [Fintype E(T)] {g : ℤ} {M : GluingDatum T d}
    (hM : M.IsFD g) {t : β} {x y : α} (hx : T.degree x = 1) (hy : T.degree y = 1)
    (htx : T.Inc t x) (hty : T.Inc t y) : x = y := by
  classical
  by_contra hxy
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have huniq : ∀ {z : α}, T.degree z = 1 → ∀ {e e' : β}, T.Inc e z → T.Inc e' z → e = e' :=
    fun hz e e' he he' ↦ by
      obtain ⟨s, hs⟩ := exists_inc_iff_of_degree_eq_one hz
      have h1 := (hs ⟨e, he.edge_mem⟩).mp he
      have h2 := (hs ⟨e', he'.edge_mem⟩).mp he'
      exact congrArg Subtype.val (h1.trans h2.symm)
  have hT := M.isTree
  have hE : (3 : ℤ) ≤ Fintype.card E(T) := by
    have h1 := hM.isPossiblyFullDim.2.2.2.2.2.1
    have h2 := hM.isPossiblyFullDim.2.1
    have h3 := hM.two_le_genus
    omega
  have hgen : T.genus = 0 := ((isTree_iff_connected_and_genus_eq_zero T).mp hT).2
  rw [genus_def] at hgen
  have hEn : (E(T).ncard : ℤ) = Fintype.card E(T) := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hVfin : V(T).Finite := M.finite_vertexSet
  have hV : 2 < V(T).encard := by
    rw [← hVfin.cast_ncard_eq]
    have : 2 < V(T).ncard := by omega
    exact_mod_cast this
  -- `t` joins `x` and `y`
  have hxy' : T.IsLink t x y := by
    obtain ⟨z, hz⟩ := htx
    rcases hty.eq_or_eq_of_isLink hz with h | h
    · exact absurd h.symm hxy
    · exact h ▸ hz
  -- swapping `x` and `y` keeps every link
  have hlink : ∀ e u w, T.IsLink e u w → T.IsLink e (Equiv.swap x y u) (Equiv.swap x y w) := by
    intro e u w he
    by_cases het : e = t
    · subst het
      rcases he.eq_and_eq_or_eq_and_eq hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact hxy'.symm
      · rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact hxy'
    · have hu : u ≠ x ∧ u ≠ y := ⟨fun h ↦ het (huniq hx (h ▸ he.inc_left) htx),
        fun h ↦ het (huniq hy (h ▸ he.inc_left) hty)⟩
      have hw : w ≠ x ∧ w ≠ y := ⟨fun h ↦ het (huniq hx (h ▸ he.inc_right) htx),
        fun h ↦ het (huniq hy (h ▸ he.inc_right) hty)⟩
      rw [Equiv.swap_apply_of_ne_of_ne hu.1 hu.2, Equiv.swap_apply_of_ne_of_ne hw.1 hw.2]
      exact he
  have := hT.1.eq_of_forall_isLink hV hlink htx.vertex_mem
  rw [Equiv.swap_apply_left] at this
  exact hxy this.symm

/-- The leaf columns of `diag(d) A_M` are even: for an edge `t` at a leaf `x`, the entry of the row
of `h` is `2` with `d_h = 1` if `h` passes above `x` (Prop. 61, Var26 Lemma 4.5(a)), and `0`
otherwise. -/
theorem IsFD.exists_even_eq_rowDen_mul [Fintype E(T)] {g : ℤ} {M : GluingDatum T d}
    (hM : M.IsFD g) {m : ℕ} (L : M.Labelling m m) {t : E(T)} {x : V(T)}
    (hx : T.degree x.val = 1) (htx : T.Inc t.val x.val) (i : Fin m) :
    ∃ z : ℤ, Even z ∧ (z : ℝ) = L.rowDen i * L.matrix i (L.tree t) := by
  set φ := M.toDTMorphism
  have hpo := DTMorphism.IsChangeMinimal.passOnce φ M.connected_graph M.isTree hM.isChangeMinimal
    hM.hasFullRank
  have H := (φ.passOnce_iff M.connected_graph fun w _ ↦ hM.isChangeMinimal w).mp hpo
  obtain ⟨h, rfl⟩ := L.source.surjective i
  have hmat : L.matrix (L.source h) (L.tree t) = φ.edgeLengthMatrix h t := by
    simp [Labelling.matrix, Matrix.reindex_apply, Matrix.submatrix_apply]
    rfl
  rw [hmat]
  by_cases hh : φ.PassesAbove h x
  · refine ⟨2, even_two, ?_⟩
    rw [hM.rowDen_eq_one_of_passesAbove L h hx hh, (H h t).1 x hx htx hh]
    norm_num
  · refine ⟨0, Even.zero, ?_⟩
    have hno : ¬ φ.PassesOver h t := by
      rintro ⟨f, hf, hft⟩
      obtain ⟨A, hA, hAf⟩ := φ.exists_vertexMap_eq_of_inc (e := f) (w := x) (hft ▸ htx)
      exact hh ⟨f, hf, A, hA, hAf⟩
    rw [(H h t).2.2 hno]
    simp

/-- The multiplicity of a full-dimensional datum is an integer (Var26, Def. 4.2; its Lemma 4.3
says so through the toric reading, which is not formalized). -/
theorem IsFD.exists_int_signedMult_eq [Fintype E(T)] {g : ℤ} {M : GluingDatum T d}
    (hM : M.IsFD g) {m : ℕ} (L : M.Labelling m m) : ∃ z : ℤ, L.signedMult = z := by
  classical
  -- the integer matrix `diag(d) A_M`
  choose Bz hBz using L.exists_int_eq_rowDen_mul
  let Bm : Matrix (Fin m) (Fin m) ℤ := Matrix.of Bz
  have hdet : (Bm.det : ℝ) = (∏ i, (L.rowDen i : ℝ)) * L.matrix.det := by
    have h1 : (Bm.det : ℝ) = (Bm.map (Int.cast : ℤ → ℝ)).det :=
      RingHom.map_det (Int.castRingHom ℝ) Bm
    have h2 : Bm.map (Int.cast : ℤ → ℝ) =
        Matrix.diagonal (fun i ↦ (L.rowDen i : ℝ)) * L.matrix := by
      ext i j
      rw [Matrix.diagonal_mul, Matrix.map_apply]
      exact hBz i j
    rw [h1, h2, Matrix.det_mul, Matrix.det_diagonal]
  -- the leaf columns: one for each leaf, and even
  set leaves : Set α := {x | T.degree x = 1} with hleaves
  have hleafV : ∀ x ∈ leaves, x ∈ V(T) := fun x hx ↦ by
    obtain ⟨t, ht⟩ := exists_inc_iff_of_degree_eq_one (G := T) hx
    exact ((ht t).mpr rfl).vertex_mem
  have hleafFin : leaves.Finite := M.finite_vertexSet.subset hleafV
  have hedge : ∀ x : leaves, ∃ t : E(T), T.Inc t.val x.val := fun x ↦ by
    obtain ⟨t, ht⟩ := exists_inc_iff_of_degree_eq_one (G := T) x.prop
    exact ⟨t, (ht t).mpr rfl⟩
  choose te hte using hedge
  let ψ : leaves → Fin m := fun x ↦ L.tree (te x)
  have hψ : Function.Injective ψ := by
    intro x y hxy
    have h1 : te x = te y := L.tree.injective hxy
    exact Subtype.ext (hM.eq_of_inc_leaf x.prop y.prop (hte x) (h1 ▸ hte y))
  have := hleafFin.fintype
  let Lf : Finset (Fin m) := Finset.univ.image ψ
  have hLf : Lf.card = leaves.ncard := by
    rw [Finset.card_image_of_injective _ hψ, Finset.card_univ, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
  have heven : ∀ i, ∀ j ∈ Lf, Even (Bm i j) := by
    intro i j hj
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨z, hz, hzeq⟩ := hM.exists_even_eq_rowDen_mul L (x := ⟨x.val, hleafV x x.prop⟩) x.prop
      (hte x) i
    have : Bm i (ψ x) = z := by
      have h2 : (Bm i (ψ x) : ℝ) = z := by
        rw [hzeq]
        exact hBz i (L.tree (te x))
      exact_mod_cast h2
    rw [this]
    exact hz
  have hdvd := Matrix.two_pow_dvd_det_of_even Bm Lf heven
  rw [hLf] at hdvd
  obtain ⟨y, hy⟩ := hdvd
  have hMult : L.signedMult = (Bm.det : ℝ) / 2 ^ leaves.ncard := by
    rw [Labelling.signedMult, hdet]
    ring
  refine ⟨y, ?_⟩
  rw [hMult, hy]
  push_cast
  field_simp

end GluingDatum

end DV19
