/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.MarkedCount
public import DV19.ForMathlib.Analysis.HyperplaneWalk

/-!
# The marked count along a segment (Var26, §4, the proof of Theorem 1)

Fix `H` and labels `λ : E(H) ≃ [6n - 3]`. The walls of the marked count are the kernels of the
linear forms `y ↦ (A_P⁻¹ y)_j` (`DV19.MarkedRep.wall`), one for each marked branch `P` and each
`j`: finitely many hyperplanes. A point is general (`DV19.IsGeneral`) when it is positive and on
no wall.

* General points are dense in the open orthant (`DV19.exists_isGeneral_mem_ball`), so they exist
  (`DV19.exists_isGeneral`).
* Near a positive point `y₀`, the classes whose cone contains `y₀` stay, those whose closed cone
  misses `y₀` stay away, and the rest are the classes with `y₀` on the boundary of their cone
  (`DV19.facetClasses`). If those balance at `y₀` (half their total `|Mult|` on each side, near
  `y₀`), the count is constant on the general points near `y₀`
  (`DV19.exists_ball_markedCount_eq`).
* So, if they balance at every positive point on at most one wall, the count is the same at all
  general points (`DV19.markedCount_eq_of_isGeneral`), by the walk across a hyperplane arrangement
  (`Convex.eq_of_forall_exists_ball_eq`).

The balance at a point on one wall is the T-wall invariance (step 4d): every facet there is
crossed at positive coordinates, so it is a wall of the first kind, and the star of Theorem 4.10
(`DV19.GluingDatum.star_trivalent`) sums to zero.
-/

@[expose] public section

open Graph Metric

open scoped Matrix

namespace DV19

variable {α β : Type*} {H : Graph α β} {n : ℕ}

namespace MarkedRep

/-- Var26, §4: the *walls* of a marked branch `P`, the linear forms `y ↦ (A_P⁻¹ y)_j`. Their
kernels are the hyperplanes spanned by the facets of the cone of `P` (`A_P` is invertible,
Lemma 35). -/
noncomputable def wall (P : MarkedRep H n) (lam : E(H) ≃ Fin (6 * n - 3))
    (j : Fin (6 * n - 3)) : Module.Dual ℝ (Fin (6 * n - 3) → ℝ) :=
  LinearMap.proj j ∘ₗ Matrix.mulVecLin (P.labelling lam).matrix⁻¹

@[simp]
theorem wall_apply (P : MarkedRep H n) (lam : E(H) ≃ Fin (6 * n - 3)) (j : Fin (6 * n - 3))
    (y : Fin (6 * n - 3) → ℝ) : P.wall lam j y = ((P.labelling lam).matrix⁻¹ *ᵥ y) j :=
  rfl

/-- The form `wall j` takes the value `δ_jk` at the `k`-th column of `A_P`. -/
theorem wall_mulVec_single (P : MarkedRep H n) (lam : E(H) ≃ Fin (6 * n - 3))
    (j k : Fin (6 * n - 3)) :
    P.wall lam j ((P.labelling lam).matrix *ᵥ Pi.single k 1) = if j = k then 1 else 0 := by
  have hdet := (P.labelling lam).det_matrix_ne_zero P.isFD
  rw [wall_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet.isUnit,
    Matrix.one_mulVec, Pi.single_apply]

/-- A wall is a hyperplane: its form is not zero. -/
theorem wall_ne_zero (P : MarkedRep H n) (lam : E(H) ≃ Fin (6 * n - 3)) (j : Fin (6 * n - 3)) :
    P.wall lam j ≠ 0 := fun h ↦ by
  have h1 := P.wall_mulVec_single lam j j
  rw [h] at h1
  simp at h1

/-- Two walls of one marked branch are distinct hyperplanes: the rows of `A_P⁻¹` are linearly
independent. -/
theorem ker_wall_ne (P : MarkedRep H n) (lam : E(H) ≃ Fin (6 * n - 3))
    {j k : Fin (6 * n - 3)} (hjk : j ≠ k) :
    LinearMap.ker (P.wall lam j) ≠ LinearMap.ker (P.wall lam k) := fun h ↦ by
  have hk : (P.labelling lam).matrix *ᵥ Pi.single j 1 ∈ LinearMap.ker (P.wall lam k) := by
    rw [LinearMap.mem_ker, wall_mulVec_single, ite_eq_right hjk.symm]
  rw [← h, LinearMap.mem_ker, wall_mulVec_single, ite_eq_left rfl] at hk
  exact one_ne_zero hk

/-- DV19, §5.3, for a marked branch: `y ∈ C_P` if and only if every wall form is positive at
`y`. -/
theorem mem_cone_iff (P : MarkedRep H n) (lam : E(H) ≃ Fin (6 * n - 3))
    (y : Fin (6 * n - 3) → ℝ) : y ∈ (P.labelling lam).cone ↔ ∀ j, 0 < P.wall lam j y :=
  (P.labelling lam).mem_cone_iff ((P.labelling lam).det_matrix_ne_zero P.isFD) y

/-- Sanity check: the wall form `j` is `1` at the `j`-th column of `A_P`. -/
example (P : MarkedRep H n) (lam : E(H) ≃ Fin (6 * n - 3)) (j : Fin (6 * n - 3)) :
    P.wall lam j ((P.labelling lam).matrix *ᵥ Pi.single j 1) = 1 :=
  (P.wall_mulVec_single lam j j).trans (ite_eq_left rfl)

/-- Sanity check, degenerate: for `n = 0` there are no marked branches (a full-dimensional datum
has genus at least 2), hence no walls. -/
example (P : MarkedRep H 0) : False := by
  have h1 := P.isFD.two_le_genus
  have h2 := P.isFD.2.2
  simp only [mul_zero, Nat.cast_zero] at h2
  omega

end MarkedRep

namespace MarkedClass

@[simp]
theorem cone_mk (lam : E(H) ≃ Fin (6 * n - 3)) (P : MarkedRep H n) :
    cone lam (⟦P⟧ : MarkedClass H n) = (P.labelling lam).cone :=
  rfl

@[simp]
theorem absMult_mk (lam : E(H) ≃ Fin (6 * n - 3)) (P : MarkedRep H n) :
    absMult lam (⟦P⟧ : MarkedClass H n) = |(P.labelling lam).signedMult| :=
  rfl

/-- The cone of a marked class is open: `A_P` is invertible. -/
theorem isOpen_cone (lam : E(H) ≃ Fin (6 * n - 3)) (P : MarkedClass H n) :
    IsOpen (P.cone lam) := by
  induction P using Quotient.inductionOn with
  | h P =>
    have : (P.labelling lam).cone = ⋂ j, {y | 0 < P.wall lam j y} := by
      ext y
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      exact P.mem_cone_iff lam y
    rw [cone_mk, this]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const
      (P.wall lam j).continuous_of_finiteDimensional

end MarkedClass

/-- The open orthant `ℝ_{>0}^m`. -/
theorem isOpen_setOf_forall_pos {m : ℕ} : IsOpen {y : Fin m → ℝ | ∀ i, 0 < y i} := by
  have : {y : Fin m → ℝ | ∀ i, 0 < y i} = Set.univ.pi fun _ ↦ Set.Ioi 0 := by
    ext y
    simp
  rw [this]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi

/-- The open orthant `ℝ_{>0}^m` is convex. -/
theorem convex_setOf_forall_pos {m : ℕ} : Convex ℝ {y : Fin m → ℝ | ∀ i, 0 < y i} := by
  have : {y : Fin m → ℝ | ∀ i, 0 < y i} = Set.univ.pi fun _ ↦ Set.Ioi 0 := by
    ext y
    simp
  rw [this]
  exact convex_pi fun _ _ ↦ convex_Ioi 0

theorem isGeneral_iff (lam : E(H) ≃ Fin (6 * n - 3)) (y : Fin (6 * n - 3) → ℝ) :
    IsGeneral H n lam y ↔ (∀ i, 0 < y i) ∧ ∀ (P : MarkedRep H n) j, P.wall lam j y ≠ 0 :=
  Iff.rfl

open scoped Classical in
/-- The marked count at `y` of the classes in `C`: the sum of `|Mult|` over the classes of `C` whose
cone contains `y`. -/
noncomputable def markedCountOn {H : Graph α β} (C : Set (MarkedClass H n))
    (lam : E(H) ≃ Fin (6 * n - 3)) (y : Fin (6 * n - 3) → ℝ) : ℝ :=
  ∑ᶠ (P : MarkedClass H n) (_ : P ∈ C), if y ∈ P.cone lam then P.absMult lam else 0

theorem markedCountOn_univ {H : Graph α β} (lam : E(H) ≃ Fin (6 * n - 3))
    (y : Fin (6 * n - 3) → ℝ) :
    markedCountOn (Set.univ : Set (MarkedClass H n)) lam y = markedCount H n lam y := by
  exact finsum_mem_univ _

variable [Finite V(H)] [Finite E(H)]

/-- Var26, Theorem 1: general points are dense in the open orthant. The walls are finitely many
hyperplanes (`DV19.MarkedRep.instFinite`, `DV19.MarkedRep.wall_ne_zero`), so the points off them
are dense (`Module.Dual.dense_setOf_forall_ne_zero`). -/
theorem exists_isGeneral_mem_ball (lam : E(H) ≃ Fin (6 * n - 3)) {y₀ : Fin (6 * n - 3) → ℝ}
    (hy₀ : ∀ i, 0 < y₀ i) {ε : ℝ} (hε : 0 < ε) : ∃ y ∈ ball y₀ ε, IsGeneral H n lam y := by
  obtain ⟨y, ⟨hyb, hypos⟩, hy⟩ := (Module.Dual.dense_setOf_forall_ne_zero
    (fun p : MarkedRep H n × Fin (6 * n - 3) ↦ p.1.wall lam p.2)
    fun p ↦ p.1.wall_ne_zero lam p.2).inter_open_nonempty _
    (isOpen_ball.inter isOpen_setOf_forall_pos) ⟨y₀, mem_ball_self hε, hy₀⟩
  exact ⟨y, hyb, hypos, fun P j ↦ hy (P, j)⟩

/-- Var26, Theorem 1: general points exist, so the theorem is not vacuous. -/
theorem exists_isGeneral (lam : E(H) ≃ Fin (6 * n - 3)) : ∃ y, IsGeneral H n lam y := by
  obtain ⟨y, -, hy⟩ := exists_isGeneral_mem_ball lam (y₀ := fun _ ↦ 1) (fun _ ↦ one_pos)
    one_pos
  exact ⟨y, hy⟩

variable (H n) in
/-- The marked classes with `y₀` on the boundary of their cone: in the closure of the cone, not
in the cone. At a point on one wall, these are the classes with `y₀` on a facet. -/
def facetClasses (lam : E(H) ≃ Fin (6 * n - 3)) (y₀ : Fin (6 * n - 3) → ℝ) :
    Set (MarkedClass H n) :=
  {P | y₀ ∈ closure (P.cone lam)} \ {P | y₀ ∈ P.cone lam}

/-- Sanity check: a class whose cone contains `y₀` is not a facet class at `y₀`. -/
example (lam : E(H) ≃ Fin (6 * n - 3)) {y₀ : Fin (6 * n - 3) → ℝ} (P : MarkedClass H n)
    (h : y₀ ∈ P.cone lam) : P ∉ facetClasses H n lam y₀ :=
  fun hP ↦ hP.2 h

/-- Sanity check, degenerate: for `n = 0` there are no facet classes. -/
example (lam : E(H) ≃ Fin (6 * 0 - 3)) (y₀ : Fin (6 * 0 - 3) → ℝ) :
    facetClasses H 0 lam y₀ = ∅ := by
  ext P
  induction P using Quotient.inductionOn with
  | h P =>
    have h1 := P.isFD.two_le_genus
    have h2 := P.isFD.2.2
    simp only [mul_zero, Nat.cast_zero] at h2
    omega

open scoped Classical in
/-- **The count of a family `C` near a point**: near the positive point `y₀`, off the walls, the
classes whose cone contains `y₀` are all counted, those whose closed cone misses `y₀` are not, and
what is left is the part of the facet classes. -/
theorem exists_ball_markedCountOn_eq_add {H : Graph α β} [Finite V(H)] [Finite E(H)]
    (C : Set (MarkedClass H n)) (lam : E(H) ≃ Fin (6 * n - 3)) {y₀ : Fin (6 * n - 3) → ℝ}
    (hy₀ : ∀ i, 0 < y₀ i) :
    ∃ ε > 0, ∀ y ∈ ball y₀ ε, (∀ i, 0 < y i) ∧
      markedCountOn C lam y =
        ∑ᶠ P ∈ {P : MarkedClass H n | y₀ ∈ P.cone lam} ∩ C, P.absMult lam +
          ∑ᶠ P ∈ facetClasses H n lam y₀ ∩ C, (if y ∈ P.cone lam then P.absMult lam else 0) := by
  set A := {P : MarkedClass H n | y₀ ∈ P.cone lam} with hA
  set B := {P : MarkedClass H n | y₀ ∈ closure (P.cone lam)} with hB
  -- an open set around `y₀`: inside the cones of `A`, outside the closed cones off `B`
  set V := {y : Fin (6 * n - 3) → ℝ | ∀ i, 0 < y i} ∩ (⋂ P ∈ A, P.cone lam) ∩
    ⋂ P ∈ Bᶜ, (closure (P.cone lam))ᶜ with hV
  have hVo : IsOpen V :=
    (isOpen_setOf_forall_pos.inter (Set.toFinite A |>.isOpen_biInter fun P _ ↦
      P.isOpen_cone lam)).inter (Set.toFinite Bᶜ |>.isOpen_biInter fun _ _ ↦
        isClosed_closure.isOpen_compl)
  have hy₀V : y₀ ∈ V := ⟨⟨hy₀, Set.mem_iInter₂.mpr fun _ hP ↦ hP⟩,
    Set.mem_iInter₂.mpr fun _ hP ↦ hP⟩
  obtain ⟨ε₁, hε₁, hV₁⟩ := Metric.isOpen_iff.mp hVo y₀ hy₀V
  refine ⟨ε₁, hε₁, fun y hy ↦ ?_⟩
  obtain ⟨⟨hypos, hyA⟩, hyB⟩ := hV₁ hy
  rw [Set.mem_iInter₂] at hyA hyB
  refine ⟨hypos, ?_⟩
  set f : MarkedClass H n → ℝ := fun P ↦ if y ∈ P.cone lam then P.absMult lam else 0 with hf
  have hAB : A ∩ C ⊆ C ∩ B := fun P hP ↦ ⟨hP.2, subset_closure hP.1⟩
  have hdiff : (C ∩ B) \ (A ∩ C) = facetClasses H n lam y₀ ∩ C := by
    ext P
    change (P ∈ C ∧ P ∈ B) ∧ ¬(P ∈ A ∧ P ∈ C) ↔ (P ∈ B ∧ P ∉ A) ∧ P ∈ C
    tauto
  have hsplit : markedCountOn C lam y =
      (∑ᶠ P ∈ A ∩ C, f P + ∑ᶠ P ∈ facetClasses H n lam y₀ ∩ C, f P) + ∑ᶠ P ∈ C \ B, f P := by
    rw [← hdiff, finsum_mem_add_sdiff hAB (Set.toFinite _),
      finsum_mem_inter_add_sdiff B (Set.toFinite C)]
    rfl
  have hfA : ∑ᶠ P ∈ A ∩ C, f P = ∑ᶠ P ∈ A ∩ C, P.absMult lam :=
    finsum_mem_congr rfl fun P hP ↦ ite_eq_left (hyA P hP.1)
  have hfB : ∑ᶠ P ∈ C \ B, f P = 0 :=
    finsum_mem_eq_zero_of_forall_eq_zero fun P hP ↦
      ite_eq_right fun h ↦ hyB P hP.2 (subset_closure h)
  rw [hsplit, hfA, hfB, add_zero]

open scoped Classical in
/-- **Local constancy for a family `C`**: if the facet classes in `C` balance near the positive
point `y₀`, the count of `C` is constant on the general points near `y₀`. -/
theorem exists_ball_markedCountOn_eq_on {H : Graph α β} [Finite V(H)] [Finite E(H)]
    (C : Set (MarkedClass H n)) (lam : E(H) ≃ Fin (6 * n - 3)) {y₀ : Fin (6 * n - 3) → ℝ}
    (hy₀ : ∀ i, 0 < y₀ i)
    (hbal : ∃ ε > 0, ∀ y ∈ ball y₀ ε, IsGeneral H n lam y →
      ∑ᶠ P ∈ facetClasses H n lam y₀ ∩ C, (if y ∈ P.cone lam then P.absMult lam else 0) =
        (∑ᶠ P ∈ facetClasses H n lam y₀ ∩ C, P.absMult lam) / 2) :
    ∃ ε > 0, ∀ y ∈ ball y₀ ε, (∀ (P : MarkedRep H n) j, P.wall lam j y ≠ 0) →
      markedCountOn C lam y =
        ∑ᶠ P ∈ {P : MarkedClass H n | y₀ ∈ P.cone lam} ∩ C, P.absMult lam +
          (∑ᶠ P ∈ facetClasses H n lam y₀ ∩ C, P.absMult lam) / 2 := by
  obtain ⟨ε₀, hε₀, hbal⟩ := hbal
  obtain ⟨ε₁, hε₁, hadd⟩ := exists_ball_markedCountOn_eq_add C lam hy₀
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun y hy hgy ↦ ?_⟩
  obtain ⟨hypos, hcount⟩ := hadd y (ball_subset_ball (min_le_right _ _) hy)
  rw [hcount, hbal y (ball_subset_ball (min_le_left _ _) hy) ⟨hypos, hgy⟩]

open scoped Classical in
/-- **Local constancy**. Let `y₀` be positive. If the classes with `y₀` on the boundary of their
cone balance near `y₀` (on the general points near `y₀`, those whose cone contains the point
carry half of their total `|Mult|`), the count is constant on the general points near `y₀`: the
classes whose cone contains `y₀` contain every point near it, and those whose closed cone misses
`y₀` miss every point near it. -/
theorem exists_ball_markedCount_eq (lam : E(H) ≃ Fin (6 * n - 3)) {y₀ : Fin (6 * n - 3) → ℝ}
    (hy₀ : ∀ i, 0 < y₀ i)
    (hbal : ∃ ε > 0, ∀ y ∈ ball y₀ ε, IsGeneral H n lam y →
      ∑ᶠ P ∈ facetClasses H n lam y₀, (if y ∈ P.cone lam then P.absMult lam else 0) =
        (∑ᶠ P ∈ facetClasses H n lam y₀, P.absMult lam) / 2) :
    ∃ ε > 0, ∀ y ∈ ball y₀ ε, (∀ (P : MarkedRep H n) j, P.wall lam j y ≠ 0) →
      markedCount H n lam y = ∑ᶠ P ∈ {P : MarkedClass H n | y₀ ∈ P.cone lam}, P.absMult lam +
        (∑ᶠ P ∈ facetClasses H n lam y₀, P.absMult lam) / 2 := by
  have h := exists_ball_markedCountOn_eq_on Set.univ lam hy₀
    (by simpa only [Set.inter_univ] using hbal)
  simpa only [markedCountOn_univ, Set.inter_univ] using h

open scoped Classical in
/-- **The count along a segment for a family `C`** (Var26, §4, the proof of Theorem 1). If at
every positive point `y₀` on at most one wall the facet classes in `C` balance, the count of `C`
takes the same value at all general points. The walk across the walls
(`Convex.eq_of_forall_exists_ball_eq`), with local constancy from
`DV19.exists_ball_markedCountOn_eq_on`. -/
theorem markedCountOn_eq_of_forall_balance (C : Set (MarkedClass H n))
    (lam : E(H) ≃ Fin (6 * n - 3))
    (hbal : ∀ y₀ : Fin (6 * n - 3) → ℝ, (∀ i, 0 < y₀ i) →
      (∀ (P Q : MarkedRep H n) j k, P.wall lam j y₀ = 0 → Q.wall lam k y₀ = 0 →
        LinearMap.ker (P.wall lam j) = LinearMap.ker (Q.wall lam k)) →
      ∃ ε > 0, ∀ y ∈ ball y₀ ε, IsGeneral H n lam y →
        ∑ᶠ P ∈ facetClasses H n lam y₀ ∩ C, (if y ∈ P.cone lam then P.absMult lam else 0) =
          (∑ᶠ P ∈ facetClasses H n lam y₀ ∩ C, P.absMult lam) / 2)
    {y y' : Fin (6 * n - 3) → ℝ} (hy : IsGeneral H n lam y) (hy' : IsGeneral H n lam y') :
    markedCountOn C lam y = markedCountOn C lam y' := by
  refine convex_setOf_forall_pos.eq_of_forall_exists_ball_eq isOpen_setOf_forall_pos
    (fun p : MarkedRep H n × Fin (6 * n - 3) ↦ p.1.wall lam p.2)
    (fun p ↦ p.1.wall_ne_zero lam p.2) (markedCountOn C lam) (fun y₀ hy₀ hone ↦ ?_)
    hy.1 hy'.1 (fun p ↦ hy.2 p.1 p.2) (fun p ↦ hy'.2 p.1 p.2)
  obtain ⟨ε, hε, hc⟩ := exists_ball_markedCountOn_eq_on C lam hy₀
    (hbal y₀ hy₀ fun P Q j k hj hk ↦ hone (P, j) (Q, k) hj hk)
  exact ⟨ε, hε, fun z hz z' hz' hgz hgz' ↦ (hc z hz fun P j ↦ hgz (P, j)).trans
    (hc z' hz' fun P j ↦ hgz' (P, j)).symm⟩

open scoped Classical in
/-- **The count along a segment** (Var26, §4, the proof of Theorem 1). If at every positive point
`y₀` on at most one wall the classes with `y₀` on the boundary of their cone balance (step 4d),
the marked count takes the same value at all general points. The walk across the walls
(`Convex.eq_of_forall_exists_ball_eq`), with local constancy from
`DV19.exists_ball_markedCount_eq`. -/
theorem markedCount_eq_of_isGeneral (lam : E(H) ≃ Fin (6 * n - 3))
    (hbal : ∀ y₀ : Fin (6 * n - 3) → ℝ, (∀ i, 0 < y₀ i) →
      (∀ (P Q : MarkedRep H n) j k, P.wall lam j y₀ = 0 → Q.wall lam k y₀ = 0 →
        LinearMap.ker (P.wall lam j) = LinearMap.ker (Q.wall lam k)) →
      ∃ ε > 0, ∀ y ∈ ball y₀ ε, IsGeneral H n lam y →
        ∑ᶠ P ∈ facetClasses H n lam y₀, (if y ∈ P.cone lam then P.absMult lam else 0) =
          (∑ᶠ P ∈ facetClasses H n lam y₀, P.absMult lam) / 2)
    {y y' : Fin (6 * n - 3) → ℝ} (hy : IsGeneral H n lam y) (hy' : IsGeneral H n lam y') :
    markedCount H n lam y = markedCount H n lam y' := by
  rw [← markedCountOn_univ, ← markedCountOn_univ]
  exact markedCountOn_eq_of_forall_balance Set.univ lam
    (by simpa only [Set.inter_univ] using hbal) hy hy'

end DV19
