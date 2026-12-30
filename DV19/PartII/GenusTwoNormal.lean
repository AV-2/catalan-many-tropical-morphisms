/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Examples.MultSanity
public import DV19.ForMathlib.Graph.GenusTwo
public import Mathlib.Tactic.FinCases

/-!
# The two full-dimensional gluing datums of genus two (Var26, Ex. 3.4)

Var26, Ex. 3.4 (`ex-genus2`, L638–706): the members of `𝔽𝔻₂` are a datum of degree 2 over the
star `T₁` with `H = θ` and one over the path `T₂` with `H` the dumbbell. The first is
`DV19.CoreSanity.thetaDatum` (DV19, Figure `fig-gluing`, left). This file gives the second,
`DV19.GenusTwo.dumbbellDatum`, over the path `DV19.GenusTwo.pathTree` with three edges: both
sheets glued above every vertex and above the middle edge, kept apart above the two end edges. Its
graph `W/∼` is the dumbbell with each loop subdivided once.

The classification itself (every member of `𝔽𝔻₂` is isomorphic to one of the two) is
`DV19.GluingDatum.IsFD.nonempty_iso_theta_or_dumbbell` (PartII/GenusTwo).

## Main definitions

* `DV19.GenusTwo.pathTree`, `DV19.GenusTwo.dumbbellDatum`.
-/

@[expose] public section

open Graph

namespace DV19.GenusTwo

/-- The path with three edges: the edge `t` joins `t` and `t + 1`. -/
abbrev pathTree : Graph (Fin 4) (Fin 3) := ofEnds fun t ↦ (t.castSucc, t.succ)

instance : pathTree.Loopless where
  not_isLoopAt t x h := by
    rw [ofEnds_isLoopAt] at h
    exact Fin.castSucc_lt_succ.ne (h.1.symm.trans h.2)

theorem pathTree_isTree : pathTree.IsTree := by
  rw [isTree_iff_connected_and_genus_eq_zero]
  refine ⟨ofEnds_connected 0 ![0, 0, 1, 2] ![0, 0, 1, 2] 3 ?_ ?_ rfl, ?_⟩
  · decide
  · decide
  · rw [genus_ofEnds]
    simp

theorem pathTree_degree_end : pathTree.degree 0 = 1 ∧ pathTree.degree 3 = 1 := by
  simp only [degree_ofEnds]
  decide

theorem pathTree_degree_mid : pathTree.degree 1 = 2 ∧ pathTree.degree 2 = 2 := by
  simp only [degree_ofEnds]
  decide

/-- The gluing relations above the edges of the path: the two sheets are glued above the middle
edge `1` and kept apart above the end edges. -/
def dumbbellEdgeRel (t : Fin 3) : Setoid (Fin 2) where
  r i j := t = 1 ∨ i = j
  iseqv := ⟨fun _ ↦ Or.inr rfl, fun h ↦ h.imp id Eq.symm, fun h₁ h₂ ↦ by
    rcases h₁ with h | rfl
    · exact Or.inl h
    · exact h₂⟩

theorem dumbbellEdgeRel_apply {t : Fin 3} {i j : Fin 2} :
    dumbbellEdgeRel t i j ↔ t = 1 ∨ i = j := Iff.rfl

/-- The vertex `x` of `W = pathTree × [2]` on sheet `i`. -/
abbrev pV (x : Fin 4) (i : Fin 2) : (V(pathTree) ⊕ E(pathTree)) × Fin 2 :=
  (.inl ⟨x, Set.mem_univ _⟩, i)

/-- The edge `t` of `W = pathTree × [2]` on sheet `i`. -/
abbrev pE (t : Fin 3) (i : Fin 2) : (V(pathTree) ⊕ E(pathTree)) × Fin 2 :=
  (.inr ⟨t, by simp⟩, i)

/-- The elementary connectedness steps of the dumbbell datum. -/
abbrev dumbbellStep := GluingStep pathTree (d := 2) (fun _ ↦ ⊤)
  (fun t ↦ dumbbellEdgeRel t.val)

theorem dumbbell_edge_left (t : Fin 3) (i : Fin 2) :
    Relation.EqvGen dumbbellStep (pE t i) (pV t.castSucc i) :=
  .rel _ _ ⟨ofEnds_inc.mpr (.inl rfl), rfl⟩

theorem dumbbell_edge_right (t : Fin 3) (i : Fin 2) :
    Relation.EqvGen dumbbellStep (pE t i) (pV t.succ i) :=
  .rel _ _ ⟨ofEnds_inc.mpr (.inr rfl), rfl⟩

theorem dumbbell_glue (x : Fin 4) (i : Fin 2) :
    Relation.EqvGen dumbbellStep (pV x i) (pV x 0) :=
  .rel _ _ ⟨rfl, trivial⟩

theorem dumbbell_step_down (t : Fin 3) :
    Relation.EqvGen dumbbellStep (pV t.succ 0) (pV t.castSucc 0) :=
  ((dumbbell_edge_right t 0).symm).trans _ _ _ (dumbbell_edge_left t 0)

theorem dumbbell_toBase (p : (V(pathTree) ⊕ E(pathTree)) × Fin 2) :
    Relation.EqvGen dumbbellStep p (pV 0 0) := by
  have hv : ∀ x : Fin 4, Relation.EqvGen dumbbellStep (pV x 0) (pV 0 0) := by
    have h1 := dumbbell_step_down 0
    have h2 := (dumbbell_step_down 1).trans _ _ _ h1
    have h3 := (dumbbell_step_down 2).trans _ _ _ h2
    intro x
    fin_cases x
    exacts [.refl _, h1, h2, h3]
  rcases p with ⟨⟨x, -⟩ | ⟨t, -⟩, i⟩
  · exact (dumbbell_glue x i).trans _ _ _ (hv x)
  · exact (dumbbell_edge_left t i).trans _ _ _ ((dumbbell_glue _ i).trans _ _ _ (hv _))

/-- The number of classes of `dumbbellEdgeRel t` met by all of `[2]`: one above the middle edge,
two above the end edges. -/
theorem ncard_image_dumbbellEdgeRel (t : Fin 3) :
    (Quotient.mk (dumbbellEdgeRel t) '' Set.univ).ncard = if t = 1 then 1 else 2 := by
  split_ifs with h
  · rw [Set.ncard_eq_one]
    refine ⟨Quotient.mk _ 0, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨0, trivial, rfl⟩, ?_⟩⟩
    rintro _ ⟨j, -, rfl⟩
    exact Quotient.sound (dumbbellEdgeRel_apply.mpr (.inl h))
  · rw [Set.ncard_image_of_injective _ fun i j hij ↦
      (dumbbellEdgeRel_apply.mp (Quotient.exact hij)).resolve_left h]
    simp [Set.ncard_univ]

/-- Var26, Ex. 3.4, the dumbbell: the gluing datum of degree 2 over the path with three edges
that glues the two sheets above every vertex and above the middle edge. Its graph `W/∼` is the
dumbbell with each loop subdivided once. -/
def dumbbellDatum : GluingDatum pathTree 2 where
  vertexRel _ := ⊤
  edgeRel t := dumbbellEdgeRel t.val
  isTree := pathTree_isTree
  finite_vertexSet := Set.toFinite _
  finite_edgeSet := Set.toFinite _
  pos := by decide
  refinement _ _ _ := le_top
  connectedness p q := (dumbbell_toBase p).trans _ _ _ (dumbbell_toBase q).symm
  rh := by
    classical
    rintro ⟨x, -⟩ i
    have hA : {j | (⊤ : Setoid (Fin 2)) i j} = Set.univ := Set.eq_univ_of_forall fun _ ↦ trivial
    simp only [hA, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin,
      ncard_image_dumbbellEdgeRel]
    have : Fintype E(pathTree) := Fintype.ofFinite _
    rw [finsum_congr fun t ↦ finsum_eq_if, finsum_eq_sum_of_fintype]
    obtain rfl | rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    · rw [pathTree_degree_end.1]
      exact le_trans (b := (0 : ℤ) - 2) (by norm_num) (sub_le_sub_right (Nat.cast_nonneg _) 2)
    · -- the end edge `0` meets `1` and is split
      have h := Finset.single_le_sum (f := fun t : E(pathTree) ↦
        if pathTree.Inc t.val (1 : Fin 4) then (if t.val = 1 then 1 else 2) else 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨0, by simp⟩)
      simp only [ofEnds_inc] at h
      rw [pathTree_degree_mid.1]
      simp only [ofEnds_inc]
      push_cast
      have h' : (2 : ℤ) ≤ ((∑ t : E(pathTree), if (1 : Fin 4) = t.val.castSucc ∨
          (1 : Fin 4) = t.val.succ then if t.val = 1 then 1 else 2 else 0 : ℕ) : ℤ) := by
        exact_mod_cast (show 2 ≤ _ by simpa using h)
      push_cast at h'
      omega
    · have h := Finset.single_le_sum (f := fun t : E(pathTree) ↦
        if pathTree.Inc t.val (2 : Fin 4) then (if t.val = 1 then 1 else 2) else 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨2, by simp⟩)
      simp only [ofEnds_inc] at h
      rw [pathTree_degree_mid.2]
      simp only [ofEnds_inc]
      push_cast
      have h' : (2 : ℤ) ≤ ((∑ t : E(pathTree), if (2 : Fin 4) = t.val.castSucc ∨
          (2 : Fin 4) = t.val.succ then if t.val = 1 then 1 else 2 else 0 : ℕ) : ℤ) := by
        exact_mod_cast (show 2 ≤ _ by simpa using h)
      push_cast at h'
      omega
    · rw [pathTree_degree_end.2]
      exact le_trans (b := (0 : ℤ) - 2) (by norm_num) (sub_le_sub_right (Nat.cast_nonneg _) 2)

/-- The star of the classification is the tripod of `DV19.CoreSanity.thetaDatum`. -/
theorem tripod_eq_ofEnds : CoreSanity.tripod = ofEnds fun t : Fin 3 ↦ ((0 : Fin 4), t.succ) :=
  rfl

end DV19.GenusTwo
