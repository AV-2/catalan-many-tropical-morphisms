/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.Genus
public import DV19.ForMathlib.Graph.Degree
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.Combinatorics.Graph.Connectivity.EdgeCut.Basic

/-!
# The caterpillar of loops (Var26, Def. 3.5)

Var26 (Part II), Def. 3.5 (L756–759). The genus-`g` *caterpillar of loops* `H^CL_g` is the path
`⟨A_1, h_1, B_2, h_2, …, B_{g-1}, h_{g-1}, A_g⟩` with a loop at each end `A_1`, `A_g`, and a
lollipop at each interior vertex `B_i` (`2 ≤ i ≤ g - 1`): a vertex `A_i` with a loop, joined to
`B_i` by a bridge.

The vertices and edges are named as in the paper, with indices in `ℕ` starting at `1`: the
vertices `CatVertex.A i` (`1 ≤ i ≤ g`) and `CatVertex.B i` (`2 ≤ i ≤ g - 1`), the edges
`CatEdge.loop i` (at `A_i`), `CatEdge.path i` (the paper's `h_i`, `1 ≤ i ≤ g - 1`) and
`CatEdge.bridge i` (from `A_i` to `B_i`). The `i`-th vertex of the path is `CatVertex.spine g i`:
`A_1`, `B_2`, …, `B_{g-1}`, `A_g`. Other values of the constructors are not vertices or edges of
`caterpillarOfLoops g`.

Mathlib and Tau Ceti have no caterpillar (`lollipop`, `chain of loops`; Pflueger's
`caterpillarDarts` is a dart graph, not a `Graph`). Mathlib's `Graph.bouquet` and `Graph.banana`
are the one- and two-vertex building blocks; gluing them would hide the paper's names, so the
graph is given directly by its links.

## Main definitions

* `DV19.caterpillarOfLoops g : Graph CatVertex CatEdge`.

## Main statements

* `DV19.caterpillarOfLoops_ncard_vertexSet`, `DV19.caterpillarOfLoops_ncard_edgeSet`: `2g - 2`
  vertices and `3g - 3` edges, for `g ≥ 2`.
* `DV19.caterpillarOfLoops_genus`: the genus is `g`.
* `DV19.caterpillarOfLoops_degree`: every vertex is trivalent, for `g ≥ 2`.
* `DV19.caterpillarOfLoops_isLoopAt_iff`: the loops are the `loop i` at `A_i`.
-/

@[expose] public section

open Graph

namespace DV19

/-- Var26, Def. 3.5: names for the vertices of a caterpillar of loops. Only `A i` with
`1 ≤ i ≤ g` and `B i` with `2 ≤ i ≤ g - 1` are vertices of `DV19.caterpillarOfLoops g`. -/
inductive CatVertex where
  /-- The vertex `A_i`, which carries a loop. -/
  | A (i : ℕ)
  /-- The interior vertex `B_i` of the path. -/
  | B (i : ℕ)
  deriving DecidableEq

/-- Var26, Def. 3.5: names for the edges of a caterpillar of loops. Only `loop i` with
`1 ≤ i ≤ g`, `path i` with `1 ≤ i ≤ g - 1` and `bridge i` with `2 ≤ i ≤ g - 1` are edges of
`DV19.caterpillarOfLoops g`. -/
inductive CatEdge where
  /-- The loop at `A_i`. -/
  | loop (i : ℕ)
  /-- The edge `h_i` of the path, from its `i`-th to its `(i+1)`-th vertex. -/
  | path (i : ℕ)
  /-- The bridge of the lollipop at `B_i`, from `A_i` to `B_i`. -/
  | bridge (i : ℕ)
  deriving DecidableEq

namespace CatVertex

/-- The `i`-th vertex of the path `⟨A_1, B_2, …, B_{g-1}, A_g⟩` of the caterpillar of loops. -/
def spine (g i : ℕ) : CatVertex :=
  if i = 1 ∨ i = g then A i else B i

theorem spine_eq_A_iff {g i j : ℕ} : spine g j = A i ↔ j = i ∧ (i = 1 ∨ i = g) := by
  unfold spine
  split_ifs with h <;> simp only [A.injEq, false_iff, not_and] <;> grind

theorem spine_eq_B_iff {g i j : ℕ} : spine g j = B i ↔ j = i ∧ i ≠ 1 ∧ i ≠ g := by
  unfold spine
  split_ifs with h <;> simp only [B.injEq, false_iff, not_and] <;> grind

theorem A_eq_spine_iff {g i j : ℕ} : A i = spine g j ↔ j = i ∧ (i = 1 ∨ i = g) :=
  eq_comm.trans spine_eq_A_iff

theorem B_eq_spine_iff {g i j : ℕ} : B i = spine g j ↔ j = i ∧ i ≠ 1 ∧ i ≠ g :=
  eq_comm.trans spine_eq_B_iff

end CatVertex

open CatVertex CatEdge

/-- `x` is an end of the unordered pair `s(a, b)` exactly when some `s(x, y)` equals it. -/
private theorem exists_mk_eq_iff {γ : Type*} {x a b : γ} :
    (∃ y, s(x, y) = s(a, b)) ↔ x = a ∨ x = b := by
  rw [← Sym2.mem_iff]
  exact ⟨fun ⟨y, h⟩ ↦ h ▸ Sym2.mem_mk_left x y,
    fun h ↦ let ⟨y, hy⟩ := Sym2.mem_iff_exists.mp h; ⟨y, hy.symm⟩⟩

/-- Which names are vertices of the genus-`g` caterpillar of loops. -/
def CatVertex.IsIn (g : ℕ) : CatVertex → Prop
  | A i => 1 ≤ i ∧ i ≤ g
  | B i => 2 ≤ i ∧ i + 1 ≤ g

/-- Which names are edges of the genus-`g` caterpillar of loops. -/
def CatEdge.IsIn (g : ℕ) : CatEdge → Prop
  | loop i => 1 ≤ i ∧ i ≤ g
  | path i => 1 ≤ i ∧ i + 1 ≤ g
  | bridge i => 2 ≤ i ∧ i + 1 ≤ g

/-- The links of the genus-`g` caterpillar of loops. -/
def CatEdge.Links (g : ℕ) : CatEdge → CatVertex → CatVertex → Prop
  | loop i, x, y => 1 ≤ i ∧ i ≤ g ∧ x = A i ∧ y = A i
  | path i, x, y => 1 ≤ i ∧ i + 1 ≤ g ∧ s(x, y) = s(spine g i, spine g (i + 1))
  | bridge i, x, y => 2 ≤ i ∧ i + 1 ≤ g ∧ s(x, y) = s(A i, B i)

theorem CatVertex.spine_isIn {g j : ℕ} (h₁ : 1 ≤ j) (h₂ : j ≤ g) : (spine g j).IsIn g := by
  unfold spine
  split_ifs with h
  · exact ⟨h₁, h₂⟩
  · exact ⟨by omega, by omega⟩

/-- Var26, Def. 3.5 (L756–759). The genus-`g` *caterpillar of loops* `H^CL_g`: the path
`⟨A_1, h_1, B_2, …, B_{g-1}, h_{g-1}, A_g⟩` (`CatEdge.path i` is `h_i`), a loop at `A_1` and at
`A_g`, and at each `B_i` (`2 ≤ i ≤ g - 1`) a lollipop: a vertex `A_i` with a loop and a bridge
from `A_i` to `B_i`. For `g = 2` it is the dumbbell, for `g = 1` a single loop. -/
def caterpillarOfLoops (g : ℕ) : Graph CatVertex CatEdge where
  vertexSet := {x | x.IsIn g}
  IsLink := CatEdge.Links g
  edgeSet := {e | e.IsIn g}
  isLink_symm := by
    rintro (i | i | i) - <;> refine ⟨fun x y h ↦ ?_⟩
    · obtain ⟨h₁, h₂, rfl, rfl⟩ := h
      exact ⟨h₁, h₂, rfl, rfl⟩
    · obtain ⟨h₁, h₂, h⟩ := h
      exact ⟨h₁, h₂, Sym2.eq_swap.trans h⟩
    · obtain ⟨h₁, h₂, h⟩ := h
      exact ⟨h₁, h₂, Sym2.eq_swap.trans h⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro (i | i | i) x y v w h h'
    · exact .inl (h.2.2.1.trans h'.2.2.1.symm)
    · have := Sym2.eq_iff.mp (h.2.2.trans h'.2.2.symm)
      tauto
    · have := Sym2.eq_iff.mp (h.2.2.trans h'.2.2.symm)
      tauto
  edge_mem_iff_exists_isLink := by
    rintro (i | i | i)
    · exact ⟨fun h ↦ ⟨A i, A i, h.1, h.2, rfl, rfl⟩, fun ⟨_, _, h⟩ ↦ ⟨h.1, h.2.1⟩⟩
    · exact ⟨fun h ↦ ⟨spine g i, spine g (i + 1), h.1, h.2, rfl⟩,
        fun ⟨_, _, h⟩ ↦ ⟨h.1, h.2.1⟩⟩
    · exact ⟨fun h ↦ ⟨A i, B i, h.1, h.2, rfl⟩, fun ⟨_, _, h⟩ ↦ ⟨h.1, h.2.1⟩⟩
  left_mem_of_isLink := by
    rintro (i | i | i) x y h
    · obtain ⟨h₁, h₂, rfl, -⟩ := h
      exact ⟨h₁, h₂⟩
    · obtain ⟨h₁, h₂, h⟩ := h
      have hx : x ∈ s(spine g i, spine g (i + 1)) := h ▸ Sym2.mem_mk_left x y
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact spine_isIn h₁ (by omega)
      · exact spine_isIn (by omega) h₂
    · obtain ⟨h₁, h₂, h⟩ := h
      have hx : x ∈ s(A i, B i) := h ▸ Sym2.mem_mk_left x y
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact ⟨by omega, by omega⟩
      · exact ⟨h₁, h₂⟩

variable {g : ℕ}

@[simp]
theorem caterpillarOfLoops_isLink {e : CatEdge} {x y : CatVertex} :
    (caterpillarOfLoops g).IsLink e x y ↔ e.Links g x y := Iff.rfl

@[simp]
theorem mem_vertexSet_caterpillarOfLoops {x : CatVertex} :
    x ∈ V(caterpillarOfLoops g) ↔ x.IsIn g := Iff.rfl

@[simp]
theorem mem_edgeSet_caterpillarOfLoops {e : CatEdge} :
    e ∈ E(caterpillarOfLoops g) ↔ e.IsIn g := Iff.rfl

/-- The vertices, as a finite set: `A_1, …, A_g` and `B_2, …, B_{g-1}`. -/
theorem vertexSet_caterpillarOfLoops :
    V(caterpillarOfLoops g) =
      ↑((Finset.Icc 1 g).image A ∪ (Finset.Icc 2 (g - 1)).image B) := by
  ext (i | i)
  · simp [CatVertex.IsIn]
  · simp [CatVertex.IsIn]
    omega

/-- The edges, as a finite set: the loops, the path and the bridges. -/
theorem edgeSet_caterpillarOfLoops :
    E(caterpillarOfLoops g) =
      ↑((Finset.Icc 1 g).image loop ∪ (Finset.Icc 1 (g - 1)).image path ∪
        (Finset.Icc 2 (g - 1)).image bridge) := by
  ext (i | i | i) <;> simp [CatEdge.IsIn] <;> omega

instance : Finite V(caterpillarOfLoops g) := by
  rw [vertexSet_caterpillarOfLoops]
  exact Finset.finite_toSet _ |>.to_subtype

instance : Finite E(caterpillarOfLoops g) := by
  rw [edgeSet_caterpillarOfLoops]
  exact Finset.finite_toSet _ |>.to_subtype

/-- The caterpillar of loops of genus `g ≥ 2` has `2g - 2` vertices. -/
theorem caterpillarOfLoops_ncard_vertexSet (hg : 2 ≤ g) :
    V(caterpillarOfLoops g).ncard = 2 * g - 2 := by
  rw [vertexSet_caterpillarOfLoops, Set.ncard_coe_finset, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ (fun _ _ h ↦ A.inj h),
    Finset.card_image_of_injective _ (fun _ _ h ↦ B.inj h), Nat.card_Icc, Nat.card_Icc]
  · omega
  · rw [Finset.disjoint_left]
    intro x h₁ h₂
    simp only [Finset.mem_image] at h₁ h₂
    grind

/-- The caterpillar of loops of genus `g ≥ 2` has `3g - 3` edges. -/
theorem caterpillarOfLoops_ncard_edgeSet (hg : 2 ≤ g) :
    E(caterpillarOfLoops g).ncard = 3 * g - 3 := by
  rw [edgeSet_caterpillarOfLoops, Set.ncard_coe_finset, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (fun _ _ h ↦ loop.inj h),
    Finset.card_image_of_injective _ (fun _ _ h ↦ path.inj h),
    Finset.card_image_of_injective _ (fun _ _ h ↦ bridge.inj h), Nat.card_Icc, Nat.card_Icc,
    Nat.card_Icc]
  · omega
  all_goals
    rw [Finset.disjoint_left]
    intro x h₁ h₂
    simp only [Finset.mem_union, Finset.mem_image] at h₁ h₂
    grind

/-- Var26, Def. 3.5: the caterpillar of loops of genus `g ≥ 2` has genus `g`. -/
theorem caterpillarOfLoops_genus (hg : 2 ≤ g) : (caterpillarOfLoops g).genus = g := by
  rw [genus_def, caterpillarOfLoops_ncard_vertexSet hg, caterpillarOfLoops_ncard_edgeSet hg]
  omega

/-! ### Incidences and valencies -/

theorem caterpillarOfLoops_inc_A {e : CatEdge} {i : ℕ} :
    (caterpillarOfLoops g).Inc e (A i) ↔
      (1 ≤ i ∧ i ≤ g ∧ e = loop i) ∨ (2 ≤ i ∧ i + 1 ≤ g ∧ e = bridge i) ∨
        (i = 1 ∧ 2 ≤ g ∧ e = path 1) ∨ (i = g ∧ 2 ≤ g ∧ e = path (g - 1)) := by
  rcases e with j | j | j <;>
    simp only [Inc, caterpillarOfLoops_isLink, CatEdge.Links, exists_and_left, exists_mk_eq_iff,
      A_eq_spine_iff, reduceCtorEq, loop.injEq, path.injEq, bridge.injEq, exists_eq, and_true,
      and_false, or_false, false_or, A.injEq] <;> omega

theorem caterpillarOfLoops_inc_B {e : CatEdge} {i : ℕ} :
    (caterpillarOfLoops g).Inc e (B i) ↔ 2 ≤ i ∧ i + 1 ≤ g ∧
      (e = path (i - 1) ∨ e = path i ∨ e = bridge i) := by
  rcases e with j | j | j <;>
    simp only [Inc, caterpillarOfLoops_isLink, CatEdge.Links, exists_and_left, exists_mk_eq_iff,
      B_eq_spine_iff, reduceCtorEq, path.injEq, bridge.injEq, false_and, and_false, or_false,
      false_or, B.injEq] <;> first | omega | grind

/-- The loops of the caterpillar of loops are the `loop i` at `A_i`. -/
theorem caterpillarOfLoops_isLoopAt_iff {e : CatEdge} {x : CatVertex} :
    (caterpillarOfLoops g).IsLoopAt e x ↔ ∃ i, 1 ≤ i ∧ i ≤ g ∧ e = loop i ∧ x = A i := by
  rcases e with j | j | j
  · change CatEdge.Links g (loop j) x x ↔ _
    constructor
    · rintro ⟨h₁, h₂, rfl, -⟩
      exact ⟨j, h₁, h₂, rfl, rfl⟩
    · rintro ⟨i, h₁, h₂, h, rfl⟩
      cases h
      exact ⟨h₁, h₂, rfl, rfl⟩
  · simp only [IsLoopAt, caterpillarOfLoops_isLink, CatEdge.Links, reduceCtorEq, false_and,
      and_false, exists_false, iff_false, not_and]
    intro _ _ h
    rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    · rw [h₁] at h₂
      unfold spine at h₂
      split_ifs at h₂ <;> simp_all
  · simp only [IsLoopAt, caterpillarOfLoops_isLink, CatEdge.Links, reduceCtorEq, false_and,
      and_false, exists_false, iff_false, not_and]
    intro _ _ h
    rcases Sym2.eq_iff.mp h with ⟨rfl, h₂⟩ | ⟨rfl, h₂⟩ <;> simp_all

/-- Var26, Def. 3.5: for `g ≥ 2` every vertex of the caterpillar of loops is trivalent (a loop
counts twice): `A_i` has its loop and one more edge, `B_i` has two path edges and a bridge. -/
theorem caterpillarOfLoops_degree (hg : 2 ≤ g) {x : CatVertex}
    (hx : x ∈ V(caterpillarOfLoops g)) : (caterpillarOfLoops g).degree x = 3 := by
  rw [degree_def, incidenceCount_def]
  rcases x with i | i
  · obtain ⟨h₁, h₂⟩ := hx
    have hloop : (caterpillarOfLoops g).loopSet (A i) = {loop i} := by
      ext e
      simp only [loopSet, Set.mem_ofPred_eq, caterpillarOfLoops_isLoopAt_iff, A.injEq,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, -, -, rfl, rfl⟩
        rfl
      · rintro rfl
        exact ⟨i, h₁, h₂, rfl, rfl⟩
    have hinc : (caterpillarOfLoops g).incidenceSet (A i) =
        {loop i, if i = 1 then path 1 else if i = g then path (g - 1) else bridge i} := by
      ext e
      simp only [incidenceSet, Set.mem_ofPred_eq, caterpillarOfLoops_inc_A, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      split_ifs <;> rcases e with j | j | j <;> simp <;> omega
    rw [hloop, hinc, Set.ncard_singleton, Set.ncard_pair (by split_ifs <;> simp)]
  · obtain ⟨h₁, h₂⟩ := hx
    have hloop : (caterpillarOfLoops g).loopSet (B i) = ∅ := by
      ext e
      simp [loopSet, caterpillarOfLoops_isLoopAt_iff]
    have hinc : (caterpillarOfLoops g).incidenceSet (B i) = {path (i - 1), path i, bridge i} := by
      ext e
      simp only [incidenceSet, Set.mem_ofPred_eq, caterpillarOfLoops_inc_B, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      tauto
    rw [hloop, hinc, Set.ncard_empty, Set.ncard_insert_of_notMem (by simp; omega),
      Set.ncard_pair (by simp)]

/-! ### Bridges -/

/-- The position of a vertex along the path: `A_i` and `B_i` are at position `i`. -/
def CatVertex.pos : CatVertex → ℕ
  | A i => i
  | B i => i

@[simp]
theorem CatVertex.pos_A (i : ℕ) : (A i).pos = i := rfl

@[simp]
theorem CatVertex.pos_B (i : ℕ) : (B i).pos = i := rfl

@[simp]
theorem CatVertex.pos_spine (g j : ℕ) : (spine g j).pos = j := by
  unfold spine
  split_ifs <;> rfl

/-- The edge `h_i` of the path is a bridge: it is the edge cut of the vertices at positions at
most `i`. -/
theorem caterpillarOfLoops_isBridge_path {i : ℕ} (h₁ : 1 ≤ i) (h₂ : i + 1 ≤ g) :
    (caterpillarOfLoops g).IsBridge (path i) := by
  suffices hcut : (caterpillarOfLoops g).edgeCut {x | x.pos ≤ i} = {path i} by
    unfold IsBridge
    rw [← hcut]
    exact isEdgeCut_edgeCut _ _
  refine Set.ext fun e ↦ ⟨fun he ↦ ?_, ?_⟩
  · obtain ⟨u, v, huv, hu, hv⟩ := mem_edgeCut_iff.mp he
    change u.pos ≤ i at hu
    change ¬ v.pos ≤ i at hv
    rcases e with j | j | j
    · obtain ⟨-, -, rfl, rfl⟩ := huv
      exact absurd hu hv
    · obtain ⟨-, -, h⟩ := huv
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [pos_spine] at hu
        rw [pos_spine] at hv
        exact congrArg path (by omega)
      · rw [pos_spine] at hu hv
        omega
    · obtain ⟨-, -, h⟩ := huv
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd hu hv
  · rintro rfl
    exact mem_edgeCut_iff.mpr ⟨spine g i, spine g (i + 1), ⟨h₁, h₂, rfl⟩, by simp, by simp⟩

/-- The bridge of the lollipop at `B_i` is a bridge: it is the edge cut of `{A_i}`. -/
theorem caterpillarOfLoops_isBridge_bridge {i : ℕ} (h₁ : 2 ≤ i) (h₂ : i + 1 ≤ g) :
    (caterpillarOfLoops g).IsBridge (bridge i) := by
  suffices hcut : (caterpillarOfLoops g).edgeCut {A i} = {bridge i} by
    unfold IsBridge
    rw [← hcut]
    exact isEdgeCut_edgeCut _ _
  refine Set.ext fun e ↦ ⟨fun he ↦ ?_, ?_⟩
  · obtain ⟨u, v, huv, hu, hv⟩ := mem_edgeCut_iff.mp he
    rw [Set.mem_singleton_iff] at hu hv
    subst hu
    rcases e with j | j | j
    · obtain ⟨-, -, h, rfl⟩ := huv
      exact (hv h.symm).elim
    · obtain ⟨-, hj₂, h⟩ := huv
      rcases Sym2.eq_iff.mp h with ⟨h', -⟩ | ⟨h', -⟩ <;>
        · rw [A_eq_spine_iff] at h'
          omega
    · obtain ⟨-, -, h⟩ := huv
      rcases Sym2.eq_iff.mp h with ⟨h', -⟩ | ⟨h', -⟩
      · cases h'
        rfl
      · cases h'
  · rintro rfl
    exact mem_edgeCut_iff.mpr ⟨A i, B i, ⟨h₁, h₂, rfl⟩, rfl, by simp⟩

/-- The bridge at the vertex `A_i` carrying a loop: `h_1` at `A_1`, `h_{g-1}` at `A_g`, and the
lollipop bridge `b_i` at the other `A_i` (Var26, proof of Lemma 3.9: Lemma 3.8 applies at every
`A_i`). -/
def CatEdge.bridgeAt (g i : ℕ) : CatEdge :=
  if i = 1 then path 1 else if i = g then path (g - 1) else bridge i

theorem caterpillarOfLoops_isBridge_bridgeAt (hg : 2 ≤ g) {i : ℕ} (h₁ : 1 ≤ i) (h₂ : i ≤ g) :
    (caterpillarOfLoops g).IsBridge (bridgeAt g i) := by
  unfold bridgeAt
  split_ifs with h h'
  · exact caterpillarOfLoops_isBridge_path le_rfl hg
  · exact caterpillarOfLoops_isBridge_path (by omega) (by omega)
  · exact caterpillarOfLoops_isBridge_bridge (by omega) (by omega)

theorem caterpillarOfLoops_isLink_bridgeAt (hg : 2 ≤ g) {i : ℕ} (h₁ : 1 ≤ i) (h₂ : i ≤ g) :
    ∃ y, (caterpillarOfLoops g).IsLink (bridgeAt g i) (A i) y := by
  unfold bridgeAt
  split_ifs with h h'
  · subst h
    exact ⟨spine g 2, le_rfl, hg, by simp [spine]⟩
  · subst h'
    exact ⟨spine i (i - 1), by omega, by omega, by
      rw [Sym2.eq_swap, show i - 1 + 1 = i by omega]
      simp [spine]⟩
  · exact ⟨B i, by omega, by omega, rfl⟩

/-- For `g ≥ 3` the bridges at different `A_i` are different edges. -/
theorem CatEdge.bridgeAt_injective (hg : 3 ≤ g) : Function.Injective (bridgeAt g) := by
  intro i j h
  unfold bridgeAt at h
  split_ifs at h <;> simp only [path.injEq, bridge.injEq] at h <;> omega

/-! ### Sanity examples -/

/-- `g = 2`: the dumbbell, two vertices and three edges. -/
example : V(caterpillarOfLoops 2).ncard = 2 ∧ E(caterpillarOfLoops 2).ncard = 3 :=
  ⟨caterpillarOfLoops_ncard_vertexSet le_rfl, caterpillarOfLoops_ncard_edgeSet le_rfl⟩

/-- `g = 4`: six vertices and nine edges, of genus 4. -/
example : V(caterpillarOfLoops 4).ncard = 6 ∧ E(caterpillarOfLoops 4).ncard = 9 ∧
    (caterpillarOfLoops 4).genus = 4 :=
  ⟨caterpillarOfLoops_ncard_vertexSet (by decide),
    caterpillarOfLoops_ncard_edgeSet (by decide), caterpillarOfLoops_genus (by decide)⟩

/-- Degenerate, `g = 1`: a single loop at `A_1`, with no path edge. -/
example : (caterpillarOfLoops 1).IsLoopAt (loop 1) (A 1) ∧
    path 1 ∉ E(caterpillarOfLoops 1) :=
  ⟨caterpillarOfLoops_isLoopAt_iff.mpr ⟨1, le_rfl, le_rfl, rfl, rfl⟩, by simp [CatEdge.IsIn]⟩

/-- In genus 4 the path edge `h_2` joins `B_2` and `B_3`, and is not a loop. -/
example : (caterpillarOfLoops 4).IsLink (path 2) (B 2) (B 3) ∧
    ¬ (caterpillarOfLoops 4).IsLoopAt (path 2) (B 2) := by
  refine ⟨⟨le_rfl.trans (by decide), by decide, ?_⟩, ?_⟩
  · simp [spine]
  · simp [caterpillarOfLoops_isLoopAt_iff]

end DV19
