/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.Caterpillar

/-!
# The tree below a caterpillar of loops (Var26, Lemma 3.9, Figure 280)

Var26, proof of Lemma 3.9 (L828–834) and Figure 280: every `φ ∈ 𝔽𝔻^CL_g` maps the non-dangling
part of its source onto the same tree `T^CL_g`. Each `A_i` lies over a divalent vertex `u_i`, each
`B_i` over a trivalent vertex `w_i`, and the loop at `A_i` passes over the leaf edge `t_i` from
`u_i` to the leaf `v_i`; the bridge at `B_i` passes over the edge from `u_i` to `w_i`, and the
spine `h_1, …, h_{g-1}` over the path `u_1, w_2, …, w_{g-1}, u_g`.

The vertices are named `CatTVertex.u i`, `CatTVertex.v i` (the paper's `u_i`, `v_i`) and
`CatTVertex.w i` (unnamed in the paper). The edges reuse the names of the caterpillar's edges,
`CatEdge`: the edge of `T^CL_g` named `e` is the one that `e` passes over, so the bijection `τ :
E(H^CL_g) ≃ E(T)` of `DV19.GluingDatum.IsFD.caterpillar_passesOver_iff` is the identity on names
for the morphisms built over this tree (Var26, Prop. 3.10(2)).

Mathlib and Tau Ceti have no constructor of a `Graph` from a map from edges to `Sym2` on a subset
of the vertices (DV19's `Graph.ofEnds` puts every element of the types in the graph), so the tree
is given by its links, like `DV19.caterpillarOfLoops`.

## Main definitions

* `DV19.CatVertex.toTree`: the vertex of `T^CL_g` below a vertex of the caterpillar.
* `DV19.CatEdge.treeEnds g e`: the ends of the edge `e` of `T^CL_g`.
* `DV19.caterpillarTree g : Graph CatTVertex CatEdge`: the tree `T^CL_g`.

## Main statements

* `DV19.isTree_caterpillarTree`: `T^CL_g` is a tree, with `3g - 2` vertices and `3g - 3` edges.
* `DV19.caterpillarTree_degree_u`, `DV19.caterpillarTree_degree_v`,
  `DV19.caterpillarTree_degree_w`: `u_i` is divalent, `v_i` a leaf and `w_i` trivalent.
-/

@[expose] public section

open Graph

namespace DV19

/-- Var26, Figure 280: names for the vertices of the tree `T^CL_g` below the caterpillar of loops.
Only `u i`, `v i` with `1 ≤ i ≤ g` and `w i` with `2 ≤ i ≤ g - 1` are vertices of
`DV19.caterpillarTree g`. -/
inductive CatTVertex where
  /-- The divalent vertex `u_i` below `A_i`. -/
  | u (i : ℕ)
  /-- The leaf `v_i` at the end of the leaf edge below the loop at `A_i`. -/
  | v (i : ℕ)
  /-- The trivalent vertex below `B_i`. -/
  | w (i : ℕ)
  deriving DecidableEq

/-- Which names are vertices of `T^CL_g`. -/
def CatTVertex.IsIn (g : ℕ) : CatTVertex → Prop
  | .u i => 1 ≤ i ∧ i ≤ g
  | .v i => 1 ≤ i ∧ i ≤ g
  | .w i => 2 ≤ i ∧ i + 1 ≤ g

open CatVertex CatEdge

/-- The vertex of `T^CL_g` below a vertex of the caterpillar of loops: `u_i` below `A_i`, `w_i`
below `B_i`. -/
def CatVertex.toTree : CatVertex → CatTVertex
  | A i => .u i
  | B i => .w i

namespace CatVertex

variable {x : CatVertex} {g i : ℕ}

@[simp] theorem toTree_A (i : ℕ) : (A i).toTree = .u i := rfl

@[simp] theorem toTree_B (i : ℕ) : (B i).toTree = .w i := rfl

theorem toTree_injective : Function.Injective toTree := by
  rintro (i | i) (j | j) h <;> simp_all [toTree]

@[simp] theorem toTree_eq_u_iff : x.toTree = .u i ↔ x = A i := by cases x <;> simp [toTree]

@[simp] theorem u_eq_toTree_iff : .u i = x.toTree ↔ A i = x := by cases x <;> simp [toTree]

@[simp] theorem toTree_eq_w_iff : x.toTree = .w i ↔ x = B i := by cases x <;> simp [toTree]

@[simp] theorem w_eq_toTree_iff : .w i = x.toTree ↔ B i = x := by cases x <;> simp [toTree]

@[simp] theorem toTree_ne_v : x.toTree ≠ .v i := by cases x <;> simp [toTree]

@[simp] theorem v_ne_toTree : .v i ≠ x.toTree := by cases x <;> simp [toTree]

@[simp] theorem isIn_toTree : x.toTree.IsIn g ↔ x.IsIn g := by cases x <;> rfl

end CatVertex

/-- Var26, Figure 280: the ends of the edge of `T^CL_g` named `e`: the leaf edge `u_i v_i` below
the loop at `A_i`, the edge `u_i w_i` below the bridge at `B_i`, and the path edges below the
spine. -/
def CatEdge.treeEnds (g : ℕ) : CatEdge → Sym2 CatTVertex
  | loop i => s(.u i, .v i)
  | path i => s((spine g i).toTree, (spine g (i + 1)).toTree)
  | bridge i => s(.u i, .w i)

namespace CatEdge

variable {g : ℕ}

/-- The ends of an edge of `T^CL_g` are vertices of `T^CL_g`. -/
theorem isIn_of_mem_treeEnds {e : CatEdge} {x : CatTVertex} (he : e.IsIn g)
    (hx : x ∈ e.treeEnds g) : x.IsIn g := by
  rcases e with i | i | i <;> obtain ⟨h₁, h₂⟩ := he <;> rcases Sym2.mem_iff.mp hx with rfl | rfl
  · exact ⟨h₁, h₂⟩
  · exact ⟨h₁, h₂⟩
  · exact isIn_toTree.mpr (spine_isIn h₁ (by omega))
  · exact isIn_toTree.mpr (spine_isIn (by omega) h₂)
  · exact ⟨by omega, by omega⟩
  · exact ⟨h₁, h₂⟩

/-- No edge of `T^CL_g` is a loop. -/
theorem not_isDiag_treeEnds (e : CatEdge) : ¬ (e.treeEnds g).IsDiag := by
  rcases e with i | i | i <;> simp only [treeEnds, Sym2.mk_isDiag_iff]
  · simp
  · intro h
    simpa using congrArg CatVertex.pos (toTree_injective h)
  · simp

end CatEdge

/-- Var26, proof of Lemma 3.9 and Figure 280: the tree `T^CL_g` below the caterpillar of loops of
genus `g`. Its edges have the names of the caterpillar's edges: `loop i` is the leaf edge from
`u_i` to the leaf `v_i`, `bridge i` joins `u_i` to `w_i`, and `path 1, …, path (g - 1)` form the
path `u_1, w_2, …, w_{g-1}, u_g` (`DV19.CatEdge.treeEnds`). -/
def caterpillarTree (g : ℕ) : Graph CatTVertex CatEdge where
  vertexSet := {x | x.IsIn g}
  edgeSet := {e | e.IsIn g}
  IsLink e x y := e.IsIn g ∧ s(x, y) = e.treeEnds g
  isLink_symm _ _ := ⟨fun _ _ h ↦ ⟨h.1, Sym2.eq_swap.trans h.2⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w ⟨-, h⟩ ⟨-, h'⟩
    have := Sym2.eq_iff.mp (h.trans h'.symm)
    tauto
  edge_mem_iff_exists_isLink e := by
    refine ⟨fun he ↦ ?_, fun ⟨_, _, he, _⟩ ↦ he⟩
    rcases e with i | i | i
    exacts [⟨_, _, he, rfl⟩, ⟨_, _, he, rfl⟩, ⟨_, _, he, rfl⟩]
  left_mem_of_isLink _ x y h := CatEdge.isIn_of_mem_treeEnds h.1 (h.2 ▸ Sym2.mem_mk_left x y)

variable {g : ℕ}

@[simp]
theorem caterpillarTree_isLink {e : CatEdge} {x y : CatTVertex} :
    (caterpillarTree g).IsLink e x y ↔ e.IsIn g ∧ s(x, y) = e.treeEnds g := Iff.rfl

@[simp]
theorem mem_vertexSet_caterpillarTree {x : CatTVertex} :
    x ∈ V(caterpillarTree g) ↔ x.IsIn g := Iff.rfl

@[simp]
theorem mem_edgeSet_caterpillarTree {e : CatEdge} :
    e ∈ E(caterpillarTree g) ↔ e.IsIn g := Iff.rfl

/-- `T^CL_g` and the caterpillar of loops have the same edge names. -/
theorem edgeSet_caterpillarTree : E(caterpillarTree g) = E(caterpillarOfLoops g) := rfl

theorem caterpillarTree_inc {e : CatEdge} {x : CatTVertex} :
    (caterpillarTree g).Inc e x ↔ e.IsIn g ∧ x ∈ e.treeEnds g := by
  constructor
  · rintro ⟨y, he, h⟩
    exact ⟨he, h ▸ Sym2.mem_mk_left x y⟩
  · rintro ⟨he, hx⟩
    obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hx
    exact ⟨y, he, hy.symm⟩

instance : (caterpillarTree g).Loopless where
  not_isLoopAt e _ h := CatEdge.not_isDiag_treeEnds e (h.2 ▸ Sym2.mk_isDiag_iff.mpr rfl)

/-- The vertices, as a finite set: `u_1, …, u_g`, `v_1, …, v_g` and `w_2, …, w_{g-1}`. -/
theorem vertexSet_caterpillarTree :
    V(caterpillarTree g) = ↑((Finset.Icc 1 g).image CatTVertex.u ∪
      (Finset.Icc 1 g).image CatTVertex.v ∪ (Finset.Icc 2 (g - 1)).image CatTVertex.w) := by
  ext (i | i | i) <;> simp [CatTVertex.IsIn]
  omega

instance : Finite V(caterpillarTree g) := by
  rw [vertexSet_caterpillarTree]
  exact Finset.finite_toSet _ |>.to_subtype

instance : Finite E(caterpillarTree g) := inferInstanceAs (Finite E(caterpillarOfLoops g))

noncomputable instance : Fintype E(caterpillarTree g) := Fintype.ofFinite _

/-- `T^CL_g` has `3g - 2` vertices, for `g ≥ 2`. -/
theorem caterpillarTree_ncard_vertexSet (hg : 2 ≤ g) :
    V(caterpillarTree g).ncard = 3 * g - 2 := by
  rw [vertexSet_caterpillarTree, Set.ncard_coe_finset, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ (fun _ _ h ↦ CatTVertex.u.inj h),
    Finset.card_image_of_injective _ (fun _ _ h ↦ CatTVertex.v.inj h),
    Finset.card_image_of_injective _ (fun _ _ h ↦ CatTVertex.w.inj h), Nat.card_Icc,
    Nat.card_Icc]
  · omega
  all_goals
    rw [Finset.disjoint_left]
    intro x h₁ h₂
    simp only [Finset.mem_union, Finset.mem_image] at h₁ h₂
    grind

/-- `T^CL_g` has `3g - 3` edges, for `g ≥ 2`. -/
theorem caterpillarTree_ncard_edgeSet (hg : 2 ≤ g) : E(caterpillarTree g).ncard = 3 * g - 3 :=
  caterpillarOfLoops_ncard_edgeSet hg

/-- `T^CL_g` is connected: every vertex is reached from `u_1` along the spine path, a bridge and
a leaf edge. -/
theorem caterpillarTree_connected (hg : 1 ≤ g) : (caterpillarTree g).Connected := by
  have hu₁ : CatTVertex.u 1 ∈ V(caterpillarTree g) := ⟨le_rfl, hg⟩
  have hspine : ∀ j, 1 ≤ j → j ≤ g →
      (caterpillarTree g).Reachable (.u 1) (spine g j).toTree := by
    intro j h₁ h₂
    induction j, h₁ using Nat.le_induction with
    | base =>
      rw [spine_eq_A_iff.mpr ⟨rfl, .inl rfl⟩]
      exact Reachable.refl hu₁
    | succ j hj ih =>
      exact (ih (by omega)).trans (IsLink.reachable (e := path j) ⟨⟨hj, h₂⟩, rfl⟩)
  have hu : ∀ i, 1 ≤ i → i ≤ g → (caterpillarTree g).Reachable (.u 1) (.u i) := by
    intro i h₁ h₂
    by_cases hi : i = 1 ∨ i = g
    · simpa [spine_eq_A_iff.mpr ⟨rfl, hi⟩] using hspine i h₁ h₂
    · have hB : spine g i = B i := spine_eq_B_iff.mpr ⟨rfl, by omega, by omega⟩
      refine (hspine i h₁ h₂).trans ?_
      rw [hB]
      exact IsLink.reachable (e := bridge i) ⟨⟨by omega, by omega⟩, Sym2.eq_swap⟩
  have hall : ∀ x, x ∈ V(caterpillarTree g) → (caterpillarTree g).Reachable (.u 1) x := by
    rintro (i | i | i) hx
    · exact hu i hx.1 hx.2
    · exact (hu i hx.1 hx.2).trans (IsLink.reachable (e := loop i) ⟨hx, rfl⟩)
    · obtain ⟨h₁, h₂⟩ := hx
      have hB : spine g i = B i := spine_eq_B_iff.mpr ⟨rfl, by omega, by omega⟩
      simpa [hB] using hspine i (by omega) (by omega)
  rw [connected_iff_forall_reachable]
  exact ⟨⟨_, hu₁⟩, fun x y hx hy ↦ (hall x hx).symm.trans (hall y hy)⟩

/-- `T^CL_g` has genus `0`, for `g ≥ 2`. -/
theorem caterpillarTree_genus (hg : 2 ≤ g) : (caterpillarTree g).genus = 0 := by
  rw [genus_def, caterpillarTree_ncard_vertexSet hg, caterpillarTree_ncard_edgeSet hg]
  omega

/-- Var26, Lemma 3.9: `T^CL_g` is a tree, for `g ≥ 2`. -/
theorem isTree_caterpillarTree (hg : 2 ≤ g) : (caterpillarTree g).IsTree :=
  (isTree_iff_connected_and_genus_eq_zero _).mpr
    ⟨caterpillarTree_connected (by omega), caterpillarTree_genus hg⟩

/-! ### Incidences and valencies -/

theorem caterpillarTree_inc_u {e : CatEdge} {i : ℕ} :
    (caterpillarTree g).Inc e (.u i) ↔
      (1 ≤ i ∧ i ≤ g ∧ e = loop i) ∨ (2 ≤ i ∧ i + 1 ≤ g ∧ e = bridge i) ∨
        (i = 1 ∧ 2 ≤ g ∧ e = path 1) ∨ (i = g ∧ 2 ≤ g ∧ e = path (g - 1)) := by
  rw [caterpillarTree_inc]
  rcases e with j | j | j <;>
    simp only [CatEdge.IsIn, CatEdge.treeEnds, Sym2.mem_iff, CatTVertex.u.injEq, reduceCtorEq,
      u_eq_toTree_iff, A_eq_spine_iff, loop.injEq, path.injEq, bridge.injEq, or_false,
      false_or, and_false] <;> omega

theorem caterpillarTree_inc_v {e : CatEdge} {i : ℕ} :
    (caterpillarTree g).Inc e (.v i) ↔ 1 ≤ i ∧ i ≤ g ∧ e = loop i := by
  rw [caterpillarTree_inc]
  rcases e with j | j | j <;>
    simp only [CatEdge.IsIn, CatEdge.treeEnds, Sym2.mem_iff, CatTVertex.v.injEq, reduceCtorEq,
      v_ne_toTree, loop.injEq, false_or, or_self, and_false]
  omega

theorem caterpillarTree_inc_w {e : CatEdge} {i : ℕ} :
    (caterpillarTree g).Inc e (.w i) ↔ 2 ≤ i ∧ i + 1 ≤ g ∧
      (e = path (i - 1) ∨ e = path i ∨ e = bridge i) := by
  rw [caterpillarTree_inc]
  rcases e with j | j | j <;>
    simp only [CatEdge.IsIn, CatEdge.treeEnds, Sym2.mem_iff, CatTVertex.w.injEq, reduceCtorEq,
      w_eq_toTree_iff, B_eq_spine_iff, path.injEq, bridge.injEq, or_false, false_or,
      and_false] <;> omega

/-- An edge of `T^CL_g` is at the vertex below `x` exactly when the caterpillar's edge of the same
name is at `x`. -/
theorem caterpillarTree_inc_toTree {e : CatEdge} {x : CatVertex} :
    (caterpillarTree g).Inc e x.toTree ↔ (caterpillarOfLoops g).Inc e x := by
  cases x with
  | A i => rw [toTree_A, caterpillarTree_inc_u, caterpillarOfLoops_inc_A]
  | B i => rw [toTree_B, caterpillarTree_inc_w, caterpillarOfLoops_inc_B]

/-- The edges at `u_i`: the leaf edge `loop i` and the edge below the bridge at `A_i`. -/
theorem caterpillarTree_incidenceSet_u (hg : 2 ≤ g) {i : ℕ} (h₁ : 1 ≤ i) (h₂ : i ≤ g) :
    (caterpillarTree g).incidenceSet (.u i) = {loop i, bridgeAt g i} := by
  ext e
  simp only [incidenceSet, Set.mem_ofPred_eq, caterpillarTree_inc_u, Set.mem_insert_iff,
    Set.mem_singleton_iff, bridgeAt]
  split_ifs <;> rcases e with j | j | j <;> simp <;> omega

/-- The edge at the leaf `v_i`: the leaf edge `loop i`. -/
theorem caterpillarTree_incidenceSet_v {i : ℕ} (h₁ : 1 ≤ i) (h₂ : i ≤ g) :
    (caterpillarTree g).incidenceSet (.v i) = {loop i} := by
  ext e
  simp only [incidenceSet, Set.mem_ofPred_eq, caterpillarTree_inc_v, Set.mem_singleton_iff]
  tauto

/-- The edges at `w_i`: the path edges `path (i - 1)`, `path i` and the edge `bridge i`. -/
theorem caterpillarTree_incidenceSet_w {i : ℕ} (h₁ : 2 ≤ i) (h₂ : i + 1 ≤ g) :
    (caterpillarTree g).incidenceSet (.w i) = {path (i - 1), path i, bridge i} := by
  ext e
  simp only [incidenceSet, Set.mem_ofPred_eq, caterpillarTree_inc_w, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  tauto

/-- `u_i` is divalent: the leaf edge below the loop at `A_i` and the edge below the bridge at
`A_i` (`DV19.CatEdge.bridgeAt`). -/
theorem caterpillarTree_degree_u (hg : 2 ≤ g) {i : ℕ} (h₁ : 1 ≤ i) (h₂ : i ≤ g) :
    (caterpillarTree g).degree (.u i) = 2 := by
  rw [degree_eq_incidenceCount, incidenceCount_def, caterpillarTree_incidenceSet_u hg h₁ h₂,
    Set.ncard_pair (by unfold bridgeAt; split_ifs <;> simp)]

/-- `v_i` is a leaf. -/
theorem caterpillarTree_degree_v {i : ℕ} (h₁ : 1 ≤ i) (h₂ : i ≤ g) :
    (caterpillarTree g).degree (.v i) = 1 := by
  rw [degree_eq_incidenceCount, incidenceCount_def, caterpillarTree_incidenceSet_v h₁ h₂,
    Set.ncard_singleton]

/-- `w_i` is trivalent: two path edges and the edge below the bridge at `B_i`. -/
theorem caterpillarTree_degree_w {i : ℕ} (h₁ : 2 ≤ i) (h₂ : i + 1 ≤ g) :
    (caterpillarTree g).degree (.w i) = 3 := by
  rw [degree_eq_incidenceCount, incidenceCount_def, caterpillarTree_incidenceSet_w h₁ h₂,
    Set.ncard_insert_of_notMem (by simp; omega), Set.ncard_pair (by simp)]

/-! ### Sums over the vertices and the edges -/

/-- A sum over the vertices of `T^CL_g`: the `u_i`, the `v_i` (`1 ≤ i ≤ g`) and the `w_i`
(`2 ≤ i ≤ g - 1`). -/
theorem sum_vertexSet_caterpillarTree {M : Type*} [AddCommMonoid M]
    [Fintype V(caterpillarTree g)] (f : CatTVertex → M) :
    ∑ x : V(caterpillarTree g), f x.val = ∑ j ∈ Finset.range g, f (.u (j + 1)) +
      ∑ j ∈ Finset.range g, f (.v (j + 1)) + ∑ j ∈ Finset.range (g - 2), f (.w (j + 2)) := by
  classical
  rw [← Finset.sum_subtype (((Finset.range g).image fun j ↦ CatTVertex.u (j + 1)) ∪
      ((Finset.range g).image fun j ↦ CatTVertex.v (j + 1)) ∪
      ((Finset.range (g - 2)).image fun j ↦ CatTVertex.w (j + 2)))
      (p := (· ∈ V(caterpillarTree g))) ?_ f]
  · rw [Finset.sum_union, Finset.sum_union, Finset.sum_image, Finset.sum_image, Finset.sum_image]
    all_goals first
      | exact fun a _ b _ h ↦ by simpa using h
      | simp [Finset.disjoint_left]
  · rintro (i | i | i) <;>
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, CatTVertex.u.injEq,
        CatTVertex.v.injEq, CatTVertex.w.injEq, reduceCtorEq, and_false, exists_false, or_false,
        false_or, mem_vertexSet_caterpillarTree, CatTVertex.IsIn]
    · exact ⟨fun ⟨a, ha, h⟩ ↦ by omega, fun h ↦ ⟨i - 1, by omega, by omega⟩⟩
    · exact ⟨fun ⟨a, ha, h⟩ ↦ by omega, fun h ↦ ⟨i - 1, by omega, by omega⟩⟩
    · exact ⟨fun ⟨a, ha, h⟩ ↦ by omega, fun h ↦ ⟨i - 2, by omega, by omega⟩⟩

/-- A sum over the edges of `T^CL_g`: the leaf edges `loop i` (`1 ≤ i ≤ g`), the path edges
`path i` (`1 ≤ i ≤ g - 1`) and the edges `bridge i` (`2 ≤ i ≤ g - 1`). -/
theorem sum_edgeSet_caterpillarTree {M : Type*} [AddCommMonoid M]
    [Fintype E(caterpillarTree g)] (f : CatEdge → M) :
    ∑ e : E(caterpillarTree g), f e.val = ∑ j ∈ Finset.range g, f (loop (j + 1)) +
      ∑ j ∈ Finset.range (g - 1), f (path (j + 1)) +
        ∑ j ∈ Finset.range (g - 2), f (bridge (j + 2)) := by
  classical
  rw [← Finset.sum_subtype (((Finset.range g).image fun j ↦ loop (j + 1)) ∪
      ((Finset.range (g - 1)).image fun j ↦ path (j + 1)) ∪
      ((Finset.range (g - 2)).image fun j ↦ bridge (j + 2)))
      (p := (· ∈ E(caterpillarTree g))) ?_ f]
  · rw [Finset.sum_union, Finset.sum_union, Finset.sum_image, Finset.sum_image, Finset.sum_image]
    all_goals first
      | exact fun a _ b _ h ↦ by simpa using h
      | simp [Finset.disjoint_left]
  · rintro (i | i | i) <;>
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, loop.injEq, path.injEq,
        bridge.injEq, reduceCtorEq, and_false, exists_false, or_false, false_or,
        mem_edgeSet_caterpillarTree, CatEdge.IsIn]
    · exact ⟨fun ⟨a, ha, h⟩ ↦ by omega, fun h ↦ ⟨i - 1, by omega, by omega⟩⟩
    · exact ⟨fun ⟨a, ha, h⟩ ↦ by omega, fun h ↦ ⟨i - 1, by omega, by omega⟩⟩
    · exact ⟨fun ⟨a, ha, h⟩ ↦ by omega, fun h ↦ ⟨i - 2, by omega, by omega⟩⟩

/-! ### Sanity examples -/

/-- Genus 4: `T^CL_4` is a tree with `10` vertices, and `w_2` is trivalent. -/
example : (caterpillarTree 4).IsTree ∧ V(caterpillarTree 4).ncard = 10 ∧
    (caterpillarTree 4).degree (.w 2) = 3 :=
  ⟨isTree_caterpillarTree (by omega), caterpillarTree_ncard_vertexSet (by omega),
    caterpillarTree_degree_w le_rfl (by omega)⟩

/-- Degenerate: in genus 2 (below the dumbbell) there is no `w`, and `path 1` joins `u_1` to
`u_2`. -/
example : CatTVertex.w 2 ∉ V(caterpillarTree 2) ∧
    (caterpillarTree 2).IsLink (path 1) (.u 1) (.u 2) := by
  refine ⟨by simp [CatTVertex.IsIn], ⟨by simp [CatEdge.IsIn], ?_⟩⟩
  simp [CatEdge.treeEnds, spine]

/-- The leaf edge below a loop is not a loop of `T^CL_g`. -/
example : ¬ (caterpillarTree 4).IsLoopAt (loop 1) (.u 1) :=
  (caterpillarTree 4).not_isLoopAt _ _

end DV19
