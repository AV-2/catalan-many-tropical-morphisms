/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.Degree
public import DV19.ForMathlib.Graph.Genus
public import TauCeti.Combinatorics.Graph.Isomorphism.Basic

/-!
# Attaching loops

`G.addLoops C` is `G` with a new loop `inr c` at each vertex `c ∈ C` of `G`; the vertices are those
of `G` and the old edges are `inl _`. Marks `c ∈ C` that are not vertices of `G` are ignored. A
marked vertex gains valency 2 (`Graph.degree_addLoops`), connectedness does not change
(`Graph.connected_addLoops_iff`) and each loop adds one to the genus (`Graph.genus_addLoops`). An
isomorphism `G ≅ G'` matching `C` with `C'` extends to the graphs with loops
(`Graph.Iso.addLoops`); conversely, an isomorphism of the graphs with loops that keeps old edges
old in both directions restricts to `G ≅ G'` (`Graph.Iso.ofAddLoops`). It is the loop analogue
of `Graph.addDigons` (ForMathlib/Graph/AddDigons).

## Main statements

* `Graph.addLoops`, with `Graph.vertexSet_addLoops`, `Graph.edgeSet_addLoops` and the link,
  incidence and loop lemmas for old and new edges.
* `Graph.degree_addLoops`: valency `val x + 2 [x ∈ C ∩ V(G)]`; `Graph.degree_addLoops_of_mem`,
  `Graph.degree_addLoops_of_notMem`.
* `Graph.toSimpleGraph_addLoops`, `Graph.connected_addLoops_iff`.
* `Graph.ncard_edgeSet_addLoops`, `Graph.genus_addLoops`: `g + |C ∩ V(G)|`.
* `Graph.edgeSetAddLoopsEquiv`, `Graph.Iso.addLoops`, `Graph.Iso.ofAddLoops`.
-/

@[expose] public section

namespace Graph

variable {α β : Type*}

/-- `G` with a new loop `inr c` at each vertex `c ∈ C` of `G`. The vertices are those of `G` and
the old edges are `inl _`. -/
def addLoops (G : Graph α β) (C : Set α) : Graph α (β ⊕ α) where
  vertexSet := V(G)
  IsLink e x y := match e with
    | .inl e => G.IsLink e x y
    | .inr c => c ∈ C ∧ c ∈ V(G) ∧ x = c ∧ y = c
  isLink_symm := by
    rintro (e | c) - <;> refine ⟨fun x y h ↦ ?_⟩
    · exact (h : G.IsLink e x y).symm
    · exact ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro (e | c) x y v w h h'
    · exact (h : G.IsLink e x y).left_eq_or_eq h'
    · obtain ⟨-, -, rfl, -⟩ := h
      obtain ⟨-, -, rfl, -⟩ := h'
      exact Or.inl rfl
  left_mem_of_isLink := by
    rintro (e | c) x y h
    · exact (h : G.IsLink e x y).left_mem
    · obtain ⟨-, hc, rfl, -⟩ := h
      exact hc

variable {G : Graph α β} {C : Set α}

/-! ### Links, incidences and loops -/

/-- The old edge `inl e` links as `e` does in `G`. -/
@[simp] theorem addLoops_isLink_inl {e : β} {x y : α} :
    (G.addLoops C).IsLink (.inl e) x y ↔ G.IsLink e x y :=
  Iff.rfl

/-- The new edge `inr c` is a loop at `c`, for `c ∈ C` a vertex of `G`. -/
@[simp] theorem addLoops_isLink_inr {c x y : α} :
    (G.addLoops C).IsLink (.inr c) x y ↔ c ∈ C ∧ c ∈ V(G) ∧ x = c ∧ y = c :=
  Iff.rfl

/-- The vertices are those of `G`. -/
@[simp] theorem vertexSet_addLoops : V(G.addLoops C) = V(G) := rfl

/-- The old edge `inl e` is an edge iff `e` is an edge of `G`. -/
@[simp] theorem inl_mem_edgeSet_addLoops {e : β} : .inl e ∈ E(G.addLoops C) ↔ e ∈ E(G) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet h
    exact (addLoops_isLink_inl.mp h).edge_mem
  · obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet h
    exact (addLoops_isLink_inl.mpr h).edge_mem

/-- The new edge `inr c` is an edge iff `c ∈ C` is a vertex of `G`. -/
@[simp] theorem inr_mem_edgeSet_addLoops {c : α} :
    .inr c ∈ E(G.addLoops C) ↔ c ∈ C ∧ c ∈ V(G) := by
  refine ⟨fun h ↦ ?_, fun ⟨hC, hV⟩ ↦ ?_⟩
  · obtain ⟨x, y, hC, hV, -⟩ := exists_isLink_of_mem_edgeSet h
    exact ⟨hC, hV⟩
  · exact (addLoops_isLink_inr.mpr ⟨hC, hV, rfl, rfl⟩).edge_mem

/-- The edges: those of `G` and a loop at each vertex of `G` in `C`. -/
theorem edgeSet_addLoops : E(G.addLoops C) = Sum.inl '' E(G) ∪ Sum.inr '' (C ∩ V(G)) := by
  ext (e | c) <;> simp

/-- An old edge meets a vertex as in `G`. -/
@[simp] theorem addLoops_inc_inl {e : β} {x : α} : (G.addLoops C).Inc (.inl e) x ↔ G.Inc e x :=
  Iff.rfl

/-- The new edge `inr c` meets only `c`. -/
@[simp] theorem addLoops_inc_inr {c x : α} :
    (G.addLoops C).Inc (.inr c) x ↔ c ∈ C ∧ c ∈ V(G) ∧ x = c := by
  constructor
  · rintro ⟨y, hC, hV, rfl, -⟩
    exact ⟨hC, hV, rfl⟩
  · rintro ⟨hC, hV, rfl⟩
    exact ⟨x, hC, hV, rfl, rfl⟩

/-- An old edge is a loop as in `G`. -/
@[simp] theorem addLoops_isLoopAt_inl {e : β} {x : α} :
    (G.addLoops C).IsLoopAt (.inl e) x ↔ G.IsLoopAt e x :=
  Iff.rfl

/-- The new edge `inr c` is a loop at `c`. -/
@[simp] theorem addLoops_isLoopAt_inr {c x : α} :
    (G.addLoops C).IsLoopAt (.inr c) x ↔ c ∈ C ∧ c ∈ V(G) ∧ x = c := by
  change (G.addLoops C).IsLink (.inr c) x x ↔ _
  rw [addLoops_isLink_inr]
  tauto

/-- `G` with loops has finitely many vertices if `G` has. -/
instance [Finite V(G)] : Finite V(G.addLoops C) :=
  inferInstanceAs (Finite V(G))

/-- `G` with loops has finitely many edges if `G` has finitely many vertices and edges. -/
instance [Finite V(G)] [Finite E(G)] : Finite E(G.addLoops C) := by
  rw [edgeSet_addLoops]
  infer_instance

/-! ### Valencies -/

open scoped Classical in
/-- A marked vertex gains a loop, which counts twice; loops of `G` still count twice. -/
theorem degree_addLoops [Finite E(G)] (x : α) :
    (G.addLoops C).degree x = G.degree x + if x ∈ C ∧ x ∈ V(G) then 2 else 0 := by
  rw [degree_def, degree_def, incidenceCount_def, incidenceCount_def]
  split_ifs with hx
  · have hI : (G.addLoops C).incidenceSet x = insert (.inr x) (Sum.inl '' G.incidenceSet x) := by
      ext (e | c)
      · simp [mem_incidenceSet]
      · simp only [mem_incidenceSet, addLoops_inc_inr, Set.mem_insert_iff, Sum.inr.injEq,
          Set.mem_image, reduceCtorEq, and_false, exists_false, or_false]
        exact ⟨fun h ↦ h.2.2.symm, by rintro rfl; exact ⟨hx.1, hx.2, rfl⟩⟩
    have hL : (G.addLoops C).loopSet x = insert (.inr x) (Sum.inl '' G.loopSet x) := by
      ext (e | c)
      · simp [mem_loopSet]
      · simp only [mem_loopSet, addLoops_isLoopAt_inr, Set.mem_insert_iff, Sum.inr.injEq,
          Set.mem_image, reduceCtorEq, and_false, exists_false, or_false]
        exact ⟨fun h ↦ h.2.2.symm, by rintro rfl; exact ⟨hx.1, hx.2, rfl⟩⟩
    rw [hI, hL, Set.ncard_insert_of_notMem (by simp) ((G.finite_incidenceSet x).image _),
      Set.ncard_insert_of_notMem (by simp) ((G.finite_loopSet x).image _),
      Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inl_injective]
    omega
  · have hI : (G.addLoops C).incidenceSet x = Sum.inl '' G.incidenceSet x := by
      ext (e | c)
      · simp [mem_incidenceSet]
      · simp only [mem_incidenceSet, addLoops_inc_inr, Set.mem_image, reduceCtorEq, and_false,
          exists_false, iff_false, not_and]
        rintro hC hV rfl
        exact hx ⟨hC, hV⟩
    have hL : (G.addLoops C).loopSet x = Sum.inl '' G.loopSet x := by
      ext (e | c)
      · simp [mem_loopSet]
      · simp only [mem_loopSet, addLoops_isLoopAt_inr, Set.mem_image, reduceCtorEq, and_false,
          exists_false, iff_false, not_and]
        rintro hC hV rfl
        exact hx ⟨hC, hV⟩
    rw [hI, hL, Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inl_injective, add_zero]

/-- A marked vertex of `G` gains valency 2. -/
theorem degree_addLoops_of_mem [Finite E(G)] {x : α} (hxC : x ∈ C) (hx : x ∈ V(G)) :
    (G.addLoops C).degree x = G.degree x + 2 := by
  rw [degree_addLoops]
  simp [hxC, hx]

/-- An unmarked vertex keeps its valency. -/
theorem degree_addLoops_of_notMem [Finite E(G)] {x : α} (hxC : x ∉ C) :
    (G.addLoops C).degree x = G.degree x := by
  rw [degree_addLoops]
  simp [hxC]

/-! ### Connectedness and genus -/

/-- Loops do not change the underlying simple graph. -/
@[simp] theorem toSimpleGraph_addLoops : (G.addLoops C).toSimpleGraph = G.toSimpleGraph := by
  ext u v
  simp only [toSimpleGraph_adj]
  refine and_congr_right fun huv ↦ ⟨?_, fun ⟨e, he⟩ ↦ ⟨.inl e, he⟩⟩
  rintro ⟨e | c, he⟩
  · exact ⟨e, he⟩
  · obtain ⟨-, -, hu, hv⟩ := he
    exact (huv (Subtype.ext (hu.trans hv.symm))).elim

/-- Attaching loops neither connects nor disconnects a graph. -/
@[simp] theorem connected_addLoops_iff : (G.addLoops C).Connected ↔ G.Connected := by
  rw [connected_iff_toSimpleGraph_connected, connected_iff_toSimpleGraph_connected,
    toSimpleGraph_addLoops]
  exact Iff.rfl

/-- `G` with loops has `|C ∩ V(G)|` more edges than `G`. -/
theorem ncard_edgeSet_addLoops [Finite V(G)] [Finite E(G)] :
    E(G.addLoops C).ncard = E(G).ncard + (C ∩ V(G)).ncard := by
  rw [edgeSet_addLoops, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]
  rw [Set.disjoint_left]
  rintro _ ⟨e, -, rfl⟩ ⟨c, -, h⟩
  exact Sum.inr_ne_inl h

/-- Each loop adds one to the genus. -/
theorem genus_addLoops [Finite V(G)] [Finite E(G)] :
    (G.addLoops C).genus = G.genus + (C ∩ V(G)).ncard := by
  rw [genus_def, genus_def, vertexSet_addLoops, ncard_edgeSet_addLoops]
  push_cast
  omega

/-! ### Isomorphisms -/

section Iso

variable {α' β' : Type*} {G' : Graph α' β'} {C' : Set α'}

variable (G C) in
/-- The edges of `G.addLoops C`: those of `G` and the loops at the vertices of `G` in `C`. -/
def edgeSetAddLoopsEquiv : E(G.addLoops C) ≃ E(G) ⊕ {x : V(G) // x.val ∈ C} where
  toFun
    | ⟨.inl e, h⟩ => .inl ⟨e, inl_mem_edgeSet_addLoops.mp h⟩
    | ⟨.inr c, h⟩ =>
      .inr ⟨⟨c, (inr_mem_edgeSet_addLoops.mp h).2⟩, (inr_mem_edgeSet_addLoops.mp h).1⟩
  invFun
    | .inl e => ⟨.inl e.val, inl_mem_edgeSet_addLoops.mpr e.prop⟩
    | .inr c => ⟨.inr c.val.val, inr_mem_edgeSet_addLoops.mpr ⟨c.prop, c.val.prop⟩⟩
  left_inv := by rintro ⟨_ | _, h⟩ <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

/-- An old edge `inl e` corresponds to `inl e`. -/
@[simp] theorem edgeSetAddLoopsEquiv_inl {e : β} (h : .inl e ∈ E(G.addLoops C)) :
    edgeSetAddLoopsEquiv G C ⟨.inl e, h⟩ = .inl ⟨e, inl_mem_edgeSet_addLoops.mp h⟩ := rfl

/-- A new loop `inr c` corresponds to its vertex `c`. -/
@[simp] theorem edgeSetAddLoopsEquiv_inr {c : α} (h : .inr c ∈ E(G.addLoops C)) :
    edgeSetAddLoopsEquiv G C ⟨.inr c, h⟩ =
      .inr ⟨⟨c, (inr_mem_edgeSet_addLoops.mp h).2⟩, (inr_mem_edgeSet_addLoops.mp h).1⟩ := rfl

/-- `inl e` corresponds to the old edge `inl e`. -/
@[simp] theorem edgeSetAddLoopsEquiv_symm_inl (e : E(G)) :
    ((edgeSetAddLoopsEquiv G C).symm (.inl e)).val = .inl e.val := rfl

/-- A marked vertex `c` corresponds to the new loop `inr c`. -/
@[simp] theorem edgeSetAddLoopsEquiv_symm_inr (c : {x : V(G) // x.val ∈ C}) :
    ((edgeSetAddLoopsEquiv G C).symm (.inr c)).val = .inr c.val.val := rfl

/-- An isomorphism `f : G ≅ G'` carrying the marked vertices `C` of `G` to the marked vertices
`C'` of `G'` extends to the graphs with loops: vertices go as under `f`, `inl e` to `inl (f e)`
and the loop `inr c` to the loop `inr (f c)`. -/
def Iso.addLoops (f : G.Iso G')
    (hC : ∀ x (hx : x ∈ V(G)), x ∈ C ↔ (f.vertexEquiv ⟨x, hx⟩).val ∈ C') :
    (G.addLoops C).Iso (G'.addLoops C') where
  vertexEquiv := f.vertexEquiv
  edgeEquiv := (edgeSetAddLoopsEquiv G C).trans
    ((f.edgeEquiv.sumCongr (f.vertexEquiv.subtypeEquiv fun x ↦ hC x.val x.prop)).trans
      (edgeSetAddLoopsEquiv G' C').symm)
  map_isLink_iff := by
    rintro ⟨e | c, he⟩ x y
    · exact f.map_isLink_iff ⟨e, inl_mem_edgeSet_addLoops.mp he⟩ x y
    · obtain ⟨hcC, hcV⟩ := inr_mem_edgeSet_addLoops.mp he
      have key : ∀ u : V(G), (f.vertexEquiv u).val = (f.vertexEquiv ⟨c, hcV⟩).val ↔ u.val = c :=
        fun u ↦ by rw [Subtype.val_inj, f.vertexEquiv.apply_eq_iff_eq, Subtype.ext_iff]
      change (f.vertexEquiv ⟨c, hcV⟩).val ∈ C' ∧ (f.vertexEquiv ⟨c, hcV⟩).val ∈ V(G') ∧
          (f.vertexEquiv x).val = (f.vertexEquiv ⟨c, hcV⟩).val ∧
          (f.vertexEquiv y).val = (f.vertexEquiv ⟨c, hcV⟩).val ↔
        c ∈ C ∧ c ∈ V(G) ∧ x.val = c ∧ y.val = c
      rw [key x, key y, ← hC c hcV]
      simp only [hcC, hcV, (f.vertexEquiv _).prop, true_and]

variable (f : G.Iso G') (hC : ∀ x (hx : x ∈ V(G)), x ∈ C ↔ (f.vertexEquiv ⟨x, hx⟩).val ∈ C')

/-- `Graph.Iso.addLoops` acts on vertices as `f`. -/
@[simp] theorem Iso.addLoops_vertexEquiv {x : α} (hx : x ∈ V(G.addLoops C)) :
    ((f.addLoops hC).vertexEquiv ⟨x, hx⟩).val = (f.vertexEquiv ⟨x, hx⟩).val := rfl

/-- `Graph.Iso.addLoops` acts on old edges as `f`. -/
@[simp] theorem Iso.addLoops_edgeEquiv_inl {e : β} (he : .inl e ∈ E(G.addLoops C)) :
    ((f.addLoops hC).edgeEquiv ⟨.inl e, he⟩).val =
      .inl (f.edgeEquiv ⟨e, inl_mem_edgeSet_addLoops.mp he⟩).val := rfl

/-- `Graph.Iso.addLoops` sends the loop at `c` to the loop at the image of `c`. -/
@[simp] theorem Iso.addLoops_edgeEquiv_inr {c : α} (hc : .inr c ∈ E(G.addLoops C)) :
    ((f.addLoops hC).edgeEquiv ⟨.inr c, hc⟩).val =
      .inr (f.vertexEquiv ⟨c, (inr_mem_edgeSet_addLoops.mp hc).2⟩).val := rfl

/-- An isomorphism `F : G.addLoops C ≅ G'.addLoops C'` that maps old edges to old edges (and whose
inverse does too) restricts to `G ≅ G'`: same vertex map, old edge `e ↦` the old edge under
`F (inl e)`. -/
def Iso.ofAddLoops (F : (G.addLoops C).Iso (G'.addLoops C'))
    (hF : ∀ (e : β) (he : Sum.inl e ∈ E(G.addLoops C)), (F.edgeEquiv ⟨.inl e, he⟩).val.isLeft)
    (hF' : ∀ (e : β') (he : Sum.inl e ∈ E(G'.addLoops C')),
      (F.symm.edgeEquiv ⟨.inl e, he⟩).val.isLeft) : G.Iso G' where
  vertexEquiv := F.vertexEquiv
  edgeEquiv :=
    { toFun e := ⟨(F.edgeEquiv ⟨.inl e.val, inl_mem_edgeSet_addLoops.mpr e.prop⟩).val.getLeft
          (hF _ _), inl_mem_edgeSet_addLoops (C := C').mp
            (by rw [Sum.inl_getLeft]; exact Subtype.prop _)⟩
      invFun e := ⟨(F.symm.edgeEquiv ⟨.inl e.val, inl_mem_edgeSet_addLoops.mpr e.prop⟩).val.getLeft
          (hF' _ _), inl_mem_edgeSet_addLoops (C := C).mp
            (by rw [Sum.inl_getLeft]; exact Subtype.prop _)⟩
      left_inv e := by
        refine Subtype.ext (Sum.inl_injective (β := α) ?_)
        simp only [Sum.inl_getLeft, Subtype.coe_eta, F.symm_edgeEquiv_apply_edgeEquiv]
      right_inv e := by
        refine Subtype.ext (Sum.inl_injective (β := α') ?_)
        simp only [Sum.inl_getLeft, Subtype.coe_eta, F.edgeEquiv_apply_symm_edgeEquiv] }
  map_isLink_iff e x y := by
    have he : Sum.inl e.val ∈ E(G.addLoops C) := inl_mem_edgeSet_addLoops.mpr e.prop
    have h := F.map_isLink_iff ⟨.inl e.val, he⟩ x y
    rw [← Sum.inl_getLeft _ (hF e.val he)] at h
    exact h

variable (F : (G.addLoops C).Iso (G'.addLoops C'))
  (hF : ∀ (e : β) (he : Sum.inl e ∈ E(G.addLoops C)), (F.edgeEquiv ⟨.inl e, he⟩).val.isLeft)
  (hF' : ∀ (e : β') (he : Sum.inl e ∈ E(G'.addLoops C')),
    (F.symm.edgeEquiv ⟨.inl e, he⟩).val.isLeft)

/-- `Graph.Iso.ofAddLoops` acts on vertices as `F`. -/
@[simp] theorem Iso.ofAddLoops_vertexEquiv {x : α} (hx : x ∈ V(G)) :
    ((F.ofAddLoops hF hF').vertexEquiv ⟨x, hx⟩).val = (F.vertexEquiv ⟨x, hx⟩).val := rfl

/-- `Graph.Iso.ofAddLoops` sends `e` to the old edge that `F` sends `inl e` to. -/
@[simp] theorem Iso.ofAddLoops_edgeEquiv {e : β} (he : e ∈ E(G)) :
    Sum.inl ((F.ofAddLoops hF hF').edgeEquiv ⟨e, he⟩).val =
      (F.edgeEquiv ⟨.inl e, inl_mem_edgeSet_addLoops.mpr he⟩).val :=
  Sum.inl_getLeft _ _

end Iso

end Graph

/-! ### Sanity examples -/

section Examples

open Graph

/-- Degenerate: a loop at the only vertex of a one-vertex graph without edges gives that vertex
valency 2. -/
example : ((Graph.noEdge {(0 : ℕ)} ℕ).addLoops {0}).degree 0 = 2 := by
  have : Finite E(Graph.noEdge {(0 : ℕ)} ℕ) := by
    rw [edgeSet_noEdge]
    infer_instance
  rw [degree_addLoops_of_mem rfl rfl]
  simp [degree_def, incidenceCount_noEdge]

/-- Degenerate: the same graph has genus 1 (one vertex, one loop). -/
example : ((Graph.noEdge {(0 : ℕ)} ℕ).addLoops {0}).genus = 1 := by
  have : Finite V(Graph.noEdge {(0 : ℕ)} ℕ) := (Set.finite_singleton (0 : ℕ)).to_subtype
  have : Finite E(Graph.noEdge {(0 : ℕ)} ℕ) := by
    rw [edgeSet_noEdge]
    infer_instance
  rw [genus_addLoops]
  simp [genus_def]

/-- Degenerate: with `C = ∅` (or marks that are not vertices) no new edge appears. -/
example : E((Graph.noEdge {(0 : ℕ)} ℕ).addLoops ∅) = ∅ ∧
    (.inr 1 : ℕ ⊕ ℕ) ∉ E((Graph.noEdge {(0 : ℕ)} ℕ).addLoops {1}) := by
  refine ⟨?_, by simp⟩
  rw [edgeSet_addLoops]
  simp

/-- A loop counts twice: a loop at the vertex of a one-loop bouquet gives it valency 4. -/
example : ((Graph.bouquet (0 : ℕ) {(0 : ℕ)}).addLoops {0}).degree 0 = 4 := by
  have : Finite E(Graph.bouquet (0 : ℕ) {(0 : ℕ)}) := (Set.finite_singleton (0 : ℕ)).to_subtype
  rw [degree_addLoops_of_mem rfl (by simp), degree_def, incidenceCount_def, incidenceSet_bouquet,
    loopSet_bouquet]
  simp

/-- Restricting `Graph.Iso.addLoops f hC` to the old edges gives back `f`, on vertices and on
edges. -/
example {α β α' β' : Type*} {G : Graph α β} {G' : Graph α' β'} {C : Set α} {C' : Set α'}
    (f : G.Iso G') (hC : ∀ x (hx : x ∈ V(G)), x ∈ C ↔ (f.vertexEquiv ⟨x, hx⟩).val ∈ C') :
    (f.addLoops hC).ofAddLoops (fun _ _ ↦ rfl) (fun _ _ ↦ by rw [Iso.symm_edgeEquiv]; rfl) = f :=
  Iso.ext rfl (Equiv.ext fun _ ↦ rfl)

/-- Degenerate: the identity of `G.addLoops C` restricts to the identity of `G`. -/
example {α β : Type*} (G : Graph α β) (C : Set α) :
    (Iso.refl (G.addLoops C)).ofAddLoops (fun _ _ ↦ by rw [Iso.refl_edgeEquiv]; rfl)
      (fun _ _ ↦ by rw [Iso.refl_symm, Iso.refl_edgeEquiv]; rfl) = Iso.refl G := by
  refine Iso.ext ?_ (Equiv.ext fun ⟨e, he⟩ ↦ Subtype.ext (Sum.inl_injective (β := α) ?_))
  · change (Iso.refl (G.addLoops C)).vertexEquiv = (Iso.refl G).vertexEquiv
    rw [Iso.refl_vertexEquiv, Iso.refl_vertexEquiv]
    rfl
  · rw [Iso.ofAddLoops_edgeEquiv, Iso.refl_edgeEquiv, Iso.refl_edgeEquiv]
    rfl

end Examples
