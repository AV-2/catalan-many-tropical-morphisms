/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.DeleteVertex
public import TauCeti.Combinatorics.Graph.Isomorphism.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.Component

/-!
# Relabelling edges and adding an edge

`G.mapEdge f` relabels the edges of `G` along an embedding `f : β ↪ β'` (`Graph.Iso.mapEdge`:
`G ≅ G.mapEdge f`), and `G.addEdge e x y` adds a new edge `e` joining `x` and `y`. DV19 uses them
to smooth a divalent vertex of a realization into one edge with a fresh label (Background/
Essential, `DV19.Realization.tropEquiv_combinatorialType`). Also: a connected graph all of whose
edges at `v` are loops has genus the number of those loops
(`Graph.Connected.genus_eq_ncard_incidenceSet`).

## Main definitions

* `Graph.mapEdge`, `Graph.Iso.mapEdge`, `Graph.addEdge`.

## Main statements

* `Graph.Connected.genus_eq_ncard_incidenceSet`.
-/

@[expose] public section

namespace Graph

variable {α β β' : Type*}

section MapEdge

/-- `G` with its edges relabelled along an embedding `f`: the edge `f e` joins the ends of `e`.
Mathlib's `Graph.map` relabels the vertices, not the edges. -/
def mapEdge (f : β ↪ β') (G : Graph α β) : Graph α β' where
  vertexSet := V(G)
  IsLink e' x y := ∃ e, f e = e' ∧ G.IsLink e x y
  edgeSet := f '' E(G)
  isLink_symm _ _ := ⟨fun _ _ ⟨e, he, h⟩ ↦ ⟨e, he, h.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro _ x y v w ⟨e, rfl, h⟩ ⟨e', he', h'⟩
    rw [f.injective he'] at h'
    exact h.left_eq_or_eq h'
  edge_mem_iff_exists_isLink e' := by
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet he
      exact ⟨x, y, e, rfl, h⟩
    · rintro ⟨x, y, e, rfl, h⟩
      exact ⟨e, h.edge_mem, rfl⟩
  left_mem_of_isLink _ _ _ := fun ⟨_, _, h⟩ ↦ h.left_mem

variable {f : β ↪ β'} {G : Graph α β}

/-- Relabelling the edges keeps the vertices. -/
@[simp] theorem vertexSet_mapEdge : V(G.mapEdge f) = V(G) := rfl

/-- The edges after relabelling are the images of the old edges. -/
@[simp] theorem edgeSet_mapEdge : E(G.mapEdge f) = f '' E(G) := rfl

/-- The edge `e'` joins `x` and `y` after relabelling if it is the image of an edge joining them. -/
theorem mapEdge_isLink {e' : β'} {x y : α} :
    (G.mapEdge f).IsLink e' x y ↔ ∃ e, f e = e' ∧ G.IsLink e x y := Iff.rfl

/-- The image `f e` joins the ends of `e`. -/
@[simp] theorem mapEdge_isLink_apply {e : β} {x y : α} :
    (G.mapEdge f).IsLink (f e) x y ↔ G.IsLink e x y :=
  ⟨fun ⟨_, he₀, h⟩ ↦ f.injective he₀ ▸ h, fun h ↦ ⟨e, rfl, h⟩⟩

/-- Relabelling the edges keeps a graph loopless. -/
instance [G.Loopless] : (G.mapEdge f).Loopless where
  not_isLoopAt _ x h := by
    obtain ⟨e, -, h⟩ := h
    exact G.not_isLoopAt e x h

variable (f G) in
/-- Relabelling the edges along an embedding is an isomorphism. -/
noncomputable def Iso.mapEdge : G.Iso (G.mapEdge f) where
  vertexEquiv := Equiv.refl _
  edgeEquiv := Equiv.Set.image f E(G) f.injective
  map_isLink_iff _ _ _ := mapEdge_isLink_apply

/-- `Graph.Iso.mapEdge` sends the edge `e` to `f e`. -/
@[simp] theorem Iso.mapEdge_edgeEquiv (e : E(G)) :
    ((Iso.mapEdge f G).edgeEquiv e).val = f e :=
  rfl

/-- `Graph.Iso.mapEdge` fixes the vertices. -/
@[simp] theorem Iso.mapEdge_vertexEquiv (x : V(G)) :
    ((Iso.mapEdge f G).vertexEquiv x).val = x :=
  rfl

end MapEdge

section AddEdge

/-- `G` with a new edge `e` joining `x` and `y` (a loop if `x = y`); `x` and `y` become vertices,
and an old edge `e` is replaced. -/
def addEdge (G : Graph α β) (e : β) (x y : α) : Graph α β where
  vertexSet := insert x (insert y V(G))
  IsLink f u v := (G.IsLink f u v ∧ f ≠ e) ∨ (f = e ∧ s(u, v) = s(x, y))
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.imp (fun h ↦ ⟨h.1.symm, h.2⟩)
    fun h ↦ ⟨h.1, Sym2.eq_swap.trans h.2⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro f u v a b (⟨h, hf⟩ | ⟨rfl, h⟩) (⟨h', hf'⟩ | ⟨hf', h'⟩)
    · exact h.left_eq_or_eq h'
    · exact absurd hf' hf
    · exact absurd rfl hf'
    · have := Sym2.eq_iff.mp (h.trans h'.symm)
      tauto
  left_mem_of_isLink := by
    rintro f u v (⟨h, -⟩ | ⟨-, h⟩)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ h.left_mem)
    · rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left u v) with rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)

variable {G : Graph α β} {e f : β} {x y u v : α}

/-- The vertices after adding an edge: the old ones and its ends. -/
@[simp] theorem vertexSet_addEdge : V(G.addEdge e x y) = insert x (insert y V(G)) := rfl

/-- The links after adding the edge `e`: the old links of edges other than `e`, and `e` from `x`
to `y`. -/
theorem addEdge_isLink :
    (G.addEdge e x y).IsLink f u v ↔ (G.IsLink f u v ∧ f ≠ e) ∨ (f = e ∧ s(u, v) = s(x, y)) :=
  Iff.rfl

/-- The new edge joins `x` and `y`. -/
theorem addEdge_isLink_self : (G.addEdge e x y).IsLink e x y :=
  .inr ⟨rfl, rfl⟩

/-- The edges after adding the edge `e`: the old ones and `e`. -/
theorem edgeSet_addEdge : E(G.addEdge e x y) = insert e E(G) := by
  ext f
  refine ⟨fun hf ↦ ?_, ?_⟩
  · obtain ⟨u, v, h⟩ := exists_isLink_of_mem_edgeSet hf
    rcases h with ⟨h, -⟩ | ⟨rfl, -⟩
    exacts [Set.mem_insert_of_mem _ h.edge_mem, Set.mem_insert _ _]
  · rintro (rfl | hf)
    · exact addEdge_isLink_self.edge_mem
    · by_cases hfe : f = e
      · exact hfe ▸ addEdge_isLink_self.edge_mem
      · obtain ⟨u, v, h⟩ := exists_isLink_of_mem_edgeSet hf
        have h' : (G.addEdge e x y).IsLink f u v := .inl ⟨h, hfe⟩
        exact h'.edge_mem

end AddEdge

/-- A connected graph in which every edge at `v` is a loop has `v` as its only vertex, and its genus
is the number of these loops. -/
theorem Connected.genus_eq_ncard_incidenceSet {G : Graph α β} (hG : G.Connected) {v : α}
    (hv : v ∈ V(G)) (h : ∀ e w, G.IsLink e v w → w = v) :
    G.genus = (G.incidenceSet v).ncard := by
  have hV : V(G) = {v} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨hv, fun w hw ↦ ?_⟩
    by_contra hwv
    obtain ⟨e, u, he, huv⟩ := (hG.reachable hv hw).exists_isLink_ne (Ne.symm hwv)
    exact huv (h e u he)
  have hE : E(G) = G.incidenceSet v := by
    refine Set.Subset.antisymm (fun e he ↦ ?_) (G.incidenceSet_subset_edgeSet v)
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet he
    have ha : a = v := by
      have := hab.left_mem
      rwa [hV, Set.mem_singleton_iff] at this
    exact ⟨b, ha ▸ hab⟩
  rw [genus_def, hE, hV, Set.ncard_singleton, Nat.cast_one, sub_add_cancel]

end Graph

/-! ### Sanity examples -/

section Examples

open Graph

/-- Degenerate: relabelling a one-loop bouquet along `some`; the loop is now `some 0`. -/
example : ((bouquet (0 : ℕ) {(0 : ℕ)}).mapEdge Function.Embedding.some).IsLink (some 0) 0 0 :=
  ⟨0, rfl, by simp⟩

/-- The label `none` is not used after relabelling along `some`. -/
example : ¬ ((banana (0 : ℕ) 1 {(0 : ℕ)}).mapEdge Function.Embedding.some).IsLink none 0 1 := by
  rintro ⟨e, he, -⟩
  exact Option.some_ne_none e he

/-- Degenerate: a new loop at the only vertex of an edgeless graph. -/
example : ((Graph.noEdge {(0 : ℕ)} ℕ).addEdge 0 0 0).IsLink 0 0 0 :=
  addEdge_isLink_self

/-- A new edge `1` beside an old edge `0` of a banana: the old edge stays. -/
example : ((banana (0 : ℕ) 1 {(0 : ℕ)}).addEdge 1 1 2).IsLink 0 0 1 ∧
    ¬ ((banana (0 : ℕ) 1 {(0 : ℕ)}).addEdge 1 1 2).IsLink 1 0 1 := by
  refine ⟨.inl ⟨by simp, by simp⟩, ?_⟩
  rintro (⟨-, h⟩ | ⟨-, h⟩)
  · exact h rfl
  · simp at h

end Examples
