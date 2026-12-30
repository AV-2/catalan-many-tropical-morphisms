/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.MapEdge
public import Mathlib.Combinatorics.Graph.Maps

/-!
# Relabelling the vertices and edges of a graph

`G.relabel f g` renames each vertex `x` of `G` to `f x` and each edge `e` to `g e`. For `f`, `g`
injective on `V(G)`, `E(G)` it is isomorphic to `G` (`Graph.Iso.relabel`), and relabelling along
the maps of an isomorphism `G ≅ H` gives `H` itself (`Graph.Iso.relabel_eq`).

With it, sequences of modification moves are carried to other labels along maps that are injective
only on the labels in use, which Mathlib's `Graph.map` (vertices only) and DV19's `Graph.mapEdge`
(an embedding of all edge labels) do not do.

## Main definitions

* `Graph.relabel`, `Graph.Iso.relabel`.

## Main statements

* `Graph.relabel_isLink_iff`, `Graph.relabel_isLink_apply`, `Graph.edgeSet_relabel`,
  `Graph.relabel_eq_mapEdge_map`, `Graph.relabel_id`, `Graph.loopless_relabel`,
  `Graph.Iso.relabel_eq`.
-/

@[expose] public section

namespace Graph

variable {α β α' β' : Type*}

/-- `G` with each vertex `x` renamed `f x` and each edge `e` renamed `g e`. A label `e'` is an edge
when exactly one edge `e` of `G` is renamed `e'`, and it then joins the images of the ends of `e`.
Meant for `f`, `g` injective on `V(G)`, `E(G)`, when it is isomorphic to `G`
(`Graph.Iso.relabel`). -/
def relabel (G : Graph α β) (f : α → α') (g : β → β') : Graph α' β' where
  vertexSet := f '' V(G)
  IsLink e' x' y' := ∃ e, g e = e' ∧ (∀ e₂ ∈ E(G), g e₂ = e' → e₂ = e) ∧
    ∃ x y, G.IsLink e x y ∧ f x = x' ∧ f y = y'
  isLink_symm _ _ := ⟨fun _ _ ⟨e, he, hu, x, y, h, hx, hy⟩ ↦ ⟨e, he, hu, y, x, h.symm, hy, hx⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro _ _ _ _ _ ⟨e, rfl, hu, x, y, h, rfl, rfl⟩ ⟨e₂, he₂, -, u, v, h₂, rfl, rfl⟩
    obtain rfl := hu e₂ h₂.edge_mem he₂
    rcases h.left_eq_or_eq h₂ with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  left_mem_of_isLink := by
    rintro _ _ _ ⟨e, -, -, x, y, h, rfl, -⟩
    exact ⟨x, h.left_mem, rfl⟩

variable {G : Graph α β} {f : α → α'} {g : β → β'} {e : β} {x y : α} {e' : β'} {x' y' : α'}

/-- The vertices after relabelling are the images of the old ones. -/
@[simp] theorem vertexSet_relabel : V(G.relabel f g) = f '' V(G) := rfl

/-- The links after relabelling, by definition. -/
theorem relabel_isLink : (G.relabel f g).IsLink e' x' y' ↔ ∃ e, g e = e' ∧
    (∀ e₂ ∈ E(G), g e₂ = e' → e₂ = e) ∧ ∃ x y, G.IsLink e x y ∧ f x = x' ∧ f y = y' :=
  Iff.rfl

/-- For `g` injective on the edges, `e'` joins `x'` and `y'` after relabelling when it is the image
of an edge joining preimages of `x'` and `y'`. -/
theorem relabel_isLink_iff (hg : Set.InjOn g E(G)) : (G.relabel f g).IsLink e' x' y' ↔
    ∃ e x y, G.IsLink e x y ∧ g e = e' ∧ f x = x' ∧ f y = y' := by
  constructor
  · rintro ⟨e, he, -, x, y, h, hx, hy⟩
    exact ⟨e, x, y, h, he, hx, hy⟩
  · rintro ⟨e, x, y, h, rfl, hx, hy⟩
    exact ⟨e, rfl, fun e₂ he₂ h₂ ↦ hg he₂ h.edge_mem h₂, x, y, h, hx, hy⟩

/-- An edge of `G`, relabelled, joins the relabelled ends. -/
theorem IsLink.relabel (hg : Set.InjOn g E(G)) (h : G.IsLink e x y) :
    (G.relabel f g).IsLink (g e) (f x) (f y) :=
  (relabel_isLink_iff hg).mpr ⟨e, x, y, h, rfl, rfl, rfl⟩

/-- For `f`, `g` injective on the vertices and edges, relabelling keeps the links of the old
vertices and edges. -/
theorem relabel_isLink_apply (hf : Set.InjOn f V(G)) (hg : Set.InjOn g E(G)) (he : e ∈ E(G))
    (hx : x ∈ V(G)) (hy : y ∈ V(G)) :
    (G.relabel f g).IsLink (g e) (f x) (f y) ↔ G.IsLink e x y := by
  refine ⟨fun h ↦ ?_, IsLink.relabel hg⟩
  obtain ⟨e₀, x₀, y₀, h, he₀, hx₀, hy₀⟩ := (relabel_isLink_iff hg).mp h
  rwa [← hg h.edge_mem he he₀, ← hf h.left_mem hx hx₀, ← hf h.right_mem hy hy₀]

/-- Every edge after relabelling is the image of an old edge. -/
theorem edgeSet_relabel_subset : E(G.relabel f g) ⊆ g '' E(G) := by
  intro e' he'
  obtain ⟨x', y', e, rfl, -, x, y, h, -, -⟩ := exists_isLink_of_mem_edgeSet he'
  exact ⟨e, h.edge_mem, rfl⟩

/-- For `g` injective on the edges, the edges after relabelling are the images of the old ones. -/
theorem edgeSet_relabel (hg : Set.InjOn g E(G)) : E(G.relabel f g) = g '' E(G) := by
  refine edgeSet_relabel_subset.antisymm ?_
  rintro _ ⟨e, he, rfl⟩
  obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet he
  exact (h.relabel (f := f) hg).edge_mem

/-- Relabelling along maps injective on the vertices keeps a graph loopless. -/
theorem loopless_relabel [G.Loopless] (hf : Set.InjOn f V(G)) : (G.relabel f g).Loopless where
  not_isLoopAt _ _ h := by
    obtain ⟨e, -, -, x, y, h, hx, hy⟩ := h
    obtain rfl := hf h.left_mem h.right_mem (hx.trans hy.symm)
    exact G.not_isLoopAt e x h

instance [Finite V(G)] : Finite V(G.relabel f g) :=
  ((Set.toFinite V(G)).image f).to_subtype

instance [Finite E(G)] : Finite E(G.relabel f g) :=
  (((Set.toFinite E(G)).image g).subset edgeSet_relabel_subset).to_subtype

/-- For an embedding of the edge labels, relabelling is `Graph.map` followed by
`Graph.mapEdge`. -/
theorem relabel_eq_mapEdge_map (G : Graph α β) (f : α → α') (g : β ↪ β') :
    G.relabel f g = (G.map f).mapEdge g := by
  refine Graph.ext rfl fun e' x' y' ↦ ?_
  rw [relabel_isLink_iff g.injective.injOn, mapEdge_isLink]
  simp only [map_isLink, Relation.Map]
  constructor
  · rintro ⟨e, x, y, h, rfl, hx, hy⟩
    exact ⟨e, rfl, x, y, h, hx, hy⟩
  · rintro ⟨e, rfl, x, y, h, hx, hy⟩
    exact ⟨e, x, y, h, rfl, hx, hy⟩

/-- Relabelling along the identities does nothing. -/
@[simp] theorem relabel_id : G.relabel id id = G := by
  refine Graph.ext (Set.image_id _) fun e' x' y' ↦ ?_
  rw [relabel_isLink_iff Function.injective_id.injOn]
  constructor
  · rintro ⟨e, x, y, h, rfl, rfl, rfl⟩
    exact h
  · exact fun h ↦ ⟨e', x', y', h, rfl, rfl, rfl⟩

/-- Relabelling along the maps of an isomorphism `φ : G ≅ H` (any values off `V(G)`, `E(G)`)
gives `H`. -/
theorem Iso.relabel_eq {H : Graph α' β'} (φ : G.Iso H) (hf : ∀ x : V(G), f x = φ.vertexEquiv x)
    (hg : ∀ e : E(G), g e = φ.edgeEquiv e) : G.relabel f g = H := by
  have hgi : Set.InjOn g E(G) := fun a ha b hb hab ↦ by
    have := (hg ⟨a, ha⟩).symm.trans (hab.trans (hg ⟨b, hb⟩))
    exact congrArg Subtype.val (φ.edgeEquiv.injective (Subtype.ext this))
  refine Graph.ext ?_ fun e' x' y' ↦ ?_
  · ext v
    refine ⟨?_, fun hv ↦ ?_⟩
    · rintro ⟨u, hu, rfl⟩
      rw [hf ⟨u, hu⟩]
      exact (φ.vertexEquiv ⟨u, hu⟩).prop
    · obtain ⟨u, hu⟩ := φ.vertexEquiv.surjective ⟨v, hv⟩
      exact ⟨u.val, u.prop, by rw [hf u, hu]⟩
  · rw [relabel_isLink_iff hgi]
    constructor
    · rintro ⟨e, x, y, h, rfl, rfl, rfl⟩
      rw [hg ⟨e, h.edge_mem⟩, hf ⟨x, h.left_mem⟩, hf ⟨y, h.right_mem⟩]
      exact (φ.map_isLink_iff ⟨e, h.edge_mem⟩ ⟨x, h.left_mem⟩ ⟨y, h.right_mem⟩).mpr h
    · intro h
      obtain ⟨e, he⟩ := φ.edgeEquiv.surjective ⟨e', h.edge_mem⟩
      obtain ⟨x, hx⟩ := φ.vertexEquiv.surjective ⟨x', h.left_mem⟩
      obtain ⟨y, hy⟩ := φ.vertexEquiv.surjective ⟨y', h.right_mem⟩
      have h' : H.IsLink (φ.edgeEquiv e) (φ.vertexEquiv x) (φ.vertexEquiv y) := by
        rw [he, hx, hy]
        exact h
      refine ⟨e, x, y, (φ.map_isLink_iff e x y).mp h', ?_, ?_, ?_⟩
      · rw [hg e, he]
      · rw [hf x, hx]
      · rw [hf y, hy]

variable (hf : Set.InjOn f V(G)) (hg : Set.InjOn g E(G))

/-- Relabelling along maps injective on the vertices and on the edges is an isomorphism: `x` goes
to `f x` and `e` to `g e`. -/
noncomputable def Iso.relabel : G.Iso (G.relabel f g) where
  vertexEquiv := Equiv.Set.imageOfInjOn f V(G) hf
  edgeEquiv := (Equiv.Set.imageOfInjOn g E(G) hg).trans (Set.equivOfEq (edgeSet_relabel hg).symm)
  map_isLink_iff e x y := relabel_isLink_apply hf hg e.prop x.prop y.prop

/-- `Graph.Iso.relabel` sends the vertex `x` to `f x`. -/
@[simp] theorem Iso.relabel_vertexEquiv (x : V(G)) :
    ((Iso.relabel hf hg).vertexEquiv x).val = f x :=
  rfl

/-- `Graph.Iso.relabel` sends the edge `e` to `g e`. -/
@[simp] theorem Iso.relabel_edgeEquiv (e : E(G)) : ((Iso.relabel hf hg).edgeEquiv e).val = g e :=
  rfl

end Graph

/-! ### Sanity examples -/

section Examples

open Graph

/-- Degenerate: a one-vertex bouquet with one loop, relabelled along `some`; the loop is now
`some 0` at `some 0`. -/
example : ((bouquet (0 : ℕ) {(0 : ℕ)}).relabel some some).IsLink (some 0) (some 0) (some 0) :=
  IsLink.relabel (Option.some_injective _).injOn (by simp)

/-- An edge `0` joining `0` and `1`, with the vertices shifted by `2`: it joins `2` and `3`, and
the relabelled graph is isomorphic to the old one. -/
example : ((banana (0 : ℕ) 1 {(0 : ℕ)}).relabel (· + 2) id).IsLink 0 2 3 ∧
    Nonempty ((banana (0 : ℕ) 1 {(0 : ℕ)}).Iso ((banana (0 : ℕ) 1 {(0 : ℕ)}).relabel (· + 2) id)) :=
  ⟨IsLink.relabel (f := (· + 2)) Function.injective_id.injOn (by simp),
    ⟨Iso.relabel (add_left_injective 2).injOn Function.injective_id.injOn⟩⟩

/-- Two parallel edges renamed alike: neither is kept, as no label may get two edges. -/
example : ¬ ((banana (0 : ℕ) 1 {0, 1}).relabel id fun _ ↦ ()).IsLink () 0 1 := by
  rintro ⟨e, -, hu, -⟩
  have h₀ := hu 0 (by simp) rfl
  have h₁ := hu 1 (by simp) rfl
  omega

end Examples
