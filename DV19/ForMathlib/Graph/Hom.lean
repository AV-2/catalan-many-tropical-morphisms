/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import TauCeti.Combinatorics.Graph.Isomorphism.Basic

/-!
# Homomorphisms of multigraphs

DV19, §1.1: "If `γ(E(G)) ⊆ E(G')`, then we call `γ` a *homomorphism*. An *isomorphism* is a
bijective homomorphism."

A homomorphism `G.Hom H` maps the vertices of `G` to vertices of `H` and the edges of `G` to edges
of `H`, so that the ends of each edge go to the ends of its image. It is the morphism of the
paper that contracts no edge. Discrete tropical morphisms (DV19, Def. 10) are non-degenerate, so
they contract no edge, and `DV19.DTMorphism` is built on `Graph.Hom`.

Mathlib has no morphisms of `Graph α β`; Tau Ceti has `Graph.Iso` (whose field names we follow)
and `SerreGraph.Hom`, but no homomorphism of `Graph α β`. The structure is Nelson's `Graph.Hom`
(apnelson1/Matroid), with Tau Ceti's field names.

## Main definitions

* `Graph.Hom G H`: a homomorphism from `G` to `H`.
* `Graph.Hom.id`, `Graph.Hom.comp`, `Graph.Iso.toHom`.
-/

@[expose] public section

namespace Graph

variable {α β α' β' α'' β'' : Type*}

/-- DV19, §1.1. A *homomorphism* from `G` to `H`: maps on vertices and on edges such that the ends
of each edge go to the ends of its image. -/
@[ext]
structure Hom (G : Graph α β) (H : Graph α' β') where
  /-- The map on vertices. -/
  vertexMap : V(G) → V(H)
  /-- The map on edges. -/
  edgeMap : E(G) → E(H)
  /-- An edge with ends `x`, `y` goes to an edge with ends the images of `x`, `y`. -/
  map_isLink ⦃e : E(G)⦄ ⦃x y : V(G)⦄ :
    G.IsLink e x y → H.IsLink (edgeMap e) (vertexMap x) (vertexMap y)

namespace Hom

variable {G : Graph α β} {H : Graph α' β'} {K : Graph α'' β''}

/-- The identity homomorphism. -/
def id (G : Graph α β) : G.Hom G where
  vertexMap := fun x ↦ x
  edgeMap := fun e ↦ e
  map_isLink := fun _ _ _ h ↦ h

/-- The composite of two homomorphisms. -/
def comp (φ : G.Hom H) (ψ : H.Hom K) : G.Hom K where
  vertexMap := ψ.vertexMap ∘ φ.vertexMap
  edgeMap := ψ.edgeMap ∘ φ.edgeMap
  map_isLink := fun _ _ _ h ↦ ψ.map_isLink (φ.map_isLink h)

@[simp]
theorem id_vertexMap (x : V(G)) : (Hom.id G).vertexMap x = x := rfl

@[simp]
theorem id_edgeMap (e : E(G)) : (Hom.id G).edgeMap e = e := rfl

@[simp]
theorem comp_vertexMap (φ : G.Hom H) (ψ : H.Hom K) (x : V(G)) :
    (φ.comp ψ).vertexMap x = ψ.vertexMap (φ.vertexMap x) := rfl

@[simp]
theorem comp_edgeMap (φ : G.Hom H) (ψ : H.Hom K) (e : E(G)) :
    (φ.comp ψ).edgeMap e = ψ.edgeMap (φ.edgeMap e) := rfl

/-- An edge incident to `x` goes to an edge incident to the image of `x`. -/
theorem map_inc (φ : G.Hom H) {e : E(G)} {x : V(G)} (h : G.Inc e x) :
    H.Inc (φ.edgeMap e) (φ.vertexMap x) := by
  obtain ⟨y, hy⟩ := h
  exact ⟨_, φ.map_isLink (x := x) (y := ⟨y, hy.right_mem⟩) hy⟩

end Hom

/-- An isomorphism is a homomorphism. -/
def Iso.toHom {G : Graph α β} {H : Graph α' β'} (f : G.Iso H) : G.Hom H where
  vertexMap := f.vertexEquiv
  edgeMap := f.edgeEquiv
  map_isLink := fun e x y h ↦ (f.map_isLink_iff e x y).2 h

end Graph

/-! ### Sanity examples -/

section Examples

open Graph

/-- The two ends of a single edge can be swapped: a non-identity homomorphism of the graph with
one edge `0` between `0` and `1`, fixing the edge. -/
example : (banana (0 : ℕ) 1 ({0} : Set ℕ)).Hom (banana (0 : ℕ) 1 ({0} : Set ℕ)) where
  vertexMap := fun x ↦ ⟨1 - x.val, by
    obtain ⟨x, hx⟩ := x
    simp only [vertexSet_banana, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    omega⟩
  edgeMap := fun e ↦ e
  map_isLink := by
    rintro ⟨e, he⟩ ⟨x, hx⟩ ⟨y, hy⟩ h
    simp only [banana_isLink, Set.mem_singleton_iff] at h ⊢
    omega

/-- A loop can only go to a loop: there is no homomorphism from a loop to a single edge
(that edge has distinct ends). -/
example : IsEmpty ((bouquet (0 : ℕ) ({0} : Set ℕ)).Hom (banana (0 : ℕ) 1 ({0} : Set ℕ))) := by
  refine ⟨fun φ ↦ ?_⟩
  have h := φ.map_isLink (e := ⟨0, by simp⟩) (x := ⟨0, by simp⟩) (y := ⟨0, by simp⟩) (by simp)
  simp only [banana_isLink] at h
  omega

end Examples
