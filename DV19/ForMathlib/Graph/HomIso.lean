/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.Hom

/-!
# A bijective homomorphism is an isomorphism

DV19, §1.1: "An *isomorphism* is a bijective homomorphism." A homomorphism `φ : G.Hom H` that is
bijective on vertices and on edges is an isomorphism `G.Iso H` (`Graph.Iso.ofHom`): an edge has
two ends, and its image has the images of those two ends, so a link of the image comes from a link
of the edge. And a homomorphism that is onto on edges is onto on the vertices that meet an edge
(`Graph.Hom.surjective_vertexMap`).

Not in Mathlib or Tau Ceti: Tau Ceti's `Graph.Iso` is built from equivalences, and Mathlib has no
homomorphisms of `Graph α β`.
-/

@[expose] public section

namespace Graph

variable {α β α' β' : Type*} {G : Graph α β} {H : Graph α' β'}

/-- DV19, §1.1: a homomorphism that is bijective on vertices and on edges is an isomorphism. -/
noncomputable def Iso.ofHom (φ : G.Hom H) (hv : Function.Bijective φ.vertexMap)
    (he : Function.Bijective φ.edgeMap) : G.Iso H where
  vertexEquiv := Equiv.ofBijective _ hv
  edgeEquiv := Equiv.ofBijective _ he
  map_isLink_iff e x y := by
    refine ⟨fun h ↦ ?_, fun h ↦ φ.map_isLink h⟩
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet e.prop
    have hl := φ.map_isLink (x := ⟨a, hab.left_mem⟩) (y := ⟨b, hab.right_mem⟩) hab
    rcases hl.eq_and_eq_or_eq_and_eq h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain rfl : (⟨a, hab.left_mem⟩ : V(G)) = x := hv.1 (Subtype.ext h1)
      obtain rfl : (⟨b, hab.right_mem⟩ : V(G)) = y := hv.1 (Subtype.ext h2)
      exact hab
    · obtain rfl : (⟨a, hab.left_mem⟩ : V(G)) = y := hv.1 (Subtype.ext h1)
      obtain rfl : (⟨b, hab.right_mem⟩ : V(G)) = x := hv.1 (Subtype.ext h2)
      exact hab.symm

@[simp]
theorem Iso.ofHom_vertexEquiv_apply (φ : G.Hom H) (hv : Function.Bijective φ.vertexMap)
    (he : Function.Bijective φ.edgeMap) (x : V(G)) :
    (Iso.ofHom φ hv he).vertexEquiv x = φ.vertexMap x :=
  rfl

@[simp]
theorem Iso.ofHom_edgeEquiv_apply (φ : G.Hom H) (hv : Function.Bijective φ.vertexMap)
    (he : Function.Bijective φ.edgeMap) (e : E(G)) :
    (Iso.ofHom φ hv he).edgeEquiv e = φ.edgeMap e :=
  rfl

/-- A homomorphism onto the edges of `H` is onto every vertex of `H` that meets an edge: the
vertex is an end of the image of an edge, whose ends are images of vertices. -/
theorem Hom.surjective_vertexMap (φ : G.Hom H) (he : Function.Surjective φ.edgeMap)
    (hH : ∀ y ∈ V(H), ∃ e, H.Inc e y) : Function.Surjective φ.vertexMap := by
  intro y
  obtain ⟨e', hy⟩ := hH y.val y.prop
  obtain ⟨e, he'⟩ := he ⟨e', hy.edge_mem⟩
  obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet e.prop
  have hl := φ.map_isLink (x := ⟨a, hab.left_mem⟩) (y := ⟨b, hab.right_mem⟩) hab
  rw [he'] at hl
  rcases hy.eq_or_eq_of_isLink hl with h | h
  · exact ⟨_, Subtype.ext h.symm⟩
  · exact ⟨_, Subtype.ext h.symm⟩

end Graph

/-! ### Sanity examples -/

section Examples

open Graph

/-- The identity homomorphism of a graph is bijective, and `Iso.ofHom` gives back the identity. -/
example {α β : Type*} (G : Graph α β) (x : V(G)) :
    (Iso.ofHom (Hom.id G) Function.bijective_id Function.bijective_id).vertexEquiv x = x :=
  rfl

/-- A graph with no edges: the surjectivity criterion needs an edge at every vertex, so it says
nothing; the identity is onto anyway. -/
example {α β : Type*} (G : Graph α β) : Function.Surjective (Hom.id G).vertexMap :=
  Function.surjective_id

end Examples
