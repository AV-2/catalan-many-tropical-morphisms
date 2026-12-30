/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Morphism.Basic

/-!
# Isomorphisms of DT-morphisms

DV19, Def. 19: "Let `φ₁ : G₁ → G'₁` and `φ₂ : G₂ → G'₂` be graph morphisms. An isomorphism from
`φ₁` to `φ₂` is given by graph isomorphisms `(γ, γ')` for which Diagram 20.a commutes. If
additionally `φ₁` and `φ₂` are DT-morphisms, then `(γ, γ')` is an isomorphism of DT-morphisms if
the index map `m_{φ₂}` pulls back to `m_{φ₁}`, namely Diagram 20.b commutes."

The graph isomorphisms are Tau Ceti's `Graph.Iso`.

## Main definitions

* `DV19.DTMorphism.Iso φ₁ φ₂`: an isomorphism of DT-morphisms (Def. 19 with Diagram 20).
-/

@[expose] public section

open Graph

namespace DV19

namespace DTMorphism

variable {α₁ β₁ α₁' β₁' α₂ β₂ α₂' β₂' : Type*}
  {G₁ : Graph α₁ β₁} {T₁ : Graph α₁' β₁'} {G₂ : Graph α₂ β₂} {T₂ : Graph α₂' β₂'}
  [G₁.Loopless] [T₁.Loopless] [G₂.Loopless] [T₂.Loopless]

/-- DV19, Def. 19. An *isomorphism* from the DT-morphism `φ₁` to `φ₂`: isomorphisms `γ` of the
sources and `γ'` of the targets with `γ' ∘ φ₁ = φ₂ ∘ γ` (Diagram 20.a) and `m_{φ₂} ∘ γ = m_{φ₁}`
(Diagram 20.b), on vertices and on edges. -/
structure Iso (φ₁ : DTMorphism G₁ T₁) (φ₂ : DTMorphism G₂ T₂) where
  /-- The isomorphism `γ` of the sources. -/
  source : G₁.Iso G₂
  /-- The isomorphism `γ'` of the targets. -/
  target : T₁.Iso T₂
  /-- Diagram 20.a on vertices. -/
  comm_vertex : ∀ A, target.vertexEquiv (φ₁.vertexMap A) = φ₂.vertexMap (source.vertexEquiv A)
  /-- Diagram 20.a on edges. -/
  comm_edge : ∀ e, target.edgeEquiv (φ₁.edgeMap e) = φ₂.edgeMap (source.edgeEquiv e)
  /-- Diagram 20.b on vertices. -/
  vertexIndex_eq : ∀ A, φ₂.vertexIndex (source.vertexEquiv A) = φ₁.vertexIndex A
  /-- Diagram 20.b on edges. -/
  edgeIndex_eq : ∀ e, φ₂.edgeIndex (source.edgeEquiv e) = φ₁.edgeIndex e

end DTMorphism

end DV19
