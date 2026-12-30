/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Morphism.Cone

/-!
# Full-dimensional DT-morphisms with a given combinatorial type

DV19, Theorem 33 ([CD18], §4) asserts that every trivalent combinatorial type `H` of genus `g` is
`H(φ)` for a DT-morphism `φ` to a tree with `dim C_φ = 3g - 3`. Its proof, an induction on `g`,
passes this property from `H - y` to `H`, so we name it:
`DV19.CoolsDraisma.HasFullDimensionalMorphism H k`.

It is close to `DV19.DTMorphism.IsFullDimensional` (Def. 34) for some `φ` with `H(φ) ≅ H`, which
also asks `3g - 3 = 2g + 2k - 5`; we keep the degree `k` free, since the induction step adds one
to it and Cor. 30 fixes it afterwards.

## Main definitions

* `DV19.CoolsDraisma.HasFullDimensionalMorphism`.
-/

@[expose] public section

open Graph

namespace DV19

namespace CoolsDraisma

/-- DV19, Thm 33 ([CD18], §4). `H` is the combinatorial type of a DT-morphism of degree `k` with
a cone of full dimension: there is a DT-morphism `φ : G → T` of degree `k`, from a finite
connected graph to a finite tree, with `H ≅ H(φ)` and `dim C_φ = 3g(H) - 3`. -/
def HasFullDimensionalMorphism {α β : Type} (H : Graph α β) (k : ℕ) : Prop :=
  ∃ (α' β' α'' β'' : Type) (G : Graph α' β') (T : Graph α'' β'') (_ : G.Loopless)
    (_ : T.Loopless) (_ : Finite V(G)) (_ : Finite E(G)) (_ : Finite V(T)) (_ : Fintype E(T))
    (φ : DTMorphism G T), T.IsTree ∧ G.Connected ∧ φ.HasDegree k ∧
      Nonempty (H.Iso (combinatorialType G)) ∧ (φ.dimCone : ℤ) = 3 * H.genus - 3

end CoolsDraisma

end DV19
