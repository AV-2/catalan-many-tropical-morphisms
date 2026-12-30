/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Morphism.Basic
public import DV19.Background.MetricGraph
public import Mathlib.Order.Lattice.Nat

/-!
# Tropical morphisms and tree gonality

DV19, Def. 16: "Let `φ : G → G'` be a DT-morphism and `ℓ_{G'}` in `C_{G'}`. The corresponding
*tropical morphism* is the unique map `τ` from the source metric graph
`(G, e ↦ ℓ_{G'}(φ(e)) / m_φ(e))` to the target `(G', ℓ_{G'})` whose restriction to each edge is a
bijective linear function and that agrees with `φ` on vertex points." We record the pair
`(φ, ℓ_{G'})` (the paper's *realization* of `τ`) and the two realizations it determines, not the
map of metric spaces.

DV19, Def. 31: "The *tree gonality* of a metric graph `Γ` is the minimum degree of a tropical
morphism from some tropical modification of `Γ` to some metric tree." `DV19.HasTreeGonalityLE Γ d`
says that the minimum is at most `d`; `DV19.treeGonality` is the minimum (`sInf`). Statements use
the predicate, which avoids the junk value `sInf ∅ = 0`.

## Main definitions

* `DV19.TropicalMorphism G T`: a DT-morphism with a positive length function on the target.
* `DV19.TropicalMorphism.sourceLength`: `e ↦ ℓ_T(φ(e)) / m_φ(e)`.
* `DV19.TropicalMorphism.sourceRealization`, `DV19.TropicalMorphism.targetRealization`.
* `DV19.HasTreeGonalityLE`, `DV19.treeGonality` (Def. 31).
-/

@[expose] public section

open Graph

namespace DV19

variable {α β α' β' : Type}

/-- DV19, Def. 16. A *tropical morphism*, given by a realization `(φ, ℓ_T)`: a DT-morphism
`φ : G → T` and a length function `ℓ_T`, positive on the edges of `T`. -/
structure TropicalMorphism (G : Graph α β) (T : Graph α' β') [G.Loopless] [T.Loopless]
    extends DTMorphism G T where
  /-- The length function `ℓ_T` of the target. -/
  targetLength : β' → ℝ
  targetLength_pos : ∀ e ∈ E(T), 0 < targetLength e

namespace TropicalMorphism

variable {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless] (τ : TropicalMorphism G T)

open scoped Classical in
/-- DV19, Def. 16. The length function of the source, `e ↦ ℓ_T(φ(e)) / m_φ(e)`, on the edges of
`G` (and `0` off `E(G)`). -/
noncomputable def sourceLength (e : β) : ℝ :=
  if h : e ∈ E(G) then
    τ.targetLength (τ.edgeMap ⟨e, h⟩).val / τ.edgeIndex ⟨e, h⟩
  else 0

theorem sourceLength_of_mem {e : β} (h : e ∈ E(G)) :
    τ.sourceLength e = τ.targetLength (τ.edgeMap ⟨e, h⟩).val / τ.edgeIndex ⟨e, h⟩ := by
  simp [sourceLength, h]

theorem sourceLength_pos {e : β} (h : e ∈ E(G)) : 0 < τ.sourceLength e := by
  rw [τ.sourceLength_of_mem h]
  exact div_pos (τ.targetLength_pos _ (τ.edgeMap ⟨e, h⟩).property)
    (Nat.cast_pos.2 (τ.edgeIndex_pos _))

/-- DV19, Def. 16. The source metric graph `(G, ℓ_T ∘ φ / m_φ)`. -/
noncomputable def sourceRealization (hV : V(G).Finite) (hE : E(G).Finite) : Realization where
  V := α
  E := β
  graph := G
  length := τ.sourceLength
  finite_vertexSet := hV
  finite_edgeSet := hE
  length_pos := fun _ he ↦ τ.sourceLength_pos he

/-- DV19, Def. 16. The target metric graph `(T, ℓ_T)`. -/
def targetRealization (hV : V(T).Finite) (hE : E(T).Finite) : Realization where
  V := α'
  E := β'
  graph := T
  length := τ.targetLength
  finite_vertexSet := hV
  finite_edgeSet := hE
  length_pos := τ.targetLength_pos

end TropicalMorphism

/-- DV19, Def. 31. The metric graph of `Γ` has *tree gonality at most `d`*: there is a tropical
morphism `τ` of degree at most `d` from a finite graph to a finite tree whose source metric graph
is a tropical modification of `Γ` (`Realization.TropEquiv`). -/
def HasTreeGonalityLE (Γ : Realization) (d : ℕ) : Prop :=
  ∃ (α β α' β' : Type) (G : Graph α β) (T : Graph α' β') (_ : G.Loopless) (_ : T.Loopless)
    (τ : TropicalMorphism G T) (hV : V(G).Finite) (hE : E(G).Finite) (k : ℕ),
    T.IsTree ∧ V(T).Finite ∧ E(T).Finite ∧ k ≤ d ∧ τ.HasDegree k ∧
      (τ.sourceRealization hV hE).TropEquiv Γ

/-- DV19, Def. 31. The *tree gonality* of the metric graph of `Γ`: the least `d` with
`HasTreeGonalityLE Γ d`. -/
noncomputable def treeGonality (Γ : Realization) : ℕ :=
  sInf {d | HasTreeGonalityLE Γ d}

theorem HasTreeGonalityLE.mono {Γ : Realization} {d d' : ℕ} (h : HasTreeGonalityLE Γ d)
    (hd : d ≤ d') : HasTreeGonalityLE Γ d' := by
  obtain ⟨α, β, α', β', G, T, hG, hT, τ, hV, hE, k, h₁, h₂, h₃, hk, h₄, h₅⟩ := h
  exact ⟨α, β, α', β', G, T, hG, hT, τ, hV, hE, k, h₁, h₂, h₃, hk.trans hd, h₄, h₅⟩

/-- Tree gonality is an invariant of the metric graph up to tropical modification. -/
theorem HasTreeGonalityLE.of_tropEquiv {Γ Γ' : Realization} {d : ℕ} (h : HasTreeGonalityLE Γ d)
    (h' : Γ.TropEquiv Γ') : HasTreeGonalityLE Γ' d := by
  obtain ⟨α, β, α', β', G, T, hG, hT, τ, hV, hE, k, h₁, h₂, h₃, hk, h₄, h₅⟩ := h
  exact ⟨α, β, α', β', G, T, hG, hT, τ, hV, hE, k, h₁, h₂, h₃, hk, h₄,
    Realization.TropEquiv.equivalence.trans h₅ h'⟩

theorem treeGonality_le {Γ : Realization} {d : ℕ} (h : HasTreeGonalityLE Γ d) :
    treeGonality Γ ≤ d :=
  Nat.sInf_le h

end DV19
