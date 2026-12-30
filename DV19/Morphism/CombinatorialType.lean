/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Morphism.Basic
public import DV19.Background.Dangling

/-!
# Combinatorial types of DT-morphisms

DV19, §2.3: "We say that the fibre `φ⁻¹(x')`, for `x'` in `G'`, is *dangling* if all its
elements are dangling in `G`."

DV19, Def. 22: "A *combinatorial type of DT-morphisms* is a DT-morphism `φ : G → G'` without
dangling fibres and such that `∑_{A ∈ φ⁻¹(v)} r_φ(A) ≥ 1` for every divalent `v` in `V(G')`."

The fibres are over vertices and over edges of the target. A fibre is dangling when all its
elements are; for a connected target every fibre is non-empty, as balancing makes `φ`
surjective.

## Main definitions

* `DV19.DTMorphism.IsDanglingVertexFibre`, `DV19.DTMorphism.IsDanglingEdgeFibre`.
* `DV19.DTMorphism.IsCombinatorialType` (Def. 22).

## Main statements

* `DV19.DTMorphism.IsCombinatorialType.three_le_change_add_degree` (Lemma 27).
-/

@[expose] public section

open Graph

namespace DV19

namespace DTMorphism

variable {α β α' β' : Type*} {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless]
  (φ : DTMorphism G T)

/-- DV19, §2.3. The fibre over the vertex `v` is *dangling*: all its vertices are dangling. -/
def IsDanglingVertexFibre (v : V(T)) : Prop :=
  ∀ A : V(G), φ.vertexMap A = v → G.IsDanglingVertex A.val

/-- DV19, §2.3. The fibre over the edge `t` is *dangling*: all its edges are dangling. -/
def IsDanglingEdgeFibre (t : E(T)) : Prop :=
  ∀ e : E(G), φ.edgeMap e = t → G.IsDanglingEdge e.val

/-- DV19, Def. 22. `φ` is a *combinatorial type of DT-morphisms*: no fibre is dangling, and the
change at every divalent vertex of the target is at least 1. -/
def IsCombinatorialType : Prop :=
  (∀ v, ¬ φ.IsDanglingVertexFibre v) ∧ (∀ t, ¬ φ.IsDanglingEdgeFibre t) ∧
    ∀ v : V(T), T.degree v.val = 2 → 1 ≤ φ.change v

/-- DV19, Lemma 27. If `φ` is a combinatorial type, then `ch v + val v ≥ 3` for every vertex `v`
of the target. The paper's graphs are connected; for a disconnected source a monovalent vertex
need not be dangling, and the proof's first step fails. The target need not be connected or
finite: no edge fibre is dangling, so every edge of `T` has a preimage and `E(T)` is finite. -/
theorem IsCombinatorialType.three_le_change_add_degree [Finite V(G)] [Finite E(G)]
    (hG : G.Connected) (hφ : φ.IsCombinatorialType) (v : V(T)) :
    3 ≤ φ.change v + T.degree v.val := by
  classical
  obtain ⟨hV, hE, h2⟩ := hφ
  -- No edge fibre is dangling, so every edge of `T` has a preimage and `E(T)` is finite.
  have : Finite E(T) := Finite.of_surjective φ.edgeMap fun t ↦ by
    have := hE t
    simp only [IsDanglingEdgeFibre, not_forall] at this
    obtain ⟨e, he, -⟩ := this
    exact ⟨e, he⟩
  have := Fintype.ofFinite V(G)
  have hchsum : φ.change v = ∑ A ∈ ({A | φ.vertexMap A = v} : Finset V(G)), φ.r A := by
    rw [change, finsum_cond_eq_sum_of_cond_iff _ (t := {A | φ.vertexMap A = v}) (by simp)]
  have hch0 : 0 ≤ φ.change v := hchsum ▸ Finset.sum_nonneg fun A _ ↦ φ.r_nonneg A
  rcases (show T.degree v.val = 0 ∨ T.degree v.val = 1 ∨ T.degree v.val = 2 ∨
      3 ≤ T.degree v.val by omega) with h0 | h1 | h2' | h3
  · -- `val v = 0`: the vertices above `v` have no edges, so the fibre over `v` is dangling.
    exfalso
    have hTinc : T.incidenceSet v.val = ∅ := by
      rw [degree_eq_incidenceCount, incidenceCount_def,
        Set.ncard_eq_zero ((Set.toFinite E(T)).subset fun _ he ↦ Inc.edge_mem he)] at h0
      exact h0
    refine hV v fun A hA ↦ ⟨A.prop, fun e he ↦ ?_⟩
    have hi := φ.map_inc (e := ⟨e, he.edge_mem⟩) (x := A) he
    rw [hA] at hi
    exact absurd hi (Set.eq_empty_iff_forall_notMem.mp hTinc _)
  · -- `val v = 1`: a non-dangling `A` above `v` has `r_φ(A) = val A - 2 + |A| ≥ 2`, since
    -- `val A ≥ 2` and `|A| ≥ val A`.
    have := hV v
    simp only [IsDanglingVertexFibre, not_forall] at this
    obtain ⟨A, hA, hAnd⟩ := this
    have hA2 := two_le_degree_of_not_isDanglingVertex hG A.prop hAnd
    have hle := φ.degree_le_mul_vertexIndex A
    rw [hA, h1, one_mul] at hle
    have hrA : φ.r A ≤ φ.change v :=
      hchsum ▸ Finset.single_le_sum (fun B _ ↦ φ.r_nonneg B) (by simp [hA])
    have : φ.r A = G.degree A.val - 2 + φ.vertexIndex A := by
      rw [r, hA, h1]; ring
    omega
  · have := h2 v h2'
    omega
  · omega

end DTMorphism

end DV19
