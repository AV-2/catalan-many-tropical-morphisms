/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.AddDigons
public import DV19.Background.DanglingCount

/-!
# Digons and dangling trees

For a finite connected loopless `G` of genus at least 1 and marks `C ⊆ V(G̃)`, the digons of
`G.addDigons C` (ForMathlib/Graph/AddDigons) survive in `G̃` (`DV19.deleteDangling_addDigons`),
and the essential vertices are the old ones and the marks (`DV19.essentialVertices_addDigons`).
Background/ChainMark uses digons to cut chains at marked vertices.

## Main statements

* `DV19.deleteDangling_addDigons`: `(G.addDigons C)~ = G̃.addDigons C` for `C ⊆ V(G̃)`.
* `DV19.essentialVertices_addDigons`.
-/

@[expose] public section


open Graph

namespace DV19

variable {α β : Type*} {G : Graph α β} {C : Set α}

/-- Digons at vertices of `G̃` are not dangling: `G̃` of `G` with digons is `G̃` with the same
digons (`DV19.deleteDangling_eq_of_le`: all valencies of `G̃.addDigons C` are at least 2, and its
genus is that of `G.addDigons C`). -/
theorem deleteDangling_addDigons [G.Loopless] [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    (hg : 1 ≤ G.genus) (hC : C ⊆ V(G.deleteDangling)) :
    (G.addDigons C).deleteDangling = G.deleteDangling.addDigons C := by
  have hCV : C ∩ V(G.deleteDangling) = C ∩ V(G) := by
    rw [Set.inter_eq_left.mpr hC, Set.inter_eq_left.mpr (hC.trans vertexSet_deleteDangling_subset)]
  refine deleteDangling_eq_of_le (hG.addDigons C) ?_ (addDigons_mono_left deleteDangling_le C)
    ?_ ?_ ?_
  · rw [genus_addDigons]
    omega
  · obtain ⟨x, hx⟩ := (connected_deleteDangling hG hg).nonempty
    exact ⟨.inl x, by simpa using hx⟩
  · rintro v (⟨x, hx, rfl⟩ | ⟨c, ⟨hc, hcV⟩, rfl⟩)
    · rw [degree_addDigons_inl]
      exact (two_le_degree_deleteDangling hG hx).trans (Nat.le_add_right _ _)
    · rw [degree_addDigons_inr hc hcV]
  · rw [genus_addDigons, genus_addDigons, genus_deleteDangling hG hg, hCV]

/-- With digons at vertices `C` of `G̃`, the essential vertices are the old essential vertices and
the marked vertices: a marked vertex has valency at least `2 + 2`, the new vertices valency 2. -/
theorem essentialVertices_addDigons [G.Loopless] [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    (hg : 1 ≤ G.genus) (hC : C ⊆ V(G.deleteDangling)) :
    essentialVertices (G.addDigons C) = Sum.inl '' (essentialVertices G ∪ C) := by
  ext (x | c)
  · simp only [essentialVertices, deleteDangling_addDigons hG hg hC, Set.mem_ofPred_eq,
      inl_mem_vertexSet_addDigons, degree_addDigons_inl, Set.mem_image, Sum.inl.injEq,
      exists_eq_right, Set.mem_union]
    by_cases hxC : x ∈ C
    · have hx := hC hxC
      have := two_le_degree_deleteDangling hG hx
      simp only [hxC, hx, and_self, ite_true, or_true, iff_true, true_and]
      omega
    · simp [hxC]
  · simp only [essentialVertices, deleteDangling_addDigons hG hg hC, Set.mem_ofPred_eq,
      Set.mem_image, reduceCtorEq, and_false, exists_false, iff_false, not_and, not_not,
      inr_mem_vertexSet_addDigons]
    rintro ⟨hc, hcV⟩
    exact degree_addDigons_inr hc hcV

end DV19

/-! ### Sanity examples -/

section Examples

open Graph

/-- The digon: vertices `0, 1` joined by the two parallel edges `0, 1`; genus 1. -/
local notation "digon" => banana (0 : ℕ) 1 ({0, 1} : Set ℕ)

/-- A second digon at the vertex `0` of the digon `0 ⇉ 1`: the hypotheses of
`DV19.essentialVertices_addDigons` hold together, and `0` becomes the only essential vertex. -/
example : DV19.essentialVertices ((digon).addDigons {0}) = {.inl 0} := by
  have : (digon).Loopless := ⟨fun _ _ h ↦ by simp [banana_isLoopAt] at h⟩
  have : Finite V(digon) := by
    rw [vertexSet_banana]
    infer_instance
  have : Finite E(digon) := by
    rw [edgeSet_banana]
    infer_instance
  have hc : (digon).Connected := componentCount_eq_one_iff.mp (componentCount_banana (by simp))
  have hdeg : ∀ a ∈ V(digon), (digon).degree a = 2 := by
    intro a ha
    rcases (by simpa using ha : a = 0 ∨ a = 1) with rfl | rfl
    · rw [degree_eq_incidenceCount, incidenceCount_banana_left, Set.ncard_pair (by decide)]
    · rw [degree_eq_incidenceCount, banana_comm, incidenceCount_banana_left,
        Set.ncard_pair (by decide)]
  have hg : (digon).genus = 1 := by
    simp [genus_def, Set.ncard_insert_of_notMem]
  have hD : (digon).deleteDangling = digon :=
    DV19.deleteDangling_eq_of_le hc hg.ge le_rfl ⟨0, by simp⟩ (fun a ha ↦ (hdeg a ha).ge) rfl
  have hE : DV19.essentialVertices digon = ∅ := by
    ext a
    simp only [DV19.essentialVertices, hD, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and, not_not]
    exact hdeg a
  rw [DV19.essentialVertices_addDigons hc hg.ge (by rw [hD]; simp), hE, Set.empty_union,
    Set.image_singleton]

end Examples
