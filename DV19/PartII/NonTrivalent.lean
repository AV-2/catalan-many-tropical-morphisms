/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Background.CombinatorialType

/-!
# A combinatorial type with one 4-valent vertex (Var26, §5.1)

Var26, L1190–1192: a graph `G` of genus `g ≥ 2` whose combinatorial type `H` has `3g - 4` edges
has a unique vertex of `H` of valency 4, and all its other vertices are trivalent. `H` has genus
`g`, so `2g - 3` vertices, and its valencies add up to `6g - 8 = 3 (2g - 3) + 1`, each at least 3.
In terms of `G`: one vertex has non-dangling valency 4 and every other has at most 3.

## Main statements

* `DV19.exists_ndDegree_eq_four`.
-/

@[expose] public section

open Graph

namespace DV19

variable {α β : Type*} {G : Graph α β} [Finite V(G)] [Finite E(G)] [G.Loopless]

omit [Finite V(G)] [Finite E(G)] in
/-- A vertex that is not essential has non-dangling valency at most 2. -/
theorem ndDegree_le_two_of_notMem_essentialVertices {x : α}
    (hx : x ∉ essentialVertices G) : G.ndDegree x ≤ 2 := by
  by_cases hmem : x ∈ V(G.deleteDangling)
  · rw [ndDegree, ← degree_eq_incidenceCount]
    by_contra h2
    exact hx ⟨hmem, by omega⟩
  · have hinc : G.deleteDangling.incidenceSet x = ∅ :=
      Set.eq_empty_of_forall_notMem fun e he ↦ hmem he.vertex_mem
    rw [ndDegree, incidenceCount_def, hinc, Set.ncard_empty]
    omega

/-- Var26, L1190–1192. If `G` is connected of genus at least 2 and `H(G)` has `3g - 4` edges, then
exactly one vertex has non-dangling valency 4, and every other has at most 3. -/
theorem exists_ndDegree_eq_four (hG : G.Connected) (hg : 2 ≤ G.genus)
    (hE : (Nat.card E(combinatorialType G) : ℤ) = 3 * G.genus - 4) :
    ∃ x, G.ndDegree x = 4 ∧ ∀ y, y ≠ x → G.ndDegree y ≤ 3 := by
  classical
  have hgH := genus_combinatorialType hG (by omega)
  have hV : (V(combinatorialType G).ncard : ℤ) = 2 * G.genus - 3 := by
    have := genus_def (combinatorialType G)
    rw [Nat.card_coe_set_eq] at hE
    omega
  have hs := (combinatorialType G).sum_toFinset_degree
  set VH := (Set.toFinite V(combinatorialType G)).toFinset with hVH
  have hcard : (VH.card : ℤ) = 2 * G.genus - 3 := by
    rw [hVH, ← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    exact hV
  rw [Nat.card_coe_set_eq] at hE
  have hsumN : ∑ x ∈ VH, (combinatorialType G).degree x = 3 * VH.card + 1 := by omega
  have h3 : ∀ x ∈ VH, 3 ≤ (combinatorialType G).degree x := fun x hx ↦
    three_le_degree_combinatorialType hG hg ((Set.Finite.mem_toFinset _).mp hx)
  -- some vertex of `H` has valency at least 4
  obtain ⟨x, hxV, hx4⟩ : ∃ x ∈ VH, 4 ≤ (combinatorialType G).degree x := by
    by_contra hall
    push Not at hall
    have hle := Finset.sum_le_card_nsmul VH (fun x ↦ (combinatorialType G).degree x) 3
      fun x hx ↦ by have := hall x hx; omega
    rw [smul_eq_mul] at hle
    omega
  -- the rest add up to at least `3 (|V| - 2)`, so `x` has valency 4 and the others 3
  have hrest : ∀ y ∈ VH, y ≠ x → (combinatorialType G).degree x = 4 ∧
      (combinatorialType G).degree y = 3 := by
    intro y hyV hyx
    have hyE : y ∈ VH.erase x := Finset.mem_erase.mpr ⟨hyx, hyV⟩
    have h1 := Finset.add_sum_erase VH (fun z ↦ (combinatorialType G).degree z) hxV
    have h2 := Finset.add_sum_erase (VH.erase x) (fun z ↦ (combinatorialType G).degree z) hyE
    have h3' := Finset.card_nsmul_le_sum ((VH.erase x).erase y)
      (fun z ↦ (combinatorialType G).degree z) 3
      fun z hz ↦ h3 z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
    rw [smul_eq_mul, Finset.card_erase_of_mem hyE, Finset.card_erase_of_mem hxV] at h3'
    have hy3 := h3 y hyV
    have hc2 : 2 ≤ VH.card := by
      have := Finset.card_pos.mpr ⟨y, hyE⟩
      rw [Finset.card_erase_of_mem hxV] at this
      omega
    constructor <;> omega
  -- translate to `G`
  have hxess : x ∈ essentialVertices G := (Set.Finite.mem_toFinset _).mp hxV
  have hdx : ∀ y, y ∈ essentialVertices G → G.ndDegree y = (combinatorialType G).degree y :=
    fun y hy ↦ by
      rw [degree_combinatorialType hG hg hy, ndDegree, ← degree_eq_incidenceCount]
  refine ⟨x, ?_, fun y hyx ↦ ?_⟩
  · rw [hdx x hxess]
    by_cases hone : ∃ y ∈ VH, y ≠ x
    · obtain ⟨y, hyV, hyx⟩ := hone
      exact (hrest y hyV hyx).1
    · push Not at hone
      have hc : VH.card = 1 := Finset.card_eq_one.mpr ⟨x, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hxV, fun y hy ↦ hone y hy⟩⟩
      have := Finset.sum_eq_single_of_mem (f := fun z ↦ (combinatorialType G).degree z) x hxV
        (fun y hy hyx ↦ absurd (hone y hy) hyx)
      omega
  · by_cases hy : y ∈ essentialVertices G
    · rw [hdx y hy, (hrest y ((Set.Finite.mem_toFinset _).mpr hy) hyx).2]
    · have := ndDegree_le_two_of_notMem_essentialVertices hy
      omega

end DV19
