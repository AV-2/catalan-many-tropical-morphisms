/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.NonTrivalent
public import DV19.Constructions.GraphGqA0
public import DV19.Background.CoreChains

/-!
# Helpers for Lemma 5.1 (Var26, rigidity above `w₀`)

* `DV19.ndDegree_le_degree`: the non-dangling valency is at most the valency.
* `DV19.ndDegree_le_three_of_card`: if `H(G)` has `3g - 3` edges, every vertex has `nd ≤ 3`.
* `DV19.GluingDatum.IsLimit.below_eq_of_inc_chain`: the vertices met by an edge of `H(M)` lying
  above `t` all lie below the same vertex of the limit.
-/

@[expose] public section

open Graph

namespace DV19

variable {α β : Type*} {G : Graph α β}

/-- The non-dangling valency is at most the valency. -/
theorem ndDegree_le_degree [G.Loopless] [Finite E(G)] (x : α) : G.ndDegree x ≤ G.degree x := by
  rw [ndDegree, degree_eq_incidenceCount, incidenceCount_def, incidenceCount_def]
  refine Set.ncard_le_ncard (fun e he ↦ ?_) ((Set.toFinite E(G)).subset fun e he ↦ he.edge_mem)
  obtain ⟨y, hy⟩ := he
  exact ⟨y, deleteDangling_le.isLink_mono hy⟩

/-- If `G` is connected of genus at least 2 and `H(G)` has `3g - 3` edges, `H(G)` is trivalent, so
every vertex of `G` has non-dangling valency at most 3. -/
theorem ndDegree_le_three_of_card [Finite V(G)] [Finite E(G)] [G.Loopless] (hG : G.Connected)
    (hg : 2 ≤ G.genus) (hE : (Nat.card E(combinatorialType G) : ℤ) = 3 * G.genus - 3) (x : α) :
    G.ndDegree x ≤ 3 := by
  classical
  have hgH := genus_combinatorialType hG (by omega)
  have hV : (V(combinatorialType G).ncard : ℤ) = 2 * G.genus - 2 := by
    have := genus_def (combinatorialType G)
    rw [Nat.card_coe_set_eq] at hE
    omega
  have hs := (combinatorialType G).sum_toFinset_degree
  set VH := (Set.toFinite V(combinatorialType G)).toFinset with hVH
  have hcard : (VH.card : ℤ) = 2 * G.genus - 2 := by
    rw [hVH, ← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    exact hV
  rw [Nat.card_coe_set_eq] at hE
  have hsumN : ∑ x ∈ VH, (combinatorialType G).degree x = 3 * VH.card := by omega
  have h3 : ∀ x ∈ VH, 3 ≤ (combinatorialType G).degree x := fun x hx ↦
    three_le_degree_combinatorialType hG hg ((Set.Finite.mem_toFinset _).mp hx)
  by_cases hx : x ∈ essentialVertices G
  · have hxV : x ∈ VH := (Set.Finite.mem_toFinset _).mpr hx
    have h1 := Finset.add_sum_erase VH (fun z ↦ (combinatorialType G).degree z) hxV
    have h2 := Finset.card_nsmul_le_sum (VH.erase x) (fun z ↦ (combinatorialType G).degree z) 3
      fun z hz ↦ h3 z (Finset.mem_of_mem_erase hz)
    rw [smul_eq_mul, Finset.card_erase_of_mem hxV] at h2
    have hc : 1 ≤ VH.card := Finset.card_pos.mpr ⟨x, hxV⟩
    rw [ndDegree, ← degree_eq_incidenceCount, ← degree_combinatorialType hG hg hx]
    omega
  · have := ndDegree_le_two_of_notMem_essentialVertices hx
    omega

namespace GluingDatum

namespace IsLimit

variable {α' β' : Type*} {T : Graph α' β'} {d : ℕ} [T.Loopless] {t : E(T)}
  [(T.contract {t.val}).Loopless] {M : GluingDatum T d} {M₀ : GluingDatum (T.contract {t.val}) d}

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- The vertices met (in `G̃`) by the edges of a chain of `G` lying above `t` all lie below the same
vertex of `G₀`: the edges of the chain join their ends, and an edge above `t` joins vertices below
the same vertex (`DV19.GluingDatum.IsLimit.below_eq_of_contractLink`). -/
theorem below_eq_of_inc_chain (h : M₀.IsLimit M) {e₀ : Σ s : E(T), Quotient (M.edgeRel s)}
    (hsub : chain M.graph e₀ ⊆ M.edgesAbove t) {y y' : Σ s : E(T), Quotient (M.edgeRel s)}
    (hy : y ∈ chain M.graph e₀) (hy' : y' ∈ chain M.graph e₀)
    {B B' : Σ x : V(T), Quotient (M.vertexRel x)} (hB : M.graph.deleteDangling.Inc y B)
    (hB' : M.graph.deleteDangling.Inc y' B') : h.below B = h.below B' := by
  set P := M.graph.restrict (M.edgesAbove t)
  have hr : P.Reachable B B' := reachable_of_mem_chain (G := M.graph) (P := P)
    (fun z hz u v huv ↦ (show P.IsLink z u v from
      ⟨hsub hz, deleteDangling_le.isLink_mono huv⟩).reachable) hy hy' hB hB'
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hr
  clear hr hB hB'
  induction p with
  | nil => rfl
  | cons e hl p ih =>
    obtain ⟨he, hl'⟩ := (hl : e ∈ M.edgesAbove t ∧ M.graph.IsLink e _ _)
    exact (h.below_eq_of_contractLink ⟨e, he, hl'⟩).trans ih
end IsLimit

end GluingDatum

end DV19
