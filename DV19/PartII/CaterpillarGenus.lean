/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.CaterpillarSheets
public import Mathlib.Tactic.LinearCombination

/-!
# The genus of the gluing datum over the caterpillar of loops (Var26, Prop. 3.10(2))

The source `G = W/∼` of the gluing datum `caterpillarDatum p hp` of a Dyck word `p` of semilength
`n ≥ 1` has genus `g = 2n` (`DV19.genus_caterpillarDatum`).

`G` has one vertex for each class of each `∼_v` and one edge for each class of each `∼_t`
(`DV19.GluingDatum.ncard_vertexSet_graph`, `DV19.GluingDatum.ncard_edgeSet_graph`). A one-block
relation on `[d]` with a non-empty block `X` has `d - |X| + 1` classes
(`DV19.nat_card_quotient_blockSetoid`). With `a_i = |C_i| = s_i` and `k_i = |K_i|`:
`|E(G)| = g(n + 1) + Σ_{i=1}^{g-1} (n + 2 - a_i) + (g - 2) n` and
`|V(G)| = 2gn + Σ_{i=2}^{g-1} (n + 2 - k_i)`, and `2 k_i = a_{i-1} + a_i + 1`
(`DV19.card_aliveSheets_pred_add_card_aliveSheets`) with `a_1 = a_{g-1} = 2` telescopes to
`|E(G)| - |V(G)| + 1 = g`.

## Main statements

* `DV19.genus_caterpillarDatum`.
-/

@[expose] public section

open Graph Finset

namespace DV19

open CatEdge CoolsDraisma

/-! ### Counting the vertices and edges of `W/∼` -/

namespace GluingDatum

variable {α β : Type*} {T : Graph α β} {d : ℕ} (M : GluingDatum T d)

/-- The vertices of `G = W/∼`: one for each class of each relation `∼_v`. -/
theorem ncard_vertexSet_graph [Fintype V(T)] :
    V(M.graph).ncard = ∑ v : V(T), Nat.card (Quotient (M.vertexRel v)) := by
  rw [vertexSet_graph, Set.ncard_univ, Nat.card_sigma]

/-- The edges of `G = W/∼`: one for each class of each relation `∼_t`. -/
theorem ncard_edgeSet_graph [Fintype E(T)] :
    E(M.graph).ncard = ∑ t : E(T), Nat.card (Quotient (M.edgeRel t)) := by
  rw [edgeSet_graph, Set.ncard_univ, Nat.card_sigma]

end GluingDatum

/-! ### Classes of a one-block relation -/

section Block

variable {d : ℕ} {X : Finset (Fin d)}

/-- The relation on `[d]` with the single non-empty block `X` has `d - |X| + 1` classes. -/
theorem nat_card_quotient_blockSetoid (hX : X.Nonempty) :
    Nat.card (Quotient (blockSetoid X)) + #X = d + 1 := by
  have := ncard_image_mk_blockSetoid (subset_univ X) hX
  rwa [coe_univ, Set.image_univ_of_surjective Quotient.mk_surjective, Set.ncard_univ, card_univ,
    Fintype.card_fin] at this

/-- With the empty block every class is a singleton: `d` classes. -/
theorem nat_card_quotient_blockSetoid_empty :
    Nat.card (Quotient (blockSetoid (∅ : Finset (Fin d)))) = d := by
  have hinj : Function.Injective (Quotient.mk (blockSetoid (∅ : Finset (Fin d)))) :=
    fun a b h ↦ by simpa [blockSetoid_iff] using Quotient.exact h
  rw [← Nat.card_eq_of_bijective _ ⟨hinj, Quotient.mk_surjective⟩, Nat.card_eq_fintype_card,
    Fintype.card_fin]

end Block

/-! ### The classes of the gluing datum of a Dyck word -/

variable (p : DyckWord) {i : ℕ}

theorem nat_card_quotient_catVertexRel_u (h₁ : 1 ≤ i) (h₂ : i ≤ 2 * p.semilength) :
    Nat.card (Quotient (catVertexRel p (.u i))) = p.semilength := by
  have := nat_card_quotient_blockSetoid (X := legSheets p i) ⟨0, mem_insert_self _ _⟩
  rw [card_legSheets p h₁ h₂] at this
  change Nat.card (Quotient (blockSetoid (legSheets p i))) = _
  omega

theorem nat_card_quotient_catVertexRel_v (h₁ : 1 ≤ i) (h₂ : i ≤ 2 * p.semilength) :
    Nat.card (Quotient (catVertexRel p (.v i))) = p.semilength :=
  nat_card_quotient_catVertexRel_u p h₁ h₂

theorem nat_card_quotient_catVertexRel_w (i : ℕ) :
    Nat.card (Quotient (catVertexRel p (.w i))) + #(spineSheets p i) = p.semilength + 2 :=
  nat_card_quotient_blockSetoid ⟨0, mem_union_left _ (zero_mem_aliveSheets p _)⟩

theorem nat_card_quotient_catEdgeRel_loop (i : ℕ) :
    Nat.card (Quotient (catEdgeRel p (loop i))) = p.semilength + 1 :=
  nat_card_quotient_blockSetoid_empty

theorem nat_card_quotient_catEdgeRel_path (i : ℕ) :
    Nat.card (Quotient (catEdgeRel p (path i))) + #(aliveSheets p i) = p.semilength + 2 :=
  nat_card_quotient_blockSetoid ⟨0, zero_mem_aliveSheets p i⟩

theorem nat_card_quotient_catEdgeRel_bridge (h₁ : 1 ≤ i) (h₂ : i ≤ 2 * p.semilength) :
    Nat.card (Quotient (catEdgeRel p (bridge i))) = p.semilength :=
  nat_card_quotient_catVertexRel_u p h₁ h₂

/-- Var26, Prop. 3.10(2): the source of the gluing datum of a Dyck word `p` of semilength `n ≥ 1`
over `T^CL_{2n}` has genus `2n`. -/
theorem genus_caterpillarDatum (hp : 1 ≤ p.semilength) :
    (caterpillarDatum p hp).graph.genus = 2 * p.semilength := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, p.semilength = m + 1 := ⟨p.semilength - 1, by omega⟩
  have hmZ : (p.semilength : ℤ) = m + 1 := by exact_mod_cast hm
  have : Fintype V(caterpillarTree (2 * p.semilength)) := Fintype.ofFinite _
  rw [hmZ, genus_def, GluingDatum.ncard_edgeSet_graph, GluingDatum.ncard_vertexSet_graph]
  change ((∑ e : E(caterpillarTree (2 * p.semilength)), Nat.card (Quotient (catEdgeRel p e.val))
      : ℕ) : ℤ) - ((∑ x : V(caterpillarTree (2 * p.semilength)),
        Nat.card (Quotient (catVertexRel p x.val)) : ℕ) : ℤ) + 1 = 2 * ((m : ℤ) + 1)
  rw [sum_edgeSet_caterpillarTree (fun e ↦ Nat.card (Quotient (catEdgeRel p e))),
    sum_vertexSet_caterpillarTree (fun x ↦ Nat.card (Quotient (catVertexRel p x)))]
  have e₁ : 2 * p.semilength - 1 = 2 * m + 1 := by omega
  have e₂ : 2 * p.semilength - 2 = 2 * m := by omega
  rw [e₁, e₂]
  -- the constant families
  have hL : ∑ j ∈ range (2 * p.semilength), Nat.card (Quotient (catEdgeRel p (loop (j + 1)))) =
      (2 * m + 2) * (m + 2) := by
    rw [sum_congr rfl fun j _ ↦ nat_card_quotient_catEdgeRel_loop p (j + 1), sum_const,
      card_range, smul_eq_mul, hm]
    ring
  have hB : ∑ j ∈ range (2 * m), Nat.card (Quotient (catEdgeRel p (bridge (j + 2)))) =
      2 * m * (m + 1) := by
    rw [sum_congr rfl fun j hj ↦ nat_card_quotient_catEdgeRel_bridge p (i := j + 2) (by omega)
      (by rw [mem_range] at hj; omega), sum_const, card_range, smul_eq_mul, hm]
  have hU : ∑ j ∈ range (2 * p.semilength), Nat.card (Quotient (catVertexRel p (.u (j + 1)))) =
      (2 * m + 2) * (m + 1) := by
    rw [sum_congr rfl fun j hj ↦ nat_card_quotient_catVertexRel_u p (i := j + 1) (by omega)
      (by rw [mem_range] at hj; omega), sum_const, card_range, smul_eq_mul, hm]
    ring
  have hV : ∑ j ∈ range (2 * p.semilength), Nat.card (Quotient (catVertexRel p (.v (j + 1)))) =
      (2 * m + 2) * (m + 1) := by
    rw [sum_congr rfl fun j hj ↦ nat_card_quotient_catVertexRel_v p (i := j + 1) (by omega)
      (by rw [mem_range] at hj; omega), sum_const, card_range, smul_eq_mul, hm]
    ring
  -- the path edges and the vertices `w_i`, against the block sizes
  have hP : ∑ j ∈ range (2 * m + 1), Nat.card (Quotient (catEdgeRel p (path (j + 1)))) +
      ∑ j ∈ range (2 * m + 1), #(aliveSheets p (j + 1)) = (2 * m + 1) * (m + 3) := by
    rw [← sum_add_distrib, sum_congr rfl fun j _ ↦ nat_card_quotient_catEdgeRel_path p (j + 1),
      sum_const, card_range, smul_eq_mul, hm]
  have hW : ∑ j ∈ range (2 * m), Nat.card (Quotient (catVertexRel p (.w (j + 2)))) +
      ∑ j ∈ range (2 * m), #(spineSheets p (j + 2)) = 2 * m * (m + 3) := by
    rw [← sum_add_distrib, sum_congr rfl fun j _ ↦ nat_card_quotient_catVertexRel_w p (j + 2),
      sum_const, card_range, smul_eq_mul, hm]
  -- `2 k_i = a_{i-1} + a_i + 1`, summed over `2 ≤ i ≤ g - 1`
  have hK : 2 * ∑ j ∈ range (2 * m), #(spineSheets p (j + 2)) =
      ∑ j ∈ range (2 * m), #(aliveSheets p (j + 1)) +
        ∑ j ∈ range (2 * m), #(aliveSheets p (j + 2)) + 2 * m := by
    rw [mul_sum, ← sum_add_distrib]
    rw [sum_congr rfl fun j hj ↦ (card_aliveSheets_pred_add_card_aliveSheets p (i := j + 2)
      (by omega) (by rw [mem_range] at hj; omega)).symm]
    simp only [show ∀ x : ℕ, x + 2 - 1 = x + 1 from fun x ↦ by omega]
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one]
  have hS₁ : ∑ j ∈ range (2 * m + 1), #(aliveSheets p (j + 1)) =
      ∑ j ∈ range (2 * m), #(aliveSheets p (j + 1)) + #(aliveSheets p (2 * m + 1)) := by
    rw [sum_range_succ]
  have hS₂ : ∑ j ∈ range (2 * m + 1), #(aliveSheets p (j + 1)) =
      #(aliveSheets p 1) + ∑ j ∈ range (2 * m), #(aliveSheets p (j + 2)) := by
    rw [sum_range_succ', add_comm]
  have ha₁ : #(aliveSheets p 1) = 2 := by
    rw [aliveSheets_one p hp, card_legSheets p le_rfl (by omega)]
  have ha₂ : #(aliveSheets p (2 * m + 1)) = 2 := by
    rw [← e₁, aliveSheets_two_mul_semilength_sub_one p hp, card_legSheets p (by omega) le_rfl]
  have hKS : ((∑ j ∈ range (2 * m), #(spineSheets p (j + 2)) : ℕ) : ℤ) =
      ((∑ j ∈ range (2 * m + 1), #(aliveSheets p (j + 1)) : ℕ) : ℤ) + m - 2 := by
    omega
  zify at hL hB hU hV hP hW
  push_cast at hKS ⊢
  linear_combination hL + hP + hB - hU - hV - hW + hKS

/-! ### Sanity examples -/

/-- Genus 4, `U U D D`: the source has genus `4`. -/
example : (caterpillarDatum (0 : DyckWord).nest.nest (by decide)).graph.genus = 4 :=
  genus_caterpillarDatum _ _

/-- Degenerate: genus 2, `U D` (the dumbbell's datum, two sheets): the source has genus `2`. -/
example : (caterpillarDatum (0 : DyckWord).nest (by decide)).graph.genus = 2 :=
  genus_caterpillarDatum _ _

/-- One class over a leaf edge per sheet: `n + 1` of them. -/
example : Nat.card (Quotient (catEdgeRel (0 : DyckWord).nest.nest (loop 1))) = 3 :=
  nat_card_quotient_catEdgeRel_loop _ _

end DV19
