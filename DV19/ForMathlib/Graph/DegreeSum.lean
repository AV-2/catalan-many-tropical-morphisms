/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.Handshake
public import DV19.ForMathlib.Graph.Leaf
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas

/-!
# Valencies over a set of vertices

For a finite set `W` of vertices of a finite loopless graph, the valencies over `W` add up to twice
the number of edges with both ends in `W` plus the number of edges with exactly one end in `W`
(`Graph.sum_degree_eq`). If `W` spans a tree (`G.induce W` is a tree), this reads
`∑_{w ∈ W} val w + 2 = 2 |W| + |∂W|` (`Graph.sum_degree_add_two_of_isTree`), where `∂W` is the set
of edges with exactly one end in `W`: contracting the tree, `|∂W|` is the valency of the new vertex.
DV19 uses it for the fibres of a contraction (Background/ChainContract).

## Main statements

* `Graph.even_card_filter_isLink_mem_notMem`: edges of a set `F` crossing from `S` to its
  complement are even in number when every vertex of `S` meets `F` evenly (cut parity).

* `Graph.sum_degree_eq`: `∑_{w ∈ W} val w = 2 |{e ⊆ W}| + |∂W|`.
* `Graph.sum_degree_add_two_of_isTree`: the case of a tree.
-/

@[expose] public section

open Finset

namespace Graph

variable {α β : Type*} {G : Graph α β}

open scoped Classical in
/-- Double counting: the valencies over `W` add up to the number of pairs of an edge and an end
of it in `W`. -/
theorem sum_degree_eq_sum_card [G.Loopless] [Fintype E(G)] (W : Finset α) :
    ∑ w ∈ W, G.degree w = ∑ e : E(G), #{w ∈ W | G.Inc e.val w} := by
  simp_rw [degree_eq_incidenceCount, incidenceCount_eq_card_filter, card_filter]
  exact sum_comm

open scoped Classical in
/-- An edge has at most two ends in `W`. -/
theorem card_filter_inc_le_two (W : Finset α) (e : E(G)) : #{w ∈ W | G.Inc e.val w} ≤ 2 := by
  obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet e.prop
  calc #{w ∈ W | G.Inc e.val w} ≤ #({x, y} : Finset α) := card_le_card fun w hw ↦ by
        rw [mem_filter] at hw
        rcases hw.2.eq_or_eq_of_isLink h with rfl | rfl <;> simp
    _ ≤ 2 := card_le_two

open scoped Classical in
/-- An edge of a loopless graph has two ends in `W` exactly when it is an edge of `G.induce W`. -/
theorem card_filter_inc_eq_two_iff [G.Loopless] (W : Finset α) (e : E(G)) :
    #{w ∈ W | G.Inc e.val w} = 2 ↔ e.val ∈ E(G.induce ↑W) := by
  obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet e.prop
  have hxy : x ≠ y := h.ne
  have hsub : ({w ∈ W | G.Inc e.val w} : Finset α) ⊆ {x, y} := fun w hw ↦ by
    rw [mem_filter] at hw
    rcases hw.2.eq_or_eq_of_isLink h with rfl | rfl <;> simp
  rw [edgeSet_induce]
  constructor
  · intro h2
    have hall : ({w ∈ W | G.Inc e.val w} : Finset α) = {x, y} :=
      eq_of_subset_of_card_le hsub (by rw [h2]; exact card_le_two)
    have hx : x ∈ ({w ∈ W | G.Inc e.val w} : Finset α) := by rw [hall]; simp
    have hy : y ∈ ({w ∈ W | G.Inc e.val w} : Finset α) := by rw [hall]; simp
    exact ⟨x, y, h, (mem_filter.mp hx).1, (mem_filter.mp hy).1⟩
  · rintro ⟨a, b, hab, ha, hb⟩
    have hall : ({w ∈ W | G.Inc e.val w} : Finset α) = {x, y} := by
      refine subset_antisymm hsub fun w hw ↦ ?_
      rcases h.eq_and_eq_or_eq_and_eq hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases mem_insert.mp hw with rfl | hw' <;>
        first
        | exact mem_filter.mpr ⟨‹_›, h.inc_left⟩
        | (rw [mem_singleton] at hw'; subst hw'; exact mem_filter.mpr ⟨‹_›, h.inc_right⟩)
    rw [hall, card_pair hxy]

open scoped Classical in
/-- An edge `xy` with `x ≠ y` has exactly one end in `W` iff exactly one of `x`, `y` lies in `W`. -/
theorem card_filter_inc_eq_one_iff {e : β} {x y : α} (h : G.IsLink e x y) (hxy : x ≠ y)
    (W : Finset α) : #{w ∈ W | G.Inc e w} = 1 ↔ (x ∈ W ∧ y ∉ W) ∨ (x ∉ W ∧ y ∈ W) := by
  have hset : ({w ∈ W | G.Inc e w} : Finset α) = ({x, y} : Finset α).filter (· ∈ W) := by
    ext w
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hw, hi⟩
      exact ⟨hi.eq_or_eq_of_isLink h, hw⟩
    · rintro ⟨rfl | rfl, hw⟩
      exacts [⟨hw, h.inc_left⟩, ⟨hw, h.inc_right⟩]
  rw [hset, filter_insert, filter_singleton]
  by_cases hx : x ∈ W <;> by_cases hy : y ∈ W <;> simp [hx, hy, card_pair hxy]

open scoped Classical in
/-- DV19, §1.1 (counting the valency of a contracted vertex). The valencies over a finite set `W`
of vertices of a finite loopless graph add up to twice the number of edges with both ends in `W`
plus the number of edges with exactly one end in `W`. -/
theorem sum_degree_eq [G.Loopless] [Fintype E(G)] (W : Finset α) :
    ∑ w ∈ W, G.degree w = 2 * #{e : E(G) | #{w ∈ W | G.Inc e.val w} = 2} +
      #{e : E(G) | #{w ∈ W | G.Inc e.val w} = 1} := by
  rw [sum_degree_eq_sum_card, card_filter, card_filter, Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  have := card_filter_inc_le_two (G := G) W e
  generalize #{w ∈ W | G.Inc e.val w} = c at this ⊢
  interval_cases c <;> simp

open scoped Classical in
/-- If `W` spans a tree of the finite loopless graph `G`, then `∑_{w ∈ W} val w + 2 = 2 |W| + |∂W|`,
where `∂W` is the set of edges with exactly one end in `W`. -/
theorem sum_degree_add_two_of_isTree [G.Loopless] [Fintype E(G)] (W : Finset α)
    (hT : (G.induce ↑W).IsTree) :
    ∑ w ∈ W, G.degree w + 2 = 2 * #W + #{e : E(G) | #{w ∈ W | G.Inc e.val w} = 1} := by
  have hE : #{e : E(G) | #{w ∈ W | G.Inc e.val w} = 2} = E(G.induce ↑W).ncard := by
    have hsub : E(G.induce ↑W) ⊆ E(G) := fun e he ↦ by
      obtain ⟨x, y, h, -⟩ := he
      exact h.edge_mem
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun e _ ↦ e.val) (fun e he ↦ ?_) (fun e _ f _ h ↦ Subtype.ext h)
      fun e he ↦ ⟨⟨e, hsub he⟩, ?_, rfl⟩
    · have he' : #{w ∈ W | G.Inc e.val w} = 2 := by simpa using he
      exact (card_filter_inc_eq_two_iff W e).mp he'
    · simpa using (card_filter_inc_eq_two_iff W ⟨e, hsub he⟩).mpr he
  have : Finite V(G.induce ↑W) := by rw [vertexSet_induce]; exact W.finite_toSet
  have hc := hT.isForest.componentCount_add_ncard_edgeSet
  rw [componentCount_eq_one_iff.mpr hT.connected, vertexSet_induce, Set.ncard_coe_finset] at hc
  rw [sum_degree_eq, hE]
  omega

end Graph

namespace Graph

variable {α β : Type*} {G : Graph α β}

open Finset in
open scoped Classical in
/-- Cut parity. In a loopless graph with finitely many vertices, if every vertex of `S` meets an
even number of edges of `F`, then an even number of edges of `F` cross from `S` to its
complement: counting the incidences between `F` and `S` in two ways, an edge meets `S` an odd
number of times exactly when it crosses. -/
theorem even_card_filter_isLink_mem_notMem [G.Loopless] [Finite V(G)] (F : Finset E(G))
    (S : Set α) (hF : ∀ x ∈ S, Even #{e ∈ F | G.Inc e.val x}) :
    Even #{e ∈ F | ∃ x y, G.IsLink e.val x y ∧ x ∈ S ∧ y ∉ S} := by
  set W : Finset α := (Set.toFinite V(G)).toFinset.filter (· ∈ S) with hW
  -- Double counting the incidences between `W` and `F`.
  have hdc : ∑ x ∈ W, #{e ∈ F | G.Inc e.val x} = ∑ e ∈ F, #{x ∈ W | G.Inc e.val x} := by
    simp only [card_filter]
    exact sum_comm
  have hev : Even (∑ e ∈ F, #{x ∈ W | G.Inc e.val x}) :=
    hdc ▸ even_sum _ fun x hx ↦ hF x (mem_filter.mp hx).2
  -- An edge meets `W` once exactly when it crosses, and otherwise 0 or 2 times.
  have hmod : ∀ e ∈ F, #{x ∈ W | G.Inc e.val x} % 2 =
      if ∃ x y, G.IsLink e.val x y ∧ x ∈ S ∧ y ∉ S then 1 else 0 := by
    intro e _
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet e.prop
    have hW' : ∀ {z}, z ∈ V(G) → (z ∈ W ↔ z ∈ S) := fun hz ↦ by simp [hW, hz]
    have hcross : (∃ x y, G.IsLink e.val x y ∧ x ∈ S ∧ y ∉ S) ↔
        #{x ∈ W | G.Inc e.val x} = 1 := by
      rw [card_filter_inc_eq_one_iff hab hab.ne, hW' hab.left_mem, hW' hab.right_mem]
      constructor
      · rintro ⟨x, y, hxy, hx, hy⟩
        rcases hab.eq_and_eq_or_eq_and_eq hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl ⟨hx, hy⟩
        · exact .inr ⟨hy, hx⟩
      · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
        · exact ⟨a, b, hab, ha, hb⟩
        · exact ⟨b, a, hab.symm, hb, ha⟩
    have h2 := card_filter_inc_le_two W e
    by_cases hc : ∃ x y, G.IsLink e.val x y ∧ x ∈ S ∧ y ∉ S
    · simp only [hc, ↓reduceIte, hcross.mp hc]
    · simp only [hc, ↓reduceIte]
      have := mt hcross.mpr hc
      omega
  rw [Nat.even_iff, card_filter, ← sum_congr rfl hmod, ← sum_nat_mod, ← Nat.even_iff]
  exact hev

end Graph
