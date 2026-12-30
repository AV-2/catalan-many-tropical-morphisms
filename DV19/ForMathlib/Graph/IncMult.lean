/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.Handshake
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Incidence multiplicities and the handshake lemma with loops

`Graph.incMult G e x` counts how often the edge `e` meets `x`: twice for a loop. The valency
(`Graph.degree`, loops counted twice) is the sum of the multiplicities at `x`, each edge meets
the vertices twice in all, and so the valencies of a finite graph add up to twice its number of
edges, loops allowed. `Graph.sum_degree_eq_two_mul_card_edgeSet` is the loopless case.

## Main statements

* `Graph.degree_eq_sum_incMult`: `deg x = ∑ₑ incMult e x`.
* `Graph.sum_incMult_eq_two`: `∑ₓ incMult e x = 2` for an edge `e`.
* `Graph.sum_degree_eq_two_mul_card_edgeSet'`: the handshake lemma, loops allowed.
* `Graph.sum_incMult_le_degree`: a partial sum of multiplicities is at most the valency.
-/

@[expose] public section

open Finset

namespace Graph

variable {α β : Type*} (G : Graph α β)

open scoped Classical in
theorem incMult_eq_add (e : β) (x : α) :
    G.incMult e x = (if G.Inc e x then 1 else 0) + (if G.IsLoopAt e x then 1 else 0) := by
  by_cases hl : G.IsLoopAt e x
  · simp [incMult, hl, hl.inc]
  · by_cases hi : G.Inc e x <;> simp [incMult, hl, hi]

theorem incMult_of_isLoopAt {e : β} {x : α} (h : G.IsLoopAt e x) : G.incMult e x = 2 := by
  simp [incMult, h]

theorem incMult_of_not_isLoopAt {e : β} {x : α} (hi : G.Inc e x) (hl : ¬ G.IsLoopAt e x) :
    G.incMult e x = 1 := by
  simp [incMult, hi, hl]

theorem incMult_eq_zero {e : β} {x : α} (h : ¬ G.Inc e x) : G.incMult e x = 0 := by
  have hl : ¬ G.IsLoopAt e x := fun hl ↦ h hl.inc
  simp [incMult, h, hl]

theorem one_le_incMult {e : β} {x : α} (h : G.Inc e x) : 1 ≤ G.incMult e x := by
  by_cases hl : G.IsLoopAt e x
  · simp [G.incMult_of_isLoopAt hl]
  · simp [G.incMult_of_not_isLoopAt h hl]

open scoped Classical in
/-- A set of edges of `G` has as many elements as the corresponding `Finset` of `E(G)`. -/
theorem ncard_eq_card_filter [Fintype E(G)] {p : β → Prop} (hp : ∀ e, p e → e ∈ E(G)) :
    {e | p e}.ncard = #{e : E(G) | p e.val} := by
  have h : {e | p e} = (({e : E(G) | p e.val} : Finset E(G)).map
      (Function.Embedding.subtype _) : Set β) := by
    ext e
    simp only [coe_map, Function.Embedding.subtype_apply, Set.mem_image, mem_coe, mem_filter,
      mem_univ, true_and, Subtype.exists, exists_and_right, exists_eq_right, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨hp e h, h⟩, fun ⟨_, h⟩ ↦ h⟩
  rw [h, Set.ncard_coe_finset, card_map]

open scoped Classical in
/-- The valency of `x` is the sum over the edges of their multiplicities at `x`. -/
theorem degree_eq_sum_incMult [Fintype E(G)] (x : α) :
    G.degree x = ∑ e : E(G), G.incMult e.val x := by
  simp_rw [incMult_eq_add, sum_add_distrib, ← card_filter]
  rw [degree_def, incidenceCount_def, incidenceSet, loopSet,
    ncard_eq_card_filter G (p := (G.Inc · x)) fun _ h ↦ h.edge_mem,
    ncard_eq_card_filter G (p := (G.IsLoopAt · x)) fun _ h ↦ h.inc.edge_mem]

open scoped Classical in
/-- An edge meets the vertices twice in all: a loop twice at its vertex, any other edge once at
each end. -/
theorem sum_incMult_eq_two [Fintype V(G)] {e : β} (he : e ∈ E(G)) :
    ∑ x : V(G), G.incMult e x.val = 2 := by
  obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet he
  simp_rw [incMult_eq_add, sum_add_distrib, ← card_filter]
  have hinc : ∀ z : V(G), G.Inc e z.val ↔ z.val = x ∨ z.val = y :=
    fun z ↦ ⟨fun hz ↦ hz.eq_or_eq_of_isLink h, fun hz ↦ hz.elim (· ▸ h.inc_left)
      (· ▸ h.inc_right)⟩
  by_cases hxy : x = y
  · subst hxy
    have h1 : ∀ z : V(G), G.Inc e z.val ↔ z = ⟨x, h.left_mem⟩ := fun z ↦ by
      rw [hinc, or_self]
      exact ⟨fun h' ↦ Subtype.ext h', fun h' ↦ h' ▸ rfl⟩
    have h2 : ∀ z : V(G), G.IsLoopAt e z.val ↔ z = ⟨x, h.left_mem⟩ := fun z ↦
      ⟨fun hz ↦ (h1 z).mp hz.inc, fun hz ↦ hz ▸ h⟩
    simp_rw [h1, h2, filter_eq', mem_univ, ite_true, card_singleton]
  · have h1 : ∀ z : V(G), G.Inc e z.val ↔ z = ⟨x, h.left_mem⟩ ∨ z = ⟨y, h.right_mem⟩ :=
      fun z ↦ by
        rw [hinc]
        exact ⟨fun h' ↦ h'.imp Subtype.ext Subtype.ext,
          fun h' ↦ h'.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩
    have h2 : ∀ z : V(G), ¬ G.IsLoopAt e z.val := fun z hz ↦ by
      rcases hz.eq_and_eq_or_eq_and_eq h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
        first | exact hxy (h₁.symm.trans h₂) | exact hxy (h₂.symm.trans h₁)
    have hne : (⟨x, h.left_mem⟩ : V(G)) ≠ ⟨y, h.right_mem⟩ := fun h' ↦ hxy (congrArg Subtype.val h')
    simp_rw [h1, h2, filter_false, card_empty, add_zero]
    rw [show ({z : V(G) | z = ⟨x, h.left_mem⟩ ∨ z = ⟨y, h.right_mem⟩} : Finset V(G)) =
      {⟨x, h.left_mem⟩, ⟨y, h.right_mem⟩} by ext; simp, card_pair hne]

/-- The handshake lemma, loops allowed: the valencies of a finite graph add up to twice its
number of edges. -/
theorem sum_degree_eq_two_mul_card_edgeSet' [Fintype V(G)] [Fintype E(G)] :
    ∑ x : V(G), G.degree x.val = 2 * Fintype.card E(G) := by
  classical
  simp_rw [degree_eq_sum_incMult]
  rw [sum_comm]
  simp_rw [fun e : E(G) ↦ G.sum_incMult_eq_two e.prop, sum_const, card_univ, smul_eq_mul,
    mul_comm]

/-- The valency as a sum over the edge set. -/
theorem degree_eq_sum_toFinset_incMult [Finite E(G)] (x : α) :
    G.degree x = ∑ e ∈ (Set.toFinite E(G)).toFinset, G.incMult e x := by
  classical
  have := Fintype.ofFinite E(G)
  rw [Finset.sum_subtype _ (p := (· ∈ E(G))) fun _ ↦ Set.Finite.mem_toFinset _,
    degree_eq_sum_incMult]

/-- The multiplicities at `x` of finitely many edges of `G` add up to at most the valency of `x`.
-/
theorem sum_incMult_le_degree {G : Graph α β} [Finite E(G)] {F : Finset β}
    (hF : ∀ e ∈ F, e ∈ E(G)) (x : α) :
    ∑ e ∈ F, G.incMult e x ≤ G.degree x := by
  rw [degree_eq_sum_toFinset_incMult]
  exact Finset.sum_le_sum_of_subset fun e he ↦ (Set.toFinite _).mem_toFinset.mpr (hF e he)

/-- A vertex of nonzero valency meets an edge. -/
theorem exists_inc_of_degree_ne_zero [Finite E(G)] {x : α} (h : G.degree x ≠ 0) :
    ∃ e, G.Inc e x := by
  by_contra! hne
  exact h (by rw [degree_eq_sum_toFinset_incMult,
    Finset.sum_eq_zero fun e _ ↦ G.incMult_eq_zero (hne e)])

/-- The multiplicity of `x` on an edge from `u` to `v` is the number of times `x` occurs among
`u, v`. -/
theorem IsLink.incMult_eq_count [DecidableEq α] {G : Graph α β} {e : β} {u v x : α}
    (h : G.IsLink e u v) : G.incMult e x = ({u, v} : Multiset α).count x := by
  by_cases hl : G.IsLoopAt e x
  · rw [G.incMult_of_isLoopAt hl]
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hl.eq_and_eq_or_eq_and_eq h <;> simp
  · by_cases hi : G.Inc e x
    · rw [G.incMult_of_not_isLoopAt hi hl]
      have huv : u ≠ v := fun huv ↦ hl (by
        subst huv
        rcases hi.eq_or_eq_of_isLink h with rfl | rfl <;> exact h)
      rcases hi.eq_or_eq_of_isLink h with rfl | rfl
      · simp [huv]
      · simp [huv, Ne.symm huv]
    · rw [G.incMult_eq_zero hi]
      have hxu : x ≠ u := fun h' ↦ hi (h' ▸ h.inc_left)
      have hxv : x ≠ v := fun h' ↦ hi (h' ▸ h.inc_right)
      simp [hxu, hxv]

/-- The handshake lemma as a sum over the vertex set. -/
theorem sum_toFinset_degree [Finite V(G)] [Finite E(G)] :
    ∑ x ∈ (Set.toFinite V(G)).toFinset, G.degree x = 2 * E(G).ncard := by
  classical
  have := Fintype.ofFinite V(G)
  have := Fintype.ofFinite E(G)
  rw [Finset.sum_subtype _ (p := (· ∈ V(G))) fun _ ↦ Set.Finite.mem_toFinset _,
    sum_degree_eq_two_mul_card_edgeSet', ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- A finite graph whose vertices all have valency 2 has as many edges as vertices. -/
theorem ncard_edgeSet_eq_of_forall_degree_eq_two [Finite V(G)] [Finite E(G)]
    (h : ∀ x ∈ V(G), G.degree x = 2) : E(G).ncard = V(G).ncard := by
  have hs := G.sum_toFinset_degree
  rw [Finset.sum_congr rfl fun x hx ↦ h x ((Set.toFinite _).mem_toFinset.mp hx), sum_const,
    smul_eq_mul, ← Set.ncard_eq_toFinset_card _ (Set.toFinite V(G))] at hs
  omega

end Graph

/-! ### Sanity examples -/

section Examples

open Graph

/-- One vertex with one loop: valency 2 and one edge. -/
example : (bouquet (0 : ℕ) ({0} : Set ℕ)).incMult 0 0 = 2 := by
  simp [incMult]

/-- An edge does not meet a vertex off it. -/
example : (banana (0 : ℕ) 1 ({0} : Set ℕ)).incMult 0 2 = 0 := by
  simp [incMult, banana_inc]

end Examples
