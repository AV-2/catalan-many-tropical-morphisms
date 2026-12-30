/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.Contract
public import DV19.ForMathlib.Graph.IsoDegree

/-!
# Leaves under contraction and isomorphism

Generic facts about the vertices of valency 1: contracting an edge `xy` whose contracted vertex
has valency at least 2 loses exactly the leaves among `x`, `y` (at most one); isomorphic graphs
have equally many leaves.

## Main statements

* `Graph.mem_vertexSet_of_degree_eq_one`, `Graph.Iso.ncard_setOf_degree_eq_one`.
* `Graph.ncard_setOf_degree_eq_one_contract` (with `_of_inc`, `_of_forall`).
-/

@[expose] public section

open Graph

namespace Graph

variable {α β α' β' : Type*} {G : Graph α β}

/-- A vertex of valency 1 is a vertex. -/
theorem mem_vertexSet_of_degree_eq_one {x : α} (hx : G.degree x = 1) : x ∈ V(G) := by
  by_contra hne
  have h1 : G.incidenceSet x = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ he ↦ hne (Inc.vertex_mem he)
  have h2 : G.loopSet x = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ he ↦ hne (IsLoopAt.inc he).vertex_mem
  rw [degree_def, incidenceCount_def, h1, h2, Set.ncard_empty] at hx
  omega

/-- Isomorphic graphs have as many leaves (vertices of valency 1). -/
theorem Iso.ncard_setOf_degree_eq_one {H : Graph α' β'} (f : G.Iso H) :
    {y | H.degree y = 1}.ncard = {x | G.degree x = 1}.ncard := by
  symm
  refine Set.ncard_congr (fun x hx ↦ (f.vertexEquiv ⟨x, mem_vertexSet_of_degree_eq_one hx⟩).val)
    (fun x hx ↦ ?_) (fun x y hx hy hxy ↦ ?_) (fun y hy ↦ ?_)
  · change H.degree _ = 1
    rw [f.degree_vertexEquiv]
    exact hx
  · have := f.vertexEquiv.injective (Subtype.ext hxy)
    exact congrArg Subtype.val this
  · refine ⟨(f.vertexEquiv.symm ⟨y, mem_vertexSet_of_degree_eq_one hy⟩).val, ?_, ?_⟩
    · change G.degree _ = 1
      rw [← f.degree_vertexEquiv, Equiv.apply_symm_apply]
      exact hy
    · simp

/-- Contracting an edge `e = xy` whose contracted vertex has valency at least 2: the leaves of
`G` are those of `G / e` and the ends of `e` that are leaves. -/
theorem ncard_setOf_degree_eq_one_contract [Finite V(G)] [Finite E(G)] {e : β} {x y : α}
    (h : G.IsLink e x y) (hw : 2 ≤ (G.contract {e}).degree (Quot.mk _ x)) :
    {z | G.degree z = 1}.ncard = {q | (G.contract {e}).degree q = 1}.ncard +
      ({z | G.degree z = 1} ∩ {x, y}).ncard := by
  set S := {z | G.degree z = 1}
  have hSfin : S.Finite := (Set.toFinite V(G)).subset fun z hz ↦ mem_vertexSet_of_degree_eq_one hz
  -- the leaves other than `x`, `y` correspond to the leaves of `G / e`
  have himg : {q | (G.contract {e}).degree q = 1} = Quot.mk _ '' (S \ {x, y}) := by
    ext q
    obtain ⟨z, rfl⟩ := Quot.exists_rep q
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_sdiff, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or, S]
    constructor
    · intro hz
      by_cases hzxy : z = x ∨ z = y
      · rw [(mk_eq_mk_iff_of_isLink h).mpr hzxy] at hz
        omega
      · push Not at hzxy
        refine ⟨z, ⟨?_, hzxy⟩, rfl⟩
        rwa [degree_contract_singleton_of_ne h hzxy.1 hzxy.2] at hz
    · rintro ⟨z', ⟨hz', hzx, hzy⟩, hzz⟩
      rw [← hzz, degree_contract_singleton_of_ne h hzx hzy]
      exact hz'
  have hinj : Set.InjOn (Quot.mk (G.ContractLink {e})) (S \ {x, y}) := by
    intro a ha b _ hab
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha
    rcases (mk_eq_mk_iff_of_isLink' h).mp hab with h' | ⟨h', -⟩
    · exact h'
    · exact absurd h' (by tauto)
  rw [himg, hinj.ncard_image, ← Set.ncard_inter_add_ncard_sdiff_eq_ncard S {x, y} hSfin,
    add_comm]

/-- Contracting an edge `e` with an end `z` that is a leaf, the contracted vertex having valency at
least 2, loses one leaf. -/
theorem ncard_setOf_degree_eq_one_contract_of_inc [Finite V(G)] [Finite E(G)] {e : β} {x y : α}
    (h : G.IsLink e x y) (hxy : x ≠ y) (hw : 2 ≤ (G.contract {e}).degree (Quot.mk _ x)) {z : α}
    (hz : G.Inc e z) (hz1 : G.degree z = 1) :
    {z | G.degree z = 1}.ncard = {q | (G.contract {e}).degree q = 1}.ncard + 1 := by
  rw [ncard_setOf_degree_eq_one_contract h hw]
  congr 1
  have hsum := degree_contract_singleton h hxy
  -- `val x + val y = val w + 2 ≥ 4`, so `z` is the only end that is a leaf
  have hone : {z | G.degree z = 1} ∩ {x, y} = {z} := by
    ext c
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hc, rfl | rfl⟩ <;> rcases hz.eq_or_eq_of_isLink h with rfl | rfl <;>
        first | rfl | omega
    · rintro rfl
      exact ⟨hz1, hz.eq_or_eq_of_isLink h⟩
  rw [hone, Set.ncard_singleton]

/-- Contracting an edge `e` with no end a leaf keeps the number of leaves, if the contracted vertex
has valency at least 2. -/
theorem ncard_setOf_degree_eq_one_contract_of_forall [Finite V(G)] [Finite E(G)] {e : β}
    {x y : α} (h : G.IsLink e x y) (hw : 2 ≤ (G.contract {e}).degree (Quot.mk _ x))
    (hz : ∀ z, G.Inc e z → G.degree z ≠ 1) :
    {z | G.degree z = 1}.ncard = {q | (G.contract {e}).degree q = 1}.ncard := by
  rw [ncard_setOf_degree_eq_one_contract h hw, add_eq_left, Set.ncard_eq_zero
    ((Set.toFinite _).subset Set.inter_subset_right)]
  refine Set.eq_empty_of_forall_notMem fun c ⟨hc, hcxy⟩ ↦ ?_
  rcases hcxy with rfl | rfl
  · exact hz _ h.inc_left hc
  · exact hz _ h.inc_right hc

end Graph
