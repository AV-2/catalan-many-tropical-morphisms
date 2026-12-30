/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Combinatorics.Graph.Delete
public import DV19.ForMathlib.Graph.Degree
public import DV19.ForMathlib.Graph.Genus
public import DV19.ForMathlib.Graph.IncMult
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Maps
public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic
public import DV19.ForMathlib.Graph.Leaf

/-!
# Contracting a set of edges

DV19, §1.1: "The *contraction of `S`*, denoted by `G / S`, is the graph `(V(G)/∼, E(G) \ S)`, where
`∼` identifies the vertices `A` and `B` if they are the ends of some `e` in `S`, with incidence map
`π ∘ ι_G|_{E(G) \ S}`."

We build it from Mathlib: `Graph.map` along the quotient map `π`, then `Graph.deleteEdges S`. The
vertex type is the quotient of `α` by the relation "joined by an edge of `S`" (`Quot` takes the
equivalence relation it generates). Mathlib and Tau Ceti have no contraction for `Graph α β`
(`minor`, `quotient`); Tau Ceti's `SerreGraph.collapse` is for Serre graphs. Nelson's
`apnelson1/Matroid` contracts the same way, along a vertex map chosen to pick representatives.

## Main definitions

* `Graph.ContractLink G S`: two vertices are the ends of an edge of `S`.
* `Graph.contract G S`: the contraction `G / S`.
* `Graph.contractVertex S x`, `Graph.ofContractEdge e`: the vertex `x` contracts to, and the edge
  of `G` an edge of `G / S` comes from.
-/

@[expose] public section

namespace Graph

variable {α β : Type*} (G : Graph α β) (S : Set β)

/-- The vertices `x` and `y` are the ends of an edge of `S`. -/
def ContractLink (x y : α) : Prop :=
  ∃ e ∈ S, G.IsLink e x y

/-- DV19, §1.1. The *contraction* `G / S`: vertices are identified along the edges of `S`, and the
edges of `S` are deleted. -/
def contract : Graph (Quot (G.ContractLink S)) β :=
  (G.map (Quot.mk _)).deleteEdges S

variable {G S}

@[simp]
theorem vertexSet_contract : V(G.contract S) = Quot.mk _ '' V(G) := rfl

@[simp]
theorem edgeSet_contract : E(G.contract S) = E(G) \ S := rfl

theorem contract_isLink {e : β} {x y : Quot (G.ContractLink S)} :
    (G.contract S).IsLink e x y ↔
      (∃ u v, G.IsLink e u v ∧ Quot.mk _ u = x ∧ Quot.mk _ v = y) ∧ e ∉ S :=
  Iff.rfl

theorem mk_eq_mk_of_isLink {e : β} {x y : α} (he : e ∈ S) (h : G.IsLink e x y) :
    (Quot.mk (G.ContractLink S) x) = Quot.mk _ y :=
  Quot.sound ⟨e, he, h⟩

variable (S) in
/-- The vertex of `G / S` that the vertex `x` of `G` contracts to. -/
def contractVertex (x : V(G)) : V(G.contract S) :=
  ⟨Quot.mk _ x.val, x.val, x.prop, rfl⟩

@[simp]
theorem contractVertex_val (x : V(G)) : (contractVertex S x).val = Quot.mk _ x.val := rfl

/-- The edge of `G` that an edge of `G / S` is. -/
def ofContractEdge (e : E(G.contract S)) : E(G) :=
  ⟨e.val, e.prop.1⟩

@[simp]
theorem ofContractEdge_val (e : E(G.contract S)) : (ofContractEdge e).val = e.val := rfl

instance [Finite V(G)] : Finite V(G.contract S) :=
  ((Set.toFinite V(G)).image _).to_subtype

instance [Finite E(G)] : Finite E(G.contract S) :=
  ((Set.toFinite E(G)).subset Set.sdiff_subset).to_subtype

/-- Contracting one edge `e` with ends `x`, `y` identifies exactly `x` and `y`. -/
theorem mk_eq_mk_iff_of_isLink {e : β} {x y a : α} (h : G.IsLink e x y) :
    Quot.mk (G.ContractLink {e}) a = Quot.mk _ x ↔ a = x ∨ a = y := by
  refine ⟨fun ha ↦ ?_, ?_⟩
  · have key : ∀ b c, Relation.EqvGen (G.ContractLink {e}) b c →
        ((b = x ∨ b = y) ↔ (c = x ∨ c = y)) := by
      intro b c hbc
      induction hbc with
      | rel b c hbc =>
        obtain ⟨f, hfe, hf⟩ := hbc
        rw [Set.mem_singleton_iff] at hfe
        subst hfe
        exact ⟨fun _ ↦ hf.right_eq_or_eq h, fun _ ↦ hf.left_eq_or_eq h⟩
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact (key a x (Quot.eqvGen_exact ha)).mpr (.inl rfl)
  · rintro (rfl | rfl)
    · rfl
    · exact Quot.sound ⟨e, rfl, h.symm⟩

/-- Contracting one edge `e` with ends `x`, `y`: two vertices are identified exactly when they are
equal or both are ends of `e`. -/
theorem mk_eq_mk_iff_of_isLink' {e : β} {x y a b : α} (h : G.IsLink e x y) :
    Quot.mk (G.ContractLink {e}) a = Quot.mk _ b ↔ a = b ∨ ((a = x ∨ a = y) ∧ (b = x ∨ b = y)) := by
  by_cases ha : a = x ∨ a = y
  · rw [(mk_eq_mk_iff_of_isLink h).mpr ha, eq_comm, mk_eq_mk_iff_of_isLink h]
    exact ⟨fun hb ↦ .inr ⟨ha, hb⟩, fun h' ↦ h'.elim (fun hab ↦ hab ▸ ha) And.right⟩
  · refine ⟨fun hab ↦ ?_, fun h' ↦ ?_⟩
    · have key : ∀ c c', Relation.EqvGen (G.ContractLink {e}) c c' → (c = a ↔ c' = a) := by
        intro c c' hcc
        induction hcc with
        | rel c c' hcc =>
          obtain ⟨f, hfe, hf⟩ := hcc
          rw [Set.mem_singleton_iff] at hfe
          subst hfe
          exact ⟨fun hc ↦ absurd (hc ▸ hf.left_eq_or_eq h) ha,
            fun hc ↦ absurd (hc ▸ hf.right_eq_or_eq h) ha⟩
        | refl => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      exact .inl ((key a b (Quot.eqvGen_exact hab)).mp rfl).symm
    · rcases h' with rfl | ⟨ha', -⟩
      · rfl
      · exact absurd ha' ha

/-- Contracting one edge `e` with ends `x ≠ y` does not change the valency of the other
vertices. -/
theorem degree_contract_singleton_of_ne [Finite E(G)] {e : β} {x y z : α} (h : G.IsLink e x y)
    (hzx : z ≠ x) (hzy : z ≠ y) : (G.contract {e}).degree (Quot.mk _ z) = G.degree z := by
  classical
  have hEF := Set.toFinite E(G)
  have hE : (Set.toFinite E(G.contract {e})).toFinset = hEF.toFinset.erase e := by
    ext f
    simp [and_comm]
  have hq : ∀ c, Quot.mk (G.ContractLink {e}) z = Quot.mk _ c ↔ z = c := fun c ↦ by
    rw [mk_eq_mk_iff_of_isLink' h]
    exact ⟨fun h' ↦ h'.elim id fun ⟨h'', _⟩ ↦ h''.elim (absurd · hzx) (absurd · hzy), .inl⟩
  have hf : ∀ f ∈ hEF.toFinset.erase e,
      (G.contract {e}).incMult f (Quot.mk _ z) = G.incMult f z := by
    intro f hf
    obtain ⟨hfe, hfE⟩ := Finset.mem_erase.mp hf
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet (hEF.mem_toFinset.mp hfE)
    have hab' : (G.contract {e}).IsLink f (Quot.mk _ a) (Quot.mk _ b) :=
      ⟨⟨a, b, hab, rfl, rfl⟩, hfe⟩
    rw [hab'.incMult_eq_count, hab.incMult_eq_count]
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton, hq]
  have hz : G.incMult e z = 0 :=
    G.incMult_eq_zero fun hi ↦ (hi.eq_or_eq_of_isLink h).elim hzx hzy
  rw [(G.contract {e}).degree_eq_sum_toFinset_incMult, hE, Finset.sum_congr rfl hf,
    G.degree_eq_sum_toFinset_incMult z, ← Finset.add_sum_erase hEF.toFinset (fun f ↦ G.incMult f z)
      (hEF.mem_toFinset.mpr h.edge_mem), hz, zero_add]

/-- Contracting one edge `e` with ends `x ≠ y`: the new vertex has valency `val x + val y - 2`
(edges parallel to `e` become loops, which count twice). -/
theorem degree_contract_singleton [Finite E(G)] {e : β} {x y : α} (h : G.IsLink e x y)
    (hxy : x ≠ y) : (G.contract {e}).degree (Quot.mk _ x) + 2 = G.degree x + G.degree y := by
  classical
  have hEF := Set.toFinite E(G)
  have hE : (Set.toFinite E(G.contract {e})).toFinset = hEF.toFinset.erase e := by
    ext f
    simp [and_comm]
  -- an edge `f ≠ e` meets the new vertex as often as it meets `x` and `y` together
  have hf : ∀ f ∈ hEF.toFinset.erase e,
      (G.contract {e}).incMult f (Quot.mk _ x) = G.incMult f x + G.incMult f y := by
    intro f hf
    obtain ⟨hfe, hfE⟩ := Finset.mem_erase.mp hf
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet (hEF.mem_toFinset.mp hfE)
    have hab' : (G.contract {e}).IsLink f (Quot.mk _ a) (Quot.mk _ b) :=
      ⟨⟨a, b, hab, rfl, rfl⟩, hfe⟩
    have key : ∀ c : α, (if Quot.mk (G.ContractLink {e}) x = Quot.mk _ c then 1 else 0) =
        (if x = c then 1 else 0) + (if y = c then 1 else 0) := by
      intro c
      by_cases hcx : c = x
      · subst hcx
        simp [Ne.symm hxy]
      · by_cases hcy : c = y
        · subst hcy
          simp [Ne.symm hcx, (mk_eq_mk_iff_of_isLink h).mpr (.inr rfl)]
        · have hq : Quot.mk (G.ContractLink {e}) x ≠ Quot.mk _ c := fun h' ↦ by
            rcases (mk_eq_mk_iff_of_isLink h).mp h'.symm with h'' | h'' <;> contradiction
          simp [hq, Ne.symm hcx, Ne.symm hcy]
    rw [hab'.incMult_eq_count, hab.incMult_eq_count, hab.incMult_eq_count]
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
    rw [key a, key b]
    omega
  have hnx : ¬ G.IsLoopAt e x := fun hl ↦ by
    rcases hl.eq_and_eq_or_eq_and_eq h with ⟨-, h'⟩ | ⟨h', -⟩ <;> exact hxy h'
  have hny : ¬ G.IsLoopAt e y := fun hl ↦ by
    rcases hl.eq_and_eq_or_eq_and_eq h with ⟨h', -⟩ | ⟨-, h'⟩ <;> exact hxy h'.symm
  have hx := Finset.add_sum_erase hEF.toFinset (fun f ↦ G.incMult f x)
    (hEF.mem_toFinset.mpr h.edge_mem)
  have hy := Finset.add_sum_erase hEF.toFinset (fun f ↦ G.incMult f y)
    (hEF.mem_toFinset.mpr h.edge_mem)
  rw [G.incMult_of_not_isLoopAt h.inc_left hnx] at hx
  rw [G.incMult_of_not_isLoopAt h.inc_right hny] at hy
  rw [(G.contract {e}).degree_eq_sum_toFinset_incMult, hE, Finset.sum_congr rfl hf,
    Finset.sum_add_distrib, G.degree_eq_sum_toFinset_incMult x,
    G.degree_eq_sum_toFinset_incMult y, ← hx, ← hy]
  omega

/-! ### Fibres of the contraction

When contracting `S` keeps the genus of a finite graph, the vertices and edges of `S` over each
vertex of `G / S` form a tree: `Graph.ncard_fiber_eq`. Conversely, if every cycle of `G` has an
edge outside `S` (`Graph.CyclesLeave`), contracting `S` keeps the genus:
`Graph.CyclesLeave.genus_contract_eq`.
-/

instance : Std.Symm (G.ContractLink S) := ⟨fun _ _ ⟨e, he, h⟩ ↦ ⟨e, he, h.symm⟩⟩

/-- Auxiliary for `Graph.ncard_fiber_eq`: the graph of the vertices of `G` that contract to `Y`,
with the edges of `S` between them. -/
private def fiberGraph (Y : Quot (G.ContractLink S)) : Graph α β where
  vertexSet := {x | x ∈ V(G) ∧ Quot.mk _ x = Y}
  IsLink e x y := e ∈ S ∧ G.IsLink e x y ∧ Quot.mk (G.ContractLink S) x = Y
  isLink_symm e _ := ⟨fun _ _ ⟨he, h, hx⟩ ↦ ⟨he, h.symm, (Quot.sound ⟨e, he, h⟩).symm.trans hx⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w ⟨-, h, -⟩ ⟨-, h', -⟩
    exact G.eq_or_eq_of_isLink_of_isLink h h'
  left_mem_of_isLink _ _ _ h := ⟨h.2.1.left_mem, h.2.2⟩

/-- The vertices over a vertex of `G / S` are joined by edges of `S` over it. -/
private theorem connected_fiberGraph {Y : Quot (G.ContractLink S)} (hY : Y ∈ V(G.contract S)) :
    (fiberGraph (G := G) (S := S) Y).Connected := by
  obtain ⟨x₀, hx₀, rfl⟩ := hY
  have hR : ∀ x, Relation.ReflTransGen (G.ContractLink S) x₀ x →
      (fiberGraph (G := G) (S := S) (Quot.mk _ x₀)).Reachable x₀ x := by
    intro x h
    induction h with
    | refl => exact Reachable.refl ⟨hx₀, rfl⟩
    | @tail b c hab hbc ih =>
      obtain ⟨e, he, hl⟩ := hbc
      have hb : Relation.EqvGen (G.ContractLink S) x₀ b := by
        rw [Relation.eqvGen_eq_reflTransGen]
        exact hab
      have hl' : (fiberGraph (G := G) (S := S) (Quot.mk _ x₀)).IsLink e b c :=
        ⟨he, hl, (Quot.eqvGen_sound hb).symm⟩
      exact ih.trans hl'.reachable
  have hR' : ∀ x ∈ V(fiberGraph (G := G) (S := S) (Quot.mk _ x₀)),
      (fiberGraph (G := G) (S := S) (Quot.mk _ x₀)).Reachable x₀ x := fun x hx ↦ by
    have h := Quot.eqvGen_exact hx.2.symm
    rw [Relation.eqvGen_eq_reflTransGen] at h
    exact hR x h
  exact connected_iff_forall_reachable.mpr
    ⟨⟨x₀, hx₀, rfl⟩, fun x y hx hy ↦ (hR' x hx).symm.trans (hR' y hy)⟩

open Finset in
/-- The vertices of `G` are partitioned by the vertex of `G / S` they contract to. -/
private theorem ncard_vertexSet_eq_sum [Finite V(G)] :
    V(G).ncard = ∑ Y ∈ (Set.toFinite V(G.contract S)).toFinset,
      {x | x ∈ V(G) ∧ Quot.mk (G.ContractLink S) x = Y}.ncard := by
  classical
  have hVF := Set.toFinite V(G)
  rw [Set.ncard_eq_toFinset_card _ hVF, card_eq_sum_card_fiberwise (f := Quot.mk _)
    (t := (Set.toFinite V(G.contract S)).toFinset) fun x hx ↦
      (Set.toFinite _).mem_toFinset.mpr ⟨x, hVF.mem_toFinset.mp hx, rfl⟩]
  refine sum_congr rfl fun Y _ ↦ ?_
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

open Finset in
/-- The edges of `S` are partitioned by the vertex of `G / S` their ends contract to. -/
private theorem ncard_inter_eq_sum [Finite V(G)] [Finite E(G)] :
    (E(G) ∩ S).ncard = ∑ Y ∈ (Set.toFinite V(G.contract S)).toFinset,
      {e | e ∈ S ∧ ∃ x y, G.IsLink e x y ∧ Quot.mk (G.ContractLink S) x = Y}.ncard := by
  classical
  have hEF := Set.toFinite E(G)
  have hEY : ∀ Y, {e | e ∈ S ∧ ∃ x y, G.IsLink e x y ∧ Quot.mk (G.ContractLink S) x = Y}.ncard =
      #(hEF.toFinset.filter fun e ↦ e ∈ S ∧
        ∃ x y, G.IsLink e x y ∧ Quot.mk (G.ContractLink S) x = Y) := by
    intro Y
    rw [← Set.ncard_coe_finset]
    congr 1
    ext e
    simp only [coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨by obtain ⟨-, x, y, hl, -⟩ := h; exact hl.edge_mem, h⟩, fun h ↦ h.2⟩
  simp_rw [hEY]
  rw [← card_biUnion]
  · rw [← Set.ncard_coe_finset]
    congr 1
    ext e
    simp only [coe_biUnion, coe_filter, Set.Finite.mem_toFinset, Set.mem_iUnion,
      Set.mem_ofPred_eq, Set.mem_inter_iff, exists_prop, Set.Finite.coe_toFinset]
    refine ⟨fun ⟨he, hS⟩ ↦ ?_, fun ⟨_, _, he, hS, _⟩ ↦ ⟨he, hS⟩⟩
    obtain ⟨x, y, hl⟩ := exists_isLink_of_mem_edgeSet he
    exact ⟨_, ⟨x, hl.left_mem, rfl⟩, he, hS, x, y, hl, rfl⟩
  · intro Y _ Y' _ hne
    refine disjoint_left.mpr fun e he he' ↦ hne ?_
    obtain ⟨-, hS, x, y, hl, rfl⟩ := mem_filter.mp he
    obtain ⟨-, -, x', y', hl', rfl⟩ := mem_filter.mp he'
    rcases hl'.left_eq_or_eq hl with rfl | rfl
    · rfl
    · exact (Quot.sound ⟨e, hS, hl⟩)

/-- Each fibre of the contraction is connected, so it has at most one vertex more than it has
edges of `S`. -/
private theorem ncard_fiber_le [Finite V(G)] [Finite E(G)] {Y : Quot (G.ContractLink S)}
    (hY : Y ∈ V(G.contract S)) :
    {x | x ∈ V(G) ∧ Quot.mk (G.ContractLink S) x = Y}.ncard ≤
      {e | e ∈ S ∧ ∃ x y, G.IsLink e x y ∧ Quot.mk (G.ContractLink S) x = Y}.ncard + 1 := by
  have hE : E(fiberGraph (G := G) (S := S) Y) =
      {e | e ∈ S ∧ ∃ x y, G.IsLink e x y ∧ Quot.mk (G.ContractLink S) x = Y} := by
    ext e
    rw [edge_mem_iff_exists_isLink]
    exact ⟨fun ⟨x, y, he, hl, hx⟩ ↦ ⟨he, x, y, hl, hx⟩,
      fun ⟨he, x, y, hl, hx⟩ ↦ ⟨x, y, he, hl, hx⟩⟩
  have : Finite V(fiberGraph (G := G) (S := S) Y) :=
    ((Set.toFinite V(G)).subset
      (fun _ hx ↦ hx.1 : V(fiberGraph (G := G) (S := S) Y) ⊆ V(G))).to_subtype
  have : Finite E(fiberGraph (G := G) (S := S) Y) := by
    rw [hE]
    exact ((Set.toFinite E(G)).subset fun e he ↦ by
      obtain ⟨-, x, y, hl, -⟩ := he; exact hl.edge_mem).to_subtype
  have h := (fiberGraph (G := G) (S := S) Y).ncard_vertexSet_le_componentCount_add
  rw [componentCount_eq_one_iff.mpr (connected_fiberGraph hY), hE] at h
  change {x | x ∈ V(G) ∧ Quot.mk (G.ContractLink S) x = Y}.ncard ≤ 1 + _ at h
  omega

open Finset in
/-- Contracting edges does not increase the genus of a finite graph. -/
theorem genus_contract_le [Finite V(G)] [Finite E(G)] : (G.contract S).genus ≤ G.genus := by
  have hle : V(G).ncard ≤ (E(G) ∩ S).ncard + V(G.contract S).ncard :=
    calc V(G).ncard = ∑ Y ∈ (Set.toFinite V(G.contract S)).toFinset,
          {x | x ∈ V(G) ∧ Quot.mk (G.ContractLink S) x = Y}.ncard := ncard_vertexSet_eq_sum
      _ ≤ ∑ Y ∈ (Set.toFinite V(G.contract S)).toFinset,
          ({e | e ∈ S ∧ ∃ x y, G.IsLink e x y ∧ Quot.mk (G.ContractLink S) x = Y}.ncard + 1) :=
          sum_le_sum fun Y hY ↦ ncard_fiber_le ((Set.toFinite _).mem_toFinset.mp hY)
      _ = (E(G) ∩ S).ncard + V(G.contract S).ncard := by
          rw [sum_add_distrib, ← ncard_inter_eq_sum, sum_const, smul_eq_mul, mul_one,
            ← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  rw [genus_def, genus_def, edgeSet_contract]
  have := Set.ncard_inter_add_ncard_sdiff_eq_ncard E(G) S (Set.toFinite _)
  omega

open Finset in
/-- If contracting `S` keeps the genus of a finite graph, then over each vertex `Y` of `G / S`
there is one vertex of `G` more than there are edges of `S`: those vertices and edges form a
tree. (Each fibre is connected, so it has at most one vertex more than it has edges; the genus
says that the excess adds up to the number of vertices of `G / S`.) -/
theorem ncard_fiber_eq [Finite V(G)] [Finite E(G)] (hg : (G.contract S).genus = G.genus)
    {Y : Quot (G.ContractLink S)} (hY : Y ∈ V(G.contract S)) :
    {x | x ∈ V(G) ∧ Quot.mk _ x = Y}.ncard =
      {e | e ∈ S ∧ ∃ x y, G.IsLink e x y ∧ Quot.mk (G.ContractLink S) x = Y}.ncard + 1 := by
  have hd : V(G).ncard = (E(G) ∩ S).ncard + V(G.contract S).ncard := by
    rw [genus_def, genus_def, edgeSet_contract] at hg
    have := Set.ncard_inter_add_ncard_sdiff_eq_ncard E(G) S (Set.toFinite _)
    omega
  have hsum : ∑ Y ∈ (Set.toFinite V(G.contract S)).toFinset,
      {x | x ∈ V(G) ∧ Quot.mk (G.ContractLink S) x = Y}.ncard =
      ∑ Y ∈ (Set.toFinite V(G.contract S)).toFinset,
        ({e | e ∈ S ∧ ∃ x y, G.IsLink e x y ∧ Quot.mk (G.ContractLink S) x = Y}.ncard + 1) := by
    rw [← ncard_vertexSet_eq_sum, sum_add_distrib, ← ncard_inter_eq_sum, sum_const, smul_eq_mul,
      mul_one, ← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    exact hd
  exact (sum_eq_sum_iff_of_le fun Y hY ↦ ncard_fiber_le ((Set.toFinite _).mem_toFinset.mp hY)).mp
    hsum Y ((Set.toFinite _).mem_toFinset.mpr hY)

/-- Every cycle of `G` has an edge outside `S`. -/
def CyclesLeave (G : Graph α β) (S : Set β) : Prop :=
  ∀ ⦃u : α⦄ (C : G.Walk u u), C.IsCycle → ∃ f ∈ C.edges, f ∉ S

open Finset in
/-- If every cycle of a finite graph leaves `S`, contracting `S` keeps the genus: each fibre of the
contraction is connected and, its cycles lying in `S`, a tree, so it has one vertex more than it
has edges. The converse is `Graph.cyclesLeave_of_genus_contract_eq`. -/
theorem CyclesLeave.genus_contract_eq [Finite V(G)] [Finite E(G)] (h : G.CyclesLeave S) :
    (G.contract S).genus = G.genus := by
  have hfib : ∀ Y ∈ (Set.toFinite V(G.contract S)).toFinset,
      {x | x ∈ V(G) ∧ Quot.mk (G.ContractLink S) x = Y}.ncard =
        {e | e ∈ S ∧ ∃ x y, G.IsLink e x y ∧ Quot.mk (G.ContractLink S) x = Y}.ncard + 1 := by
    intro Y hY
    have hY' := (Set.toFinite _).mem_toFinset.mp hY
    have hE : E(fiberGraph (G := G) (S := S) Y) =
        {e | e ∈ S ∧ ∃ x y, G.IsLink e x y ∧ Quot.mk (G.ContractLink S) x = Y} := by
      ext e
      rw [edge_mem_iff_exists_isLink]
      exact ⟨fun ⟨x, y, he, hl, hx⟩ ↦ ⟨he, x, y, hl, hx⟩,
        fun ⟨he, x, y, hl, hx⟩ ↦ ⟨x, y, he, hl, hx⟩⟩
    have : Finite V(fiberGraph (G := G) (S := S) Y) :=
      ((Set.toFinite V(G)).subset
        (fun _ hx ↦ hx.1 : V(fiberGraph (G := G) (S := S) Y) ⊆ V(G))).to_subtype
    have hle : fiberGraph (G := G) (S := S) Y ≤ G := ⟨fun _ hx ↦ hx.1, fun _ _ _ hl ↦ hl.2.1⟩
    have hF : (fiberGraph (G := G) (S := S) Y).IsForest := isForest_def.mpr fun u p hp ↦ by
      obtain ⟨f, hf, hfS⟩ := h (p.mapLe hle) ((Walk.isCycle_mapLe hle p).mpr hp)
      rw [Walk.edges_mapLe_eq_edges] at hf
      obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet (p.edges_subset_edgeSet hf)
      exact hfS hxy.1
    have hc := hF.componentCount_add_ncard_edgeSet
    rw [componentCount_eq_one_iff.mpr (connected_fiberGraph hY'), hE] at hc
    change 1 + _ = {x | x ∈ V(G) ∧ Quot.mk (G.ContractLink S) x = Y}.ncard at hc
    omega
  have hd : V(G).ncard = (E(G) ∩ S).ncard + V(G.contract S).ncard := by
    rw [ncard_vertexSet_eq_sum, sum_congr rfl hfib, sum_add_distrib, ← ncard_inter_eq_sum,
      sum_const, smul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  rw [genus_def, genus_def, edgeSet_contract]
  have := Set.ncard_inter_add_ncard_sdiff_eq_ncard E(G) S (Set.toFinite _)
  omega

/-- Contracting edges keeps a graph connected: a walk maps to a walk, its edges in `S` becoming
equalities. -/
theorem Connected.contract (h : G.Connected) : (G.contract S).Connected := by
  obtain ⟨x₀, hx₀⟩ := h.nonempty
  refine connected_iff_forall_reachable.mpr ⟨⟨_, x₀, hx₀, rfl⟩, ?_⟩
  rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (h.reachable hx hy)
  clear hy
  induction p with
  | nil => exact Reachable.refl ⟨_, hx, rfl⟩
  | @cons a b c e he p ih =>
    refine Reachable.trans ?_ (ih he.right_mem)
    by_cases heS : e ∈ S
    · rw [Quot.sound ⟨e, heS, he⟩]
      exact Reachable.refl ⟨_, he.right_mem, rfl⟩
    · exact (show (G.contract S).IsLink e (Quot.mk _ a) (Quot.mk _ b) from
        ⟨⟨a, b, he, rfl, rfl⟩, heS⟩).reachable

/-- Contracting an edge of a finite tree gives a tree. -/
theorem IsTree.contract_singleton [Finite V(G)] [Finite E(G)] (h : G.IsTree) (e : β) :
    (G.contract {e}).IsTree := by
  rw [isTree_iff_connected_and_genus_eq_zero G] at h
  have hc := h.1.contract (S := {e})
  rw [isTree_iff_connected_and_genus_eq_zero (G.contract {e})]
  refine ⟨hc, le_antisymm (genus_contract_le.trans h.2.le) ?_⟩
  have := (G.contract {e}).ncard_vertexSet_le_componentCount_add
  rw [componentCount_eq_one_iff.mpr hc] at this
  rw [genus_def]
  omega

/-- Contracting edges of a finite tree gives a tree. -/
theorem IsTree.contract [Finite V(G)] [Finite E(G)] (h : G.IsTree) (S : Set β) :
    (G.contract S).IsTree := by
  rw [isTree_iff_connected_and_genus_eq_zero G] at h
  have hc := h.1.contract (S := S)
  rw [isTree_iff_connected_and_genus_eq_zero (G.contract S)]
  refine ⟨hc, le_antisymm (genus_contract_le.trans h.2.le) ?_⟩
  have := (G.contract S).ncard_vertexSet_le_componentCount_add
  rw [componentCount_eq_one_iff.mpr hc] at this
  rw [genus_def]
  omega

/-! ### Walks and bridges under contraction -/

/-- Two vertices with the same image in `G / S` are equal or joined by edges of `S`, hence joined
in `G - D` when `D` avoids `S`. -/
theorem eq_or_reachable_of_mk_eq_mk {D : Set β} (hD : Disjoint D S) {a b : α}
    (h : Quot.mk (G.ContractLink S) a = Quot.mk _ b) :
    a = b ∨ (G.deleteEdges D).Reachable a b := by
  have key : ∀ x y, Relation.EqvGen (G.ContractLink S) x y →
      x = y ∨ (G.deleteEdges D).Reachable x y := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      obtain ⟨e, he, hl⟩ := hxy
      exact .inr (show (G.deleteEdges D).IsLink e x y from
        ⟨hl, Set.disjoint_right.mp hD he⟩).reachable
    | refl => exact .inl rfl
    | symm x y _ ih => exact ih.imp Eq.symm Reachable.symm
    | trans x y z _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | h₁
      · exact ih₂
      · rcases ih₂ with rfl | h₂
        · exact .inr h₁
        · exact .inr (h₁.trans h₂)
  exact key a b (Quot.eqvGen_exact h)

/-- Contracting `S` does not change which vertices are joined in `G - D`, for `D` disjoint from
`S`: a walk maps to a walk (its edges in `S` becoming equalities), and a walk of `G / S - D` lifts
by joining representatives inside a fibre along edges of `S`. -/
theorem reachable_deleteEdges_contract_iff {D : Set β} (hD : Disjoint D S) {a b : α}
    (ha : a ∈ V(G)) :
    ((G.contract S).deleteEdges D).Reachable (Quot.mk _ a) (Quot.mk _ b) ↔
      (G.deleteEdges D).Reachable a b := by
  constructor
  · intro h
    obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp h
    have key : ∀ {X Y} (p : ((G.contract S).deleteEdges D).Walk X Y) (a b : α), a ∈ V(G) →
        Quot.mk _ a = X → Quot.mk _ b = Y → (G.deleteEdges D).Reachable a b := by
      intro X Y p
      induction p with
      | nil =>
        intro a b ha hX hY
        rcases eq_or_reachable_of_mk_eq_mk hD (hX.trans hY.symm) with rfl | h
        · exact Reachable.refl ha
        · exact h
      | cons e he p ih =>
        intro a b ha hX hY
        obtain ⟨⟨⟨a', z', hl, ha', hz'⟩, -⟩, heD⟩ := he
        have h₁ : (G.deleteEdges D).Reachable a a' := by
          rcases eq_or_reachable_of_mk_eq_mk hD (hX.trans ha'.symm) with rfl | h
          · exact Reachable.refl ha
          · exact h
        exact h₁.trans ((show (G.deleteEdges D).IsLink e a' z' from ⟨hl, heD⟩).reachable.trans
          (ih z' b hl.right_mem hz' hY))
    exact key p a b ha rfl rfl
  · intro h
    obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp h
    clear h
    revert ha
    induction p with
    | nil => exact fun ha ↦ Reachable.refl ⟨_, ha, rfl⟩
    | @cons a c b e he p ih =>
      intro _
      obtain ⟨hl, heD⟩ := he
      refine Reachable.trans ?_ (ih hl.right_mem)
      by_cases heS : e ∈ S
      · rw [Quot.sound ⟨e, heS, hl⟩]
        exact Reachable.refl ⟨_, hl.right_mem, rfl⟩
      · exact (show ((G.contract S).deleteEdges D).IsLink e (Quot.mk _ a) (Quot.mk _ c) from
          ⟨⟨⟨a, c, hl, rfl, rfl⟩, heS⟩, heD⟩).reachable

/-- An edge outside `S` is a bridge of `G - D` exactly when it is a bridge of `G / S - D`, for `D`
disjoint from `S`. -/
theorem isBridge_deleteEdges_contract_iff {D : Set β} (hD : Disjoint D S) {f : β} (hfS : f ∉ S) :
    ((G.contract S).deleteEdges D).IsBridge f ↔ (G.deleteEdges D).IsBridge f := by
  by_cases hf : f ∈ E(G.deleteEdges D)
  · obtain ⟨a, b, hl⟩ := exists_isLink_of_mem_edgeSet hf
    have hl' : G.IsLink f a b := hl.1
    have hfD : f ∉ D := hl.2
    have hl₀ : ((G.contract S).deleteEdges D).IsLink f (Quot.mk _ a) (Quot.mk _ b) :=
      ⟨⟨⟨a, b, hl', rfl, rfl⟩, hfS⟩, hfD⟩
    have hD' : Disjoint (D ∪ {f}) S :=
      Set.disjoint_union_left.mpr ⟨hD, Set.disjoint_singleton_left.mpr hfS⟩
    rw [hl.isBridge_iff_not_reachable_deleteEdges, hl₀.isBridge_iff_not_reachable_deleteEdges,
      deleteEdges_deleteEdges, deleteEdges_deleteEdges,
      reachable_deleteEdges_contract_iff hD' hl'.left_mem]
  · have hf₀ : f ∉ E((G.contract S).deleteEdges D) := by
      intro h
      obtain ⟨X, Y, hXY⟩ := exists_isLink_of_mem_edgeSet h
      obtain ⟨⟨⟨a, b, hl, -, -⟩, -⟩, hfD⟩ := hXY
      exact hf (show (G.deleteEdges D).IsLink f a b from ⟨hl, hfD⟩).edge_mem
    exact ⟨fun h ↦ absurd (bridgeSet_subset_edgeSet _ (mem_bridgeSet.mpr h)) hf₀,
      fun h ↦ absurd (bridgeSet_subset_edgeSet _ (mem_bridgeSet.mpr h)) hf⟩

/-- A walk along edges of `S` stays in one fibre of the contraction: its edges are edges of the
fibre graph over the class of its start. -/
private theorem mem_edgeSet_fiberGraph_of_walk {x y : α} (p : G.Walk x y)
    (hp : ∀ e ∈ p.edges, e ∈ S) :
    ∀ e ∈ p.edges, e ∈ E(fiberGraph (G := G) (S := S) (Quot.mk _ x)) := by
  induction p with
  | nil => simp
  | @cons a c b e he p ih =>
    intro f hf
    rw [Walk.edges_cons, List.mem_cons] at hf
    have heS : e ∈ S := hp e (by simp)
    have hac : Quot.mk (G.ContractLink S) c = Quot.mk _ a := (Quot.sound ⟨e, heS, he⟩).symm
    rcases hf with rfl | hf
    · exact (show (fiberGraph (G := G) (S := S) (Quot.mk _ a)).IsLink f a c from
        ⟨heS, he, rfl⟩).edge_mem
    · have := ih (fun e he ↦ hp e (by simp [he])) f hf
      rwa [hac] at this

/-- If contracting `S` keeps the genus of a finite graph, every cycle has an edge outside `S`: the
fibres of the contraction are trees. -/
theorem exists_notMem_of_isCycle [Finite V(G)] [Finite E(G)]
    (hg : (G.contract S).genus = G.genus) {u : α} {C : G.Walk u u} (hC : C.IsCycle)
    (hu : u ∈ V(G)) :
    ∃ e ∈ C.edges, e ∉ S := by
  by_contra! hS
  have hY : Quot.mk (G.ContractLink S) u ∈ V(G.contract S) := ⟨u, hu, rfl⟩
  have hle : fiberGraph (G := G) (S := S) (Quot.mk _ u) ≤ G :=
    ⟨fun _ hx ↦ hx.1, fun _ _ _ h ↦ h.2.1⟩
  have hE : E(fiberGraph (G := G) (S := S) (Quot.mk _ u)) =
      {e | e ∈ S ∧ ∃ x y, G.IsLink e x y ∧ Quot.mk (G.ContractLink S) x = Quot.mk _ u} := by
    ext e
    rw [edge_mem_iff_exists_isLink]
    exact ⟨fun ⟨x, y, he, hl, hx⟩ ↦ ⟨he, x, y, hl, hx⟩,
      fun ⟨he, x, y, hl, hx⟩ ↦ ⟨x, y, he, hl, hx⟩⟩
  have : Finite V(fiberGraph (G := G) (S := S) (Quot.mk _ u)) :=
    ((Set.toFinite V(G)).subset (fun _ hx ↦ hx.1 :
      V(fiberGraph (G := G) (S := S) (Quot.mk _ u)) ⊆ V(G))).to_subtype
  have : Finite E(fiberGraph (G := G) (S := S) (Quot.mk _ u)) :=
    ((Set.toFinite E(G)).subset (IsSubgraph.edgeSet_mono hle)).to_subtype
  have htree : (fiberGraph (G := G) (S := S) (Quot.mk _ u)).IsTree := by
    rw [isTree_iff_connected_and_genus_eq_zero]
    refine ⟨connected_fiberGraph hY, ?_⟩
    have hV : V(fiberGraph (G := G) (S := S) (Quot.mk _ u)) =
        {x | x ∈ V(G) ∧ Quot.mk (G.ContractLink S) x = Quot.mk _ u} := rfl
    rw [genus_def, hE, hV]
    have := ncard_fiber_eq hg hY
    omega
  exact isForest_def.mp htree.isForest _ ((Walk.isCycle_transfer hle C
    (mem_edgeSet_fiberGraph_of_walk C hS)).mpr hC)

/-- The edges of `G / t` at the merged vertex are the edges of `G` at the two ends of `t`. -/
theorem inc_contractVertex_iff {t : E(G)} {p w : V(G)} (htp : G.IsLink t.val p.val w.val)
    (s : E(G.contract {t.val})) :
    (G.contract {t.val}).Inc s.val (contractVertex {t.val} p).val ↔
      G.Inc s.val p.val ∨ G.Inc s.val w.val := by
  constructor
  · rintro ⟨Y, hl⟩
    obtain ⟨⟨a, b, hab, ha, -⟩, -⟩ := contract_isLink.mp hl
    rcases (mk_eq_mk_iff_of_isLink htp).mp ha with rfl | rfl
    · exact .inl hab.inc_left
    · exact .inr hab.inc_left
  · have hs : s.val ∉ ({t.val} : Set β) := s.prop.2
    rintro (⟨y, hy⟩ | ⟨y, hy⟩)
    · exact ⟨Quot.mk _ y, contract_isLink.mpr ⟨⟨_, _, hy, rfl, rfl⟩, hs⟩⟩
    · refine ⟨Quot.mk _ y, contract_isLink.mpr ⟨⟨_, _, hy, ?_, rfl⟩, hs⟩⟩
      exact (mk_eq_mk_of_isLink (Set.mem_singleton _) htp).symm

end Graph

/-! ### Sanity examples -/

section Examples

open Graph

/-- Contracting one of two parallel edges leaves a loop. -/
example : ((banana (0 : ℕ) 1 ({0, 1} : Set ℕ)).contract {0}).IsLoopAt 1 (Quot.mk _ 0) := by
  refine ⟨⟨0, 1, by simp, rfl, ?_⟩, by simp⟩
  have h : (banana (0 : ℕ) 1 ({0, 1} : Set ℕ)).IsLink 0 0 1 := by simp
  exact (mk_eq_mk_of_isLink (by simp) h).symm

/-- Contracting the only edge of an edge leaves one vertex and no edge. -/
example : E((banana (0 : ℕ) 1 ({0} : Set ℕ)).contract {0}) = ∅ := by
  simp

/-- Contracting nothing changes nothing up to the quotient map: an edge stays an edge. -/
example : ((banana (0 : ℕ) 1 ({0} : Set ℕ)).contract ∅).IsLink 0 (Quot.mk _ 0) (Quot.mk _ 1) :=
  ⟨⟨0, 1, by simp, rfl, rfl⟩, by simp⟩

end Examples
