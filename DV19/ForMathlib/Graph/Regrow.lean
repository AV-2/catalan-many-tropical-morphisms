/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.Contract
public import TauCeti.Combinatorics.Graph.Isomorphism.Basic
public import Mathlib.Data.List.ReduceOption
public import DV19.ForMathlib.Data.Set.InsertNone

/-!
# Regrowing a vertex: the trees `T_S`

DV19, §6.4 (L2867): "To construct a tree that contracts to `T₀` choose disjoint sets `S`, `S'`
whose union is `{2, …, deg w₀ + 1}`. … Replace `w₀` with an edge `t₁` with ends `u, v`; the edges
indexed by `S` are incident to `u`, and those indexed by `S'` are incident to `v`. We denote the
resulting tree by `T_S`."

`G.regrow w S` is this construction for any graph `G`, vertex `w` and set of edges `S`, on the
vertex type `Option α` and the edge type `Option β`. The new edge `t₁` is `none`, with ends
`u = some w` and `v = none`. An edge `e` at `w` keeps its end at `u` if `e ∈ S` and moves it to `v`
otherwise. Edges in `S` that are not at `w` are ignored, so `S` plays the paper's `S` and its
complement the paper's `S'`.

Neither Mathlib nor Tau Ceti has vertex splitting for `Graph α β`. Tau Ceti's
`Network/VertexSplitting` is the flow-network construction `v⁻ → v⁺`, which splits every vertex
and keeps no incidence at the old vertex.

## Main definitions

* `Graph.regrowEnd`: where an end of an edge goes.
* `Graph.regrow`: the graph `T_S`.
* `Graph.contractRegrowIso`: contracting the new edge gives back `G`, as a Tau Ceti `Graph.Iso`.
* `Graph.Iso.regrow`: an isomorphism `φ : G ≅ G'` regrows to `G.regrow w S ≅ G'.regrow φ(w) φ(S)`,
  with `φ(S)` Tau Ceti's `Graph.Iso.mapEdgeSet`; `Graph.regrow_congr`: `regrow` sees `S` only at
  `w`.
-/

@[expose] public section

namespace Graph

variable {α β : Type*} (G : Graph α β) (w : α) (S : Set β)

/-- DV19, §6.4. In `T_S`, the end `x` of the edge `e` is `v = none` if `x = w` and `e ∉ S`, and
`x` itself otherwise (in particular `u = some w` for `e ∈ S`). -/
noncomputable def regrowEnd (w : α) (S : Set β) (e : β) (x : α) : Option α :=
  open scoped Classical in
  if x = w ∧ e ∉ S then none else some x

/-- DV19, §6.4. The graph `T_S`: the vertex `w` of `G` is replaced with the edge `t₁ = none`, whose
ends are `u = some w` and `v = none`. The edges of `S` at `w` stay at `u`; the other edges at `w`
move to `v`. -/
def regrow : Graph (Option α) (Option β) where
  vertexSet := insert none (some '' V(G))
  IsLink
    | some e, a, b => ∃ x y, G.IsLink e x y ∧ regrowEnd w S e x = a ∧ regrowEnd w S e y = b
    | none, a, b => w ∈ V(G) ∧ (a = some w ∧ b = none ∨ a = none ∧ b = some w)
  isLink_symm e _ := by
    refine ⟨fun a b h ↦ ?_⟩
    cases e with
    | some e =>
      obtain ⟨x, y, h, rfl, rfl⟩ := h
      exact ⟨y, x, h.symm, rfl, rfl⟩
    | none =>
      obtain ⟨hw, h⟩ := h
      exact ⟨hw, h.symm.imp (fun h ↦ ⟨h.2, h.1⟩) (fun h ↦ ⟨h.2, h.1⟩)⟩
  eq_or_eq_of_isLink_of_isLink e a b c d h h' := by
    cases e with
    | some e =>
      obtain ⟨x, y, h, rfl, rfl⟩ := h
      obtain ⟨x', y', h', rfl, rfl⟩ := h'
      rcases G.eq_or_eq_of_isLink_of_isLink h h' with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    | none =>
      obtain ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h <;> obtain ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h' <;>
        simp
  left_mem_of_isLink e a b h := by
    cases e with
    | some e =>
      obtain ⟨x, y, h, rfl, -⟩ := h
      unfold regrowEnd
      split_ifs
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨x, h.left_mem, rfl⟩
    | none =>
      obtain ⟨hw, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := h
      · exact Set.mem_insert_of_mem _ ⟨w, hw, rfl⟩
      · exact Set.mem_insert _ _

variable {G w S}

@[simp]
theorem vertexSet_regrow : V(G.regrow w S) = insert none (some '' V(G)) := rfl

theorem regrow_isLink_some {e : β} {a b : Option α} :
    (G.regrow w S).IsLink (some e) a b ↔
      ∃ x y, G.IsLink e x y ∧ regrowEnd w S e x = a ∧ regrowEnd w S e y = b :=
  Iff.rfl

theorem regrow_isLink_none {a b : Option α} :
    (G.regrow w S).IsLink none a b ↔
      w ∈ V(G) ∧ (a = some w ∧ b = none ∨ a = none ∧ b = some w) :=
  Iff.rfl

/-- The new edge `t₁` joins `u = some w` and `v = none`. -/
theorem regrow_isLink_none_some_none (hw : w ∈ V(G)) : (G.regrow w S).IsLink none (some w) none :=
  ⟨hw, .inl ⟨rfl, rfl⟩⟩

theorem regrow_isLink_some_of_isLink {e : β} {x y : α} (h : G.IsLink e x y) :
    (G.regrow w S).IsLink (some e) (regrowEnd w S e x) (regrowEnd w S e y) :=
  ⟨x, y, h, rfl, rfl⟩

@[simp]
theorem edgeSet_regrow (hw : w ∈ V(G)) : E(G.regrow w S) = insert none (some '' E(G)) := by
  ext e
  cases e with
  | none => simpa using ⟨_, _, regrow_isLink_none_some_none (S := S) hw⟩
  | some e =>
    simp only [Set.mem_insert_iff, reduceCtorEq, Set.mem_image, Option.some.injEq, exists_eq_right,
      false_or]
    refine ⟨fun ⟨_, _, _, _, h, _, _⟩ ↦ h.edge_mem, fun he ↦ ?_⟩
    obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet he
    exact ⟨_, _, regrow_isLink_some_of_isLink h⟩

@[simp]
theorem regrowEnd_getD (e : β) (x : α) : (regrowEnd w S e x).getD w = x := by
  unfold regrowEnd
  split_ifs with h
  · exact h.1.symm
  · rfl

theorem regrowEnd_injective (e : β) : Function.Injective (regrowEnd w S e) := fun x y h ↦ by
  rw [← regrowEnd_getD (w := w) (S := S) e x, h, regrowEnd_getD]

theorem regrowEnd_of_mem {e : β} (he : e ∈ S) (x : α) : regrowEnd w S e x = some x := by
  simp [regrowEnd, he]

theorem regrowEnd_of_ne {e : β} {x : α} (hx : x ≠ w) : regrowEnd w S e x = some x := by
  simp [regrowEnd, hx]

theorem regrowEnd_self_of_notMem {e : β} (he : e ∉ S) : regrowEnd w S e w = none := by
  simp [regrowEnd, he]

theorem regrowEnd_eq_some_iff {e : β} {x y : α} :
    regrowEnd w S e x = some y ↔ x = y ∧ (x = w → e ∈ S) := by
  unfold regrowEnd
  split_ifs with h
  · simp only [false_iff, not_and]
    rintro rfl hS
    exact h.2 (hS h.1)
  · simp only [Option.some.injEq, iff_self_and]
    rintro rfl hx
    by_contra hS
    exact h ⟨hx, hS⟩

theorem regrowEnd_eq_none_iff {e : β} {x : α} : regrowEnd w S e x = none ↔ x = w ∧ e ∉ S := by
  unfold regrowEnd
  split_ifs with h <;> simp [h]

theorem regrow_inc_some_some {e : β} {x : α} :
    (G.regrow w S).Inc (some e) (some x) ↔ G.Inc e x ∧ (x = w → e ∈ S) := by
  constructor
  · rintro ⟨b, x', y, h, hx, -⟩
    obtain ⟨rfl, h'⟩ := regrowEnd_eq_some_iff.mp hx
    exact ⟨⟨y, h⟩, h'⟩
  · rintro ⟨⟨y, h⟩, h'⟩
    exact ⟨_, x, y, h, regrowEnd_eq_some_iff.mpr ⟨rfl, h'⟩, rfl⟩

theorem regrow_inc_some_none {e : β} : (G.regrow w S).Inc (some e) none ↔ G.Inc e w ∧ e ∉ S := by
  constructor
  · rintro ⟨b, x', y, h, hx, -⟩
    obtain ⟨rfl, h'⟩ := regrowEnd_eq_none_iff.mp hx
    exact ⟨⟨y, h⟩, h'⟩
  · rintro ⟨⟨y, h⟩, h'⟩
    exact ⟨_, w, y, h, regrowEnd_eq_none_iff.mpr ⟨rfl, h'⟩, rfl⟩

theorem regrow_inc_none {a : Option α} :
    (G.regrow w S).Inc none a ↔ w ∈ V(G) ∧ (a = some w ∨ a = none) := by
  constructor
  · rintro ⟨b, hw, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
    · exact ⟨hw, .inl rfl⟩
    · exact ⟨hw, .inr rfl⟩
  · rintro ⟨hw, rfl | rfl⟩
    · exact ⟨none, hw, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨some w, hw, .inr ⟨rfl, rfl⟩⟩

theorem incidenceSet_regrow_some_self (hw : w ∈ V(G)) :
    (G.regrow w S).incidenceSet (some w) = insert none (some '' (S ∩ G.incidenceSet w)) := by
  ext e
  cases e with
  | none => simp [mem_incidenceSet, regrow_inc_none, hw]
  | some e => simp [mem_incidenceSet, regrow_inc_some_some, and_comm]

theorem incidenceSet_regrow_none (hw : w ∈ V(G)) :
    (G.regrow w S).incidenceSet none = insert none (some '' (G.incidenceSet w \ S)) := by
  ext e
  cases e with
  | none => simp [mem_incidenceSet, regrow_inc_none, hw]
  | some e => simp [mem_incidenceSet, regrow_inc_some_none]

theorem incidenceSet_regrow_some_of_ne {x : α} (hx : x ≠ w) :
    (G.regrow w S).incidenceSet (some x) = some '' G.incidenceSet x := by
  ext e
  cases e with
  | none => simp [mem_incidenceSet, regrow_inc_none, hx]
  | some e => simp [mem_incidenceSet, regrow_inc_some_some, hx]

theorem loopSet_regrow_some_of_ne {x : α} (hx : x ≠ w) :
    (G.regrow w S).loopSet (some x) = some '' G.loopSet x := by
  ext e
  cases e with
  | none =>
    simp only [mem_loopSet, IsLoopAt, regrow_isLink_none, Set.mem_image, reduceCtorEq, and_false,
      exists_false, iff_false, not_and]
    rintro - (⟨h, -⟩ | ⟨-, h⟩); simp_all
  | some e =>
    simp only [mem_loopSet, IsLoopAt, regrow_isLink_some, regrowEnd_eq_some_iff, Set.mem_image,
      Option.some.injEq, exists_eq_right]
    constructor
    · rintro ⟨_, _, h, ⟨rfl, -⟩, ⟨rfl, -⟩⟩
      exact h
    · intro h
      exact ⟨x, x, h, ⟨rfl, fun h ↦ absurd h hx⟩, ⟨rfl, fun h ↦ absurd h hx⟩⟩

private theorem ncard_insert_none_image {X : Set β} (hX : X.Finite) :
    (insert none (some '' X)).ncard = X.ncard + 1 := by
  rw [Set.ncard_insert_of_notMem (by simp) (hX.image _),
    Set.ncard_image_of_injective _ (Option.some_injective _)]

instance [G.Loopless] : (G.regrow w S).Loopless where
  not_isLoopAt e a h := by
    cases e with
    | some e =>
      obtain ⟨x, y, h, hx, hy⟩ := h
      exact h.ne (regrowEnd_injective e (hx.trans hy.symm))
    | none =>
      obtain ⟨-, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ := (regrow_isLink_none.mp h) <;> simp_all

/-! ### Contracting the new edge -/

/-- Contracting the new edge `none` identifies `some w` with `none`. -/
theorem mk_none_eq_mk_some (hw : w ∈ V(G)) :
    Quot.mk ((G.regrow w S).ContractLink {none}) none = Quot.mk _ (some w) :=
  (mk_eq_mk_of_isLink rfl (regrow_isLink_none_some_none hw)).symm

theorem mk_eq_mk_some_getD (hw : w ∈ V(G)) (a : Option α) :
    Quot.mk ((G.regrow w S).ContractLink {none}) a = Quot.mk _ (some (a.getD w)) := by
  cases a with
  | none => exact mk_none_eq_mk_some hw
  | some x => rfl

/-- The vertex of `G` that a vertex of `T_S / t₁` comes from. -/
def contractRegrowVertex : Quot ((G.regrow w S).ContractLink {none}) → α :=
  Quot.lift (fun a ↦ a.getD w) fun a b ⟨e, he, h⟩ ↦ by
    rw [Set.mem_singleton_iff] at he
    subst he
    obtain ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := regrow_isLink_none.mp h <;> rfl

@[simp]
theorem contractRegrowVertex_mk (a : Option α) :
    G.contractRegrowVertex (w := w) (S := S) (Quot.mk _ a) = a.getD w := rfl

theorem contractRegrowVertex_mem (hw : w ∈ V(G)) {p : Quot ((G.regrow w S).ContractLink {none})}
    (hp : p ∈ V((G.regrow w S).contract {none})) : G.contractRegrowVertex p ∈ V(G) := by
  obtain ⟨a, ha, rfl⟩ := hp
  rcases ha with rfl | ⟨x, hx, rfl⟩
  · exact hw
  · exact hx

theorem ne_none_of_mem_edgeSet_contract {e : Option β}
    (he : e ∈ E((G.regrow w S).contract {none})) : e ≠ none :=
  he.2

/-- DV19, §6.4: `T_S` contracts to `T₀` at `t₁`. Contracting the new edge of `G.regrow w S` gives
back `G`: a Tau Ceti isomorphism `T_S / t₁ ≅ G`. -/
def contractRegrowIso (hw : w ∈ V(G)) : ((G.regrow w S).contract {none}).Iso G where
  vertexEquiv :=
    { toFun p := ⟨G.contractRegrowVertex p.val, contractRegrowVertex_mem hw p.prop⟩
      invFun x := ⟨Quot.mk _ (some x.val), ⟨some x.val, Set.mem_insert_of_mem _ ⟨x, x.prop, rfl⟩,
        rfl⟩⟩
      left_inv p := by
        obtain ⟨p, a, -, rfl⟩ := p
        exact Subtype.ext (mk_eq_mk_some_getD hw a).symm
      right_inv x := rfl }
  edgeEquiv :=
    { toFun e := ⟨e.val.get (Option.ne_none_iff_isSome.mp (ne_none_of_mem_edgeSet_contract e.prop)),
        by
          obtain ⟨e, he⟩ := e
          obtain ⟨he, hne⟩ : e ∈ E(G.regrow w S) ∧ e ∉ ({none} : Set (Option β)) := he
          rw [edgeSet_regrow hw] at he
          rcases he with rfl | ⟨e', he', rfl⟩
          · exact absurd rfl hne
          · exact he'⟩
      invFun e := ⟨some e.val, by
        change some e.val ∈ E(G.regrow w S) ∧ some e.val ∉ ({none} : Set (Option β))
        refine ⟨?_, by simp⟩
        rw [edgeSet_regrow hw]
        exact Set.mem_insert_of_mem _ ⟨e, e.prop, rfl⟩⟩
      left_inv e := by
        obtain ⟨e, he⟩ := e
        have hne := ne_none_of_mem_edgeSet_contract he
        obtain ⟨e, rfl⟩ := Option.ne_none_iff_exists'.mp hne
        rfl
      right_inv e := rfl }
  map_isLink_iff e p q := by
    obtain ⟨e, he⟩ := e
    obtain ⟨e, rfl⟩ := Option.ne_none_iff_exists'.mp (ne_none_of_mem_edgeSet_contract he)
    obtain ⟨p, a, -, rfl⟩ := p
    obtain ⟨q, b, -, rfl⟩ := q
    change G.IsLink e (a.getD w) (b.getD w) ↔ ((G.regrow w S).contract {none}).IsLink (some e)
      (Quot.mk _ a) (Quot.mk _ b)
    rw [contract_isLink]
    simp only [Set.mem_singleton_iff, reduceCtorEq, not_false_eq_true, and_true]
    constructor
    · intro h
      refine ⟨_, _, regrow_isLink_some_of_isLink h, ?_, ?_⟩
      · rw [mk_eq_mk_some_getD hw, regrowEnd_getD, ← mk_eq_mk_some_getD hw]
      · rw [mk_eq_mk_some_getD hw, regrowEnd_getD, ← mk_eq_mk_some_getD hw]
    · rintro ⟨_, _, ⟨x, y, h, rfl, rfl⟩, hx, hy⟩
      have hx' := congrArg G.contractRegrowVertex hx
      have hy' := congrArg G.contractRegrowVertex hy
      simp only [contractRegrowVertex_mk, regrowEnd_getD] at hx' hy'
      rwa [← hx', ← hy']

/-! ### Walks in `T_S` -/

theorem isLink_getD_of_regrow_isLink_some {e : β} {a b : Option α}
    (h : (G.regrow w S).IsLink (some e) a b) : G.IsLink e (a.getD w) (b.getD w) := by
  obtain ⟨x, y, h, rfl, rfl⟩ := h
  simpa using h

theorem getD_eq_of_regrow_isLink_none {a b : Option α} (h : (G.regrow w S).IsLink none a b) :
    a.getD w = b.getD w := by
  obtain ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h <;> rfl

/-- A walk in `T_S` projects to a walk in `G`: `t₁` is dropped and `u`, `v` go to `w`. -/
def regrowProj : {a b : Option α} → (G.regrow w S).Walk a b → G.Walk (a.getD w) (b.getD w)
  | _, _, .nil => .nil
  | _, _, .cons e h p =>
    match e, h with
    | some e, h => .cons e (isLink_getD_of_regrow_isLink_some h) (regrowProj p)
    | none, h => (regrowProj p).copy (getD_eq_of_regrow_isLink_none h).symm rfl

theorem edges_regrowProj {a b : Option α} (p : (G.regrow w S).Walk a b) :
    (regrowProj p).edges = p.edges.reduceOption := by
  induction p with
  | nil => simp only [regrowProj, Walk.edges_nil, List.reduceOption_nil]
  | cons e h p ih =>
    cases e with
    | some e => simp only [regrowProj, Walk.edges_cons, List.reduceOption_cons_of_some, ih]
    | none =>
      simp only [regrowProj, Walk.edges_copy, Walk.edges_cons, List.reduceOption_cons_of_none, ih]

/-- A vertex `a` of `T_S` over `x` is joined to the end of `e` over `x`: they are equal, or both lie
over `w`, where `u` and `v` are joined by `t₁`. -/
theorem regrow_reachable_regrowEnd (hw : w ∈ V(G)) {a : Option α} (ha : a ∈ V(G.regrow w S))
    (e : β) : (G.regrow w S).Reachable a (regrowEnd w S e (a.getD w)) := by
  have hu : some w ∈ V(G.regrow w S) := Set.mem_insert_of_mem _ ⟨w, hw, rfl⟩
  have hl := regrow_isLink_none_some_none (S := S) hw
  have hb : ∀ b c : Option α, (b = some w ∨ b = none) → (c = some w ∨ c = none) →
      (G.regrow w S).Reachable b c := by
    rintro b c (rfl | rfl) (rfl | rfl)
    · exact .refl hu
    · exact hl.reachable
    · exact hl.symm.reachable
    · exact .refl (Set.mem_insert _ _)
  rcases a with _ | x
  · exact hb _ _ (.inr rfl) (by unfold regrowEnd; split_ifs <;> simp)
  · by_cases hxw : x = w
    · subst hxw
      exact hb _ _ (.inl rfl) (by unfold regrowEnd; split_ifs <;> simp)
    · rw [Option.getD_some, regrowEnd_of_ne hxw]
      exact .refl ha

/-- A walk of `G` from `x` lifts to `T_S`, from any vertex over `x`. -/
theorem exists_regrow_reachable (hw : w ∈ V(G)) {x y : α} (p : G.Walk x y) {a : Option α}
    (ha : a ∈ V(G.regrow w S)) (hax : a.getD w = x) :
    ∃ b, b.getD w = y ∧ (G.regrow w S).Reachable a b := by
  induction p generalizing a with
  | nil => exact ⟨a, hax, .refl ha⟩
  | cons e h p ih =>
    subst hax
    have h₁ := regrow_reachable_regrowEnd hw ha e
    have hl := regrow_isLink_some_of_isLink (w := w) (S := S) h
    obtain ⟨b, hb, hr⟩ := ih hl.right_mem (regrowEnd_getD e _)
    exact ⟨b, hb, (h₁.trans hl.reachable).trans hr⟩

/-- DV19, §6.4: regrowing a vertex of a forest gives a forest. -/
theorem IsForest.regrow (hG : G.IsForest) : (G.regrow w S).IsForest := by
  refine isForest_def.mpr fun a p hp ↦ ?_
  have hq : (regrowProj p).IsTrail := by
    rw [Walk.isTrail_def, edges_regrowProj]
    exact ((Walk.isTrail_def _).mp hp.isTrail).filterMap fun a a' b ha ha' ↦ by
      simp only [id_eq, Option.mem_def] at ha ha'
      rw [ha, ha']
  have hnil : p.edges.reduceOption = [] := by
    rw [← edges_regrowProj]
    refine List.eq_nil_iff_forall_not_mem.mpr fun e he ↦ ?_
    exact (hG.isBridge ((regrowProj p).edges_subset_edgeSet he)).notMem_edges_of_isTrail hq he
  have htr := hp.isTrail
  rw [Walk.isTrail_def] at htr
  cases p with
  | nil => exact hp.ne_nil rfl
  | cons e h p' =>
    cases e with
    | some e => simp [Walk.edges_cons, List.reduceOption_cons_of_some] at hnil
    | none =>
      cases p' with
      | nil => obtain ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := regrow_isLink_none.mp h <;> simp_all
      | cons f h' p'' =>
        cases f with
        | some f => simp [Walk.edges_cons, List.reduceOption_cons_of_some] at hnil
        | none => simp [Walk.edges_cons] at htr

/-! ### DV19, §6.4: the trees contracting to `T₀` -/

/-- DV19, §6.4: `T_S` is a tree when `T₀` is. -/
theorem IsTree.regrow (hG : G.IsTree) (hw : w ∈ V(G)) : (G.regrow w S).IsTree := by
  obtain ⟨hc, hf⟩ := (isTree_iff G).mp hG
  have hu : some w ∈ V(G.regrow w S) := Set.mem_insert_of_mem _ ⟨w, hw, rfl⟩
  have hr : ∀ a ∈ V(G.regrow w S), (G.regrow w S).Reachable a (some w) := by
    intro a ha
    have hx : a.getD w ∈ V(G) := by
      rcases ha with rfl | ⟨x, hx, rfl⟩
      · exact hw
      · exact hx
    obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp ((connected_iff_forall_reachable.mp hc).2 hx hw)
    obtain ⟨b, hb, hab⟩ := exists_regrow_reachable hw p ha rfl
    refine hab.trans ?_
    rcases b with _ | b
    · exact (regrow_isLink_none_some_none hw).symm.reachable
    · obtain rfl : b = w := hb
      exact .refl hu
  refine (isTree_iff _).mpr ⟨connected_iff_forall_reachable.mpr ⟨⟨none, Set.mem_insert _ _⟩,
    fun a b ha hb ↦ (hr a ha).trans (hr b hb).symm⟩, hf.regrow⟩

/-- DV19, §6.4: in `T_S`, `val u = |S| + 1`, counting the edges of `S` at `w`. -/
theorem degree_regrow_some_self [G.Loopless] [Finite E(G)] (hw : w ∈ V(G)) :
    (G.regrow w S).degree (some w) = (S ∩ G.incidenceSet w).ncard + 1 := by
  rw [degree_eq_incidenceCount, incidenceCount_def, incidenceSet_regrow_some_self hw,
    ncard_insert_none_image ((G.finite_incidenceSet w).subset Set.inter_subset_right)]

/-- DV19, §6.4: in `T_S`, `val v = |S'| + 1`, with `S'` the edges at `w` outside `S`. -/
theorem degree_regrow_none [G.Loopless] [Finite E(G)] (hw : w ∈ V(G)) :
    (G.regrow w S).degree none = (G.incidenceSet w \ S).ncard + 1 := by
  rw [degree_eq_incidenceCount, incidenceCount_def, incidenceSet_regrow_none hw,
    ncard_insert_none_image ((G.finite_incidenceSet w).subset Set.sdiff_subset)]

/-- DV19, §6.4: the other vertices keep their valency. -/
theorem degree_regrow_some_of_ne {x : α} (hx : x ≠ w) :
    (G.regrow w S).degree (some x) = G.degree x := by
  rw [degree_def, degree_def, incidenceCount_def, incidenceCount_def,
    incidenceSet_regrow_some_of_ne hx, loopSet_regrow_some_of_ne hx,
    Set.ncard_image_of_injective _ (Option.some_injective _),
    Set.ncard_image_of_injective _ (Option.some_injective _)]

section IsoRegrow

variable {t : β} {u v : α}

open scoped Classical in
/-- The vertex of `(G / t).regrow [u] S` that a vertex `x` of `G` goes to: `v ↦ none`, and
`x ↦ some [x]` otherwise. -/
private noncomputable def isoV (G : Graph α β) (t : β) (v x : α) :
    Option (Quot (G.ContractLink {t})) :=
  if x = v then none else some (Quot.mk _ x)

open scoped Classical in
/-- The edge of `(G / t).regrow [u] S` that an edge `e` of `G` goes to: `t ↦ none`. -/
private noncomputable def isoE (t e : β) : Option β :=
  if e = t then none else some e

private theorem isoV_injective (h : G.IsLink t u v) : Function.Injective (isoV G t v) := by
  intro x y hxy
  unfold isoV at hxy
  by_cases hx : x = v <;> by_cases hy : y = v
  · exact hx.trans hy.symm
  · simp [hx, hy] at hxy
  · simp [hx, hy] at hxy
  · simp only [hx, hy, ↓reduceIte, Option.some.injEq] at hxy
    rcases (mk_eq_mk_iff_of_isLink' h).mp hxy with hxy | ⟨hx' | hx', hy' | hy'⟩
    · exact hxy
    · exact hx'.trans hy'.symm
    · exact absurd hy' hy
    · exact absurd hx' hx
    · exact absurd hx' hx

private theorem regrowEnd_mk_eq_isoV (h : G.IsLink t u v) (huv : u ≠ v)
    (hpar : ∀ e, G.IsLink e u v → e = t) {e : β} (he : e ≠ t) {x y : α} (hl : G.IsLink e x y) :
    regrowEnd (Quot.mk _ u) {e | G.Inc e u} e (Quot.mk (G.ContractLink {t}) x) = isoV G t v x := by
  unfold regrowEnd isoV
  by_cases hxv : x = v
  · subst hxv
    have hmk : Quot.mk (G.ContractLink {t}) x = Quot.mk _ u :=
      (mk_eq_mk_iff_of_isLink h).mpr (.inr rfl)
    have hinc : ¬ G.Inc e u := by
      intro hi
      rcases hi.eq_or_eq_of_isLink hl with rfl | rfl
      · exact huv rfl
      · exact he (hpar e hl.symm)
    simp [hmk, hinc]
  · have hc : ¬ (Quot.mk (G.ContractLink {t}) x = Quot.mk _ u ∧ e ∉ {e | G.Inc e u}) := by
      rintro ⟨hmk, hinc⟩
      rcases (mk_eq_mk_iff_of_isLink h).mp hmk with rfl | rfl
      · exact hinc hl.inc_left
      · exact hxv rfl
    simp only [hc, hxv, ↓reduceIte]

private theorem isoV_mem {x : α} (hx : x ∈ V(G)) :
    isoV G t v x ∈ V((G.contract {t}).regrow (Quot.mk _ u) {e | G.Inc e u}) := by
  unfold isoV
  split_ifs
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩

private theorem isLink_iso_iff (h : G.IsLink t u v) (huv : u ≠ v)
    (hpar : ∀ e, G.IsLink e u v → e = t) (e : β) (x y : α) :
    ((G.contract {t}).regrow (Quot.mk _ u) {e | G.Inc e u}).IsLink (isoE t e) (isoV G t v x)
      (isoV G t v y) ↔ G.IsLink e x y := by
  have hu : u ∈ V(G) := h.left_mem
  by_cases he : e = t
  · subst he
    have hV : ∀ z, isoV G e v z = some (Quot.mk _ u) ↔ z = u := fun z ↦ by
      unfold isoV
      split_ifs with hz
      · simp only [false_iff]
        rintro rfl
        exact huv hz
      · rw [Option.some.injEq, mk_eq_mk_iff_of_isLink h]
        exact ⟨fun h' ↦ h'.resolve_right hz, .inl⟩
    have hN : ∀ z, isoV G e v z = none ↔ z = v := fun z ↦ by
      unfold isoV
      split_ifs with hz <;> simp [hz]
    simp only [isoE, ↓reduceIte]
    rw [regrow_isLink_none, hV, hV, hN, hN, h.isLink_iff]
    simp only [show Quot.mk (G.ContractLink {e}) u ∈ V(G.contract {e}) from ⟨u, hu, rfl⟩,
      true_and]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, rfl⟩
  · simp only [isoE, he, ↓reduceIte]
    rw [regrow_isLink_some]
    constructor
    · rintro ⟨X, Y, ⟨⟨x', y', hl, rfl, rfl⟩, -⟩, hx, hy⟩
      rw [regrowEnd_mk_eq_isoV h huv hpar he hl] at hx
      rw [regrowEnd_mk_eq_isoV h huv hpar he hl.symm] at hy
      rwa [← isoV_injective h hx, ← isoV_injective h hy]
    · intro hl
      exact ⟨_, _, ⟨⟨x, y, hl, rfl, rfl⟩, he⟩, regrowEnd_mk_eq_isoV h huv hpar he hl,
        regrowEnd_mk_eq_isoV h huv hpar he hl.symm⟩

end IsoRegrow

/-- `exists_iso_regrow_contract` with the action on every cell: a vertex `x ≠ v` goes to
`some [x]` and an edge `e ≠ t` to `some e`. -/
theorem exists_iso_regrow_contract_spec {t : β} {u v : α} (h : G.IsLink t u v) (huv : u ≠ v)
    (hpar : ∀ e, G.IsLink e u v → e = t) :
    ∃ f : G.Iso ((G.contract {t}).regrow (Quot.mk _ u) {e | G.Inc e u}),
      (f.edgeEquiv ⟨t, h.edge_mem⟩).val = none ∧
      (f.vertexEquiv ⟨u, h.left_mem⟩).val = some (Quot.mk _ u) ∧
      (f.vertexEquiv ⟨v, h.right_mem⟩).val = none ∧
      (∀ x : V(G), x.val ≠ v → (f.vertexEquiv x).val = some (Quot.mk _ x.val)) ∧
      ∀ e : E(G), e.val ≠ t → (f.edgeEquiv e).val = some e.val := by
  have hu : u ∈ V(G) := h.left_mem
  have hw : Quot.mk (G.ContractLink {t}) u ∈ V(G.contract {t}) := ⟨u, hu, rfl⟩
  let fV : V(G) → V((G.contract {t}).regrow (Quot.mk _ u) {e | G.Inc e u}) :=
    fun x ↦ ⟨isoV G t v x.val, isoV_mem (u := u) x.prop⟩
  have hfV : Function.Bijective fV := by
    refine ⟨fun x y hxy ↦ Subtype.ext (isoV_injective h (congrArg Subtype.val hxy)), ?_⟩
    rintro ⟨a, ha⟩
    rcases ha with rfl | ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    · exact ⟨⟨v, h.right_mem⟩, Subtype.ext (by simp [fV, isoV])⟩
    · by_cases hxv : x = v
      · subst hxv
        refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
        simp only [fV, isoV, huv, ↓reduceIte, Option.some.injEq]
        exact ((mk_eq_mk_iff_of_isLink h).mpr (.inr rfl)).symm
      · exact ⟨⟨x, hx⟩, Subtype.ext (by simp [fV, isoV, hxv])⟩
  let fE : E(G) → E((G.contract {t}).regrow (Quot.mk _ u) {e | G.Inc e u}) :=
    fun e ↦ ⟨isoE t e.val, by
      rw [edgeSet_regrow hw, edgeSet_contract]
      unfold isoE
      split_ifs with he
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨e.val, ⟨e.prop, he⟩, rfl⟩⟩
  have hfE : Function.Bijective fE := by
    refine ⟨fun e f hef ↦ Subtype.ext ?_, ?_⟩
    · have := congrArg Subtype.val hef
      simp only [fE, isoE] at this
      split_ifs at this with he hf hf
      · exact he.trans hf.symm
      · exact Option.some.inj this
    · rintro ⟨a, ha⟩
      rw [edgeSet_regrow hw, edgeSet_contract] at ha
      rcases ha with rfl | ⟨e, ⟨he, het⟩, rfl⟩
      · exact ⟨⟨t, h.edge_mem⟩, Subtype.ext (by simp [fE, isoE])⟩
      · exact ⟨⟨e, he⟩, Subtype.ext (by simp [fE, isoE, show e ≠ t from het])⟩
  refine ⟨⟨Equiv.ofBijective fV hfV, Equiv.ofBijective fE hfE, fun e x y ↦ ?_⟩, ?_, ?_, ?_, ?_,
    ?_⟩
  · exact isLink_iso_iff h huv hpar e.val x.val y.val
  · simp [fE, isoE]
  · change isoV G t v u = _
    simp [isoV, huv]
  · change isoV G t v v = _
    simp [isoV]
  · intro x hx
    change isoV G t v x.val = _
    simp [isoV, hx]
  · intro e he
    change isoE t e.val = _
    simp [isoE, he]

/-- DV19, §6.4 (L2867): every graph with an edge `t = uv` that is not a loop and has no parallel
edge (e.g. an edge of a tree) is `T_S` for `T₀ = G / t`, `w₀ = [u]` and `S` the edges at `u`. The
isomorphism sends `t` to the new edge `t₁ = none`, `u` to `some w₀` and `v` to `none`. -/
theorem exists_iso_regrow_contract {t : β} {u v : α} (h : G.IsLink t u v) (huv : u ≠ v)
    (hpar : ∀ e, G.IsLink e u v → e = t) :
    ∃ f : G.Iso ((G.contract {t}).regrow (Quot.mk _ u) {e | G.Inc e u}),
      (f.edgeEquiv ⟨t, h.edge_mem⟩).val = none ∧
      (f.vertexEquiv ⟨u, h.left_mem⟩).val = some (Quot.mk _ u) ∧
      (f.vertexEquiv ⟨v, h.right_mem⟩).val = none := by
  obtain ⟨f, h₁, h₂, h₃, -, -⟩ := exists_iso_regrow_contract_spec h huv hpar
  exact ⟨f, h₁, h₂, h₃⟩

end Graph

namespace Graph

/-! ### Regrowing along an isomorphism -/

variable {α β α' β' : Type*} {G : Graph α β} {G' : Graph α' β'}

namespace Iso

/-- `regrowEnd` commutes with an isomorphism: its value at `x` is `none` or `some x`. -/
theorem regrowEnd_map (φ : G.Iso G') {w : α} (hw : w ∈ V(G)) (S : Set β) (e : E(G))
    (x : V(G)) :
    regrowEnd (φ.vertexEquiv ⟨w, hw⟩).val (φ.mapEdgeSet S) (φ.edgeEquiv e).val
        (φ.vertexEquiv x).val =
      (regrowEnd w S e.val x.val).map fun _ ↦ (φ.vertexEquiv x).val := by
  have hxw : (φ.vertexEquiv x).val = (φ.vertexEquiv ⟨w, hw⟩).val ↔ x.val = w :=
    ⟨fun h ↦ congrArg Subtype.val (φ.vertexEquiv.injective (Subtype.ext h)),
      fun h ↦ by rw [show x = ⟨w, hw⟩ from Subtype.ext h]⟩
  unfold regrowEnd
  rw [Graph.Iso.mem_mapEdgeSet_iff, Equiv.symm_apply_apply, hxw]
  split_ifs <;> rfl

/-- The vertices of `G.regrow w S` and `G'.regrow w' S'` correspond through `φ`. -/
def regrowVertexEquiv (φ : G.Iso G') (w : α) (S : Set β) (w' : α') (S' : Set β') :
    V(G.regrow w S) ≃ V(G'.regrow w' S') :=
  (Equiv.subtypeEquivRight fun x ↦
    Set.ext_iff.mp (vertexSet_regrow (G := G) (w := w) (S := S)) x).trans
    ((Set.insertNoneEquiv V(G)).trans
    ((Equiv.optionCongr φ.vertexEquiv).trans ((Set.insertNoneEquiv V(G')).symm.trans
      (Equiv.subtypeEquivRight fun x ↦
        Set.ext_iff.mp (vertexSet_regrow (G := G') (w := w') (S := S')) x).symm)))

theorem regrowVertexEquiv_none (φ : G.Iso G') (w : α) (S : Set β) (w' : α') (S' : Set β')
    (h : none ∈ V(G.regrow w S)) :
    (φ.regrowVertexEquiv w S w' S' ⟨none, h⟩).val = none := rfl

theorem regrowVertexEquiv_some (φ : G.Iso G') (w : α) (S : Set β) (w' : α') (S' : Set β')
    {x : α} (h : some x ∈ V(G.regrow w S)) (hx : x ∈ V(G)) :
    (φ.regrowVertexEquiv w S w' S' ⟨some x, h⟩).val = some (φ.vertexEquiv ⟨x, hx⟩).val := rfl

/-- The edges of `G.regrow w S` and `G'.regrow w' S'` correspond through `φ`. -/
def regrowEdgeEquiv (φ : G.Iso G') {w : α} (hw : w ∈ V(G)) (S : Set β) {w' : α'}
    (hw' : w' ∈ V(G')) (S' : Set β') : E(G.regrow w S) ≃ E(G'.regrow w' S') :=
  (Equiv.subtypeEquivRight fun x ↦
    Set.ext_iff.mp (edgeSet_regrow (S := S) hw) x).trans ((Set.insertNoneEquiv E(G)).trans
    ((Equiv.optionCongr φ.edgeEquiv).trans ((Set.insertNoneEquiv E(G')).symm.trans
      (Equiv.subtypeEquivRight fun x ↦
        Set.ext_iff.mp (edgeSet_regrow (S := S') hw') x).symm)))

theorem regrowEdgeEquiv_none (φ : G.Iso G') {w : α} (hw : w ∈ V(G)) (S : Set β) {w' : α'}
    (hw' : w' ∈ V(G')) (S' : Set β') (h : none ∈ E(G.regrow w S)) :
    (φ.regrowEdgeEquiv hw S hw' S' ⟨none, h⟩).val = none := rfl

theorem regrowEdgeEquiv_some (φ : G.Iso G') {w : α} (hw : w ∈ V(G)) (S : Set β) {w' : α'}
    (hw' : w' ∈ V(G')) (S' : Set β') {e : β} (h : some e ∈ E(G.regrow w S)) (he : e ∈ E(G)) :
    (φ.regrowEdgeEquiv hw S hw' S' ⟨some e, h⟩).val = some (φ.edgeEquiv ⟨e, he⟩).val := rfl

/-- A value `none` or `some x` of `regrowEnd` at `x`, carried by the vertex correspondence. -/
theorem regrowVertexEquiv_of_eq (φ : G.Iso G') {w : α} (hw : w ∈ V(G)) (S : Set β) (x : V(G))
    {r : Option α} (hr : r ∈ V(G.regrow w S)) (hrx : r = none ∨ r = some x.val) :
    (φ.regrowVertexEquiv w S (φ.vertexEquiv ⟨w, hw⟩).val (φ.mapEdgeSet S) ⟨r, hr⟩).val =
      r.map fun _ ↦ (φ.vertexEquiv x).val := by
  rcases hrx with rfl | rfl
  · rfl
  · exact regrowVertexEquiv_some φ w S _ _ hr x.prop

theorem regrowEnd_eq_none_or (w : α) (S : Set β) (e : β) (x : α) :
    regrowEnd w S e x = none ∨ regrowEnd w S e x = some x := by
  unfold regrowEnd
  split_ifs
  exacts [.inl rfl, .inr rfl]

/-- An edge `some e` of the regrown graph links the same ends as `some φ(e)`. -/
theorem regrow_isLink_some_iff (φ : G.Iso G') {w : α} (hw : w ∈ V(G)) (S : Set β) (e : E(G))
    (a b : V(G.regrow w S)) :
    (G'.regrow (φ.vertexEquiv ⟨w, hw⟩).val (φ.mapEdgeSet S)).IsLink (some (φ.edgeEquiv e).val)
        (φ.regrowVertexEquiv w S (φ.vertexEquiv ⟨w, hw⟩).val (φ.mapEdgeSet S) a).val
        (φ.regrowVertexEquiv w S (φ.vertexEquiv ⟨w, hw⟩).val (φ.mapEdgeSet S) b).val ↔
      (G.regrow w S).IsLink (some e.val) a.val b.val := by
  set vE := φ.regrowVertexEquiv w S (φ.vertexEquiv ⟨w, hw⟩).val (φ.mapEdgeSet S)
  -- the image of a value of `regrowEnd`
  have hval : ∀ x : V(G), ∀ hr : regrowEnd w S e.val x.val ∈ V(G.regrow w S),
      (vE ⟨_, hr⟩).val = (regrowEnd w S e.val x.val).map fun _ ↦ (φ.vertexEquiv x).val :=
    fun x hr ↦ φ.regrowVertexEquiv_of_eq hw S x hr (regrowEnd_eq_none_or w S e.val x.val)
  rw [regrow_isLink_some, regrow_isLink_some]
  constructor
  · rintro ⟨x', y', hl, hx', hy'⟩
    set x := φ.vertexEquiv.symm ⟨x', hl.left_mem⟩
    set y := φ.vertexEquiv.symm ⟨y', hl.right_mem⟩
    have hxx : (φ.vertexEquiv x).val = x' := by simp [x]
    have hyy : (φ.vertexEquiv y).val = y' := by simp [y]
    have hl' : G.IsLink e.val x.val y.val := by
      rw [← φ.map_isLink_iff, hxx, hyy]; exact hl
    have hra := (regrow_isLink_some_of_isLink (w := w) (S := S) hl').left_mem
    have hrb := (regrow_isLink_some_of_isLink (w := w) (S := S) hl').right_mem
    refine ⟨x.val, y.val, hl', ?_, ?_⟩
    · have h1 := hval x hra
      rw [← hxx, φ.regrowEnd_map hw S e x] at hx'
      rw [← h1] at hx'
      exact congrArg Subtype.val (vE.injective (Subtype.ext hx'))
    · have h1 := hval y hrb
      rw [← hyy, φ.regrowEnd_map hw S e y] at hy'
      rw [← h1] at hy'
      exact congrArg Subtype.val (vE.injective (Subtype.ext hy'))
  · rintro ⟨x, y, hl, hx, hy⟩
    have hxV : x ∈ V(G) := hl.left_mem
    have hyV : y ∈ V(G) := hl.right_mem
    refine ⟨(φ.vertexEquiv ⟨x, hxV⟩).val, (φ.vertexEquiv ⟨y, hyV⟩).val,
      (φ.map_isLink_iff e ⟨x, hxV⟩ ⟨y, hyV⟩).mpr hl, ?_, ?_⟩
    · rw [φ.regrowEnd_map hw S e ⟨x, hxV⟩]
      have h1 := hval ⟨x, hxV⟩ (hx ▸ a.prop)
      rw [← h1]
      congr 2
      exact Subtype.ext hx
    · rw [φ.regrowEnd_map hw S e ⟨y, hyV⟩]
      have h1 := hval ⟨y, hyV⟩ (hy ▸ b.prop)
      rw [← h1]
      congr 2
      exact Subtype.ext hy

/-- DV19, §6.4: an isomorphism `φ : G ≅ G'` regrows to `G.regrow w S ≅ G'.regrow φ(w) φ(S)`,
sending the new edge to the new edge, `some x` to `some φ(x)` and `none` to `none`. -/
def regrow (φ : G.Iso G') {w : α} (hw : w ∈ V(G)) (S : Set β) :
    (G.regrow w S).Iso (G'.regrow (φ.vertexEquiv ⟨w, hw⟩).val (φ.mapEdgeSet S)) where
  vertexEquiv := φ.regrowVertexEquiv w S _ _
  edgeEquiv := φ.regrowEdgeEquiv hw S (φ.vertexEquiv ⟨w, hw⟩).prop _
  map_isLink_iff := by
    rintro ⟨_ | e, he⟩ a b
    · set vE := φ.regrowVertexEquiv w S (φ.vertexEquiv ⟨w, hw⟩).val (φ.mapEdgeSet S)
      have hsome : ∀ a : V(G.regrow w S),
          (vE a).val = some (φ.vertexEquiv ⟨w, hw⟩).val ↔ a.val = some w := by
        rintro ⟨_ | x, hx⟩
        · rw [show (vE ⟨none, hx⟩).val = none from rfl]
          simp
        · have hxV : x ∈ V(G) := by simpa using hx
          rw [regrowVertexEquiv_some φ w S _ _ hx hxV, Option.some_inj, Option.some_inj]
          exact ⟨fun h ↦ congrArg Subtype.val (φ.vertexEquiv.injective (Subtype.ext h)),
            fun h ↦ by subst h; rfl⟩
      have hnone : ∀ a : V(G.regrow w S), (vE a).val = none ↔ a.val = none := by
        rintro ⟨_ | x, hx⟩
        · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
        · have hxV : x ∈ V(G) := by simpa using hx
          rw [regrowVertexEquiv_some φ w S _ _ hx hxV]
          simp
      change (G'.regrow _ _).IsLink none (vE a).val (vE b).val ↔ (G.regrow w S).IsLink none _ _
      rw [regrow_isLink_none, regrow_isLink_none, hsome, hsome, hnone, hnone]
      simp only [(φ.vertexEquiv ⟨w, hw⟩).prop, hw, true_and]
    · have he' : e ∈ E(G) := by
        rw [edgeSet_regrow hw] at he
        simpa using he
      change (G'.regrow _ _).IsLink
        (φ.regrowEdgeEquiv hw S (φ.vertexEquiv ⟨w, hw⟩).prop (φ.mapEdgeSet S)
          ⟨some e, he⟩).val _ _ ↔ _
      rw [regrowEdgeEquiv_some φ hw S _ _ he he']
      exact φ.regrow_isLink_some_iff hw S ⟨e, he'⟩ a b

end Iso

/-- `G.regrow w S` depends on `S` only through the edges at `w`. -/
theorem regrow_congr {w : α} {S S' : Set β} (h : ∀ e, G.Inc e w → (e ∈ S ↔ e ∈ S')) :
    G.regrow w S = G.regrow w S' := by
  have hend : ∀ {e x y}, G.IsLink e x y → regrowEnd w S e x = regrowEnd w S' e x := by
    intro e x y hl
    unfold regrowEnd
    by_cases hx : x = w
    · subst hx
      rw [h e hl.inc_left]
    · simp [hx]
  refine Graph.ext (by rw [vertexSet_regrow, vertexSet_regrow]) fun e a b ↦ ?_
  cases e with
  | none => exact Iff.rfl
  | some e =>
    rw [regrow_isLink_some, regrow_isLink_some]
    exact ⟨fun ⟨x, y, hl, ha, hb⟩ ↦ ⟨x, y, hl, (hend hl).symm.trans ha,
        (hend hl.symm).symm.trans hb⟩,
      fun ⟨x, y, hl, ha, hb⟩ ↦ ⟨x, y, hl, (hend hl).trans ha, (hend hl.symm).trans hb⟩⟩

theorem none_mem_vertexSet_regrow {w : α} {S : Set β} : none ∈ V(G.regrow w S) := by
  rw [vertexSet_regrow]
  exact Set.mem_insert _ _

theorem none_mem_edgeSet_regrow {w : α} (hw : w ∈ V(G)) {S : Set β} :
    none ∈ E(G.regrow w S) := by
  rw [edgeSet_regrow hw]
  exact Set.mem_insert _ _

end Graph

/-! ### Sanity examples -/

section Examples

open Graph

/-- Degenerate: regrowing the one vertex of a point gives a single edge `t₁`. -/
example : (Graph.regrow (noEdge {0} ℕ) 0 ∅).IsLink none (some 0) none :=
  regrow_isLink_none_some_none rfl

example : E(Graph.regrow (noEdge {0} ℕ) 0 ∅) = {none} := by
  rw [edgeSet_regrow rfl]; simp

/-- Contracting `t₁` in the regrown point gives the point back. -/
example : Nonempty (((Graph.regrow (noEdge {0} ℕ) 0 ∅).contract {none}).Iso (noEdge {0} ℕ)) :=
  ⟨contractRegrowIso rfl⟩

/-- A segment `0 —e— 1` regrown at `0` with `S = ∅`: `e` moves to `v = none`. -/
example : (Graph.regrow (banana 0 1 ({0} : Set ℕ)) 0 ∅).IsLink (some 0) none (some 1) := by
  have := regrow_isLink_some_of_isLink (w := 0) (S := ∅) (e := 0) (x := 0) (y := 1)
    (G := banana 0 1 ({0} : Set ℕ)) (by simp)
  rwa [regrowEnd_self_of_notMem (Set.notMem_empty 0), regrowEnd_of_ne one_ne_zero] at this

/-- With `S = {e}`, `e` stays at `u = some 0`, and no longer reaches `v = none`. -/
example : (Graph.regrow (banana 0 1 ({0} : Set ℕ)) 0 {0}).IsLink (some 0) (some 0) (some 1) := by
  have := regrow_isLink_some_of_isLink (w := 0) (S := {0}) (e := 0) (x := 0) (y := 1)
    (G := banana 0 1 ({0} : Set ℕ)) (by simp)
  rwa [regrowEnd_of_mem rfl, regrowEnd_of_mem rfl] at this

example : ¬ (Graph.regrow (banana 0 1 ({0} : Set ℕ)) 0 {0}).IsLink (some 0) none (some 1) := by
  rintro ⟨x, y, -, hx, -⟩
  rw [regrowEnd_of_mem rfl] at hx
  simp at hx

end Examples
