/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.Degree
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import DV19.ForMathlib.Graph.Genus

/-!
# Subdividing every edge once

`G.subdivide s t` puts a new vertex on every edge of `G`. Its vertices are `inl x` for the
vertices `x` of `G` and `inr e` for the edges `e` (the midpoints). The edge `e`, with ends `s e`
and `t e`, becomes two halves: `(e, false)` joins `inl (s e)` to `inr e`, and `(e, true)` joins
`inr e` to `inl (t e)`. A loop becomes a digon, so the subdivision is loopless.

DV19 uses it in [CD18]'s base case `g = 2` (CoolsDraisma/GenusTwo): the theta graph and the
dumbbell are the combinatorial types of their subdivisions, which carry DT-morphisms of degree 2.

## Main statements

* `Graph.subdivide`, with `Graph.subdivide_isLink`, `Graph.edgeSet_subdivide`.
* `Graph.degree_subdivide_inl`, `Graph.degree_subdivide_inr`: valencies `val x` and `2`.
* `Graph.Connected.subdivide`, `Graph.genus_subdivide`.
* `Graph.Reachable.of_forall_isLink`: a vertex map that sends links to reachable pairs preserves
  reachability.
-/

@[expose] public section

namespace Graph

variable {α β α' β' : Type*} (G : Graph α β) (s t : β → α)

/-- The graph obtained from `G` by subdividing every edge `e` once, where `s e` and `t e` are the
two ends of `e`: the vertices are `inl x` (`x` a vertex of `G`) and `inr e` (`e` an edge of `G`),
and the half `(e, b)` joins `inr e` to `inl (s e)` for `b = false` and to `inl (t e)` for
`b = true`. The half exists only when `e` links `s e` and `t e`. -/
def subdivide : Graph (α ⊕ β) (β × Bool) where
  vertexSet := Sum.inl '' V(G) ∪ Sum.inr '' E(G)
  IsLink f x y := G.IsLink f.1 (s f.1) (t f.1) ∧
    ((x = Sum.inl (cond f.2 (t f.1) (s f.1)) ∧ y = Sum.inr f.1) ∨
      (x = Sum.inr f.1 ∧ y = Sum.inl (cond f.2 (t f.1) (s f.1))))
  isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ by tauto⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro f x y v w ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ ⟨-, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ <;> simp_all
  left_mem_of_isLink := by
    rintro ⟨e, b⟩ x y ⟨h, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
    · left
      cases b
      · exact ⟨s e, h.left_mem, rfl⟩
      · exact ⟨t e, h.right_mem, rfl⟩
    · exact Or.inr ⟨e, h.edge_mem, rfl⟩

variable {G s t}

theorem subdivide_isLink {f : β × Bool} {x y : α ⊕ β} :
    (G.subdivide s t).IsLink f x y ↔ G.IsLink f.1 (s f.1) (t f.1) ∧
      ((x = Sum.inl (cond f.2 (t f.1) (s f.1)) ∧ y = Sum.inr f.1) ∨
        (x = Sum.inr f.1 ∧ y = Sum.inl (cond f.2 (t f.1) (s f.1)))) :=
  Iff.rfl

theorem subdivide_inc_iff {f : β × Bool} {x : α ⊕ β} :
    (G.subdivide s t).Inc f x ↔ G.IsLink f.1 (s f.1) (t f.1) ∧
      (x = Sum.inl (cond f.2 (t f.1) (s f.1)) ∨ x = Sum.inr f.1) := by
  constructor
  · rintro ⟨y, hl, ⟨hx, -⟩ | ⟨hx, -⟩⟩
    exacts [⟨hl, Or.inl hx⟩, ⟨hl, Or.inr hx⟩]
  · rintro ⟨hl, rfl | rfl⟩
    exacts [⟨_, hl, Or.inl ⟨rfl, rfl⟩⟩, ⟨_, hl, Or.inr ⟨rfl, rfl⟩⟩]

@[simp]
theorem vertexSet_subdivide : V(G.subdivide s t) = Sum.inl '' V(G) ∪ Sum.inr '' E(G) := rfl

@[simp]
theorem inl_mem_vertexSet_subdivide {x : α} : Sum.inl x ∈ V(G.subdivide s t) ↔ x ∈ V(G) := by
  simp

@[simp]
theorem inr_mem_vertexSet_subdivide {e : β} : Sum.inr e ∈ V(G.subdivide s t) ↔ e ∈ E(G) := by
  simp

/-- Every graph on a nonempty type of vertices has a choice of ends for its edges. -/
theorem exists_ends [Nonempty α] (G : Graph α β) :
    ∃ s t : β → α, ∀ e ∈ E(G), G.IsLink e (s e) (t e) := by
  have h : ∀ e : β, ∃ x y : α, e ∈ E(G) → G.IsLink e x y := by
    intro e
    by_cases he : e ∈ E(G)
    · obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet he
      exact ⟨x, y, fun _ ↦ h⟩
    · exact ⟨Classical.arbitrary α, Classical.arbitrary α, fun h ↦ (he h).elim⟩
  choose s t hst using h
  exact ⟨s, t, hst⟩

variable (hst : ∀ e ∈ E(G), G.IsLink e (s e) (t e))
include hst

theorem edgeSet_subdivide : E(G.subdivide s t) = Prod.fst ⁻¹' E(G) := by
  ext ⟨e, b⟩
  simp only [Set.mem_preimage]
  refine ⟨fun h ↦ ?_, fun he ↦ ?_⟩
  · obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet h
    exact h.1.edge_mem
  · exact (G.subdivide s t).edge_mem_iff_exists_isLink _ |>.mpr
      ⟨_, _, hst e he, Or.inl ⟨rfl, rfl⟩⟩

theorem subdivide_inc_inl {f : β × Bool} {x : α} :
    (G.subdivide s t).Inc f (Sum.inl x) ↔ f.1 ∈ E(G) ∧ cond f.2 (t f.1) (s f.1) = x := by
  constructor
  · rintro ⟨y, h, ⟨hx, -⟩ | ⟨hx, -⟩⟩
    · exact ⟨h.edge_mem, (Sum.inl_injective hx).symm⟩
    · exact (Sum.inl_ne_inr hx).elim
  · rintro ⟨he, rfl⟩
    exact ⟨_, hst f.1 he, Or.inl ⟨rfl, rfl⟩⟩

theorem subdivide_inc_inr {f : β × Bool} {e : β} :
    (G.subdivide s t).Inc f (Sum.inr e) ↔ f.1 = e ∧ e ∈ E(G) := by
  constructor
  · rintro ⟨y, h, ⟨hx, -⟩ | ⟨hx, -⟩⟩
    · exact (Sum.inr_ne_inl hx).elim
    · obtain rfl := Sum.inr_injective hx
      exact ⟨rfl, h.edge_mem⟩
  · rintro ⟨rfl, he⟩
    exact ⟨_, hst f.1 he, Or.inr ⟨rfl, rfl⟩⟩

omit hst in
instance : (G.subdivide s t).Loopless where
  not_isLoopAt f x h := by
    rcases h.2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Sum.inl_ne_inr (h₁.symm.trans h₂)
    · exact Sum.inr_ne_inl (h₁.symm.trans h₂)

omit hst in
instance [Finite V(G)] [Finite E(G)] : Finite V(G.subdivide s t) := by
  rw [vertexSet_subdivide]
  exact ((Set.toFinite _).image _ |>.union ((Set.toFinite _).image _)).to_subtype

omit hst in
instance [Finite E(G)] : Finite E(G.subdivide s t) := by
  have : E(G.subdivide s t) ⊆ E(G) ×ˢ Set.univ := by
    rintro f hf
    obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet hf
    exact ⟨h.1.edge_mem, trivial⟩
  exact ((Set.toFinite _).prod Set.finite_univ |>.subset this).to_subtype

/-- A midpoint is divalent. -/
theorem degree_subdivide_inr {e : β} (he : e ∈ E(G)) :
    (G.subdivide s t).degree (Sum.inr e) = 2 := by
  rw [degree_eq_incidenceCount, incidenceCount_def]
  have : (G.subdivide s t).incidenceSet (Sum.inr e) = {(e, false), (e, true)} := by
    ext ⟨f, b⟩
    rw [mem_incidenceSet, subdivide_inc_inr hst]
    cases b <;> simp [he]
  rw [this, Set.ncard_pair (by simp)]

/-- An old vertex keeps its valency: a loop at `x` gives two halves at `inl x`. -/
theorem degree_subdivide_inl [Finite E(G)] (x : α) :
    (G.subdivide s t).degree (Sum.inl x) = G.degree x := by
  set S := {e | e ∈ E(G) ∧ s e = x}
  set T := {e | e ∈ E(G) ∧ t e = x}
  have hS : S.Finite := (Set.toFinite E(G)).subset fun _ h ↦ h.1
  have hT : T.Finite := (Set.toFinite E(G)).subset fun _ h ↦ h.1
  have hsplit : (G.subdivide s t).incidenceSet (Sum.inl x) =
      (fun e ↦ (e, false)) '' S ∪ (fun e ↦ (e, true)) '' T := by
    ext ⟨e, b⟩
    rw [mem_incidenceSet, subdivide_inc_inl hst]
    cases b <;> simp [S, T]
  have hdisj : Disjoint ((fun e ↦ (e, false)) '' S) ((fun e ↦ (e, true)) '' T) := by
    rw [Set.disjoint_left]
    rintro _ ⟨e, -, rfl⟩ ⟨e', -, h⟩
    simp at h
  have hinc : G.incidenceSet x = S ∪ T := by
    ext e
    simp only [mem_incidenceSet, Set.mem_union, S, T, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, h⟩
      rcases (hst e h.edge_mem).eq_and_eq_or_eq_and_eq h with ⟨h₁, -⟩ | ⟨-, h₂⟩
      exacts [Or.inl ⟨h.edge_mem, h₁⟩, Or.inr ⟨h.edge_mem, h₂⟩]
    · rintro (⟨he, rfl⟩ | ⟨he, rfl⟩)
      exacts [(hst e he).inc_left, (hst e he).inc_right]
  have hloop : G.loopSet x = S ∩ T := by
    ext e
    simp only [mem_loopSet, Set.mem_inter_iff, S, T, Set.mem_ofPred_eq]
    constructor
    · intro h
      rcases (hst e h.edge_mem).eq_and_eq_or_eq_and_eq h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      exacts [⟨⟨h.edge_mem, h₁⟩, h.edge_mem, h₂⟩, ⟨⟨h.edge_mem, h₁⟩, h.edge_mem, h₂⟩]
    · rintro ⟨⟨he, rfl⟩, -, h⟩
      have := hst e he
      rwa [h] at this
  rw [degree_eq_incidenceCount, incidenceCount_def, hsplit,
    Set.ncard_union_eq hdisj (hS.image _) (hT.image _),
    Set.ncard_image_of_injective _ fun a b h ↦ (Prod.ext_iff.mp h).1,
    Set.ncard_image_of_injective _ fun a b h ↦ (Prod.ext_iff.mp h).1, degree_def,
    incidenceCount_def, hinc, hloop, Set.ncard_union_add_ncard_inter _ _ hS hT]

omit hst in
/-- A vertex map that sends the ends of each edge of `G` to vertices reachable from each other in
`G'` preserves reachability. -/
theorem Reachable.of_forall_isLink {G' : Graph α' β'} (f : α → α') {x y : α}
    (h : G.Reachable x y) (hf : ∀ e u v, G.IsLink e u v → G'.Reachable (f u) (f v))
    (hx : f x ∈ V(G')) : G'.Reachable (f x) (f y) := by
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp h
  clear h
  induction p with
  | nil => exact Reachable.refl hx
  | cons e he p ih => exact (hf _ _ _ he).trans (ih (hf _ _ _ he).right_mem)

/-- The two ends of an edge are joined in the subdivision, through its midpoint. -/
theorem reachable_subdivide_of_isLink {e : β} {u v : α} (h : G.IsLink e u v) :
    (G.subdivide s t).Reachable (Sum.inl u) (Sum.inl v) := by
  have h₁ : (G.subdivide s t).IsLink (e, false) (Sum.inl (s e)) (Sum.inr e) :=
    ⟨hst e h.edge_mem, Or.inl ⟨rfl, rfl⟩⟩
  have h₂ : (G.subdivide s t).IsLink (e, true) (Sum.inr e) (Sum.inl (t e)) :=
    ⟨hst e h.edge_mem, Or.inr ⟨rfl, rfl⟩⟩
  have h₀ := h₁.reachable.trans h₂.reachable
  rcases (hst e h.edge_mem).eq_and_eq_or_eq_and_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [h₀, h₀.symm]

/-- The subdivision of a connected graph is connected. -/
theorem Connected.subdivide (hG : G.Connected) : (G.subdivide s t).Connected := by
  rw [connected_iff_forall_reachable]
  obtain ⟨x₀, hx₀⟩ := hG.nonempty
  have hold : ∀ a ∈ V(G.subdivide s t), ∃ x ∈ V(G),
      (G.subdivide s t).Reachable (Sum.inl x) a := by
    rintro a (⟨x, hx, rfl⟩ | ⟨e, he, rfl⟩)
    · exact ⟨x, hx, Reachable.refl (by simpa using hx)⟩
    · have h₁ : (G.subdivide s t).IsLink (e, false) (Sum.inl (s e)) (Sum.inr e) :=
        ⟨hst e he, Or.inl ⟨rfl, rfl⟩⟩
      exact ⟨s e, (hst e he).left_mem, h₁.reachable⟩
  refine ⟨⟨_, Or.inl ⟨x₀, hx₀, rfl⟩⟩, fun a b ha hb ↦ ?_⟩
  obtain ⟨x, hx, hxa⟩ := hold a ha
  obtain ⟨y, hy, hyb⟩ := hold b hb
  refine hxa.symm.trans (Reachable.trans ?_ hyb)
  exact (hG.reachable hx hy).of_forall_isLink Sum.inl
    (fun e u v h ↦ reachable_subdivide_of_isLink hst h) (by simpa using hx)

omit hst in
theorem ncard_vertexSet_subdivide [Finite V(G)] [Finite E(G)] :
    V(G.subdivide s t).ncard = V(G).ncard + E(G).ncard := by
  rw [vertexSet_subdivide, Set.ncard_union_eq ?_ ((Set.toFinite _).image _)
    ((Set.toFinite _).image _), Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]
  rw [Set.disjoint_left]
  rintro _ ⟨x, -, rfl⟩ ⟨e, -, h⟩
  exact Sum.inr_ne_inl h

theorem ncard_edgeSet_subdivide [Finite E(G)] : E(G.subdivide s t).ncard = 2 * E(G).ncard := by
  have : E(G.subdivide s t) = E(G) ×ˢ (Set.univ : Set Bool) := by
    rw [edgeSet_subdivide hst]
    ext
    simp
  rw [this, Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool,
    mul_comm]

/-- Subdividing keeps the genus. -/
theorem genus_subdivide [Finite V(G)] [Finite E(G)] : (G.subdivide s t).genus = G.genus := by
  rw [genus_def, genus_def, ncard_vertexSet_subdivide, ncard_edgeSet_subdivide hst]
  push_cast
  omega

end Graph

/-! ### Sanity examples -/

open Graph

/-- Degenerate: subdividing a graph without edges changes nothing but the names. -/
example : V((Graph.noEdge {(0 : ℕ)} ℕ).subdivide id id) = {Sum.inl 0} := by
  ext a
  simp

/-- A loop becomes a digon: the subdivision of a one-loop bouquet is loopless, and its old vertex
keeps valency 2. -/
example : ((Graph.bouquet (0 : ℕ) {(0 : ℕ)}).subdivide (fun _ ↦ 0) fun _ ↦ 0).degree
    (Sum.inl 0) = 2 := by
  have : Finite E(Graph.bouquet (0 : ℕ) {(0 : ℕ)}) := (Set.finite_singleton (0 : ℕ)).to_subtype
  rw [Graph.degree_subdivide_inl (by simp), Graph.degree_def, Graph.incidenceCount_def,
    Graph.incidenceSet_bouquet, Graph.loopSet_bouquet, Set.ncard_singleton]
