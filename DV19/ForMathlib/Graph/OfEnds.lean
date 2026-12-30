/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.IncMult
public import DV19.ForMathlib.Graph.Genus
public import DV19.ForMathlib.Multiset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Sym.Sym2
public import TauCeti.Combinatorics.Graph.Isomorphism.Basic

/-!
# Graphs given by a list of edge ends

`Graph.ofEnds ends` is the graph on all of `α` whose edge `e` joins `(ends e).1` and
`(ends e).2` (a loop when they agree). On finite types with decidable equality its links,
incidences and valencies are decidable, so statements about small concrete graphs, written with
`![…]`, can be checked by `decide`. DV19 uses it for the concrete graphs of [CD18]'s case
`g = 3` (CoolsDraisma/).

## Main statements

* `Graph.ofEnds`, `Graph.ofEnds_isLink`, `Graph.ofEnds_inc`, `Graph.degree_ofEnds`.
* `Graph.ofEnds_connected`: connectivity from parent pointers.
* `Graph.degree_induce_ofEnds`, `Graph.genus_ofEnds`, `Graph.genus_induce_ofEnds`: counts.
* `Graph.isoOfEnds`, `Graph.nonempty_iso_ofEnds`: a graph whose vertices and edges are listed is
  an `ofEnds` graph;
  `Graph.nonempty_iso_ofEnds_of_map_eq`: equal multisets of unordered ends give isomorphic graphs.
-/

@[expose] public section

open Graph Finset

namespace Graph

variable {α β : Type*} (ends : β → α × α)

/-- The graph on all of `α` whose edge `e` joins `(ends e).1` and `(ends e).2`. -/
def ofEnds : Graph α β where
  vertexSet := Set.univ
  IsLink e x y := (x = (ends e).1 ∧ y = (ends e).2) ∨ (x = (ends e).2 ∧ y = (ends e).1)
  isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ by tauto⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> simp_all
  left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _

variable {ends}

theorem ofEnds_isLink {e : β} {x y : α} :
    (ofEnds ends).IsLink e x y ↔ (x = (ends e).1 ∧ y = (ends e).2) ∨
      (x = (ends e).2 ∧ y = (ends e).1) := Iff.rfl

@[simp] theorem vertexSet_ofEnds : V(ofEnds ends) = Set.univ := rfl

@[simp] theorem edgeSet_ofEnds : E(ofEnds ends) = Set.univ := by
  ext e
  simp only [Set.mem_univ, iff_true]
  exact (ofEnds ends).edge_mem_iff_exists_isLink e |>.mpr ⟨_, _, Or.inl ⟨rfl, rfl⟩⟩

instance [DecidableEq α] (e : β) (x y : α) : Decidable ((ofEnds ends).IsLink e x y) :=
  decidable_of_iff _ ofEnds_isLink.symm

theorem ofEnds_inc {e : β} {x : α} : (ofEnds ends).Inc e x ↔ x = (ends e).1 ∨ x = (ends e).2 := by
  constructor
  · rintro ⟨y, (⟨rfl, -⟩ | ⟨rfl, -⟩)⟩
    exacts [Or.inl rfl, Or.inr rfl]
  · rintro (rfl | rfl)
    exacts [⟨_, Or.inl ⟨rfl, rfl⟩⟩, ⟨_, Or.inr ⟨rfl, rfl⟩⟩]

instance [DecidableEq α] (e : β) (x : α) : Decidable ((ofEnds ends).Inc e x) :=
  decidable_of_iff _ ofEnds_inc.symm

theorem ofEnds_isLoopAt {e : β} {x : α} :
    (ofEnds ends).IsLoopAt e x ↔ x = (ends e).1 ∧ x = (ends e).2 := by
  change (ofEnds ends).IsLink e x x ↔ _
  rw [ofEnds_isLink]
  tauto

open scoped Classical in
theorem incMult_ofEnds [DecidableEq α] (e : β) (x : α) :
    (ofEnds ends).incMult e x =
      (if (ends e).1 = x then 1 else 0) + if (ends e).2 = x then 1 else 0 := by
  rw [IsLink.incMult_eq_count (Or.inl ⟨rfl, rfl⟩ : (ofEnds ends).IsLink e (ends e).1 (ends e).2)]
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  rw [add_comm]
  congr 1 <;> exact if_congr eq_comm rfl rfl

/-- The valency in `ofEnds` as a count over the edges. -/
theorem degree_ofEnds [Fintype β] [DecidableEq α] (x : α) :
    (ofEnds ends).degree x = ∑ e : β, ((if (ends e).1 = x then 1 else 0) +
      if (ends e).2 = x then 1 else 0) := by
  classical
  have : Fintype E(ofEnds ends) := Fintype.ofFinite _
  rw [degree_eq_sum_incMult]
  refine (Fintype.sum_equiv (Equiv.subtypeUnivEquiv (p := (· ∈ E(ofEnds ends))) fun e ↦ by simp)
    (fun e ↦ (ofEnds ends).incMult e.val x) (fun e ↦ (ofEnds ends).incMult e x)
    fun _ ↦ rfl).trans ?_
  simp only [incMult_ofEnds]

theorem ofEnds_loopless (h : ∀ e, (ends e).1 ≠ (ends e).2) : (ofEnds ends).Loopless :=
  ⟨fun e _ hx ↦ h e ((ofEnds_isLoopAt.mp hx).1.symm.trans (ofEnds_isLoopAt.mp hx).2)⟩

/-- A connectivity certificate: every vertex reaches the root `r` by following `parent`, each
step along an edge. -/
theorem ofEnds_connected [Nonempty α] (r : α) (parent : α → α) (pe : α → β) (n : ℕ)
    (hp : ∀ x, x ≠ r → (ofEnds ends).IsLink (pe x) x (parent x))
    (hn : ∀ x, parent^[n] x = r) (hr : parent r = r) : (ofEnds ends).Connected := by
  have hreach : ∀ k x, (ofEnds ends).Reachable x (parent^[k] x) := by
    intro k
    induction k with
    | zero => exact fun x ↦ Reachable.refl (Set.mem_univ _)
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply']
      refine (ih x).trans ?_
      by_cases hx : parent^[k] x = r
      · rw [hx, hr]
        exact Reachable.refl (Set.mem_univ _)
      · exact (hp _ hx).reachable
  rw [connected_iff_forall_reachable]
  refine ⟨⟨r, Set.mem_univ _⟩, fun x y _ _ ↦ ?_⟩
  have hx := hreach n x
  have hy := hreach n y
  rw [hn] at hx hy
  exact hx.trans hy.symm

/-- The links of `ofEnds` restricted to a finite set of vertices. -/
theorem induce_ofEnds_inc {S : Finset α} {e : β} {x : α} :
    ((ofEnds ends).induce ↑S).Inc e x ↔
      (x = (ends e).1 ∨ x = (ends e).2) ∧ (ends e).1 ∈ S ∧ (ends e).2 ∈ S := by
  constructor
  · rintro ⟨y, hl, hx, hy⟩
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨Or.inl rfl, hx, hy⟩, ⟨Or.inr rfl, hy, hx⟩]
  · rintro ⟨rfl | rfl, h1, h2⟩
    exacts [⟨_, Or.inl ⟨rfl, rfl⟩, h1, h2⟩, ⟨_, Or.inr ⟨rfl, rfl⟩, h2, h1⟩]

theorem edgeSet_induce_ofEnds {S : Finset α} :
    E((ofEnds ends).induce ↑S) = {e | (ends e).1 ∈ S ∧ (ends e).2 ∈ S} := by
  ext e
  constructor
  · intro he
    obtain ⟨x, y, hl, hx, hy⟩ := exists_isLink_of_mem_edgeSet he
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨hx, hy⟩, ⟨hy, hx⟩]
  · rintro ⟨h1, h2⟩
    exact ((ofEnds ends).induce ↑S).edge_mem_iff_exists_isLink _ |>.mpr
      ⟨_, _, Or.inl ⟨rfl, rfl⟩, h1, h2⟩

/-- The valency in `ofEnds` restricted to `S`, for a loopless list of ends, by counting. -/
theorem degree_induce_ofEnds [Fintype β] [DecidableEq α] (hl : ∀ e, (ends e).1 ≠ (ends e).2)
    (S : Finset α) (x : α) :
    ((ofEnds ends).induce ↑S).degree x = (univ.filter fun e ↦
      (x = (ends e).1 ∨ x = (ends e).2) ∧ (ends e).1 ∈ S ∧ (ends e).2 ∈ S).card := by
  have : (ofEnds ends).Loopless := ofEnds_loopless hl
  have : ((ofEnds ends).induce ↑S).Loopless :=
    ⟨fun e y h ↦ (ofEnds ends).not_isLoopAt e y h.1⟩
  rw [degree_eq_incidenceCount, incidenceCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext e
  simp [mem_incidenceSet, induce_ofEnds_inc]

theorem genus_ofEnds [Fintype α] [Fintype β] :
    (ofEnds ends).genus = (Fintype.card β : ℤ) - Fintype.card α + 1 := by
  rw [genus_def, edgeSet_ofEnds, vertexSet_ofEnds, Set.ncard_univ, Set.ncard_univ,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

theorem genus_induce_ofEnds [Fintype β] [DecidableEq α] (S : Finset α) :
    ((ofEnds ends).induce ↑S).genus =
      ((univ.filter fun e ↦ (ends e).1 ∈ S ∧ (ends e).2 ∈ S).card : ℤ) - S.card + 1 := by
  have hE : {e | (ends e).1 ∈ S ∧ (ends e).2 ∈ S}.ncard =
      (univ.filter fun e ↦ (ends e).1 ∈ S ∧ (ends e).2 ∈ S).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext e
    simp
  rw [genus_def, edgeSet_induce_ofEnds, vertexSet_induce, Set.ncard_coe_finset, hE]

theorem incMult_induce_ofEnds [DecidableEq α]
    {S : Finset α} {f : β} (hf : (ends f).1 ∈ S ∧ (ends f).2 ∈ S) (x : α) :
    ((ofEnds ends).induce ↑S).incMult f x =
      (if (ends f).1 = x then 1 else 0) + if (ends f).2 = x then 1 else 0 := by
  have hlink : ((ofEnds ends).induce ↑S).IsLink f (ends f).1 (ends f).2 :=
    ⟨Or.inl ⟨rfl, rfl⟩, hf.1, hf.2⟩
  rw [hlink.incMult_eq_count]
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  rw [add_comm]
  congr 1 <;> exact if_congr eq_comm rfl rfl


/-! ### Sanity examples -/

/-- Degenerate: one vertex with a loop has valency 2. -/
example : (ofEnds (fun _ : Fin 1 ↦ ((0 : Fin 1), (0 : Fin 1)))).degree 0 = 2 := by
  rw [degree_ofEnds]
  decide

/-- The theta graph: three edges between two vertices; both vertices are trivalent. -/
example : ∀ x : Fin 2, (ofEnds (fun _ : Fin 3 ↦ ((0 : Fin 2), (1 : Fin 2)))).degree x = 3 := by
  intro x
  rw [degree_ofEnds]
  revert x
  decide

section Iso

variable {α' β' : Type*}

/-- A graph whose vertices and edges are listed without repetition by `f` and `g`, the edge `g e`
joining `f (ends e).1` and `f (ends e).2`, is isomorphic to `ofEnds ends`, by `f` and `g`. -/
noncomputable def isoOfEnds {G : Graph α β} {ends : β' → α' × α'} {f : α' → α} {g : β' → β}
    (hf : f.Injective) (hg : g.Injective) (hfV : Set.range f = V(G)) (hgE : Set.range g = E(G))
    (hl : ∀ e, G.IsLink (g e) (f (ends e).1) (f (ends e).2)) : (ofEnds ends).Iso G := by
  have hfV' : ∀ x, f x ∈ V(G) := fun x ↦ hfV ▸ Set.mem_range_self x
  have hgE' : ∀ e, g e ∈ E(G) := fun e ↦ hgE ▸ Set.mem_range_self e
  refine ⟨Equiv.ofBijective (fun x ↦ ⟨f x.val, hfV' x.val⟩) ⟨fun x y h ↦ ?_, fun x ↦ ?_⟩,
    Equiv.ofBijective (fun e ↦ ⟨g e.val, hgE' e.val⟩) ⟨fun e e' h ↦ ?_, fun e ↦ ?_⟩, ?_⟩
  · exact Subtype.ext (hf (congrArg Subtype.val h))
  · obtain ⟨a, ha⟩ : x.val ∈ Set.range f := by
      rw [hfV]
      exact x.prop
    exact ⟨⟨a, by simp⟩, Subtype.ext ha⟩
  · exact Subtype.ext (hg (congrArg Subtype.val h))
  · obtain ⟨a, ha⟩ : e.val ∈ Set.range g := by
      rw [hgE]
      exact e.prop
    exact ⟨⟨a, by simp⟩, Subtype.ext ha⟩
  · intro e x y
    change G.IsLink (g e.val) (f x.val) (f y.val) ↔ (ofEnds ends).IsLink e.val x.val y.val
    rw [(hl e.val).isLink_iff, ofEnds_isLink]
    simp only [hf.eq_iff]
    constructor <;> rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    exacts [Or.inl ⟨h₁.symm, h₂.symm⟩, Or.inr ⟨h₂.symm, h₁.symm⟩, Or.inl ⟨h₁.symm, h₂.symm⟩,
      Or.inr ⟨h₂.symm, h₁.symm⟩]

/-- `Graph.isoOfEnds` sends the vertex `x` to `f x`. -/
@[simp]
theorem isoOfEnds_vertexEquiv_apply {G : Graph α β} {ends : β' → α' × α'} {f : α' → α}
    {g : β' → β} (hf : f.Injective) (hg : g.Injective) (hfV : Set.range f = V(G))
    (hgE : Set.range g = E(G)) (hl : ∀ e, G.IsLink (g e) (f (ends e).1) (f (ends e).2))
    (x : V(ofEnds ends)) : ((isoOfEnds hf hg hfV hgE hl).vertexEquiv x).val = f x.val :=
  rfl

/-- `Graph.isoOfEnds` sends the edge `e` to `g e`. -/
@[simp]
theorem isoOfEnds_edgeEquiv_apply {G : Graph α β} {ends : β' → α' × α'} {f : α' → α}
    {g : β' → β} (hf : f.Injective) (hg : g.Injective) (hfV : Set.range f = V(G))
    (hgE : Set.range g = E(G)) (hl : ∀ e, G.IsLink (g e) (f (ends e).1) (f (ends e).2))
    (e : E(ofEnds ends)) : ((isoOfEnds hf hg hfV hgE hl).edgeEquiv e).val = g e.val :=
  rfl

/-- Degenerate: one vertex with a loop, listed by the identity. -/
example : ((isoOfEnds (G := ofEnds fun _ : Fin 1 ↦ ((0 : Fin 1), (0 : Fin 1)))
    (ends := fun _ ↦ (0, 0)) (f := id) (g := id) Function.injective_id Function.injective_id
    (by simp) (by simp) fun _ ↦ Or.inl ⟨rfl, rfl⟩).vertexEquiv ⟨0, Set.mem_univ _⟩).val = 0 :=
  rfl

/-- One edge `0–1`, its ends listed in the other order: the vertex `0` goes to `1`. -/
example : ((isoOfEnds (G := ofEnds fun _ : Fin 1 ↦ ((0 : Fin 2), (1 : Fin 2)))
    (ends := fun _ ↦ (0, 1)) (f := ![1, 0]) (g := id) (by decide) Function.injective_id
    (Set.eq_univ_of_forall fun x ↦ ⟨![1, 0] x, by revert x; decide⟩) (by simp)
    fun _ ↦ Or.inr ⟨rfl, rfl⟩).vertexEquiv ⟨0, Set.mem_univ _⟩).val = 1 :=
  rfl

/-- A graph whose vertices and edges are listed without repetition by `f` and `g`, the edge `g e`
joining `f (ends e).1` and `f (ends e).2`, is isomorphic to `ofEnds ends`. -/
theorem nonempty_iso_ofEnds {G : Graph α β} {ends : β' → α' × α'} {f : α' → α} {g : β' → β}
    (hf : f.Injective) (hg : g.Injective) (hfV : Set.range f = V(G)) (hgE : Set.range g = E(G))
    (hl : ∀ e, G.IsLink (g e) (f (ends e).1) (f (ends e).2)) :
    Nonempty ((ofEnds ends).Iso G) :=
  ⟨isoOfEnds hf hg hfV hgE hl⟩

/-- Two `ofEnds` graphs whose multisets of unordered ends agree after a bijection `σ` of the
vertices are isomorphic. -/
theorem nonempty_iso_ofEnds_of_map_eq [Fintype β] {ends : β → α × α} {ends' : β → α' × α'}
    (σ : α → α') (hσ : σ.Bijective)
    (h : Multiset.map (fun e ↦ s(σ (ends e).1, σ (ends e).2)) Finset.univ.val =
      Multiset.map (fun e ↦ s((ends' e).1, (ends' e).2)) Finset.univ.val) :
    Nonempty ((ofEnds ends).Iso (ofEnds ends')) := by
  obtain ⟨τ, hτ⟩ := Multiset.exists_equiv_of_map_univ_eq h
  refine nonempty_iso_ofEnds hσ.1 τ.injective (by simp [hσ.2.range_eq])
    (by simp [τ.surjective.range_eq]) fun e ↦ ?_
  rw [ofEnds_isLink]
  rcases Sym2.eq_iff.mp (hτ e) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨h₁.symm, h₂.symm⟩
  · exact Or.inr ⟨h₂.symm, h₁.symm⟩

end Iso

end Graph
