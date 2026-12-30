/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.Subdivide
public import DV19.ForMathlib.Graph.IncMult

/-!
# Attaching digons

`G.addDigons C` is `G` with a digon at each vertex `c ∈ C` of `G`: a new vertex `inr c` joined to
`inl c` by two new edges `inr (c, false)` and `inr (c, true)`. The old vertices and edges are
`inl _`; marks `c ∈ C` that are not vertices of `G` are ignored. A marked vertex gains valency 2
(`Graph.degree_addDigons_inl`) and the new vertex is divalent (`Graph.degree_addDigons_inr`), so
marked vertices become essential for DV19's combinatorial type and each digon is one chain, a
loop of the combinatorial type (Background/DanglingDigons).

## Main statements

* `Graph.addDigons`, with `Graph.vertexSet_addDigons`, `Graph.edgeSet_addDigons` and the link,
  incidence, loop and `incMult` lemmas for old and new edges at old and new vertices.
* `Graph.degree_addDigons_inl`, `Graph.degree_addDigons_inr`: valencies `val x + 2 [x ∈ C]` and
  `2`.
* `Graph.addDigons_mono_left`, `Graph.addDigons_mono_right`, `Graph.addDigons_mono`.
* `Graph.Connected.addDigons`, `Graph.genus_addDigons`: `g + |C ∩ V(G)|`.
-/

@[expose] public section

namespace Graph

variable {α β : Type*}

/-- `G` with a digon at each vertex `c ∈ C` of `G`: a new vertex `inr c` joined to `inl c` by two
new edges `inr (c, false)` and `inr (c, true)`. The old vertices and edges are `inl _`. -/
def addDigons (G : Graph α β) (C : Set α) : Graph (α ⊕ α) (β ⊕ α × Bool) where
  vertexSet := Sum.inl '' V(G) ∪ Sum.inr '' (C ∩ V(G))
  IsLink e x y := match e with
    | .inl f => ∃ a b, G.IsLink f a b ∧ x = .inl a ∧ y = .inl b
    | .inr (c, _) => c ∈ C ∧ c ∈ V(G) ∧ ((x = .inl c ∧ y = .inr c) ∨ (x = .inr c ∧ y = .inl c))
  isLink_symm := by
    rintro (f | ⟨c, b⟩) - <;> refine ⟨fun x y h ↦ ?_⟩
    · obtain ⟨a, b, h, rfl, rfl⟩ := h
      exact ⟨b, a, h.symm, rfl, rfl⟩
    · obtain ⟨hC, hV, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
      exacts [⟨hC, hV, Or.inr ⟨rfl, rfl⟩⟩, ⟨hC, hV, Or.inl ⟨rfl, rfl⟩⟩]
  eq_or_eq_of_isLink_of_isLink := by
    rintro (f | ⟨c, b⟩) x y v w
    · rintro ⟨a, b, h, rfl, rfl⟩ ⟨a', b', h', rfl, rfl⟩
      rcases h.left_eq_or_eq h' with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
    · rintro ⟨-, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ ⟨-, -, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ <;> simp_all
  left_mem_of_isLink := by
    rintro (f | ⟨c, b⟩) x y
    · rintro ⟨a, b, h, rfl, -⟩
      exact Or.inl ⟨a, h.left_mem, rfl⟩
    · rintro ⟨hC, hV, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
      exacts [Or.inl ⟨c, hV, rfl⟩, Or.inr ⟨c, ⟨hC, hV⟩, rfl⟩]

variable {G H : Graph α β} {C C' : Set α}

/-! ### Links, incidences and loops -/

theorem addDigons_isLink_inl {f : β} {x y : α ⊕ α} :
    (G.addDigons C).IsLink (.inl f) x y ↔ ∃ a b, G.IsLink f a b ∧ x = .inl a ∧ y = .inl b :=
  Iff.rfl

@[simp]
theorem addDigons_isLink_inr {c : α} {b : Bool} {x y : α ⊕ α} :
    (G.addDigons C).IsLink (.inr (c, b)) x y ↔
      c ∈ C ∧ c ∈ V(G) ∧ ((x = .inl c ∧ y = .inr c) ∨ (x = .inr c ∧ y = .inl c)) :=
  Iff.rfl

@[simp]
theorem addDigons_isLink_inl_inl {f : β} {a b : α} :
    (G.addDigons C).IsLink (.inl f) (.inl a) (.inl b) ↔ G.IsLink f a b := by
  simp [addDigons_isLink_inl]

@[simp]
theorem vertexSet_addDigons : V(G.addDigons C) = Sum.inl '' V(G) ∪ Sum.inr '' (C ∩ V(G)) := rfl

@[simp]
theorem inl_mem_vertexSet_addDigons {x : α} : Sum.inl x ∈ V(G.addDigons C) ↔ x ∈ V(G) := by
  simp

@[simp]
theorem inr_mem_vertexSet_addDigons {c : α} :
    Sum.inr c ∈ V(G.addDigons C) ↔ c ∈ C ∧ c ∈ V(G) := by
  simp

theorem edgeSet_addDigons :
    E(G.addDigons C) = Sum.inl '' E(G) ∪ Sum.inr '' ((C ∩ V(G)) ×ˢ Set.univ) := by
  ext (f | ⟨c, b⟩)
  · simp only [Set.mem_union, Set.mem_image, Sum.inl.injEq, exists_eq_right, reduceCtorEq,
      and_false, exists_false, or_false]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨x, y, a, b, hl, -, -⟩ := exists_isLink_of_mem_edgeSet h
      exact hl.edge_mem
    · obtain ⟨x, y, hl⟩ := exists_isLink_of_mem_edgeSet h
      exact (addDigons_isLink_inl_inl.mpr hl).edge_mem
  · simp only [Set.mem_union, Set.mem_image, reduceCtorEq, and_false, exists_false, false_or,
      Sum.inr.injEq, exists_eq_right, Set.mem_prod, Set.mem_inter_iff, Set.mem_univ, and_true]
    refine ⟨fun h ↦ ?_, fun ⟨hC, hV⟩ ↦ ?_⟩
    · obtain ⟨x, y, hC, hV, -⟩ := exists_isLink_of_mem_edgeSet h
      exact ⟨hC, hV⟩
    · exact (addDigons_isLink_inr (b := b)).mpr ⟨hC, hV, Or.inl ⟨rfl, rfl⟩⟩ |>.edge_mem

@[simp]
theorem addDigons_inc_inl_inl {f : β} {x : α} :
    (G.addDigons C).Inc (.inl f) (.inl x) ↔ G.Inc f x := by
  constructor
  · rintro ⟨y, a, b, h, hx, -⟩
    rw [Sum.inl_injective hx]
    exact h.inc_left
  · rintro ⟨y, h⟩
    exact ⟨_, addDigons_isLink_inl_inl.mpr h⟩

@[simp]
theorem addDigons_inc_inl_inr {f : β} {c : α} : ¬ (G.addDigons C).Inc (.inl f) (.inr c) := by
  rintro ⟨y, a, b, -, h, -⟩
  exact Sum.inr_ne_inl h

@[simp]
theorem addDigons_inc_inr_inl {c x : α} {b : Bool} :
    (G.addDigons C).Inc (.inr (c, b)) (.inl x) ↔ c ∈ C ∧ c ∈ V(G) ∧ x = c := by
  constructor
  · rintro ⟨y, hC, hV, ⟨h, -⟩ | ⟨h, -⟩⟩
    · exact ⟨hC, hV, Sum.inl_injective h⟩
    · exact (Sum.inl_ne_inr h).elim
  · rintro ⟨hC, hV, rfl⟩
    exact ⟨_, hC, hV, Or.inl ⟨rfl, rfl⟩⟩

@[simp]
theorem addDigons_inc_inr_inr {c d : α} {b : Bool} :
    (G.addDigons C).Inc (.inr (c, b)) (.inr d) ↔ c ∈ C ∧ c ∈ V(G) ∧ d = c := by
  constructor
  · rintro ⟨y, hC, hV, ⟨h, -⟩ | ⟨h, -⟩⟩
    · exact (Sum.inr_ne_inl h).elim
    · exact ⟨hC, hV, Sum.inr_injective h⟩
  · rintro ⟨hC, hV, rfl⟩
    exact ⟨_, hC, hV, Or.inr ⟨rfl, rfl⟩⟩

@[simp]
theorem addDigons_isLoopAt_inl_inl {f : β} {x : α} :
    (G.addDigons C).IsLoopAt (.inl f) (.inl x) ↔ G.IsLoopAt f x :=
  addDigons_isLink_inl_inl

@[simp]
theorem addDigons_isLoopAt_inl_inr {f : β} {c : α} :
    ¬ (G.addDigons C).IsLoopAt (.inl f) (.inr c) :=
  fun h ↦ addDigons_inc_inl_inr h.inc

/-- The new edges are not loops. -/
@[simp]
theorem addDigons_isLoopAt_inr {p : α × Bool} {v : α ⊕ α} :
    ¬ (G.addDigons C).IsLoopAt (.inr p) v := by
  obtain ⟨c, b⟩ := p
  rintro ⟨-, -, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
  · exact Sum.inl_ne_inr (h₁.symm.trans h₂)
  · exact Sum.inr_ne_inl (h₁.symm.trans h₂)

instance [G.Loopless] : (G.addDigons C).Loopless where
  not_isLoopAt e v h := by
    rcases e with f | p
    · rcases v with x | c
      · exact G.not_isLoopAt f x (addDigons_isLoopAt_inl_inl.mp h)
      · exact addDigons_isLoopAt_inl_inr h
    · exact addDigons_isLoopAt_inr h

instance [Finite V(G)] : Finite V(G.addDigons C) := by
  rw [vertexSet_addDigons]
  infer_instance

instance [Finite V(G)] [Finite E(G)] : Finite E(G.addDigons C) := by
  rw [edgeSet_addDigons]
  infer_instance

/-! ### Multiplicities and valencies -/

@[simp]
theorem incMult_addDigons_inl_inl {f : β} {x : α} :
    (G.addDigons C).incMult (.inl f) (.inl x) = G.incMult f x := by
  classical
  simp [incMult]

@[simp]
theorem incMult_addDigons_inl_inr {f : β} {c : α} :
    (G.addDigons C).incMult (.inl f) (.inr c) = 0 :=
  incMult_eq_zero _ addDigons_inc_inl_inr

open scoped Classical in
theorem incMult_addDigons_inr_inl {c x : α} {b : Bool} :
    (G.addDigons C).incMult (.inr (c, b)) (.inl x) =
      if c ∈ C ∧ c ∈ V(G) ∧ x = c then 1 else 0 := by
  simp [incMult]

open scoped Classical in
theorem incMult_addDigons_inr_inr {c d : α} {b : Bool} :
    (G.addDigons C).incMult (.inr (c, b)) (.inr d) =
      if c ∈ C ∧ c ∈ V(G) ∧ d = c then 1 else 0 := by
  simp [incMult]

theorem loopSet_addDigons_inl (x : α) :
    (G.addDigons C).loopSet (.inl x) = Sum.inl '' G.loopSet x := by
  ext (f | p) <;> simp [mem_loopSet]

open scoped Classical in
/-- A marked vertex gains the two edges of its digon; loops of `G` still count twice. -/
theorem degree_addDigons_inl [Finite E(G)] (x : α) :
    (G.addDigons C).degree (.inl x) = G.degree x + if x ∈ C ∧ x ∈ V(G) then 2 else 0 := by
  have hfin := (G.finite_incidenceSet x).image (Sum.inl : β → β ⊕ α × Bool)
  rw [degree_def, degree_def, incidenceCount_def, incidenceCount_def, loopSet_addDigons_inl,
    Set.ncard_image_of_injective _ Sum.inl_injective]
  split_ifs with hx
  · have hI : (G.addDigons C).incidenceSet (.inl x) =
        Sum.inl '' G.incidenceSet x ∪ {.inr (x, false), .inr (x, true)} := by
      ext (f | ⟨c, b⟩)
      · simp [mem_incidenceSet]
      · have h : c ∈ C ∧ c ∈ V(G) ∧ x = c ↔ c = x := by
          refine ⟨fun h ↦ h.2.2.symm, ?_⟩
          rintro rfl
          exact ⟨hx.1, hx.2, rfl⟩
        cases b <;> simp [mem_incidenceSet, h]
    rw [hI, Set.ncard_union_eq ?_ hfin (Set.toFinite _), Set.ncard_pair (by simp),
      Set.ncard_image_of_injective _ Sum.inl_injective]
    · omega
    · rw [Set.disjoint_left]
      rintro _ ⟨f, -, rfl⟩ h
      simp at h
  · have hI : (G.addDigons C).incidenceSet (.inl x) = Sum.inl '' G.incidenceSet x := by
      ext (f | ⟨c, b⟩)
      · simp [mem_incidenceSet]
      · simp only [mem_incidenceSet, addDigons_inc_inr_inl, Set.mem_image, reduceCtorEq,
          and_false, exists_false, iff_false, not_and]
        rintro hC hV rfl
        exact hx ⟨hC, hV⟩
    rw [hI, Set.ncard_image_of_injective _ Sum.inl_injective, add_zero]

/-- The new vertex of a digon is divalent. -/
theorem degree_addDigons_inr {c : α} (hc : c ∈ C) (hcV : c ∈ V(G)) :
    (G.addDigons C).degree (.inr c) = 2 := by
  have hI : (G.addDigons C).incidenceSet (.inr c) = {.inr (c, false), .inr (c, true)} := by
    ext (f | ⟨d, b⟩)
    · simp [mem_incidenceSet]
    · have h : d ∈ C ∧ d ∈ V(G) ∧ c = d ↔ d = c := by
        refine ⟨fun h ↦ h.2.2.symm, ?_⟩
        rintro rfl
        exact ⟨hc, hcV, rfl⟩
      cases b <;> simp [mem_incidenceSet, h]
  have hL : (G.addDigons C).loopSet (.inr c) = ∅ := by
    ext (f | p) <;> simp [mem_loopSet]
  rw [degree_def, incidenceCount_def, hI, hL, Set.ncard_pair (by simp), Set.ncard_empty]

/-! ### Order -/

theorem addDigons_mono_left (h : H ≤ G) (C : Set α) : H.addDigons C ≤ G.addDigons C := by
  refine ⟨Set.union_subset_union (Set.image_mono (IsSubgraph.vertexSet_mono h))
    (Set.image_mono (Set.inter_subset_inter_right _ (IsSubgraph.vertexSet_mono h))), ?_⟩
  rintro (f | ⟨c, b⟩) x y
  · rintro ⟨a, b, hl, rfl, rfl⟩
    exact ⟨a, b, hl.mono h, rfl, rfl⟩
  · rintro ⟨hC, hV, hxy⟩
    exact ⟨hC, IsSubgraph.vertexSet_mono h hV, hxy⟩

theorem addDigons_mono_right (G : Graph α β) (h : C ⊆ C') : G.addDigons C ≤ G.addDigons C' := by
  refine ⟨Set.union_subset_union_right _ (Set.image_mono (Set.inter_subset_inter_left _ h)), ?_⟩
  rintro (f | ⟨c, b⟩) x y hl
  · exact hl
  · obtain ⟨hC, hV, hxy⟩ := hl
    exact ⟨h hC, hV, hxy⟩

@[gcongr]
theorem addDigons_mono (hG : H ≤ G) (hC : C ⊆ C') : H.addDigons C ≤ G.addDigons C' :=
  (addDigons_mono_left hG C).trans (addDigons_mono_right G hC)

/-! ### Connectedness and genus -/

/-- Attaching digons keeps a graph connected. -/
theorem Connected.addDigons (hG : G.Connected) (C : Set α) : (G.addDigons C).Connected := by
  rw [connected_iff_forall_reachable]
  obtain ⟨x₀, hx₀⟩ := hG.nonempty
  have hold : ∀ v ∈ V(G.addDigons C), ∃ x ∈ V(G), (G.addDigons C).Reachable (.inl x) v := by
    rintro v (⟨x, hx, rfl⟩ | ⟨c, ⟨hc, hcV⟩, rfl⟩)
    · exact ⟨x, hx, Reachable.refl (by simpa using hx)⟩
    · have h : (G.addDigons C).IsLink (.inr (c, false)) (.inl c) (.inr c) :=
        ⟨hc, hcV, Or.inl ⟨rfl, rfl⟩⟩
      exact ⟨c, hcV, h.reachable⟩
  refine ⟨⟨_, Or.inl ⟨x₀, hx₀, rfl⟩⟩, fun a b ha hb ↦ ?_⟩
  obtain ⟨x, hx, hxa⟩ := hold a ha
  obtain ⟨y, hy, hyb⟩ := hold b hb
  refine hxa.symm.trans (Reachable.trans ?_ hyb)
  exact (hG.reachable hx hy).of_forall_isLink Sum.inl
    (fun e u v h ↦ (addDigons_isLink_inl_inl.mpr h).reachable) (by simpa using hx)

theorem ncard_vertexSet_addDigons [Finite V(G)] :
    V(G.addDigons C).ncard = V(G).ncard + (C ∩ V(G)).ncard := by
  rw [vertexSet_addDigons, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]
  rw [Set.disjoint_left]
  rintro _ ⟨x, -, rfl⟩ ⟨c, -, h⟩
  exact Sum.inr_ne_inl h

theorem ncard_edgeSet_addDigons [Finite V(G)] [Finite E(G)] :
    E(G.addDigons C).ncard = E(G).ncard + 2 * (C ∩ V(G)).ncard := by
  rw [edgeSet_addDigons, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_prod, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_bool, mul_comm]
  rw [Set.disjoint_left]
  rintro _ ⟨x, -, rfl⟩ ⟨c, -, h⟩
  exact Sum.inr_ne_inl h

/-- Each digon adds one to the genus. -/
theorem genus_addDigons [Finite V(G)] [Finite E(G)] :
    (G.addDigons C).genus = G.genus + (C ∩ V(G)).ncard := by
  rw [genus_def, genus_def, ncard_vertexSet_addDigons, ncard_edgeSet_addDigons]
  push_cast
  omega

end Graph

/-! ### Sanity examples -/

section Examples

open Graph

/-- Degenerate: a digon at the only vertex of a one-vertex graph without edges gives that vertex
valency 2. -/
example : ((Graph.noEdge {(0 : ℕ)} ℕ).addDigons {0}).degree (.inl 0) = 2 := by
  have : Finite E(Graph.noEdge {(0 : ℕ)} ℕ) := by
    rw [edgeSet_noEdge]
    infer_instance
  rw [degree_addDigons_inl]
  simp [degree_def, incidenceCount_noEdge]

/-- Degenerate: the same graph has genus 1 (one vertex, one digon). -/
example : ((Graph.noEdge {(0 : ℕ)} ℕ).addDigons {0}).genus = 1 := by
  have : Finite V(Graph.noEdge {(0 : ℕ)} ℕ) := (Set.finite_singleton (0 : ℕ)).to_subtype
  have : Finite E(Graph.noEdge {(0 : ℕ)} ℕ) := by
    rw [edgeSet_noEdge]
    infer_instance
  rw [genus_addDigons]
  simp [genus_def]

/-- A mark that is not a vertex adds nothing. -/
example : V((Graph.noEdge {(0 : ℕ)} ℕ).addDigons {1}) = {.inl 0} := by
  ext v
  simp

/-- A loop counts twice: a digon at the vertex of a one-loop bouquet gives it valency 4. -/
example : ((Graph.bouquet (0 : ℕ) {(0 : ℕ)}).addDigons {0}).degree (.inl 0) = 4 := by
  have : Finite E(Graph.bouquet (0 : ℕ) {(0 : ℕ)}) := (Set.finite_singleton (0 : ℕ)).to_subtype
  rw [degree_addDigons_inl, degree_def, incidenceCount_def, incidenceSet_bouquet, loopSet_bouquet]
  simp

end Examples
