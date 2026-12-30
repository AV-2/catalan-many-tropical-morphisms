/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Morphism.TypeExists
public import DV19.Morphism.ContractEdges
public import DV19.ForMathlib.Graph.EdgeInduce

/-!
# Restricting a DT-morphism to a component above some target edges

DV19, §5.4 (the lollipop trick in the proof of Theorem 2) deletes a path of the target tree and
"everything above" it. In general: for a set `N` of edges of the target and a vertex `x₀` of the
source that meets an edge above `N`, the component of `x₀` in the preimage of `N`
(`DV19.DTMorphism.componentOver`) maps to the subgraph formed by `N` (`Graph.edgeInduce`) by a
DT-morphism with the same indices (`DV19.DTMorphism.restrictComponent`), of degree at most
`deg φ` (`DV19.DTMorphism.exists_hasDegree_restrictComponent`). Balancing holds because the
component contains every edge above `N` at its vertices. Dropping edges only raises
`r = 2(m(A) - 1) - ∑ (m(e) - 1)`. The deletion of dangling fibres (`DV19.DTMorphism.restrictCore`,
Morphism/TypeExists) is the case of the edges with non-dangling fibres.

## Main statements

* `DV19.DTMorphism.componentOver`, `DV19.DTMorphism.restrictComponent`,
  `DV19.DTMorphism.exists_hasDegree_restrictComponent`.
-/

@[expose] public section

open Graph


namespace DV19

namespace DTMorphism

variable {α β α' β' : Type*} {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless]
  (φ : DTMorphism G T) (N : Set β')

/-- The component of `x₀` in the preimage of the edges `N`: the vertices of `G` joined to `x₀` by
edges above `N`, and the edges above `N` at them. -/
def componentOver (x₀ : α) : Graph α β :=
  (G.restrict (φ.edgesOver N)).induce {y | (G.restrict (φ.edgesOver N)).Reachable x₀ y}

variable {φ N} {x₀ : α}

/-- The links of the component of `x₀`: links of `G` above `N` at vertices joined to `x₀`. -/
theorem componentOver_isLink {e : β} {x y : α} :
    (φ.componentOver N x₀).IsLink e x y ↔ e ∈ φ.edgesOver N ∧ G.IsLink e x y ∧
      (G.restrict (φ.edgesOver N)).Reachable x₀ x := by
  simp only [componentOver, induce_isLink, restrict_isLink, Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨he, h⟩, hx, _⟩ ↦ ⟨he, h, hx⟩, fun ⟨he, h, hx⟩ ↦ ⟨⟨he, h⟩, hx, ?_⟩⟩
  exact hx.trans (show (G.restrict (φ.edgesOver N)).IsLink e x y from ⟨he, h⟩).reachable

/-- The component of `x₀` is a subgraph of `G`. -/
theorem componentOver_le : φ.componentOver N x₀ ≤ G :=
  (induce_le (G := G.restrict (φ.edgesOver N))
    (X := {y | (G.restrict (φ.edgesOver N)).Reachable x₀ y})
    fun _ h ↦ Reachable.right_mem h).trans restrict_le

/-- The vertices of the component of `x₀` are those joined to `x₀` by edges above `N`. -/
theorem mem_vertexSet_componentOver {y : α} :
    y ∈ V(φ.componentOver N x₀) ↔ (G.restrict (φ.edgesOver N)).Reachable x₀ y :=
  Iff.rfl

/-- The component of `x₀` is connected. -/
theorem connected_componentOver (hx₀ : x₀ ∈ V(G)) : (φ.componentOver N x₀).Connected := by
  refine connected_iff_forall_reachable.mpr ⟨⟨x₀, Reachable.refl hx₀⟩, fun u w hu hw ↦ ?_⟩
  exact (Reachable.induce_setOf_reachable hu).symm.trans (Reachable.induce_setOf_reachable hw)

/-- The component of `x₀` is loopless, as a subgraph of `G`. -/
instance : (φ.componentOver N x₀).Loopless := Loopless.anti componentOver_le

/-- The component of `x₀` has finitely many edges. -/
instance [Finite E(G)] : Finite E(φ.componentOver N x₀) :=
  Finite.Set.subset E(G) componentOver_le.edgeSet_mono

/-- The component of `x₀` has finitely many vertices. -/
instance [Finite V(G)] : Finite V(φ.componentOver N x₀) :=
  Finite.Set.subset V(G) componentOver_le.vertexSet_mono

/-- A vertex of the component of `x₀` is a vertex of `G`. -/
theorem mem_vertexSet_of_mem_componentOver {y : α} (hy : y ∈ V(φ.componentOver N x₀)) :
    y ∈ V(G) :=
  componentOver_le.vertexSet_mono hy

/-- An edge of the component of `x₀` is an edge of `G`. -/
theorem mem_edgeSet_of_mem_componentOver {e : β} (he : e ∈ E(φ.componentOver N x₀)) :
    e ∈ E(G) :=
  componentOver_le.edgeSet_mono he

/-- At a vertex of the component, an edge above `N` meets the vertex in the component exactly
when it does in `G`. -/
theorem componentOver_inc_iff {e : E(G)} {x : α} (hx : x ∈ V(φ.componentOver N x₀))
    (he : (φ.edgeMap e).val ∈ N) :
    (φ.componentOver N x₀).Inc e.val x ↔ G.Inc e.val x :=
  ⟨fun ⟨y, h⟩ ↦ ⟨y, (componentOver_isLink.mp h).2.1⟩,
    fun ⟨y, h⟩ ↦ ⟨y, componentOver_isLink.mpr ⟨⟨e.prop, he⟩, h, hx⟩⟩⟩

/-- If `x₀` meets an edge above `N`, so does every vertex of its component. -/
theorem exists_inc_of_mem_componentOver
    (hx₀ : ∃ e : E(G), (φ.edgeMap e).val ∈ N ∧ G.Inc e.val x₀)
    {y : α} (hy : y ∈ V(φ.componentOver N x₀)) :
    ∃ e : E(G), (φ.edgeMap e).val ∈ N ∧ G.Inc e.val y := by
  by_cases hyx : y = x₀
  · subst hyx
    exact hx₀
  · obtain ⟨e, w, h, -⟩ := (mem_vertexSet_componentOver.mp hy).symm.exists_isLink_ne hyx
    obtain ⟨⟨he, hN⟩, h⟩ := h
    exact ⟨⟨e, he⟩, hN, h.inc_left⟩

variable (φ N) in
/-- The restriction of `φ` to the component of `x₀` above `N`, as a homomorphism to the
subgraph of the target formed by `N`. -/
def componentOverHom (hx₀ : ∃ e : E(G), (φ.edgeMap e).val ∈ N ∧ G.Inc e.val x₀) :
    (φ.componentOver N x₀).Hom (T.edgeInduce N) where
  vertexMap y := ⟨(φ.vertexMap ⟨y.val, mem_vertexSet_of_mem_componentOver y.prop⟩).val, by
    obtain ⟨e, he, hi⟩ := exists_inc_of_mem_componentOver hx₀ y.prop
    exact ⟨_, he, φ.map_inc (x := ⟨y.val, mem_vertexSet_of_mem_componentOver y.prop⟩) hi⟩⟩
  edgeMap e := ⟨(φ.edgeMap ⟨e.val, mem_edgeSet_of_mem_componentOver e.prop⟩).val, by
    rw [edgeSet_edgeInduce]
    obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet e.prop
    obtain ⟨⟨he, hN⟩, -⟩ := componentOver_isLink.mp h
    exact ⟨hN, (φ.edgeMap _).prop⟩⟩
  map_isLink := by
    rintro ⟨e, he⟩ ⟨x, hx⟩ ⟨y, hy⟩ h
    obtain ⟨⟨heG, hN⟩, hG, -⟩ := componentOver_isLink.mp h
    have hl := φ.map_isLink (e := ⟨e, heG⟩) (x := ⟨x, hG.left_mem⟩) (y := ⟨y, hG.right_mem⟩) hG
    exact edgeInduce_isLink.mpr ⟨hN, hl⟩

variable (φ N) in
/-- DV19, §5.4 (and §2.3): the restriction of `φ` to the component of `x₀` in the preimage of the
target edges `N`, a DT-morphism to the subgraph formed by `N`, with the same indices. Balancing
holds since every edge at a vertex of the component above an edge of `N` is in the component;
dropping edges only raises `r = 2(m(A) - 1) - ∑ (m(e) - 1)`. -/
def restrictComponent [Finite E(G)] [Finite E(T)]
    (hx₀ : ∃ e : E(G), (φ.edgeMap e).val ∈ N ∧ G.Inc e.val x₀) :
    DTMorphism (φ.componentOver N x₀) (T.edgeInduce N) :=
  have hbal : ∀ (A : V(φ.componentOver N x₀)) (s : E(T.edgeInduce N)),
      (T.edgeInduce N).Inc s.val ((φ.componentOverHom N hx₀).vertexMap A).val →
      φ.vertexIndex ⟨A.val, mem_vertexSet_of_mem_componentOver A.prop⟩ =
        ∑ᶠ (e : E(φ.componentOver N x₀)) (_ : (φ.componentOver N x₀).Inc e.val A.val ∧
          (φ.componentOverHom N hx₀).edgeMap e = s),
          φ.edgeIndex ⟨e.val, mem_edgeSet_of_mem_componentOver e.prop⟩ := by
    intro A s hs
    have hsN : s.val ∈ N := mem_of_mem_edgeSet_edgeInduce s.prop
    have hsT : s.val ∈ E(T) := edgeInduce_le.edgeSet_mono s.prop
    have hinc : T.Inc s.val
        (φ.vertexMap ⟨A.val, mem_vertexSet_of_mem_componentOver A.prop⟩).val := by
      obtain ⟨y, hy⟩ := hs
      exact ⟨y, (edgeInduce_isLink.mp hy).2⟩
    let P : β → Prop := fun b ↦ ∃ hb : b ∈ E(G), G.Inc b A.val ∧
      (φ.edgeMap ⟨b, hb⟩).val = s.val
    rw [φ.balancing _ ⟨s.val, hsT⟩ hinc]
    have h₁ : ∀ e : E(G), (∑ᶠ (_ : G.Inc e.val A.val ∧ φ.edgeMap e = ⟨s.val, hsT⟩),
        φ.edgeIndex e) = ∑ᶠ (_ : P e.val), φ.edgeIndex e := fun e ↦ by
      refine finsum_congr_Prop (propext ⟨fun ⟨h, h'⟩ ↦ ⟨e.prop, h, by rw [h']⟩,
        fun ⟨_, h, h'⟩ ↦ ⟨h, Subtype.ext h'⟩⟩) fun _ ↦ rfl
    have h₂ : ∀ e : E(φ.componentOver N x₀), (∑ᶠ (_ : (φ.componentOver N x₀).Inc e.val A.val ∧
        (φ.componentOverHom N hx₀).edgeMap e = s),
        φ.edgeIndex ⟨e.val, mem_edgeSet_of_mem_componentOver e.prop⟩) =
        ∑ᶠ (_ : P e.val), φ.edgeIndex
          (Set.inclusion (fun _ ↦ mem_edgeSet_of_mem_componentOver) e) := fun e ↦ by
      have heN : (φ.edgeMap ⟨e.val, mem_edgeSet_of_mem_componentOver e.prop⟩).val ∈ N :=
        mem_of_mem_edgeSet_edgeInduce ((φ.componentOverHom N hx₀).edgeMap e).prop
      refine finsum_congr_Prop (propext ?_) fun _ ↦ rfl
      rw [componentOver_inc_iff A.prop heN]
      refine ⟨fun ⟨h, h'⟩ ↦ ⟨mem_edgeSet_of_mem_componentOver e.prop, h, by rw [← h']; rfl⟩,
        fun ⟨_, h, h'⟩ ↦ ⟨h, Subtype.ext h'⟩⟩
    rw [finsum_congr h₁, finsum_congr h₂]
    refine (finsum_subtype_cond_eq_of_subset (fun _ ↦ mem_edgeSet_of_mem_componentOver) P
      (fun b _ ⟨hb, hi, hbs⟩ ↦ ?_) _).symm
    obtain ⟨y, hy⟩ := hi
    exact (componentOver_isLink.mpr ⟨⟨hb, hbs ▸ hsN⟩, hy, A.prop⟩).edge_mem
  { toHom := φ.componentOverHom N hx₀
    vertexIndex := fun A ↦ φ.vertexIndex ⟨A.val, mem_vertexSet_of_mem_componentOver A.prop⟩
    edgeIndex := fun e ↦ φ.edgeIndex ⟨e.val, mem_edgeSet_of_mem_componentOver e.prop⟩
    vertexIndex_pos := fun _ ↦ φ.vertexIndex_pos _
    edgeIndex_pos := fun _ ↦ φ.edgeIndex_pos _
    balancing := hbal
    rh := fun A ↦ by
      rw [rh_eq_of_balancing _ _ _ hbal A]
      have hr := φ.r_nonneg ⟨A.val, mem_vertexSet_of_mem_componentOver A.prop⟩
      rw [r, rh_eq_of_balancing_of_finite φ.toHom φ.vertexIndex φ.edgeIndex φ.balancing _
        (φ.finite_incidenceSet_vertexMap _)] at hr
      let g : E(G) → ℤ := fun e ↦ (φ.edgeIndex e : ℤ) - 1
      have h₁ := finsum_subtype_cond_eq_of_subset (fun _ ↦ mem_edgeSet_of_mem_componentOver)
        (fun b ↦ (φ.componentOver N x₀).Inc b A.val) (fun b _ h ↦ h.edge_mem) g
      have h₂ := finsum_cond_le_finsum_cond
        (p := fun e : E(G) ↦ (φ.componentOver N x₀).Inc e.val A.val)
        (q := fun e : E(G) ↦ G.Inc e.val A.val) g
        (fun e ⟨y, h⟩ ↦ ⟨y, (componentOver_isLink.mp h).2.1⟩)
        (fun e _ ↦ by simp only [g, sub_nonneg, Nat.one_le_cast]; exact φ.edgeIndex_pos e)
        (Set.toFinite _)
      change 0 ≤ 2 * ((φ.vertexIndex ⟨A.val, _⟩ : ℤ) - 1) -
        ∑ᶠ (e : E(φ.componentOver N x₀)) (_ : (φ.componentOver N x₀).Inc e.val A.val),
          g (Set.inclusion (fun _ ↦ mem_edgeSet_of_mem_componentOver) e)
      rw [h₁]
      linarith }

/-- The restriction to a component has degree at most `deg φ`, when the subgraph formed by `N`
is connected: its fibres are parts of those of `φ`. -/
theorem exists_hasDegree_restrictComponent [Finite V(G)] [Finite E(G)] [Finite E(T)]
    (hN : (T.edgeInduce N).Connected)
    (hx₀ : ∃ e : E(G), (φ.edgeMap e).val ∈ N ∧ G.Inc e.val x₀) {d : ℕ} (hd : φ.HasDegree d) :
    ∃ k ≤ d, (φ.restrictComponent N hx₀).HasDegree k := by
  have hx₀G : x₀ ∈ V(G) := by
    obtain ⟨e, -, he⟩ := hx₀
    exact he.vertex_mem
  have hx₀' : x₀ ∈ V(φ.componentOver N x₀) := Reachable.refl hx₀G
  set w₀ := (φ.restrictComponent N hx₀).vertexMap ⟨x₀, hx₀'⟩
  refine ⟨(φ.restrictComponent N hx₀).degreeAt w₀, ?_,
    fun w ↦ (φ.restrictComponent N hx₀).degreeAt_eq_degreeAt hN w w₀⟩
  rw [← hd (φ.vertexMap ⟨x₀, hx₀G⟩), degreeAt, degreeAt]
  let P : α → Prop := fun a ↦ a ∈ V(φ.componentOver N x₀) ∧
    ∃ ha : a ∈ V(G), φ.vertexMap ⟨a, ha⟩ = φ.vertexMap ⟨x₀, hx₀G⟩
  have h₁ : ∀ A : V(φ.componentOver N x₀), (∑ᶠ (_ : (φ.restrictComponent N hx₀).vertexMap A = w₀),
      (φ.restrictComponent N hx₀).vertexIndex A) = ∑ᶠ (_ : P A.val),
        φ.vertexIndex (Set.inclusion (fun _ ↦ mem_vertexSet_of_mem_componentOver) A) :=
    fun A ↦ finsum_congr_Prop (propext ⟨fun h ↦ ⟨A.prop,
      mem_vertexSet_of_mem_componentOver A.prop, by
        have := congrArg Subtype.val h
        exact Subtype.ext this⟩,
      fun ⟨_, _, h⟩ ↦ by
        have := congrArg Subtype.val h
        exact Subtype.ext this⟩) fun _ ↦ rfl
  rw [finsum_congr h₁, finsum_subtype_cond_eq_of_subset
    (fun _ ↦ mem_vertexSet_of_mem_componentOver) P (fun _ _ h ↦ h.1)]
  exact finsum_cond_le_finsum_cond _ (fun A ⟨_, _, h⟩ ↦ h) (fun _ _ ↦ Nat.zero_le _)
    (Set.toFinite _)

end DTMorphism

end DV19
