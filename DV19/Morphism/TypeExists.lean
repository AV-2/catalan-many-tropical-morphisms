/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Morphism.Local
public import DV19.ForMathlib.Finsum
public import DV19.ForMathlib.LinearAlgebra.RankCols
public import DV19.ForMathlib.Graph.HomReachable
public import DV19.ForMathlib.Graph.DeleteVertex
public import DV19.Background.ChainContract
public import DV19.Background.DanglingCount

/-!
# The combinatorial type of a DT-morphism to a tree

DV19, §2.3 and Def. 22, as the proof of Corollary 30 uses them: "Let `φ̂ : Ĝ → Ĝ'` be a
combinatorial type of DT-morphisms that is equivalent under tropical modification to `φ`". For a
DT-morphism `φ : G → T` of degree `d` from a connected graph of genus at least 2 to a tree, there
is a combinatorial type `φ̂ : Ĝ → T̂` (Def. 22) to a tree, with `Ĝ` connected of the same genus,
a cone of sources of the same dimension, and degree at most `d`
(`DV19.DTMorphism.exists_isCombinatorialType`).

The proof is an induction on the number of edges of the target, with two moves.
* The deletion of dangling fibres (§2.3): `Ĝ'` is the subgraph of the edges with non-dangling
  fibres and `Ĝ` the component of a core vertex in the preimage
  (`DV19.DTMorphism.restrictCore`). The core `G̃` does not change, so `H` does not, and the
  columns of `A_φ` that are dropped are zero.
* At a divalent vertex `v` of the target with change `0` and edges `t₁`, `t₂`, every vertex above
  `v` is divalent, with one edge above each `tᵢ`, of its own index. Contracting `t₂` and the edges
  `F` above it gives a DT-morphism `G / F → T / t₂` of the same degree
  (`DV19.DTMorphism.ZeroChange.morphism`). The chains lose their edges in `F`
  (`DV19.chain_contract`), and `A_φ` has equal columns at `t₁` and `t₂` (Lemma 25).

## Main definitions

* `DV19.DTMorphism.nonDanglingEdges`, `DV19.DTMorphism.nonDanglingTarget` (§2.3),
  `DV19.DTMorphism.coreComponent`, `DV19.DTMorphism.restrictCore`.
* `DV19.DTMorphism.ZeroChange`, `DV19.DTMorphism.ZeroChange.morphism`.

## Main statements

* `DV19.DTMorphism.exists_isCombinatorialType`.
-/

@[expose] public section

open Graph

/-- The combinatorial type of `G` depends only on `G̃`. -/
theorem DV19.combinatorialType_congr {α β : Type*} {G₁ G₂ : Graph α β}
    (h : G₁.deleteDangling = G₂.deleteDangling) :
    DV19.combinatorialType G₁ = DV19.combinatorialType G₂ := by
  have hs : DV19.ChainStep G₁ = DV19.ChainStep G₂ := by
    unfold DV19.ChainStep
    rw [h]
  have he : DV19.essentialVertices G₁ = DV19.essentialVertices G₂ := by
    unfold DV19.essentialVertices
    rw [h]
  have hc : DV19.chain G₁ = DV19.chain G₂ := by
    unfold DV19.chain
    rw [h, hs]
  have hce : DV19.chainEnds G₁ = DV19.chainEnds G₂ := by
    unfold DV19.chainEnds
    rw [he, h]
  refine Graph.ext (by simp [DV19.vertexSet_combinatorialType, he]) fun e x y ↦ ?_
  simp only [DV19.combinatorialType_isLink, he, hc, hce, h]

namespace DV19.DTMorphism

open Finset in
open scoped Classical in
/-- DV19, proof of Lemma 13, before the RH-condition: for a homomorphism with indices that satisfy
the balancing condition, `(val A - 2) - (val φ(A) - 2) m(A) = 2 (m(A) - 1) - ∑_{e ∋ A} (m(e) - 1)`,
when the target has finitely many edges at `φ(A)`. Used to check the RH-condition of a new
DT-morphism from its indices. -/
theorem rh_eq_of_balancing_of_finite {α β α' β' : Type*} {G : Graph α β} {T : Graph α' β'}
    [G.Loopless] [T.Loopless] [Finite E(G)] (f : G.Hom T) (vi : V(G) → ℕ) (ei : E(G) → ℕ)
    (hbal : ∀ (A : V(G)) (e' : E(T)), T.Inc e'.val (f.vertexMap A).val →
      vi A = ∑ᶠ (e : E(G)) (_ : G.Inc e.val A.val ∧ f.edgeMap e = e'), ei e) (A : V(G))
    (hfin : (T.incidenceSet (f.vertexMap A).val).Finite) :
    ((G.degree A.val : ℤ) - 2) - ((T.degree (f.vertexMap A).val : ℤ) - 2) * vi A =
      2 * ((vi A : ℤ) - 1) - ∑ᶠ (e : E(G)) (_ : G.Inc e.val A.val), ((ei e : ℤ) - 1) := by
  have := Fintype.ofFinite E(G)
  have hsum : ∑ e ∈ {e : E(G) | G.Inc e.val A.val}, ei e =
      hfin.toFinset.card * vi A := by
    rw [← sum_fiberwise_of_maps_to (g := fun e ↦ (f.edgeMap e).val) (t := hfin.toFinset)
      (fun e he ↦ by
        simp only [mem_filter, mem_univ, true_and] at he
        exact hfin.mem_toFinset.mpr (f.map_inc he)), ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun e' he' ↦ ?_
    have hinc : T.Inc e' (f.vertexMap A).val := hfin.mem_toFinset.mp he'
    rw [hbal A ⟨e', hinc.edge_mem⟩ hinc, finsum_cond_eq_sum_of_cond_iff _
      (t := {e : E(G) | G.Inc e.val A.val ∧ f.edgeMap e = ⟨e', hinc.edge_mem⟩}) (by simp),
      filter_filter]
    refine sum_congr (Finset.filter_congr fun e _ ↦ ?_) fun _ _ ↦ rfl
    exact and_congr_right fun _ ↦ ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  have hdeg : (T.degree (f.vertexMap A).val : ℤ) = hfin.toFinset.card := by
    rw [degree_eq_incidenceCount, incidenceCount_def, Set.ncard_eq_toFinset_card _ hfin]
  rw [finsum_cond_eq_sum_of_cond_iff _ (t := {e : E(G) | G.Inc e.val A.val}) (by simp),
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_sum,
    hsum, ← incidenceCount_eq_card_filter, ← degree_eq_incidenceCount, hdeg]
  push_cast
  ring

/-- `DV19.DTMorphism.rh_eq_of_balancing_of_finite` for a target with finitely many edges. -/
theorem rh_eq_of_balancing {α β α' β' : Type*} {G : Graph α β} {T : Graph α' β'}
    [G.Loopless] [T.Loopless] [Finite E(G)] [Finite E(T)] (f : G.Hom T) (vi : V(G) → ℕ)
    (ei : E(G) → ℕ)
    (hbal : ∀ (A : V(G)) (e' : E(T)), T.Inc e'.val (f.vertexMap A).val →
      vi A = ∑ᶠ (e : E(G)) (_ : G.Inc e.val A.val ∧ f.edgeMap e = e'), ei e) (A : V(G)) :
    ((G.degree A.val : ℤ) - 2) - ((T.degree (f.vertexMap A).val : ℤ) - 2) * vi A =
      2 * ((vi A : ℤ) - 1) - ∑ᶠ (e : E(G)) (_ : G.Inc e.val A.val), ((ei e : ℤ) - 1) :=
  rh_eq_of_balancing_of_finite f vi ei hbal A ((Set.toFinite E(T)).subset fun _ h ↦ h.edge_mem)

universe u v u' v'

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'} {G : Graph α β}
  {T : Graph α' β'} [G.Loopless] [T.Loopless] (φ : DTMorphism G T)

section Deletion

/-- DV19, §2.3. The edges of the target whose fibres are not dangling: `E(G') \ D`. -/
def nonDanglingEdges : Set β' :=
  {t | ∃ ht : t ∈ E(T), ¬ φ.IsDanglingEdgeFibre ⟨t, ht⟩}

/-- DV19, §2.3. "Consider the subgraph `Ĝ'` of `G'` induced by `E(G') \ D`": the edges with
non-dangling fibres and their ends. (Mathlib's `Graph.restrict` keeps every vertex; we keep the
ends only, with `Graph.induce`.) -/
def nonDanglingTarget : Graph α' β' :=
  (T.restrict φ.nonDanglingEdges).induce {v | ∃ t ∈ φ.nonDanglingEdges, T.Inc t v}

/-- The edges of `G` above edges with non-dangling fibres. -/
def edgesAboveNonDangling : Set β :=
  {e | ∃ he : e ∈ E(G), (φ.edgeMap ⟨e, he⟩).val ∈ φ.nonDanglingEdges}

/-- The connected component of `x₀` in the preimage of `Ĝ'`: the vertices of `G` joined to `x₀`
by edges above `Ĝ'`, and those edges. -/
def coreComponent (x₀ : α) : Graph α β :=
  (G.restrict φ.edgesAboveNonDangling).induce
    {y | (G.restrict φ.edgesAboveNonDangling).Reachable x₀ y}

variable {φ}

/-- The image of a non-dangling edge of `G` has a non-dangling fibre. -/
theorem mem_nonDanglingEdges_of_not_isDanglingEdge {e : E(G)} (he : ¬ G.IsDanglingEdge e.val) :
    (φ.edgeMap e).val ∈ φ.nonDanglingEdges :=
  ⟨(φ.edgeMap e).prop, fun h ↦ he (h e rfl)⟩

/-- The edges of `Ĝ'` are the edges with non-dangling fibres. -/
theorem edgeSet_nonDanglingTarget : E(φ.nonDanglingTarget) = φ.nonDanglingEdges := by
  ext t
  simp only [nonDanglingTarget, edgeSet_induce, restrict_isLink, Set.mem_ofPred_eq]
  refine ⟨fun ⟨_, _, ⟨ht, _⟩, _⟩ ↦ ht, fun ht ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet ht.1
  exact ⟨a, b, ⟨ht, hab⟩, ⟨t, ht, hab.inc_left⟩, ⟨t, ht, hab.inc_right⟩⟩

/-- `Ĝ'` is a subgraph of the target. -/
theorem nonDanglingTarget_le : φ.nonDanglingTarget ≤ T := by
  refine (induce_le (G := T.restrict φ.nonDanglingEdges)
    (X := {v | ∃ t ∈ φ.nonDanglingEdges, T.Inc t v}) ?_).trans restrict_le
  rintro v ⟨t, -, ht⟩
  exact ht.vertex_mem

variable {x₀ : α}

/-- The edges of the component of `x₀`: edges above `Ĝ'` at a vertex joined to `x₀`. -/
theorem coreComponent_isLink {e : β} {x y : α} :
    (φ.coreComponent x₀).IsLink e x y ↔ e ∈ φ.edgesAboveNonDangling ∧ G.IsLink e x y ∧
      (G.restrict φ.edgesAboveNonDangling).Reachable x₀ x := by
  simp only [coreComponent, induce_isLink, restrict_isLink, Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨he, h⟩, hx, _⟩ ↦ ⟨he, h, hx⟩, fun ⟨he, h, hx⟩ ↦ ⟨⟨he, h⟩, hx, ?_⟩⟩
  exact hx.trans (show (G.restrict φ.edgesAboveNonDangling).IsLink e x y from ⟨he, h⟩).reachable

/-- The component of `x₀` is a subgraph of `G`. -/
theorem coreComponent_le : φ.coreComponent x₀ ≤ G :=
  (induce_le (G := G.restrict φ.edgesAboveNonDangling)
    (X := {y | (G.restrict φ.edgesAboveNonDangling).Reachable x₀ y})
    fun _ h ↦ Reachable.right_mem h).trans restrict_le

/-- The vertices of the component of `x₀` are those joined to `x₀` by edges above `Ĝ'`. -/
theorem mem_vertexSet_coreComponent {y : α} :
    y ∈ V(φ.coreComponent x₀) ↔ (G.restrict φ.edgesAboveNonDangling).Reachable x₀ y :=
  Iff.rfl

/-- The component of `x₀` is connected. -/
theorem connected_coreComponent (hx₀ : x₀ ∈ V(G)) : (φ.coreComponent x₀).Connected := by
  refine connected_iff_forall_reachable.mpr ⟨⟨x₀, Reachable.refl hx₀⟩, fun u w hu hw ↦ ?_⟩
  exact (Reachable.induce_setOf_reachable hu).symm.trans (Reachable.induce_setOf_reachable hw)

/-- The component of `x₀` is loopless, as a subgraph of `G`. -/
instance : (φ.coreComponent x₀).Loopless := Loopless.anti coreComponent_le

/-- The component of `x₀` has finitely many edges. -/
instance [Finite E(G)] : Finite E(φ.coreComponent x₀) :=
  Finite.Set.subset E(G) coreComponent_le.edgeSet_mono

/-- The component of `x₀` has finitely many vertices. -/
instance [Finite V(G)] : Finite V(φ.coreComponent x₀) :=
  Finite.Set.subset V(G) coreComponent_le.vertexSet_mono

/-- `Ĝ'` has finitely many edges. -/
instance [Finite E(T)] : Finite E(φ.nonDanglingTarget) :=
  Finite.Set.subset E(T) nonDanglingTarget_le.edgeSet_mono

/-- Every edge of the target at `φ(A)` is the image of an edge at `A` (balancing), so there are
finitely many when `G` has finitely many edges. -/
theorem finite_incidenceSet_vertexMap [Finite E(G)] (A : V(G)) :
    (T.incidenceSet (φ.vertexMap A).val).Finite := by
  classical
  have := Fintype.ofFinite E(G)
  refine (Set.finite_range fun e : E(G) ↦ (φ.edgeMap e).val).subset fun t ht ↦ ?_
  have hinc : T.Inc t (φ.vertexMap A).val := ht
  have hsum := φ.sum_edgeIndex_filter A (e' := ⟨t, hinc.edge_mem⟩) hinc
  obtain ⟨e, he⟩ : ({e : E(G) | G.Inc e.val A.val ∧ φ.edgeMap e = ⟨t, hinc.edge_mem⟩} :
      Finset E(G)).Nonempty := by
    refine Finset.nonempty_of_sum_ne_zero (f := φ.edgeIndex) ?_
    rw [hsum]
    exact (φ.vertexIndex_pos A).ne'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
  exact ⟨e, congrArg Subtype.val he.2⟩

/-- `Ĝ'` has finitely many edges when `G` has: each has an edge of `G` above it. -/
instance [Finite E(G)] : Finite E(φ.nonDanglingTarget) := by
  refine Finite.Set.subset (Set.range fun e : E(G) ↦ (φ.edgeMap e).val) fun t ht ↦ ?_
  rw [edgeSet_nonDanglingTarget] at ht
  obtain ⟨ht', hnd⟩ := ht
  simp only [IsDanglingEdgeFibre, not_forall] at hnd
  obtain ⟨e, he, -⟩ := hnd
  exact ⟨e, congrArg Subtype.val he⟩

/-- `Ĝ'` is loopless, as a subgraph of the target. -/
instance : φ.nonDanglingTarget.Loopless := Loopless.anti nonDanglingTarget_le

/-- A vertex of the component of `x₀` is a vertex of `G`. -/
theorem mem_vertexSet_of_mem_coreComponent {y : α} (hy : y ∈ V(φ.coreComponent x₀)) :
    y ∈ V(G) :=
  coreComponent_le.vertexSet_mono hy

/-- An edge of the component of `x₀` is an edge of `G`. -/
theorem mem_edgeSet_of_mem_coreComponent {e : β} (he : e ∈ E(φ.coreComponent x₀)) :
    e ∈ E(G) :=
  coreComponent_le.edgeSet_mono he

/-- An edge of `G` above an edge with non-dangling fibre, at a vertex of the component, is an edge
of the component. -/
theorem coreComponent_isLink_of_isLink {e : β} {x y : α} (hx : x ∈ V(φ.coreComponent x₀))
    (he : e ∈ φ.edgesAboveNonDangling) (h : G.IsLink e x y) :
    (φ.coreComponent x₀).IsLink e x y :=
  coreComponent_isLink.mpr ⟨he, h, hx⟩

/-- At a vertex of the component, an edge above `Ĝ'` meets the vertex in the component exactly
when it does in `G`. -/
theorem coreComponent_inc_iff {e : E(G)} {x : α} (hx : x ∈ V(φ.coreComponent x₀))
    (he : (φ.edgeMap e).val ∈ φ.nonDanglingEdges) :
    (φ.coreComponent x₀).Inc e.val x ↔ G.Inc e.val x :=
  ⟨fun ⟨y, h⟩ ↦ ⟨y, (coreComponent_isLink.mp h).2.1⟩,
    fun ⟨y, h⟩ ↦ ⟨y, coreComponent_isLink_of_isLink hx ⟨e.prop, he⟩ h⟩⟩

/-- Every vertex of the component of a core vertex `x₀` meets an edge above an edge with
non-dangling fibre. -/
theorem exists_inc_of_mem_coreComponent (hx₀ : x₀ ∈ V(G.deleteDangling)) {y : α}
    (hy : y ∈ V(φ.coreComponent x₀)) :
    ∃ e : E(G), (φ.edgeMap e).val ∈ φ.nonDanglingEdges ∧ G.Inc e.val y := by
  by_cases hyx : y = x₀
  · subst hyx
    rw [vertexSet_deleteDangling] at hx₀
    have : ∃ e, G.Inc e y ∧ ¬ G.IsDanglingEdge e := by
      by_contra hc
      push Not at hc
      exact hx₀.2 ⟨hx₀.1, hc⟩
    obtain ⟨e, he, hnd⟩ := this
    exact ⟨⟨e, he.edge_mem⟩, mem_nonDanglingEdges_of_not_isDanglingEdge hnd, he⟩
  · obtain ⟨e, w, h, -⟩ := (mem_vertexSet_coreComponent.mp hy).symm.exists_isLink_ne hyx
    obtain ⟨⟨he, hN⟩, h⟩ := h
    exact ⟨⟨e, he⟩, hN, h.inc_left⟩

/-- The restriction of `φ` to the component of a core vertex, as a homomorphism to `Ĝ'`. -/
def coreComponentHom (φ : DTMorphism G T) (hx₀ : x₀ ∈ V(G.deleteDangling)) :
    (φ.coreComponent x₀).Hom φ.nonDanglingTarget where
  vertexMap y := ⟨(φ.vertexMap ⟨y.val, mem_vertexSet_of_mem_coreComponent y.prop⟩).val, by
    obtain ⟨e, he, hi⟩ := exists_inc_of_mem_coreComponent hx₀ y.prop
    exact ⟨_, he, φ.map_inc (x := ⟨y.val, mem_vertexSet_of_mem_coreComponent y.prop⟩) hi⟩⟩
  edgeMap e := ⟨(φ.edgeMap ⟨e.val, mem_edgeSet_of_mem_coreComponent e.prop⟩).val, by
    rw [edgeSet_nonDanglingTarget]
    obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet e.prop
    obtain ⟨⟨he, hN⟩, -⟩ := coreComponent_isLink.mp h
    exact hN⟩
  map_isLink := by
    rintro ⟨e, he⟩ ⟨x, hx⟩ ⟨y, hy⟩ h
    obtain ⟨⟨heG, hN⟩, hG, -⟩ := coreComponent_isLink.mp h
    have hl := φ.map_isLink (e := ⟨e, heG⟩) (x := ⟨x, hG.left_mem⟩) (y := ⟨y, hG.right_mem⟩) hG
    exact ⟨⟨hN, hl⟩, ⟨_, hN, hl.inc_left⟩, ⟨_, hN, hl.inc_right⟩⟩

/-- DV19, §2.3: the deletion of dangling fibres `φ̂ : Ĝ → Ĝ'`, the restriction of `φ` to the
component of a core vertex `x₀`, with the same indices. -/
def restrictCore (φ : DTMorphism G T) [Finite E(G)] (hx₀ : x₀ ∈ V(G.deleteDangling)) :
    DTMorphism (φ.coreComponent x₀) φ.nonDanglingTarget :=
  have hbal : ∀ (A : V(φ.coreComponent x₀)) (s : E(φ.nonDanglingTarget)),
      φ.nonDanglingTarget.Inc s.val ((φ.coreComponentHom hx₀).vertexMap A).val →
      φ.vertexIndex ⟨A.val, mem_vertexSet_of_mem_coreComponent A.prop⟩ =
        ∑ᶠ (e : E(φ.coreComponent x₀)) (_ : (φ.coreComponent x₀).Inc e.val A.val ∧
          (φ.coreComponentHom hx₀).edgeMap e = s),
          φ.edgeIndex ⟨e.val, mem_edgeSet_of_mem_coreComponent e.prop⟩ := by
    intro A s hs
    have hsN : s.val ∈ φ.nonDanglingEdges := (edgeSet_nonDanglingTarget (φ := φ)) ▸ s.prop
    have hsT : s.val ∈ E(T) := hsN.1
    have hinc : T.Inc s.val
        (φ.vertexMap ⟨A.val, mem_vertexSet_of_mem_coreComponent A.prop⟩).val := by
      obtain ⟨y, hy⟩ := hs
      exact ⟨y, hy.1.2⟩
    let P : β → Prop := fun b ↦ ∃ hb : b ∈ E(G), G.Inc b A.val ∧
      (φ.edgeMap ⟨b, hb⟩).val = s.val
    rw [φ.balancing _ ⟨s.val, hsT⟩ hinc]
    have h₁ : ∀ e : E(G), (∑ᶠ (_ : G.Inc e.val A.val ∧ φ.edgeMap e = ⟨s.val, hsT⟩),
        φ.edgeIndex e) = ∑ᶠ (_ : P e.val), φ.edgeIndex e := fun e ↦ by
      refine finsum_congr_Prop (propext ⟨fun ⟨h, h'⟩ ↦ ⟨e.prop, h, by rw [h']⟩,
        fun ⟨_, h, h'⟩ ↦ ⟨h, Subtype.ext h'⟩⟩) fun _ ↦ rfl
    have h₂ : ∀ e : E(φ.coreComponent x₀), (∑ᶠ (_ : (φ.coreComponent x₀).Inc e.val A.val ∧
        (φ.coreComponentHom hx₀).edgeMap e = s),
        φ.edgeIndex ⟨e.val, mem_edgeSet_of_mem_coreComponent e.prop⟩) =
        ∑ᶠ (_ : P e.val), φ.edgeIndex
          (Set.inclusion (fun _ ↦ mem_edgeSet_of_mem_coreComponent) e) := fun e ↦ by
      have heN : (φ.edgeMap ⟨e.val, mem_edgeSet_of_mem_coreComponent e.prop⟩).val ∈
          φ.nonDanglingEdges := by
        exact (Set.ext_iff.mp (edgeSet_nonDanglingTarget (φ := φ)) _).mp
          ((φ.coreComponentHom hx₀).edgeMap e).prop
      refine finsum_congr_Prop (propext ?_) fun _ ↦ rfl
      rw [coreComponent_inc_iff A.prop heN]
      refine ⟨fun ⟨h, h'⟩ ↦ ⟨mem_edgeSet_of_mem_coreComponent e.prop, h, by rw [← h']; rfl⟩,
        fun ⟨_, h, h'⟩ ↦ ⟨h, Subtype.ext h'⟩⟩
    rw [finsum_congr h₁, finsum_congr h₂]
    refine (finsum_subtype_cond_eq_of_subset (fun _ ↦ mem_edgeSet_of_mem_coreComponent) P
      (fun b _ ⟨hb, hi, hbs⟩ ↦ ?_) _).symm
    obtain ⟨y, hy⟩ := hi
    exact (coreComponent_isLink_of_isLink A.prop ⟨hb, hbs ▸ hsN⟩ hy).edge_mem
  { toHom := φ.coreComponentHom hx₀
    vertexIndex := fun A ↦ φ.vertexIndex ⟨A.val, mem_vertexSet_of_mem_coreComponent A.prop⟩
    edgeIndex := fun e ↦ φ.edgeIndex ⟨e.val, mem_edgeSet_of_mem_coreComponent e.prop⟩
    vertexIndex_pos := fun _ ↦ φ.vertexIndex_pos _
    edgeIndex_pos := fun _ ↦ φ.edgeIndex_pos _
    balancing := hbal
    rh := fun A ↦ by
      rw [rh_eq_of_balancing _ _ _ hbal A]
      have hr := φ.r_nonneg ⟨A.val, mem_vertexSet_of_mem_coreComponent A.prop⟩
      rw [r, rh_eq_of_balancing_of_finite φ.toHom φ.vertexIndex φ.edgeIndex φ.balancing _
        (φ.finite_incidenceSet_vertexMap _)] at hr
      let g : E(G) → ℤ := fun e ↦ (φ.edgeIndex e : ℤ) - 1
      have h₁ := finsum_subtype_cond_eq_of_subset (fun _ ↦ mem_edgeSet_of_mem_coreComponent)
        (fun b ↦ (φ.coreComponent x₀).Inc b A.val) (fun b _ h ↦ h.edge_mem) g
      have h₂ := finsum_cond_le_finsum_cond
        (p := fun e : E(G) ↦ (φ.coreComponent x₀).Inc e.val A.val)
        (q := fun e : E(G) ↦ G.Inc e.val A.val) g
        (fun e ⟨y, h⟩ ↦ ⟨y, (coreComponent_isLink.mp h).2.1⟩)
        (fun e _ ↦ by simp only [g, sub_nonneg, Nat.one_le_cast]; exact φ.edgeIndex_pos e)
        (Set.toFinite _)
      change 0 ≤ 2 * ((φ.vertexIndex ⟨A.val, _⟩ : ℤ) - 1) -
        ∑ᶠ (e : E(φ.coreComponent x₀)) (_ : (φ.coreComponent x₀).Inc e.val A.val),
          g (Set.inclusion (fun _ ↦ mem_edgeSet_of_mem_coreComponent) e)
      rw [h₁]
      linarith }

/-- The core of `G` lies in the preimage of `Ĝ'`. -/
theorem deleteDangling_le_restrict :
    G.deleteDangling ≤ G.restrict φ.edgesAboveNonDangling where
  vertexSet_mono := fun x hx ↦ (vertexSet_deleteDangling (G := G) ▸ hx).1
  isLink_mono := fun e x y h ↦ by
    obtain ⟨h, hnd, -, -⟩ := deleteDangling_isLink.mp h
    exact ⟨⟨h.edge_mem, mem_nonDanglingEdges_of_not_isDanglingEdge (e := ⟨e, h.edge_mem⟩) hnd⟩,
      h⟩

/-- The core of `G` lies in the component of a core vertex. -/
theorem deleteDangling_le_coreComponent [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    (hg : 1 ≤ G.genus) (hx₀ : x₀ ∈ V(G.deleteDangling)) :
    G.deleteDangling ≤ φ.coreComponent x₀ where
  vertexSet_mono := fun z hz ↦ ((connected_deleteDangling hG hg).reachable hx₀ hz).mono
    deleteDangling_le_restrict
  isLink_mono := fun e x y h ↦ by
    have hP := deleteDangling_le_restrict (φ := φ) |>.isLink_mono h
    exact coreComponent_isLink.mpr ⟨hP.1, hP.2,
      ((connected_deleteDangling hG hg).reachable hx₀ h.left_mem).mono deleteDangling_le_restrict⟩

/-- Deleting the dangling fibres keeps the core: `Ĝ` and `G` have the same `G̃`. -/
theorem deleteDangling_coreComponent [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    (hg : 1 ≤ G.genus) (hx₀ : x₀ ∈ V(G.deleteDangling)) :
    (φ.coreComponent x₀).deleteDangling = G.deleteDangling ∧
      1 ≤ (φ.coreComponent x₀).genus := by
  have hG₀ := connected_coreComponent (φ := φ) (vertexSet_deleteDangling (G := G) ▸ hx₀).1
  have hK₀ := deleteDangling_le_coreComponent (φ := φ) hG (by omega) hx₀
  have hgK := genus_deleteDangling hG (by omega)
  have hg₀ : 1 ≤ (φ.coreComponent x₀).genus := by
    by_contra hlt
    have h0 : (φ.coreComponent x₀).genus = 0 := by
      have := hG₀.genus_nonneg
      omega
    have hT₀ := (isTree_iff_connected_and_genus_eq_zero _).mpr ⟨hG₀, h0⟩
    have hKT : G.deleteDangling.IsTree := ⟨connected_deleteDangling hG (by omega), hT₀.2.anti hK₀⟩
    have : Finite V(G.deleteDangling) :=
      Finite.Set.subset V(G) deleteDangling_le.vertexSet_mono
    have : Finite E(G.deleteDangling) :=
      Finite.Set.subset E(G) deleteDangling_le.edgeSet_mono
    have := ((isTree_iff_connected_and_genus_eq_zero _).mp hKT).2
    omega
  refine ⟨le_antisymm ?_ (le_deleteDangling hG₀ hK₀ fun x hx ↦ two_le_degree_deleteDangling hG hx),
    hg₀⟩
  exact le_deleteDangling hG (deleteDangling_le.trans coreComponent_le)
    fun x hx ↦ two_le_degree_deleteDangling hG₀ hx

/-- Deleting the dangling fibres keeps the genus. -/
theorem genus_coreComponent [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    (hg : 1 ≤ G.genus) (hx₀ : x₀ ∈ V(G.deleteDangling)) :
    (φ.coreComponent x₀).genus = G.genus := by
  obtain ⟨h, hg₀⟩ := deleteDangling_coreComponent (φ := φ) hG hg hx₀
  have hG₀ := connected_coreComponent (φ := φ) (vertexSet_deleteDangling (G := G) ▸ hx₀).1
  rw [← genus_deleteDangling hG₀ hg₀, h, genus_deleteDangling hG (by omega)]

/-- The ends of a non-dangling edge of `G` lie in the component of a core vertex. -/
theorem mem_vertexSet_coreComponent_of_isLink [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    (hg : 1 ≤ G.genus) (hx₀ : x₀ ∈ V(G.deleteDangling)) {e : β} {x y : α} (h : G.IsLink e x y)
    (he : ¬ G.IsDanglingEdge e) : x ∈ V(φ.coreComponent x₀) := by
  refine (deleteDangling_le_coreComponent (φ := φ) hG hg hx₀).vertexSet_mono ?_
  rw [vertexSet_deleteDangling]
  exact ⟨h.left_mem, fun hd ↦ he (hd.2 e h.inc_left)⟩

/-- `Ĝ'` is connected: it is the image of the connected graph `Ĝ`. -/
theorem connected_nonDanglingTarget [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    (hg : 1 ≤ G.genus) (hx₀ : x₀ ∈ V(G.deleteDangling)) : φ.nonDanglingTarget.Connected := by
  have hx₀G : x₀ ∈ V(G) := (vertexSet_deleteDangling (G := G) ▸ hx₀).1
  have hG₀ := connected_coreComponent (φ := φ) hx₀G
  have hx₀' : x₀ ∈ V(φ.coreComponent x₀) := Reachable.refl hx₀G
  set f := φ.coreComponentHom hx₀
  have key : ∀ a ∈ V(φ.nonDanglingTarget), φ.nonDanglingTarget.Reachable
      (f.vertexMap ⟨x₀, hx₀'⟩).val a := by
    rintro a ⟨s, ⟨hs, hnd⟩, hsa⟩
    simp only [IsDanglingEdgeFibre, not_forall] at hnd
    obtain ⟨e, hes, hnde⟩ := hnd
    obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet e.prop
    have hl := φ.map_isLink (e := e) (x := ⟨x, hxy.left_mem⟩) (y := ⟨y, hxy.right_mem⟩) hxy
    rw [hes] at hl
    have hx := mem_vertexSet_coreComponent_of_isLink (φ := φ) hG hg hx₀ hxy hnde
    have hy := mem_vertexSet_coreComponent_of_isLink (φ := φ) hG hg hx₀ hxy.symm hnde
    rcases hsa.eq_or_eq_of_isLink hl with rfl | rfl
    · exact f.reachable (x := ⟨x₀, hx₀'⟩) (y := ⟨x, hx⟩) (hG₀.reachable hx₀' hx)
    · exact f.reachable (x := ⟨x₀, hx₀'⟩) (y := ⟨y, hy⟩) (hG₀.reachable hx₀' hy)
  exact connected_iff_forall_reachable.mpr ⟨⟨_, (f.vertexMap ⟨x₀, hx₀'⟩).prop⟩,
    fun a b ha hb ↦ (key a ha).symm.trans (key b hb)⟩

/-- `Ĝ'` is a tree: it is a subgraph of the tree `T`, and the image of the connected graph `Ĝ`. -/
theorem isTree_nonDanglingTarget [Finite V(G)] [Finite E(G)] [Finite E(T)] (hG : G.Connected)
    (hg : 1 ≤ G.genus) (hT : T.IsTree) (hx₀ : x₀ ∈ V(G.deleteDangling)) :
    φ.nonDanglingTarget.IsTree :=
  ⟨connected_nonDanglingTarget hG hg hx₀, hT.2.anti nonDanglingTarget_le⟩

/-- Deleting the dangling fibres keeps the cone: `A_φ̂` is `A_φ` without the zero columns of the
dangling fibres. -/
theorem dimCone_restrictCore [Finite V(G)] [Finite E(G)] [Fintype E(T)]
    [Fintype E(φ.nonDanglingTarget)] (hG : G.Connected) (hg : 2 ≤ G.genus)
    (hx₀ : x₀ ∈ V(G.deleteDangling)) : (φ.restrictCore hx₀).dimCone = φ.dimCone := by
  rw [finrank_span_cone_eq_rank, finrank_span_cone_eq_rank]
  have hH := combinatorialType_congr (deleteDangling_coreComponent (φ := φ) hG (by omega) hx₀).1
  let eq : E(combinatorialType (φ.coreComponent x₀)) ≃ E(combinatorialType G) :=
    Equiv.subtypeEquivRight fun h ↦ by rw [hH]
  have hentry : ∀ (s : E(φ.nonDanglingTarget)) (hsT : s.val ∈ E(T)) h',
      (φ.restrictCore hx₀).edgeLengthMatrix h' s = φ.edgeLengthMatrix (eq h') ⟨s.val, hsT⟩ := by
    intro s hsT h'
    let P : β → Prop := fun b ↦ b ∈ h'.val ∧ ∃ hb : b ∈ E(G), (φ.edgeMap ⟨b, hb⟩).val = s.val
    let g : E(G) → ℝ := fun e ↦ 1 / φ.edgeIndex e
    have h₁ : ∀ e : E(φ.coreComponent x₀), (∑ᶠ (_ : e.val ∈ h'.val ∧
        (φ.restrictCore hx₀).edgeMap e = s), (1 : ℝ) / (φ.restrictCore hx₀).edgeIndex e) =
        ∑ᶠ (_ : P e.val), g (Set.inclusion (fun _ ↦ mem_edgeSet_of_mem_coreComponent) e) :=
      fun e ↦ finsum_congr_Prop (propext ⟨fun ⟨h, h'⟩ ↦
        ⟨h, mem_edgeSet_of_mem_coreComponent e.prop, by rw [← h']; rfl⟩,
        fun ⟨h, _, h'⟩ ↦ ⟨h, Subtype.ext h'⟩⟩) fun _ ↦ rfl
    have h₂ : ∀ e : E(G), (∑ᶠ (_ : e.val ∈ (eq h').val ∧ φ.edgeMap e = ⟨s.val, hsT⟩),
        (1 : ℝ) / φ.edgeIndex e) = ∑ᶠ (_ : P e.val), g e :=
      fun e ↦ finsum_congr_Prop (propext ⟨fun ⟨h, h'⟩ ↦ ⟨h, e.prop, by rw [h']⟩,
        fun ⟨h, _, h'⟩ ↦ ⟨h, Subtype.ext h'⟩⟩) fun _ ↦ rfl
    simp only [edgeLengthMatrix]
    rw [finsum_congr h₁, finsum_congr h₂]
    refine finsum_subtype_cond_eq_of_subset (fun _ ↦ mem_edgeSet_of_mem_coreComponent) P
      (fun b _ ⟨hb, _⟩ ↦ ?_) g
    exact deleteDangling_le.edgeSet_mono
      (mem_edgeSet_deleteDangling_of_mem hb)
  refine Matrix.rank_eq_of_forall_col _ _ eq (fun s ↦ ?_) (fun j ↦ ?_)
  · have hsN : s.val ∈ φ.nonDanglingEdges := (edgeSet_nonDanglingTarget (φ := φ)) ▸ s.prop
    exact ⟨⟨s.val, hsN.1⟩, hentry s hsN.1⟩
  · by_cases hj : j.val ∈ φ.nonDanglingEdges
    · exact .inr ⟨⟨j.val, (edgeSet_nonDanglingTarget (φ := φ)).symm ▸ hj⟩, hentry _ j.prop⟩
    · classical
      refine .inl fun h ↦ ?_
      simp only [edgeLengthMatrix]
      refine finsum_eq_zero_of_forall_eq_zero fun e ↦ ?_
      rw [finsum_eq_if]
      refine ite_eq_right_iff.mpr fun hc ↦ absurd ?_ hj
      rw [← hc.2]
      exact mem_nonDanglingEdges_of_not_isDanglingEdge (not_isDanglingEdge_of_mem
        (mem_edgeSet_deleteDangling_of_mem hc.1))

/-- The deletion of dangling fibres has degree at most `deg φ`: its fibres are parts of those
of `φ`. -/
theorem exists_hasDegree_restrictCore [Finite V(G)] [Finite E(G)] [Finite E(T)]
    (hG : G.Connected) (hg : 1 ≤ G.genus) (hT : T.IsTree) (hx₀ : x₀ ∈ V(G.deleteDangling))
    {d : ℕ} (hd : φ.HasDegree d) : ∃ k ≤ d, (φ.restrictCore hx₀).HasDegree k := by
  have hx₀G : x₀ ∈ V(G) := (vertexSet_deleteDangling (G := G) ▸ hx₀).1
  have hx₀' : x₀ ∈ V(φ.coreComponent x₀) := Reachable.refl hx₀G
  have hT₀ := isTree_nonDanglingTarget (φ := φ) hG hg hT hx₀
  set w₀ := (φ.restrictCore hx₀).vertexMap ⟨x₀, hx₀'⟩
  refine ⟨(φ.restrictCore hx₀).degreeAt w₀, ?_,
    fun w ↦ (φ.restrictCore hx₀).degreeAt_eq_degreeAt hT₀.1 w w₀⟩
  rw [← hd (φ.vertexMap ⟨x₀, hx₀G⟩), degreeAt, degreeAt]
  let P : α → Prop := fun a ↦ a ∈ V(φ.coreComponent x₀) ∧
    ∃ ha : a ∈ V(G), φ.vertexMap ⟨a, ha⟩ = φ.vertexMap ⟨x₀, hx₀G⟩
  have h₁ : ∀ A : V(φ.coreComponent x₀), (∑ᶠ (_ : (φ.restrictCore hx₀).vertexMap A = w₀),
      (φ.restrictCore hx₀).vertexIndex A) = ∑ᶠ (_ : P A.val),
        φ.vertexIndex (Set.inclusion (fun _ ↦ mem_vertexSet_of_mem_coreComponent) A) :=
    fun A ↦ finsum_congr_Prop (propext ⟨fun h ↦ ⟨A.prop,
      mem_vertexSet_of_mem_coreComponent A.prop, by
        have := congrArg Subtype.val h
        exact Subtype.ext this⟩,
      fun ⟨_, _, h⟩ ↦ by
        have := congrArg Subtype.val h
        exact Subtype.ext this⟩) fun _ ↦ rfl
  rw [finsum_congr h₁, finsum_subtype_cond_eq_of_subset
    (fun _ ↦ mem_vertexSet_of_mem_coreComponent) P (fun _ _ h ↦ h.1)]
  exact finsum_cond_le_finsum_cond _ (fun A ⟨_, _, h⟩ ↦ h) (fun _ _ ↦ Nat.zero_le _)
    (Set.toFinite _)

/-- Step (b): deleting the dangling fibres. -/
theorem exists_restrict_of_isDanglingEdgeFibre [Finite V(G)] [Finite E(G)] [Fintype E(T)]
    (hG : G.Connected) (hT : T.IsTree) (hg : 2 ≤ G.genus) {d : ℕ} (hd : φ.HasDegree d)
    {t : E(T)} (ht : φ.IsDanglingEdgeFibre t) :
    ∃ (G₀ : Graph α β) (T₀ : Graph α' β') (_ : G₀.Loopless) (_ : T₀.Loopless)
      (φ₀ : DTMorphism G₀ T₀) (_ : Fintype E(T₀)), G₀ ≤ G ∧ E(T₀).ncard < E(T).ncard ∧
      G₀.Connected ∧ T₀.IsTree ∧ G₀.genus = G.genus ∧ φ₀.dimCone = φ.dimCone ∧
      ∃ k ≤ d, φ₀.HasDegree k := by
  classical
  obtain ⟨x₀, hx₀, hnx₀⟩ := exists_not_isDanglingVertex hG (by omega)
  have hx₀K : x₀ ∈ V(G.deleteDangling) := by
    rw [vertexSet_deleteDangling]
    exact ⟨hx₀, hnx₀⟩
  have : Fintype E(φ.nonDanglingTarget) := Fintype.ofFinite _
  refine ⟨φ.coreComponent x₀, φ.nonDanglingTarget, inferInstance, inferInstance,
    φ.restrictCore hx₀K, this, coreComponent_le, ?_, connected_coreComponent hx₀,
    isTree_nonDanglingTarget hG (by omega) hT hx₀K, genus_coreComponent hG (by omega) hx₀K,
    dimCone_restrictCore hG hg hx₀K, exists_hasDegree_restrictCore hG (by omega) hT hx₀K hd⟩
  rw [edgeSet_nonDanglingTarget]
  refine Set.ncard_lt_ncard ⟨fun s hs ↦ hs.1, fun h ↦ ?_⟩ (Set.toFinite _)
  obtain ⟨_, hnd⟩ := h t.prop
  exact hnd ht

end Deletion

section Contraction

/-- The data of step (c): a divalent vertex `v` of the target with change `0`, with its edges
`t₁` (to `u`) and `t₂` (to `w`), where `u ≠ w`. -/
structure ZeroChange where
  /-- The divalent vertex of change `0`. -/
  v : V(T)
  /-- The edge at `v` that is kept. -/
  t₁ : E(T)
  /-- The edge at `v` that is contracted. -/
  t₂ : E(T)
  /-- The other end of `t₁`. -/
  u : α'
  /-- The other end of `t₂`. -/
  w : α'
  degree_eq : T.degree v.val = 2
  change_eq : φ.change v = 0
  ne : t₁ ≠ t₂
  inc_iff : ∀ s : E(T), T.Inc s.val v.val ↔ s = t₁ ∨ s = t₂
  isLink₁ : T.IsLink t₁.val v.val u
  isLink₂ : T.IsLink t₂.val v.val w
  u_ne_w : u ≠ w

variable {φ} (D : φ.ZeroChange)

namespace ZeroChange

/-- `t₁` is not a loop. -/
theorem u_ne_v : D.u ≠ D.v.val := fun h ↦ T.not_isLoopAt _ _ (h ▸ D.isLink₁ :)

/-- `t₂` is not a loop. -/
theorem w_ne_v : D.w ≠ D.v.val := fun h ↦ T.not_isLoopAt _ _ (h ▸ D.isLink₂ :)

/-- The edges of `G` above `t₂`, which are contracted. -/
def F : Set β := {e | ∃ he : e ∈ E(G), φ.edgeMap ⟨e, he⟩ = D.t₂}

variable [Finite V(G)]

/-- A vertex above `v` has `r_φ = 0`, since `ch v = 0`. -/
theorem r_eq_zero {A : V(G)} (hA : φ.vertexMap A = D.v) : φ.r A = 0 := by
  classical
  have := Fintype.ofFinite V(G)
  have hsum : φ.change D.v = ∑ B ∈ ({B | φ.vertexMap B = D.v} : Finset V(G)), φ.r B := by
    rw [change, finsum_cond_eq_sum_of_cond_iff _ (t := {B | φ.vertexMap B = D.v}) (by simp)]
  have h := D.change_eq
  rw [hsum] at h
  exact (Finset.sum_eq_zero_iff_of_nonneg fun B _ ↦ φ.r_nonneg B).mp h A (by simp [hA])

/-- A vertex above `v` is divalent: `r_φ = 0` and `v` is divalent. -/
theorem degree_eq_two {A : V(G)} (hA : φ.vertexMap A = D.v) : G.degree A.val = 2 := by
  have hr := D.r_eq_zero hA
  rw [r, hA, D.degree_eq] at hr
  norm_num at hr
  omega

variable [Finite E(G)] [Finite E(T)]

/-- Every edge at a vertex above `v` has the index of the vertex. -/
theorem edgeIndex_eq {A : V(G)} (hA : φ.vertexMap A = D.v) {e : E(G)} (he : G.Inc e.val A.val) :
    φ.edgeIndex e = φ.vertexIndex A := by
  have hr := D.r_eq_zero hA
  obtain ⟨e₁, e₂, hne, h12⟩ := exists_inc_iff_of_degree_eq_two (D.degree_eq_two hA)
  rw [φ.r_eq] at hr
  have hs : (∑ᶠ (f : E(G)) (_ : G.Inc f.val A.val), ((φ.edgeIndex f : ℤ) - 1)) =
      ∑ᶠ f ∈ ({e₁, e₂} : Set E(G)), ((φ.edgeIndex f : ℤ) - 1) :=
    finsum_congr fun f ↦ finsum_congr_Prop (propext ((h12 f).trans (by simp))) fun _ ↦ rfl
  rw [hs, finsum_mem_pair hne] at hr
  have hi₁ := φ.edgeIndex_le_vertexIndex ((h12 e₁).mpr (.inl rfl))
  have hi₂ := φ.edgeIndex_le_vertexIndex ((h12 e₂).mpr (.inr rfl))
  rcases (h12 e).mp he with rfl | rfl <;> omega

/-- Above an edge `s` at `v`, a vertex `A` above `v` has exactly one edge. -/
theorem existsUnique_inc {A : V(G)} (hA : φ.vertexMap A = D.v) {s : E(T)}
    (hs : T.Inc s.val D.v.val) : ∃! e : E(G), G.Inc e.val A.val ∧ φ.edgeMap e = s := by
  classical
  have := Fintype.ofFinite E(G)
  have hsum := φ.sum_edgeIndex_filter A (hA ▸ hs)
  obtain ⟨e, he⟩ : ({e : E(G) | G.Inc e.val A.val ∧ φ.edgeMap e = s} : Finset E(G)).Nonempty := by
    refine Finset.nonempty_of_sum_ne_zero (f := φ.edgeIndex) ?_
    rw [hsum]
    exact (φ.vertexIndex_pos A).ne'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
  refine ⟨e, he, fun f hf ↦ (φ.eq_of_edgeIndex_eq_vertexIndex he.1 hf.1 (he.2.trans hf.2.symm)
    (D.edgeIndex_eq hA he.1)).symm⟩

/-- `a` is a vertex of `G` above `v`. -/
def Over (a : α) : Prop := ∃ ha : a ∈ V(G), φ.vertexMap ⟨a, ha⟩ = D.v

omit [Finite V(G)] [Finite E(G)] [Finite E(T)] in
/-- An edge above `t₂` has one end above `v` and the other above `w`. -/
theorem ends_of_mem_F {e : β} (he : e ∈ D.F) {x y : α} (h : G.IsLink e x y) :
    (D.Over x ∧ (φ.vertexMap ⟨y, h.right_mem⟩).val = D.w) ∨
      ((φ.vertexMap ⟨x, h.left_mem⟩).val = D.w ∧ D.Over y) := by
  obtain ⟨he', hφ⟩ := he
  have hl := φ.map_isLink (e := ⟨e, he'⟩) (x := ⟨x, h.left_mem⟩) (y := ⟨y, h.right_mem⟩) h
  rw [hφ] at hl
  rcases hl.eq_and_eq_or_eq_and_eq D.isLink₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨⟨h.left_mem, Subtype.ext h1⟩, h2⟩
  · exact .inr ⟨h1, ⟨h.right_mem, Subtype.ext h2⟩⟩

/-- A vertex above `v` has an edge above `t₂`. -/
theorem exists_mem_F {a : α} (ha : D.Over a) : ∃ y, ∃ e ∈ D.F, G.IsLink e a y := by
  obtain ⟨ha, hav⟩ := ha
  obtain ⟨e, ⟨⟨y, hy⟩, he⟩, -⟩ := D.existsUnique_inc hav ((D.inc_iff D.t₂).mpr (.inr rfl))
  exact ⟨y, e.val, ⟨e.prop, he⟩, hy⟩

open scoped Classical in
/-- The representative of the class of `a` in `G / F`: the other end of the edge above `t₂` if
`a` is above `v`, and `a` itself otherwise. -/
noncomputable def ρ (a : α) : α :=
  if h : D.Over a then (D.exists_mem_F h).choose else a

/-- A vertex above `v` is joined to its representative by an edge above `t₂`. -/
theorem ρ_spec {a : α} (ha : D.Over a) : ∃ e ∈ D.F, G.IsLink e a (D.ρ a) := by
  simp only [ρ, ha, ↓reduceDIte]
  exact (D.exists_mem_F ha).choose_spec

/-- A vertex not above `v` is its own representative. -/
theorem ρ_of_not_over {a : α} (ha : ¬ D.Over a) : D.ρ a = a := by
  simp only [ρ, ha, ↓reduceDIte]

/-- At a vertex above `v`, the edge above `t₂` is unique. -/
theorem eq_of_mem_F {a : α} (ha : D.Over a) {e f : β} (he : e ∈ D.F) (hf : f ∈ D.F)
    (hea : G.Inc e a) (hfa : G.Inc f a) : e = f := by
  obtain ⟨ha, hav⟩ := ha
  obtain ⟨g, -, hg⟩ := D.existsUnique_inc hav ((D.inc_iff D.t₂).mpr (.inr rfl))
  obtain ⟨he', he⟩ := he
  obtain ⟨hf', hf⟩ := hf
  have h1 := hg ⟨e, he'⟩ ⟨hea, he⟩
  have h2 := hg ⟨f, hf'⟩ ⟨hfa, hf⟩
  exact congrArg Subtype.val (h1.trans h2.symm)

/-- The representative of a vertex above `v` is the other end of its edge above `t₂`. -/
theorem ρ_eq_of_isLink {a : α} (ha : D.Over a) {e : β} (he : e ∈ D.F) {y : α}
    (h : G.IsLink e a y) : D.ρ a = y := by
  obtain ⟨f, hf, hl⟩ := D.ρ_spec ha
  rw [D.eq_of_mem_F ha he hf h.inc_left hl.inc_left] at h
  exact hl.right_unique h

/-- The representative of a vertex above `v` lies above `w`. -/
theorem vertexMap_ρ_of_over {a : α} (ha : D.Over a) (h : D.ρ a ∈ V(G)) :
    (φ.vertexMap ⟨D.ρ a, h⟩).val = D.w := by
  obtain ⟨e, he, hl⟩ := D.ρ_spec ha
  rcases D.ends_of_mem_F he hl with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · exfalso
    obtain ⟨ha', hav⟩ := ha
    exact D.w_ne_v (h.symm.trans (congrArg Subtype.val hav))

/-- The representative of a vertex of `G` is a vertex of `G`. -/
theorem ρ_mem {a : α} (ha : a ∈ V(G)) : D.ρ a ∈ V(G) := by
  by_cases h : D.Over a
  · obtain ⟨e, -, hl⟩ := D.ρ_spec h
    exact hl.right_mem
  · rw [D.ρ_of_not_over h]
    exact ha

/-- A representative is not above `v`. -/
theorem not_over_ρ {a : α} (ha : a ∈ V(G)) : ¬ D.Over (D.ρ a) := by
  rintro ⟨h, hv⟩
  by_cases hov : D.Over a
  · have := D.vertexMap_ρ_of_over hov h
    rw [hv] at this
    exact D.w_ne_v this.symm
  · have he := D.ρ_of_not_over hov
    exact hov ⟨ha, by convert hv using 3; exact he.symm⟩

/-- A representative is its own representative. -/
theorem ρ_ρ {a : α} : D.ρ (D.ρ a) = D.ρ a := by
  by_cases ha : a ∈ V(G)
  · exact D.ρ_of_not_over (D.not_over_ρ ha)
  · have : ¬ D.Over a := fun ⟨h, _⟩ ↦ ha h
    rw [D.ρ_of_not_over this, D.ρ_of_not_over this]

/-- The ends of an edge above `t₂` have the same representative. -/
theorem ρ_eq_of_contractLink {a b : α} (h : G.ContractLink D.F a b) : D.ρ a = D.ρ b := by
  obtain ⟨e, he, hl⟩ := h
  rcases D.ends_of_mem_F he hl with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [D.ρ_eq_of_isLink ha he hl, D.ρ_of_not_over]
    rintro ⟨_, hv⟩
    exact D.w_ne_v (hb.symm.trans (congrArg Subtype.val hv))
  · rw [D.ρ_eq_of_isLink hb he hl.symm, D.ρ_of_not_over]
    rintro ⟨_, hv⟩
    exact D.w_ne_v (ha.symm.trans (congrArg Subtype.val hv))

/-- A vertex and its representative have the same image in `G / F`. -/
theorem mk_ρ (a : α) : Quot.mk (G.ContractLink D.F) (D.ρ a) = Quot.mk _ a := by
  by_cases ha : D.Over a
  · obtain ⟨e, he, hl⟩ := D.ρ_spec ha
    exact (Quot.sound ⟨e, he, hl⟩).symm
  · rw [D.ρ_of_not_over ha]

/-- Two vertices have the same image in `G / F` exactly when they have the same representative. -/
theorem mk_eq_mk_iff {a b : α} :
    Quot.mk (G.ContractLink D.F) a = Quot.mk _ b ↔ D.ρ a = D.ρ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← D.mk_ρ a, h, D.mk_ρ]⟩
  exact congrArg (Quot.lift D.ρ fun _ _ ↦ D.ρ_eq_of_contractLink) h

/-- The representative of a vertex of `G / F`. -/
noncomputable def rep : Quot (G.ContractLink D.F) → α :=
  Quot.lift D.ρ fun _ _ ↦ D.ρ_eq_of_contractLink

/-- The representative of the image of `a` is the representative of `a`. -/
@[simp]
theorem rep_mk (a : α) : D.rep (Quot.mk _ a) = D.ρ a := rfl

/-- The representative of a vertex of `G / F` is a vertex of `G`. -/
theorem rep_mem {X : Quot (G.ContractLink D.F)} (hX : X ∈ V(G.contract D.F)) : D.rep X ∈ V(G) := by
  obtain ⟨a, ha, rfl⟩ := hX
  exact D.ρ_mem ha

/-- A vertex of `G / F` is the image of its representative. -/
theorem mk_rep (X : Quot (G.ContractLink D.F)) : Quot.mk _ (D.rep X) = X := by
  induction X using Quot.ind with
  | mk a => exact D.mk_ρ a

/-- The representative of a vertex of `G / F` is not above `v`. -/
theorem not_over_rep {X : Quot (G.ContractLink D.F)} (hX : X ∈ V(G.contract D.F)) :
    ¬ D.Over (D.rep X) := by
  obtain ⟨a, ha, rfl⟩ := hX
  exact D.not_over_ρ ha

omit [Finite V(G)] [Finite E(G)] [Finite E(T)] in
/-- Contracting `t₂` creates no loop: the only other edge at `v` is `t₁`, and `u ≠ w`. -/
theorem loopless_target : (T.contract {D.t₂.val}).Loopless := by
  refine ⟨fun s X h ↦ ?_⟩
  obtain ⟨⟨a, b, hab, rfl, hb⟩, hs⟩ := (show (T.contract {D.t₂.val}).IsLink s X X from h)
  rcases (mk_eq_mk_iff_of_isLink' D.isLink₂).mp hb.symm with h' | ⟨ha, hb'⟩
  · exact T.not_isLoopAt s b (by rw [h'] at hab; exact hab)
  · have hne : a ≠ b := fun h' ↦ T.not_isLoopAt s b (by rw [h'] at hab; exact hab)
    -- `s` joins `v` and `w`
    have hsv : T.Inc s D.v.val := by
      rcases ha with rfl | rfl
      · exact hab.inc_left
      · rcases hb' with rfl | rfl
        · exact hab.inc_right
        · exact absurd rfl hne
    rcases (D.inc_iff ⟨s, hab.edge_mem⟩).mp hsv with h1 | h1
    · have hl : T.IsLink D.t₁.val a b := by rw [← h1]; exact hab
      -- `t₁` would join `v` and `w`
      have hvw : T.IsLink D.t₁.val D.v.val D.w := by
        rcases ha with rfl | rfl <;> rcases hb' with rfl | rfl
        · exact absurd rfl hne
        · exact hl
        · exact hl.symm
        · exact absurd rfl hne
      exact D.u_ne_w (D.isLink₁.right_unique hvw)
    · exact hs (by rw [Set.mem_singleton_iff]; exact congrArg Subtype.val h1)

/-- A vertex and its representative have the same image in `T / t₂`. -/
theorem mk_vertexMap_ρ {a : α} (ha : a ∈ V(G)) :
    Quot.mk (T.ContractLink {D.t₂.val}) (φ.vertexMap ⟨D.ρ a, D.ρ_mem ha⟩).val =
      Quot.mk _ (φ.vertexMap ⟨a, ha⟩).val := by
  by_cases hov : D.Over a
  · rw [D.vertexMap_ρ_of_over hov, hov.2]
    exact (mk_eq_mk_of_isLink rfl D.isLink₂).symm
  · have he : (⟨D.ρ a, D.ρ_mem ha⟩ : V(G)) = ⟨a, ha⟩ := Subtype.ext (D.ρ_of_not_over hov)
    rw [he]

/-- The map `G / F → T / t₂` on vertices. -/
noncomputable def vertexMap₁ (X : V(G.contract D.F)) : V(T.contract {D.t₂.val}) :=
  ⟨Quot.mk _ (φ.vertexMap ⟨D.rep X.val, D.rep_mem X.prop⟩).val, ⟨_, (φ.vertexMap _).prop, rfl⟩⟩

/-- The image in `T / t₂` of the image in `G / F` of a vertex of `G`. -/
theorem vertexMap₁_mk {a : α} (ha : a ∈ V(G)) :
    (D.vertexMap₁ ⟨Quot.mk _ a, ⟨a, ha, rfl⟩⟩).val = Quot.mk _ (φ.vertexMap ⟨a, ha⟩).val :=
  D.mk_vertexMap_ρ ha

omit [Finite V(G)] [Finite E(G)] [Finite E(T)] in
/-- An edge of `G / F` is not above `t₂`. -/
theorem edgeMap_ne_t₂ {e : β} (he : e ∈ E(G.contract D.F)) :
    (φ.edgeMap ⟨e, he.1⟩).val ∉ ({D.t₂.val} : Set β') := fun h ↦
  he.2 ⟨he.1, Subtype.ext (Set.mem_singleton_iff.mp h)⟩

/-- The map `G / F → T / t₂` on edges. -/
def edgeMap₁ (e : E(G.contract D.F)) : E(T.contract {D.t₂.val}) :=
  ⟨(φ.edgeMap ⟨e.val, e.prop.1⟩).val, ⟨(φ.edgeMap _).prop, D.edgeMap_ne_t₂ e.prop⟩⟩

/-- The maps `G / F → T / t₂` on vertices and edges form a homomorphism. -/
theorem map_isLink₁ {e : E(G.contract D.F)} {X Y : V(G.contract D.F)}
    (h : (G.contract D.F).IsLink e.val X.val Y.val) :
    (T.contract {D.t₂.val}).IsLink (D.edgeMap₁ e).val (D.vertexMap₁ X).val
      (D.vertexMap₁ Y).val := by
  obtain ⟨⟨x, y, hxy, hx, hy⟩, -⟩ := h
  obtain ⟨X, hX⟩ := X
  obtain ⟨Y, hY⟩ := Y
  simp only at hx hy
  subst hx hy
  have hl := φ.map_isLink (e := ⟨e.val, e.prop.1⟩) (x := ⟨x, hxy.left_mem⟩)
    (y := ⟨y, hxy.right_mem⟩) hxy
  refine ⟨⟨_, _, hl, (D.vertexMap₁_mk hxy.left_mem).symm, (D.vertexMap₁_mk hxy.right_mem).symm⟩,
    D.edgeMap_ne_t₂ e.prop⟩

/-- `G / F` has no loops: they would map to loops of `T / t₂`. -/
theorem loopless_source : (G.contract D.F).Loopless := by
  have := D.loopless_target
  refine ⟨fun e X h ↦ ?_⟩
  have h' : (G.contract D.F).IsLink e X X := h
  have hX : X ∈ V(G.contract D.F) := h'.left_mem
  have hl := D.map_isLink₁ (e := ⟨e, h'.edge_mem⟩) (X := ⟨X, hX⟩) (Y := ⟨X, hX⟩) h'
  exact (T.contract {D.t₂.val}).not_isLoopAt _ _ hl

omit [Finite V(G)] [Finite E(G)] [Finite E(T)] in
/-- An edge above an edge `s` at `v` has an end above `v`. -/
theorem exists_over_of_inc {s : E(T)} (hs : T.Inc s.val D.v.val) {e : E(G)}
    (he : φ.edgeMap e = s) : ∃ A : V(G), φ.vertexMap A = D.v ∧ G.Inc e.val A.val := by
  obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet e.prop
  have hl := φ.map_isLink (e := e) (x := ⟨x, hxy.left_mem⟩) (y := ⟨y, hxy.right_mem⟩) hxy
  rw [he] at hl
  rcases hs.eq_or_eq_of_isLink hl with h | h
  · exact ⟨_, Subtype.ext h.symm, hxy.inc_left⟩
  · exact ⟨_, Subtype.ext h.symm, hxy.inc_right⟩

omit [Finite V(G)] [Finite E(G)] [Finite E(T)] in
/-- An edge above an edge at `v` has only one end above `v`. -/
theorem eq_of_over_of_inc {e : E(G)} {A A' : V(G)} (hA : φ.vertexMap A = D.v)
    (hA' : φ.vertexMap A' = D.v) (he : G.Inc e.val A.val) (he' : G.Inc e.val A'.val) :
    A = A' := by
  obtain ⟨z, hz⟩ := he
  rcases he'.eq_or_eq_of_isLink hz with h | h
  · exact (Subtype.ext h).symm
  · have hl := φ.map_isLink (e := e) (x := A) (y := ⟨z, hz.right_mem⟩) hz
    rw [hA, show (⟨z, hz.right_mem⟩ : V(G)) = A' from Subtype.ext h.symm, hA'] at hl
    exact (T.not_isLoopAt _ _ hl).elim

/-- Above an edge `s` at `v`, edges and vertices above `v` correspond, with the same indices:
a condition on edges that is a condition on their ends above `v` gives the same sums. -/
theorem finsum_edge_eq_finsum_over {M : Type*} [AddCommMonoid M] {s : E(T)}
    (hs : T.Inc s.val D.v.val) (P : V(G) → Prop) (Q : E(G) → Prop)
    (hQ : ∀ e, Q e → φ.edgeMap e = s)
    (hPQ : ∀ A : V(G), φ.vertexMap A = D.v → ∀ e : E(G), G.Inc e.val A.val →
      φ.edgeMap e = s → (Q e ↔ P A)) (f : ℕ → M) :
    ∑ᶠ (e : E(G)) (_ : Q e), f (φ.edgeIndex e) =
      ∑ᶠ (A : V(G)) (_ : φ.vertexMap A = D.v ∧ P A), f (φ.vertexIndex A) := by
  classical
  have := Fintype.ofFinite E(G)
  have := Fintype.ofFinite V(G)
  rw [finsum_cond_eq_sum_of_cond_iff _ (t := ({e | Q e} : Finset E(G))) (by simp),
    finsum_cond_eq_sum_of_cond_iff _ (t := ({A | φ.vertexMap A = D.v ∧ P A} : Finset V(G)))
      (by simp)]
  symm
  refine Finset.sum_bij (fun A hA ↦ (D.existsUnique_inc
    (Finset.mem_filter.mp hA).2.1 hs).exists.choose) (fun A hA ↦ ?_) (fun A hA A' hA' h ↦ ?_)
    (fun e he ↦ ?_) (fun A hA ↦ ?_)
  · obtain ⟨hAv, hP⟩ := (Finset.mem_filter.mp hA).2
    have hspec := (D.existsUnique_inc hAv hs).exists.choose_spec
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hPQ A hAv _ hspec.1 hspec.2).mpr hP
  · have hAv := (Finset.mem_filter.mp hA).2.1
    have hA'v := (Finset.mem_filter.mp hA').2.1
    have h1 := (D.existsUnique_inc hAv hs).exists.choose_spec
    have h2 := (D.existsUnique_inc hA'v hs).exists.choose_spec
    exact D.eq_of_over_of_inc hAv hA'v h1.1 (h ▸ h2.1)
  · have hQe := (Finset.mem_filter.mp he).2
    obtain ⟨A, hAv, hAe⟩ := D.exists_over_of_inc hs (hQ e hQe)
    refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAv,
      (hPQ A hAv e hAe (hQ e hQe)).mp hQe⟩, ?_⟩
    exact ((D.existsUnique_inc hAv hs).unique
      (D.existsUnique_inc hAv hs).exists.choose_spec ⟨hAe, hQ e hQe⟩)
  · have hAv := (Finset.mem_filter.mp hA).2.1
    rw [D.edgeIndex_eq hAv (D.existsUnique_inc hAv hs).exists.choose_spec.1]

/-- An edge of `G / F` meets a vertex when it meets in `G` a vertex with the same
representative. -/
theorem inc₁_iff {X : Quot (G.ContractLink D.F)} {e : β} :
    (G.contract D.F).Inc e X ↔ e ∉ D.F ∧ ∃ x, G.Inc e x ∧ D.ρ x = D.rep X := by
  constructor
  · rintro ⟨Y, ⟨x, y, hxy, rfl, -⟩, heF⟩
    exact ⟨heF, x, hxy.inc_left, rfl⟩
  · rintro ⟨heF, x, ⟨y, hxy⟩, hx⟩
    refine ⟨Quot.mk _ y, ⟨x, y, hxy, ?_, rfl⟩, heF⟩
    rw [← D.mk_ρ x, hx, D.mk_rep]

/-- The vertex `rep X` is not above `v`, so an edge at it above `t₂` ends above `w`. -/
theorem vertexMap_rep_eq_w_of_mem_F {X : Quot (G.ContractLink D.F)} (hX : X ∈ V(G.contract D.F))
    {e : β} (he : e ∈ D.F) (hi : G.Inc e (D.rep X)) :
    (φ.vertexMap ⟨D.rep X, D.rep_mem hX⟩).val = D.w := by
  obtain ⟨y, hy⟩ := hi
  rcases D.ends_of_mem_F he hy with ⟨h, -⟩ | ⟨h, -⟩
  · exact absurd h (D.not_over_rep hX)
  · exact h

/-- Balancing of the contracted morphism. -/
theorem balancing₁ (X : V(G.contract D.F)) (s : E(T.contract {D.t₂.val}))
    (hs : (T.contract {D.t₂.val}).Inc s.val (D.vertexMap₁ X).val) :
    φ.vertexIndex ⟨D.rep X.val, D.rep_mem X.prop⟩ =
      ∑ᶠ (e : E(G.contract D.F)) (_ : (G.contract D.F).Inc e.val X.val ∧ D.edgeMap₁ e = s),
        φ.edgeIndex ⟨e.val, e.prop.1⟩ := by
  set B : V(G) := ⟨D.rep X.val, D.rep_mem X.prop⟩ with hBdef
  have hBv : ¬ D.Over B.val := D.not_over_rep X.prop
  have hBv' : φ.vertexMap B ≠ D.v := fun h ↦ hBv ⟨B.prop, h⟩
  have hst₂ : s.val ≠ D.t₂.val := fun h ↦ s.prop.2 (Set.mem_singleton_iff.mpr h)
  -- move the sum to the edges of `G`
  have hsub : E(G.contract D.F) ⊆ E(G) := fun _ h ↦ h.1
  let P : β → Prop := fun b ↦ b ∉ D.F ∧ (∃ x, G.Inc b x ∧ D.ρ x = B.val) ∧
    ∃ hb : b ∈ E(G), (φ.edgeMap ⟨b, hb⟩).val = s.val
  have h₁ : ∀ e : E(G.contract D.F), (∑ᶠ (_ : (G.contract D.F).Inc e.val X.val ∧
      D.edgeMap₁ e = s), φ.edgeIndex ⟨e.val, e.prop.1⟩) = ∑ᶠ (_ : P e.val),
        φ.edgeIndex (Set.inclusion hsub e) := fun e ↦ by
    refine finsum_congr_Prop (propext ?_) fun _ ↦ rfl
    rw [D.inc₁_iff]
    exact ⟨fun ⟨h, h'⟩ ↦ ⟨h.1, h.2, e.prop.1, congrArg Subtype.val h'⟩,
      fun ⟨h, h', _, h''⟩ ↦ ⟨⟨h, h'⟩, Subtype.ext h''⟩⟩
  rw [finsum_congr h₁, finsum_subtype_cond_eq_of_subset hsub P (fun b hb (h : P b) ↦ ⟨hb, h.1⟩)]
  -- the end of `s` at the vertex
  obtain ⟨Y, ⟨a, b, hab, ha, -⟩, -⟩ := hs
  have ha' : Quot.mk (T.ContractLink {D.t₂.val}) a =
      Quot.mk _ (φ.vertexMap B).val := ha
  have key : T.Inc s.val (φ.vertexMap B).val ∨
      (s = ⟨D.t₁.val, D.t₁.prop, fun h ↦ D.ne (Subtype.ext h)⟩ ∧ (φ.vertexMap B).val = D.w) := by
    rcases (mk_eq_mk_iff_of_isLink' D.isLink₂).mp ha' with h | ⟨h1, h2⟩
    · exact .inl (h ▸ hab.inc_left)
    · have hBw : (φ.vertexMap B).val = D.w := h2.resolve_left fun h ↦ hBv' (Subtype.ext h)
      rcases h1 with h1 | h1
      · rcases (D.inc_iff ⟨s.val, s.prop.1⟩).mp (h1 ▸ hab.inc_left) with h | h
        · have := congrArg Subtype.val h
          exact .inr ⟨Subtype.ext this, hBw⟩
        · exact absurd (congrArg Subtype.val h) hst₂
      · exact .inl (by rw [hBw, ← h1]; exact hab.inc_left)
  rcases key with hinc | ⟨rfl, hBw⟩
  · -- Case: `s` meets the image of the vertex in `T`.
    rw [φ.balancing B ⟨s.val, s.prop.1⟩ hinc]
    refine finsum_congr fun e ↦ finsum_congr_Prop (propext ⟨fun ⟨h, h'⟩ ↦ ⟨?_, ⟨_, h, ?_⟩,
      e.prop, congrArg Subtype.val h'⟩, fun ⟨_, ⟨x, hx, hxB⟩, _, h⟩ ↦ ⟨?_, Subtype.ext h⟩⟩)
      fun _ ↦ rfl
    · rintro ⟨_, he⟩
      exact hst₂ ((congrArg Subtype.val h').symm.trans (congrArg Subtype.val he))
    · exact D.ρ_of_not_over hBv
    · by_cases hx' : D.Over x
      · exfalso
        obtain ⟨hxV, hxv⟩ := hx'
        have hsv : T.Inc s.val D.v.val := by
          rw [← h, ← hxv]
          exact φ.map_inc (x := ⟨x, hxV⟩) hx
        rcases (D.inc_iff ⟨s.val, s.prop.1⟩).mp hsv with h1 | h1
        · -- `s = t₁` meets `φ B = w`
          have hBw := D.vertexMap_ρ_of_over ⟨hxV, hxv⟩ (D.ρ_mem hxV)
          simp only [hxB] at hBw
          have hinc' : T.Inc D.t₁.val D.w := by
            rw [← congrArg Subtype.val h1, ← hBw]
            exact hinc
          rcases hinc'.eq_or_eq_of_isLink D.isLink₁ with h2 | h2
          · exact D.w_ne_v h2
          · exact D.u_ne_w h2.symm
        · exact hst₂ (congrArg Subtype.val h1)
      · rw [D.ρ_of_not_over hx'] at hxB
        exact hxB ▸ hx
  · -- Case: `s = t₁` and the vertex is above `w`: count the vertices above `v` over it.
    have ht₂v : T.Inc D.t₂.val D.v.val := D.isLink₂.inc_left
    have ht₁v : T.Inc D.t₁.val D.v.val := D.isLink₁.inc_left
    have hB₂ : T.Inc D.t₂.val (φ.vertexMap B).val := hBw ▸ D.isLink₂.inc_right
    rw [φ.balancing B D.t₂ hB₂]
    have hL := D.finsum_edge_eq_finsum_over ht₂v (fun A ↦ D.ρ A.val = B.val)
      (fun e ↦ G.Inc e.val B.val ∧ φ.edgeMap e = D.t₂) (fun e h ↦ h.2) (fun A hA e he hes ↦ by
        obtain ⟨z, hz⟩ := he
        have hρ := D.ρ_eq_of_isLink ⟨A.prop, hA⟩ ⟨e.prop, hes⟩ hz
        refine ⟨fun ⟨hB, _⟩ ↦ ?_, fun h ↦ ⟨?_, hes⟩⟩
        · rcases hB.eq_or_eq_of_isLink hz with h | h
          · exact absurd ⟨A.prop, hA⟩ (h ▸ hBv)
          · exact hρ.trans h.symm
        · rw [← h, hρ]
          exact hz.inc_right) id
    have hR := D.finsum_edge_eq_finsum_over ht₁v (fun A ↦ D.ρ A.val = B.val)
      (fun e ↦ P e.val) (fun e h ↦ Subtype.ext h.2.2.2) (fun A hA e he hes ↦ by
        obtain ⟨z, hz⟩ := he
        have hl := φ.map_isLink (e := e) (x := A) (y := ⟨z, hz.right_mem⟩) hz
        rw [hes, hA] at hl
        have hzu : (φ.vertexMap ⟨z, hz.right_mem⟩).val = D.u := hl.right_unique D.isLink₁
        refine ⟨fun ⟨_, ⟨x, hx, hxB⟩, _⟩ ↦ ?_, fun h ↦ ⟨?_, ⟨A.val, ⟨z, hz⟩, h⟩, e.prop,
          congrArg Subtype.val hes⟩⟩
        · rcases hx.eq_or_eq_of_isLink hz with rfl | rfl
          · exact hxB
          · exfalso
            have hzv : ¬ D.Over x := fun ⟨_, h⟩ ↦ D.u_ne_v (hzu.symm.trans (congrArg _ h))
            rw [D.ρ_of_not_over hzv] at hxB
            have : (φ.vertexMap ⟨x, hz.right_mem⟩).val = (φ.vertexMap B).val := by
              congr 2
              exact Subtype.ext hxB
            exact D.u_ne_w (hzu.symm.trans (this.trans hBw))
        · rintro ⟨_, hF⟩
          exact D.ne (hes.symm.trans hF)) id
    simp only [id] at hL hR
    exact hL.trans hR.symm

/-- At a vertex `B` not above `v`, an edge above `t₂` at a vertex `A` above `v` meets `B` exactly
when `B` is the representative of `A`. -/
theorem inc_iff_ρ_eq {B : α} (hB : ¬ D.Over B) {A : V(G)} (hA : φ.vertexMap A = D.v) {e : E(G)}
    (he : G.Inc e.val A.val) (hes : φ.edgeMap e = D.t₂) : G.Inc e.val B ↔ D.ρ A.val = B := by
  obtain ⟨z, hz⟩ := he
  have hρ := D.ρ_eq_of_isLink ⟨A.prop, hA⟩ ⟨e.prop, hes⟩ hz
  refine ⟨fun hB' ↦ ?_, fun h ↦ ?_⟩
  · rcases hB'.eq_or_eq_of_isLink hz with h | h
    · exact absurd ⟨A.prop, hA⟩ (h ▸ hB)
    · exact hρ.trans h.symm
  · rw [← h, hρ]
    exact hz.inc_right

/-- The RH-condition of the contracted morphism, in terms of indices (Lemma 13). -/
theorem finsum_inc₁_le (X : V(G.contract D.F)) :
    ∑ᶠ (e : E(G.contract D.F)) (_ : (G.contract D.F).Inc e.val X.val),
      ((φ.edgeIndex ⟨e.val, e.prop.1⟩ : ℤ) - 1) ≤
        2 * ((φ.vertexIndex ⟨D.rep X.val, D.rep_mem X.prop⟩ : ℤ) - 1) := by
  classical
  set B : V(G) := ⟨D.rep X.val, D.rep_mem X.prop⟩ with hBdef
  have hBv : ¬ D.Over B.val := D.not_over_rep X.prop
  have hr := φ.r_nonneg B
  rw [φ.r_eq] at hr
  let g : E(G) → ℤ := fun e ↦ (φ.edgeIndex e : ℤ) - 1
  have hsub : E(G.contract D.F) ⊆ E(G) := fun _ h ↦ h.1
  let Q : β → Prop := fun b ↦ b ∉ D.F ∧ ∃ x, G.Inc b x ∧ D.ρ x = B.val
  have h₁ : ∀ e : E(G.contract D.F), (∑ᶠ (_ : (G.contract D.F).Inc e.val X.val),
      ((φ.edgeIndex ⟨e.val, e.prop.1⟩ : ℤ) - 1)) = ∑ᶠ (_ : Q e.val), g (Set.inclusion hsub e) :=
    fun e ↦ finsum_congr_Prop (propext D.inc₁_iff) fun _ ↦ rfl
  rw [finsum_congr h₁, finsum_subtype_cond_eq_of_subset hsub Q (fun b hb (h : Q b) ↦ ⟨hb, h.1⟩)]
  -- the sum over the edges of `G` at `B` is at most `2 (m(B) - 1)`
  suffices h : ∑ᶠ (e : E(G)) (_ : Q e.val), g e = ∑ᶠ (e : E(G)) (_ : G.Inc e.val B.val), g e by
    rw [h]
    linarith
  by_cases hBw : (φ.vertexMap B).val = D.w
  · -- Case: `B` is above `w`; the edges above `t₂` at `B` become the edges above `t₁`.
    let S₁ : Set E(G) := {e | G.Inc e.val B.val ∧ e.val ∉ D.F}
    let S₂ : Set E(G) := {e | φ.edgeMap e = D.t₁ ∧
      ∃ A : V(G), φ.vertexMap A = D.v ∧ D.ρ A.val = B.val ∧ G.Inc e.val A.val}
    let S₃ : Set E(G) := {e | G.Inc e.val B.val ∧ φ.edgeMap e = D.t₂}
    have hQ : {e : E(G) | Q e.val} = S₁ ∪ S₂ := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_union, Q, S₁, S₂]
      refine ⟨fun ⟨heF, x, hx, hxB⟩ ↦ ?_, ?_⟩
      · by_cases hxo : D.Over x
        · obtain ⟨hxV, hxv⟩ := hxo
          have hsv : T.Inc (φ.edgeMap e).val D.v.val := hxv ▸ φ.map_inc (x := ⟨x, hxV⟩) hx
          rcases (D.inc_iff _).mp hsv with h | h
          · exact .inr ⟨h, ⟨x, hxV⟩, hxv, hxB, hx⟩
          · exact absurd ⟨e.prop, h⟩ heF
        · rw [D.ρ_of_not_over hxo] at hxB
          exact .inl ⟨hxB ▸ hx, heF⟩
      · rintro (⟨h, heF⟩ | ⟨hes, A, hA, hAB, he⟩)
        · exact ⟨heF, B.val, h, D.ρ_of_not_over hBv⟩
        · exact ⟨fun ⟨_, h⟩ ↦ D.ne (hes.symm.trans h), A.val, he, hAB⟩
    have hI : {e : E(G) | G.Inc e.val B.val} = S₁ ∪ S₃ := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_union, S₁, S₃]
      by_cases heF : e.val ∈ D.F
      · obtain ⟨_, h⟩ := heF
        exact ⟨fun hi ↦ .inr ⟨hi, h⟩, fun h' ↦ h'.elim And.left And.left⟩
      · exact ⟨fun hi ↦ .inl ⟨hi, heF⟩, fun h' ↦ h'.elim And.left And.left⟩
    have hd₁₂ : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun e ⟨hi, _⟩ ⟨hes, A, hA, _, he⟩ ↦ by
      obtain ⟨z, hz⟩ := he
      have hl := φ.map_isLink (e := e) (x := A) (y := ⟨z, hz.right_mem⟩) hz
      rw [hes, hA] at hl
      have hzu : (φ.vertexMap ⟨z, hz.right_mem⟩).val = D.u := hl.right_unique D.isLink₁
      rcases hi.eq_or_eq_of_isLink hz with h | h
      · exact hBv (h ▸ ⟨A.prop, hA⟩)
      · have : (φ.vertexMap ⟨z, hz.right_mem⟩).val = (φ.vertexMap B).val := by
          congr 2
          exact Subtype.ext h.symm
        exact D.u_ne_w (hzu.symm.trans (this.trans hBw))
    have hd₁₃ : Disjoint S₁ S₃ :=
      Set.disjoint_left.mpr fun e ⟨_, heF⟩ ⟨_, h⟩ ↦ heF ⟨e.prop, h⟩
    have h₂ := D.finsum_edge_eq_finsum_over D.isLink₁.inc_left (fun A ↦ D.ρ A.val = B.val)
      (· ∈ S₂) (fun e h ↦ h.1) (fun A hA e he hes ↦ ⟨fun ⟨_, A', hA', hA'B, he'⟩ ↦ by
        rw [D.eq_of_over_of_inc hA hA' he he']; exact hA'B,
        fun h ↦ ⟨hes, A, hA, h, he⟩⟩) (fun n : ℕ ↦ (n : ℤ) - 1)
    have h₃ := D.finsum_edge_eq_finsum_over D.isLink₂.inc_left (fun A ↦ D.ρ A.val = B.val)
      (· ∈ S₃) (fun e h ↦ h.2) (fun A hA e he hes ↦ ⟨fun ⟨hi, _⟩ ↦
        (D.inc_iff_ρ_eq hBv hA he hes).mp hi,
        fun h ↦ ⟨(D.inc_iff_ρ_eq hBv hA he hes).mpr h, hes⟩⟩) (fun n : ℕ ↦ (n : ℤ) - 1)
    change ∑ᶠ e ∈ {e : E(G) | Q e.val}, g e = ∑ᶠ e ∈ {e : E(G) | G.Inc e.val B.val}, g e
    rw [hQ, hI, finsum_mem_union hd₁₂ (Set.toFinite _) (Set.toFinite _),
      finsum_mem_union hd₁₃ (Set.toFinite _) (Set.toFinite _)]
    congr 1
    exact h₂.trans h₃.symm
  · -- Case: `B` is not above `w`; nothing is identified with it.
    refine finsum_congr fun e ↦ finsum_congr_Prop (propext ⟨fun ⟨_, x, hx, hxB⟩ ↦ ?_,
      fun hi ↦ ⟨fun heF ↦ ?_, B.val, hi, D.ρ_of_not_over hBv⟩⟩) fun _ ↦ rfl
    · by_cases hxo : D.Over x
      · exfalso
        have := D.vertexMap_ρ_of_over hxo (D.ρ_mem hxo.1)
        simp only [hxB] at this
        exact hBw this
      · rw [D.ρ_of_not_over hxo] at hxB
        exact hxB ▸ hx
    · exact hBw (D.vertexMap_rep_eq_w_of_mem_F X.prop heF hi)

/-- `T / t₂` is loopless (`DV19.DTMorphism.ZeroChange.loopless_target`). -/
instance : (T.contract {D.t₂.val}).Loopless := D.loopless_target

/-- `G / F` is loopless (`DV19.DTMorphism.ZeroChange.loopless_source`). -/
instance : (G.contract D.F).Loopless := D.loopless_source

/-- The contraction `G / F → T / t₂` as a homomorphism. -/
noncomputable def hom₁ : (G.contract D.F).Hom (T.contract {D.t₂.val}) where
  vertexMap := D.vertexMap₁
  edgeMap := D.edgeMap₁
  map_isLink := fun _ _ _ h ↦ D.map_isLink₁ h

/-- The contracted DT-morphism `G / F → T / t₂`. -/
noncomputable def morphism : DTMorphism (G.contract D.F) (T.contract {D.t₂.val}) where
  toHom := D.hom₁
  vertexIndex X := φ.vertexIndex ⟨D.rep X.val, D.rep_mem X.prop⟩
  edgeIndex e := φ.edgeIndex ⟨e.val, e.prop.1⟩
  vertexIndex_pos _ := φ.vertexIndex_pos _
  edgeIndex_pos _ := φ.edgeIndex_pos _
  balancing := D.balancing₁
  rh X := by
    have h := rh_eq_of_balancing D.hom₁ (fun X ↦ φ.vertexIndex ⟨D.rep X.val, D.rep_mem X.prop⟩)
      (fun e ↦ φ.edgeIndex ⟨e.val, e.prop.1⟩) D.balancing₁ X
    rw [h]
    linarith [D.finsum_inc₁_le X]

omit [Finite V(G)] [Finite E(G)] in
/-- Contracting `t₂` removes an edge of the target. -/
theorem ncard_edgeSet_lt : E(T.contract {D.t₂.val}).ncard < E(T).ncard := by
  rw [edgeSet_contract]
  exact Set.ncard_sdiff_singleton_lt_of_mem D.t₂.prop (Set.toFinite _)

/-- Contracting `F` keeps the genus: the edges of `F` and the vertices above `v` correspond. -/
theorem genus_eq : (G.contract D.F).genus = G.genus := by
  classical
  let P : Set α := {a | D.Over a}
  have hPV : P ⊆ V(G) := fun a ha ↦ ha.1
  -- the vertices of `G / F` are the vertices of `G` not above `v`
  have hV : V(G.contract D.F).ncard = (V(G) \ P).ncard := by
    refine (Set.ncard_congr (s := V(G) \ P) (t := V(G.contract D.F)) (fun a _ ↦ Quot.mk _ a)
      (fun a ha ↦ ⟨a, ha.1, rfl⟩)
      (fun a b ha hb h ↦ ?_) (fun X hX ↦ ?_)).symm
    · rw [D.mk_eq_mk_iff, D.ρ_of_not_over ha.2, D.ρ_of_not_over hb.2] at h
      exact h
    · exact ⟨D.rep X, ⟨D.rep_mem hX, D.not_over_rep hX⟩, D.mk_rep X⟩
  -- the edges above `t₂` correspond to the vertices above `v`
  have hF : (E(G) ∩ D.F).ncard = P.ncard := by
    refine (Set.ncard_congr (s := P) (t := E(G) ∩ D.F) (fun a (ha : D.Over a) ↦
      (D.existsUnique_inc ha.2
      (D.isLink₂.inc_left)).exists.choose.val) (fun a ha ↦ ?_) (fun a b ha hb h ↦ ?_)
      (fun e he ↦ ?_)).symm
    · have := (D.existsUnique_inc ha.2 D.isLink₂.inc_left).exists.choose_spec
      exact ⟨Subtype.prop _, Subtype.prop _, this.2⟩
    · have h1 := (D.existsUnique_inc ha.2 D.isLink₂.inc_left).exists.choose_spec
      have h2 := (D.existsUnique_inc hb.2 D.isLink₂.inc_left).exists.choose_spec
      have := D.eq_of_over_of_inc ha.2 hb.2 h1.1 (Subtype.ext h ▸ h2.1)
      exact congrArg Subtype.val this
    · obtain ⟨heG, he', hes⟩ := he
      obtain ⟨A, hA, hAe⟩ := D.exists_over_of_inc D.isLink₂.inc_left (e := ⟨e, heG⟩) hes
      refine ⟨A.val, ⟨A.prop, hA⟩, ?_⟩
      have := (D.existsUnique_inc hA D.isLink₂.inc_left).unique
        (D.existsUnique_inc hA D.isLink₂.inc_left).exists.choose_spec ⟨hAe, hes⟩
      exact congrArg Subtype.val this
  have hVP := Set.ncard_sdiff_add_ncard_of_subset hPV (Set.toFinite _)
  have hEF := Set.ncard_inter_add_ncard_sdiff_eq_ncard E(G) D.F (Set.toFinite _)
  rw [genus_def, genus_def, edgeSet_contract]
  omega

/-- The contracted morphism has the degree of `φ`, computed over the edge `t₁`. -/
theorem hasDegree [Finite V(T)] (hT : T.IsTree) {d : ℕ} (hd : φ.HasDegree d) :
    D.morphism.HasDegree d := by
  classical
  have hT₁ := hT.contract_singleton D.t₂.val
  have hu : D.u ∈ V(T) := D.isLink₁.right_mem
  let U : V(T.contract {D.t₂.val}) := ⟨Quot.mk _ D.u, ⟨D.u, hu, rfl⟩⟩
  let V₁ : V(T.contract {D.t₂.val}) := ⟨Quot.mk _ D.v.val, ⟨D.v.val, D.v.prop, rfl⟩⟩
  have ht₁' : D.t₁.val ∈ E(T.contract {D.t₂.val}) :=
    ⟨D.t₁.prop, fun h ↦ D.ne (Subtype.ext (Set.mem_singleton_iff.mp h))⟩
  have hl : (T.contract {D.t₂.val}).IsLink D.t₁.val U.val V₁.val :=
    ⟨⟨D.u, D.v.val, D.isLink₁.symm, rfl, rfl⟩, ht₁'.2⟩
  intro X
  rw [D.morphism.degreeAt_eq_degreeAt hT₁.1 X U,
    D.morphism.degreeAt_eq_finsum_edgeIndex (e' := ⟨D.t₁.val, ht₁'⟩) hl,
    ← hd ⟨D.u, hu⟩, φ.degreeAt_eq_finsum_edgeIndex (e' := D.t₁) (w := D.v) D.isLink₁.symm]
  have hsub : E(G.contract D.F) ⊆ E(G) := fun _ h ↦ h.1
  let P : β → Prop := fun b ↦ ∃ hb : b ∈ E(G), φ.edgeMap ⟨b, hb⟩ = D.t₁
  have h₁ : ∀ e : E(G.contract D.F), (∑ᶠ (_ : D.morphism.edgeMap e = ⟨D.t₁.val, ht₁'⟩),
      D.morphism.edgeIndex e) = ∑ᶠ (_ : P e.val), φ.edgeIndex (Set.inclusion hsub e) :=
    fun e ↦ finsum_congr_Prop (propext ⟨fun h ↦ ⟨e.prop.1, by
        have := congrArg Subtype.val h
        exact Subtype.ext this⟩,
      fun ⟨_, h⟩ ↦ by
        have := congrArg Subtype.val h
        exact Subtype.ext this⟩) fun _ ↦ rfl
  rw [finsum_congr h₁, finsum_subtype_cond_eq_of_subset hsub P (fun b hb ⟨_, h⟩ ↦
    ⟨hb, fun ⟨_, h'⟩ ↦ D.ne (h.symm.trans h')⟩)]
  exact finsum_congr fun e ↦ finsum_congr_Prop (propext ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨e.prop, h⟩⟩)
    fun _ ↦ rfl

/-- Every chain of `G` has an edge outside `F`: an edge above `t₂` in `G̃` meets, at its end above
`v`, the edge above `t₁`, in the same chain. -/
theorem exists_mem_notMem_F (hG : G.Connected) {h : Set β} (hh : h ∈ E(combinatorialType G)) :
    ∃ e ∈ h, e ∉ D.F := by
  obtain ⟨e₀, he₀, rfl⟩ := exists_eq_chain_of_mem_edgeSet hh
  by_cases hF : e₀ ∈ D.F
  · obtain ⟨he₀G, hes⟩ := hF
    obtain ⟨A, hA, hAe⟩ := D.exists_over_of_inc D.isLink₂.inc_left (e := ⟨e₀, he₀G⟩) hes
    have hnd : ¬ G.IsDanglingVertex A.val := fun hd ↦
      (deleteDangling_isLink.mp (exists_isLink_of_mem_edgeSet he₀).choose_spec.choose_spec).2.1
        (hd.2 _ hAe)
    obtain ⟨hinc, hdeg⟩ := deleteDangling_incidenceSet_eq_of_degree_eq_two hG A.prop hnd
      (D.degree_eq_two hA)
    obtain ⟨e₁, ⟨he₁A, he₁s⟩, -⟩ := D.existsUnique_inc hA D.isLink₁.inc_left
    have h₁ : G.deleteDangling.Inc e₁.val A.val := by
      have : e₁.val ∈ G.incidenceSet A.val := he₁A
      rw [← hinc] at this
      exact this
    have h₀ : G.deleteDangling.Inc e₀ A.val := by
      have : e₀ ∈ G.incidenceSet A.val := hAe
      rw [← hinc] at this
      exact this
    exact ⟨e₁.val, mem_chain_of_inc hdeg h₀ h₁, fun ⟨_, h⟩ ↦ D.ne (he₁s.symm.trans h)⟩
  · exact ⟨e₀, mem_chain_self he₀, hF⟩

/-- The chains of `G / F` are the chains of `G` without the edges of `F`. -/
theorem chainMap_mem (hG : G.Connected) (hg : 2 ≤ G.genus) (h : E(combinatorialType G)) :
    h.val \ D.F ∈ E(combinatorialType (G.contract D.F)) := by
  have hS := cyclesLeave_of_genus_contract_eq D.genus_eq
  obtain ⟨e, heh, heF⟩ := D.exists_mem_notMem_F hG h.prop
  have heK := mem_edgeSet_deleteDangling_of_mem heh
  rw [val_eq_chain_of_mem heh, ← chain_contract hG hS heK heF]
  exact chain_mem_edgeSet_combinatorialType hG.contract (D.genus_eq ▸ hg)
    ((mem_edgeSet_deleteDangling_contract_iff hG hS).mpr ⟨heK, heF⟩)

/-- The bijection `h ↦ h \ F` from the chains of `G` to those of `G / F`. -/
noncomputable def chainMap (hG : G.Connected) (hg : 2 ≤ G.genus) :
    E(combinatorialType G) → E(combinatorialType (G.contract D.F)) :=
  fun h ↦ ⟨h.val \ D.F, D.chainMap_mem hG hg h⟩

/-- `h ↦ h \ F` is a bijection from the chains of `G` to those of `G / F`. -/
theorem chainMap_bijective (hG : G.Connected) (hg : 2 ≤ G.genus) :
    Function.Bijective (D.chainMap hG hg) := by
  have hS := cyclesLeave_of_genus_contract_eq D.genus_eq
  refine ⟨fun h h' hh ↦ ?_, fun h₁ ↦ ?_⟩
  · obtain ⟨e, heh, heF⟩ := D.exists_mem_notMem_F hG h.prop
    have heh' : e ∈ h'.val := (Set.ext_iff.mp (congrArg Subtype.val hh) e).mp ⟨heh, heF⟩ |>.1
    exact Subtype.ext ((val_eq_chain_of_mem heh).trans (val_eq_chain_of_mem heh').symm)
  · obtain ⟨e, he, hh₁⟩ := exists_eq_chain_of_mem_edgeSet h₁.prop
    obtain ⟨heK, heF⟩ := (mem_edgeSet_deleteDangling_contract_iff hG hS).mp he
    refine ⟨⟨chain G e, chain_mem_edgeSet_combinatorialType hG hg heK⟩, Subtype.ext ?_⟩
    change chain G e \ D.F = h₁.val
    rw [hh₁, chain_contract hG hS heK heF]

/-- Contracting `t₂` keeps the cone: `A_φ` has equal columns at `t₁` and `t₂` (Lemma 25). -/
theorem dimCone_morphism [Fintype E(T)] [Fintype E(T.contract {D.t₂.val})] (hG : G.Connected)
    (hg : 2 ≤ G.genus) : D.morphism.dimCone = φ.dimCone := by
  classical
  rw [finrank_span_cone_eq_rank, finrank_span_cone_eq_rank]
  set f := D.chainMap hG hg
  have hf := D.chainMap_bijective hG hg
  have hsub : E(G.contract D.F) ⊆ E(G) := fun _ h ↦ h.1
  have hentry : ∀ (h : E(combinatorialType G)) (s : E(T.contract {D.t₂.val})),
      D.morphism.edgeLengthMatrix (f h) s = φ.edgeLengthMatrix h ⟨s.val, s.prop.1⟩ := by
    intro h s
    let P : β → Prop := fun b ↦ b ∈ h.val ∧ b ∉ D.F ∧
      ∃ hb : b ∈ E(G), (φ.edgeMap ⟨b, hb⟩).val = s.val
    let g : E(G) → ℝ := fun e ↦ 1 / φ.edgeIndex e
    have h₁ : ∀ e : E(G.contract D.F), (∑ᶠ (_ : e.val ∈ (f h).val ∧
        D.morphism.edgeMap e = s), (1 : ℝ) / D.morphism.edgeIndex e) =
        ∑ᶠ (_ : P e.val), g (Set.inclusion hsub e) :=
      fun e ↦ finsum_congr_Prop (propext ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, e.prop.1, by
          have := congrArg Subtype.val h3
          exact this⟩,
        fun ⟨h1, h2, _, h3⟩ ↦ ⟨⟨h1, h2⟩, Subtype.ext h3⟩⟩) fun _ ↦ rfl
    have h₂ : ∀ e : E(G), (∑ᶠ (_ : e.val ∈ h.val ∧ φ.edgeMap e = ⟨s.val, s.prop.1⟩),
        (1 : ℝ) / φ.edgeIndex e) = ∑ᶠ (_ : P e.val), g e :=
      fun e ↦ finsum_congr_Prop (propext ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun ⟨_, hF⟩ ↦ s.prop.2
          (Set.mem_singleton_iff.mpr (by rw [← congrArg Subtype.val h2, hF])),
          e.prop, by rw [h2]⟩,
        fun ⟨h1, _, _, h3⟩ ↦ ⟨h1, Subtype.ext h3⟩⟩) fun _ ↦ rfl
    simp only [edgeLengthMatrix]
    rw [finsum_congr h₁, finsum_congr h₂]
    exact finsum_subtype_cond_eq_of_subset hsub P (fun b hb (hP : P b) ↦ ⟨hb, hP.2.1⟩) g
  let eq := (Equiv.ofBijective f hf).symm
  have hrow : ∀ i', i' = f (eq i') := fun i' ↦ (Equiv.ofBijective_apply_symm_apply f hf i').symm
  have ht₁' : D.t₁.val ∈ E(T.contract {D.t₂.val}) :=
    ⟨D.t₁.prop, fun h ↦ D.ne (Subtype.ext (Set.mem_singleton_iff.mp h))⟩
  refine Matrix.rank_eq_of_forall_col _ _ eq (fun s ↦ ⟨⟨s.val, s.prop.1⟩, fun i' ↦ ?_⟩)
    (fun j ↦ .inr ?_)
  · conv_lhs => rw [hrow i']
    exact hentry _ s
  · by_cases hj : j = D.t₂
    · refine ⟨⟨D.t₁.val, ht₁'⟩, fun i' ↦ ?_⟩
      conv_lhs => rw [hrow i']
      rw [hentry, hj]
      exact φ.edgeLengthMatrix_apply_eq_of_change_eq_zero hG D.degree_eq D.isLink₁.inc_left
        D.isLink₂.inc_left D.ne D.change_eq _
    · refine ⟨⟨j.val, j.prop, fun h ↦ hj (Subtype.ext (Set.mem_singleton_iff.mp h))⟩,
        fun i' ↦ ?_⟩
      conv_lhs => rw [hrow i']
      exact hentry _ _

end ZeroChange

/-- A DT-morphism of some degree from a nonempty finite graph is onto the vertices of the target,
so the target has finitely many vertices. -/
theorem finite_vertexSet_of_hasDegree [Finite V(G)] (hG : V(G).Nonempty) {d : ℕ}
    (hd : φ.HasDegree d) : V(T).Finite := by
  classical
  have := Fintype.ofFinite V(G)
  obtain ⟨A₀, hA₀⟩ := hG
  have hpos : 0 < d := by
    rw [← hd (φ.vertexMap ⟨A₀, hA₀⟩), degreeAt, finsum_cond_eq_sum_of_cond_iff _
      (t := ({A | φ.vertexMap A = φ.vertexMap ⟨A₀, hA₀⟩} : Finset V(G))) (by simp)]
    exact (φ.vertexIndex_pos ⟨A₀, hA₀⟩).trans_le (Finset.single_le_sum
      (f := φ.vertexIndex) (fun _ _ ↦ Nat.zero_le _) (by simp))
  refine (Set.finite_range fun A : V(G) ↦ (φ.vertexMap A).val).subset fun v hv ↦ ?_
  by_contra hne
  have h0 : φ.degreeAt ⟨v, hv⟩ = 0 := by
    rw [degreeAt, finsum_cond_eq_sum_of_cond_iff _
      (t := ({A | φ.vertexMap A = ⟨v, hv⟩} : Finset V(G))) (by simp)]
    refine Finset.sum_eq_zero fun A hA ↦ absurd ⟨A, ?_⟩ hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
    simp [hA]
  have := hd ⟨v, hv⟩
  omega

/-- Step (c): contracting an edge at a divalent vertex of change `0`. -/
theorem exists_contract_of_change_eq_zero [Finite V(G)] [Finite E(G)] [Fintype E(T)]
    (hG : G.Connected) (hT : T.IsTree) (hg : 2 ≤ G.genus) {d : ℕ} (hd : φ.HasDegree d)
    {v : V(T)} (hv : T.degree v.val = 2) (hch : φ.change v < 1) :
    ∃ (α₁ : Type u) (α₁' : Type u') (G₁ : Graph α₁ β) (T₁ : Graph α₁' β') (_ : G₁.Loopless)
      (_ : T₁.Loopless) (φ₁ : DTMorphism G₁ T₁) (_ : Finite V(G₁)) (_ : Finite E(G₁))
      (_ : Fintype E(T₁)), E(T₁).ncard < E(T).ncard ∧ G₁.Connected ∧ T₁.IsTree ∧
      G₁.genus = G.genus ∧ φ₁.dimCone = φ.dimCone ∧ φ₁.HasDegree d := by
  classical
  have : Finite V(T) := (φ.finite_vertexSet_of_hasDegree hG.nonempty hd).to_subtype
  have hch0 : φ.change v = 0 := by
    have : 0 ≤ φ.change v := finsum_nonneg fun A ↦ finsum_nonneg fun _ ↦ φ.r_nonneg A
    omega
  obtain ⟨t₁, t₂, hne, h12⟩ := exists_inc_iff_of_degree_eq_two hv
  obtain ⟨u, hu⟩ := (h12 t₁).mpr (.inl rfl)
  obtain ⟨w, hw⟩ := (h12 t₂).mpr (.inr rfl)
  have huw : u ≠ w := fun h ↦ hne (Subtype.ext (hT.2.eq_of_isLink (h ▸ hw) hu))
  let D : φ.ZeroChange := ⟨v, t₁, t₂, u, w, hv, hch0, hne, h12, hu, hw, huw⟩
  have iE : Fintype E(T.contract {D.t₂.val}) := Fintype.ofFinite _
  have := D.loopless_target
  have := D.loopless_source
  exact ⟨_, _, G.contract D.F, T.contract {D.t₂.val}, inferInstance, inferInstance, D.morphism,
    inferInstance, inferInstance, iE, D.ncard_edgeSet_lt, hG.contract,
    hT.contract_singleton _, D.genus_eq, D.dimCone_morphism hG hg, D.hasDegree hT hd⟩

end Contraction

/-- A DT-morphism that is not a combinatorial type has a dangling edge fibre or a divalent target
vertex of change `0`. A dangling vertex fibre over a vertex with an edge forces a dangling edge
fibre there; a target vertex without edges would make the target a point and `G` edgeless. -/
theorem exists_of_not_isCombinatorialType [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    (hT : T.Connected) (hg : 1 ≤ G.genus) (h : ¬ φ.IsCombinatorialType) :
    (∃ t, φ.IsDanglingEdgeFibre t) ∨ ∃ v : V(T), T.degree v.val = 2 ∧ φ.change v < 1 := by
  by_contra hne
  simp only [not_or, not_exists, not_and, not_lt] at hne
  obtain ⟨hE, hch⟩ := hne
  refine h ⟨fun v hv ↦ ?_, hE, hch⟩
  -- a non-dangling edge of `G`
  obtain ⟨x₀, hx₀, hnx₀⟩ := exists_not_isDanglingVertex hG hg
  have : ∃ e₀, G.Inc e₀ x₀ ∧ ¬ G.IsDanglingEdge e₀ := by
    by_contra hc
    push Not at hc
    exact hnx₀ ⟨hx₀, hc⟩
  obtain ⟨e₀, he₀, -⟩ := this
  obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet (φ.edgeMap ⟨e₀, he₀.edge_mem⟩).prop
  by_cases hvt : ∃ t : E(T), T.Inc t.val v.val
  · obtain ⟨t, ht⟩ := hvt
    have hnt := hE t
    simp only [IsDanglingEdgeFibre, not_forall] at hnt
    obtain ⟨e, het, hnd⟩ := hnt
    obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet e.prop
    have hl := φ.map_isLink (e := e) (x := ⟨x, hxy.left_mem⟩) (y := ⟨y, hxy.right_mem⟩) hxy
    rw [het] at hl
    rcases ht.eq_or_eq_of_isLink hl with hv' | hv'
    · exact hnd ((hv ⟨x, hxy.left_mem⟩ (Subtype.ext hv'.symm)).2 _ hxy.inc_left)
    · exact hnd ((hv ⟨y, hxy.right_mem⟩ (Subtype.ext hv'.symm)).2 _ hxy.inc_right)
  · push Not at hvt
    have hva : v.val ≠ a := fun h' ↦ hvt _ (h' ▸ hab.inc_left)
    obtain ⟨f, w, hf, -⟩ := (hT.reachable v.prop hab.left_mem).exists_isLink_ne hva
    exact hvt ⟨f, hf.edge_mem⟩ hf.inc_left

/-- The statement of `exists_isCombinatorialType`, for the induction on `|E(T)|`. -/
private def TypeExistsStatement (n : ℕ) : Prop :=
  ∀ (α : Type u) (β : Type v) (α' : Type u') (β' : Type v') (G : Graph α β) (T : Graph α' β')
    (_ : G.Loopless) (_ : T.Loopless) (φ : DTMorphism G T) (_ : Finite V(G)) (_ : Finite E(G))
    (_ : Fintype E(T)), E(T).ncard = n → G.Connected → T.IsTree → ∀ d : ℕ, φ.HasDegree d →
    2 ≤ G.genus →
    ∃ (α₁ : Type u) (β₁ : Type v) (α₁' : Type u') (β₁' : Type v') (G₀ : Graph α₁ β₁)
      (T₀ : Graph α₁' β₁') (_ : G₀.Loopless) (_ : T₀.Loopless) (φ₀ : DTMorphism G₀ T₀)
      (_ : Finite V(G₀)) (_ : Finite E(G₀)) (_ : Fintype E(T₀)), G₀.Connected ∧
      φ₀.IsCombinatorialType ∧ T₀.IsTree ∧ G₀.genus = G.genus ∧ φ₀.dimCone = φ.dimCone ∧
      ∃ k ≤ d, φ₀.HasDegree k

/-- `exists_isCombinatorialType` for targets with `n` edges, by strong induction on `n`. -/
private theorem typeExistsStatement (n : ℕ) : TypeExistsStatement.{u, v, u', v'} n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro α β α' β' G T iG iT φ iV iE iE' hn hG hT d hd hg
  by_cases hc : φ.IsCombinatorialType
  · exact ⟨α, β, α', β', G, T, iG, iT, φ, iV, iE, iE', hG, hc, hT, rfl, rfl, d, le_rfl, hd⟩
  rcases φ.exists_of_not_isCombinatorialType hG hT.connected (by omega) hc with
    ⟨t, ht⟩ | ⟨v, hv, hch⟩
  · -- Case: a dangling edge fibre.
    obtain ⟨G₀, T₀, iG₀, iT₀, φ₀, iE₀, hle, hlt, hG₀, hT₀, hgG₀, hdim, k, hk, hdk⟩ :=
      φ.exists_restrict_of_isDanglingEdgeFibre hG hT hg hd ht
    have iV₀ : Finite V(G₀) := Finite.Set.subset V(G) hle.vertexSet_mono
    have iE₀' : Finite E(G₀) := Finite.Set.subset E(G) hle.edgeSet_mono
    obtain ⟨α₁, β₁, α₁', β₁', G₂, T₂, i₁, i₂, φ₂, i₃, i₄, i₅, h₁, h₂, h₃, h₄, h₅, k', hk', h₆⟩ :=
      ih _ (hn ▸ hlt) α β α' β' G₀ T₀ iG₀ iT₀ φ₀ iV₀ iE₀' iE₀ rfl hG₀ hT₀ k hdk (hgG₀ ▸ hg)
    exact ⟨α₁, β₁, α₁', β₁', G₂, T₂, i₁, i₂, φ₂, i₃, i₄, i₅, h₁, h₂, h₃, h₄.trans hgG₀,
      h₅.trans hdim, k', hk'.trans hk, h₆⟩
  · -- Case: a divalent vertex of change `0`.
    obtain ⟨α₁, α₁', G₁, T₁, iG₁, iT₁, φ₁, iV₁, iE₁, iE₁', hlt, hG₁, hT₁, hg₁, hdim, hd₁⟩ :=
      φ.exists_contract_of_change_eq_zero hG hT hg hd hv hch
    obtain ⟨α₂, β₂, α₂', β₂', G₂, T₂, i₁, i₂, φ₂, i₃, i₄, i₅, h₁, h₂, h₃, h₄, h₅, k', hk', h₆⟩ :=
      ih _ (hn ▸ hlt) α₁ β α₁' β' G₁ T₁ iG₁ iT₁ φ₁ iV₁ iE₁ iE₁' rfl hG₁ hT₁ d hd₁ (hg₁ ▸ hg)
    exact ⟨α₂, β₂, α₂', β₂', G₂, T₂, i₁, i₂, φ₂, i₃, i₄, i₅, h₁, h₂, h₃, h₄.trans hg₁,
      h₅.trans hdim, k', hk', h₆⟩

/-- The combinatorial type of a DT-morphism to a tree exists. -/
theorem exists_isCombinatorialType [Finite V(G)] [Finite E(G)] [Fintype E(T)]
    (hG : G.Connected) (hT : T.IsTree) {d : ℕ} (hd : φ.HasDegree d) (hg : 2 ≤ G.genus) :
    ∃ (α₁ : Type u) (β₁ : Type v) (α₁' : Type u') (β₁' : Type v') (G₀ : Graph α₁ β₁)
      (T₀ : Graph α₁' β₁') (_ : G₀.Loopless) (_ : T₀.Loopless) (φ₀ : DTMorphism G₀ T₀)
      (_ : Finite V(G₀)) (_ : Finite E(G₀)) (_ : Fintype E(T₀)), G₀.Connected ∧
      φ₀.IsCombinatorialType ∧ T₀.IsTree ∧ G₀.genus = G.genus ∧ φ₀.dimCone = φ.dimCone ∧
      ∃ k ≤ d, φ₀.HasDegree k := by
  have h := typeExistsStatement.{u, v, u', v'} E(T).ncard
  exact h α β α' β' G T inferInstance inferInstance φ inferInstance inferInstance inferInstance rfl
    hG hT d hd hg

end DV19.DTMorphism
