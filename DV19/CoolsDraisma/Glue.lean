/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Morphism.Basic
public import DV19.ForMathlib.Graph.Genus
public import DV19.ForMathlib.Graph.Subdivide
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Set.Finite.Range

/-!
# Gluing a new sheet ([CD18], L790–L811)

[CD18] builds its morphisms from gluing data: copies ("sheets") of a tree `T`, glued at points.
On DT-morphisms the basic step is `DV19.DTMorphism.glueSheet`: from `φ : G → T` and vertices
`z i` of `G` with distinct images, glue a new copy of `T` to `G`, the copy of `φ(z i)` being `z i`.
The degree goes up by 1 (`DV19.DTMorphism.glueSheet_hasDegree`) and the genus by `n - 1` for `n`
glue points over a tree (`DV19.DTMorphism.genus_sheetGraph`). Starting from the identity of a tree
(`DV19.DTMorphism.id`), gluing a second sheet at two vertices gives the double cover of a cycle,
and a third sheet at three vertices glues in [CD18]'s tripod; this is how CoolsDraisma/GenusThree
builds its morphisms.

Not in Mathlib or Tau Ceti (DV19's DT-morphisms are bespoke, Morphism/Basic).

## Main definitions

* `DV19.DTMorphism.id`: the identity, all indices 1.
* `DV19.DTMorphism.sheetGraph`, `DV19.DTMorphism.glueSheet`.

## Main statements

* `DV19.DTMorphism.id_hasDegree`, `DV19.DTMorphism.glueSheet_hasDegree`.
* `DV19.DTMorphism.connected_sheetGraph`, `DV19.DTMorphism.genus_sheetGraph`.
-/

@[expose] public section

open Graph

namespace DV19

namespace DTMorphism

variable {α β α' β' : Type*} {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless]

/-- The identity DT-morphism of a loopless graph, all indices 1. -/
def id (T : Graph α' β') [T.Loopless] : DTMorphism T T where
  vertexMap := _root_.id
  edgeMap := _root_.id
  map_isLink _ _ _ h := h
  vertexIndex _ := 1
  edgeIndex _ := 1
  vertexIndex_pos _ := one_pos
  edgeIndex_pos _ := one_pos
  balancing A e' he' := by
    classical
    rw [finsum_cond_eq_sum_of_cond_iff _ (t := {e'}) fun {f} _ ↦ ?_, Finset.sum_singleton]
    rw [Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ he', h⟩⟩
  rh A := by simp

theorem id_hasDegree (T : Graph α' β') [T.Loopless] : (DTMorphism.id T).HasDegree 1 := by
  classical
  intro v
  rw [degreeAt, finsum_cond_eq_sum_of_cond_iff _ (t := {v}) fun {A} _ ↦ ?_, Finset.sum_singleton]
  · rfl
  · rw [Finset.mem_singleton]
    rfl

section Sheet

variable (φ : DTMorphism G T) {ι : Type*} (z : ι → V(G))

/-- The glue points `φ(z i)` of `T`. -/
def gluePoints : Set α' := Set.range fun i ↦ (φ.vertexMap (z i)).val

open scoped Classical in
/-- The vertex of the new sheet over `q`: the glue vertex `z i` if `q = φ(z i)`, else a new
vertex `inr q`. -/
noncomputable def sheetPoint (q : α') : α ⊕ α' :=
  if h : ∃ i, (φ.vertexMap (z i)).val = q then Sum.inl (z h.choose).val else Sum.inr q

theorem sheetPoint_of_notMem {q : α'} (hq : q ∉ φ.gluePoints z) : φ.sheetPoint z q = .inr q := by
  rw [sheetPoint, dite_eq_right]
  rintro ⟨i, hi⟩
  exact hq ⟨i, hi⟩

theorem sheetPoint_of_eq (hz : Function.Injective fun i ↦ φ.vertexMap (z i)) (i : ι) :
    φ.sheetPoint z (φ.vertexMap (z i)).val = .inl (z i).val := by
  have h : ∃ j, (φ.vertexMap (z j)).val = (φ.vertexMap (z i)).val := ⟨i, rfl⟩
  rw [sheetPoint, dite_eq_left h, hz (Subtype.ext h.choose_spec)]

theorem sheetPoint_mem {q : α'} (hq : q ∈ V(T)) :
    φ.sheetPoint z q ∈ Sum.inl '' V(G) ∪ Sum.inr '' (V(T) \ φ.gluePoints z) := by
  by_cases h : ∃ i, (φ.vertexMap (z i)).val = q
  · rw [sheetPoint, dite_eq_left h]
    exact Or.inl ⟨_, (z h.choose).prop, rfl⟩
  · rw [sheetPoint, dite_eq_right h]
    exact Or.inr ⟨q, ⟨hq, fun ⟨i, hi⟩ ↦ h ⟨i, hi⟩⟩, rfl⟩

/-- `φ` with a new sheet: a copy of `T` glued to `G` at the vertices `z i`, the copy of `φ(z i)`
being `z i` itself. -/
def sheetGraph : Graph (α ⊕ α') (β ⊕ β') where
  vertexSet := Sum.inl '' V(G) ∪ Sum.inr '' (V(T) \ φ.gluePoints z)
  IsLink f a b := Sum.elim (fun e ↦ ∃ x y, G.IsLink e x y ∧ a = .inl x ∧ b = .inl y)
    (fun t ↦ ∃ q r, T.IsLink t q r ∧ a = φ.sheetPoint z q ∧ b = φ.sheetPoint z r) f
  isLink_symm := by
    rintro (e | t) - <;> refine ⟨fun a b h ↦ ?_⟩
    · obtain ⟨x, y, h, rfl, rfl⟩ := h
      exact ⟨y, x, h.symm, rfl, rfl⟩
    · obtain ⟨q, r, h, rfl, rfl⟩ := h
      exact ⟨r, q, h.symm, rfl, rfl⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro (e | t) a b c d
    · rintro ⟨x, y, h, rfl, rfl⟩ ⟨x', y', h', rfl, rfl⟩
      rcases h.left_eq_or_eq h' with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
    · rintro ⟨q, r, h, rfl, rfl⟩ ⟨q', r', h', rfl, rfl⟩
      rcases h.left_eq_or_eq h' with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
  left_mem_of_isLink := by
    rintro (e | t) a b
    · rintro ⟨x, y, h, rfl, rfl⟩
      exact Or.inl ⟨x, h.left_mem, rfl⟩
    · rintro ⟨q, r, h, rfl, -⟩
      exact φ.sheetPoint_mem z h.left_mem

variable {φ z}

theorem sheetGraph_isLink_inl {e : β} {a b : α ⊕ α'} :
    (φ.sheetGraph z).IsLink (.inl e) a b ↔ ∃ x y, G.IsLink e x y ∧ a = .inl x ∧ b = .inl y :=
  Iff.rfl

theorem sheetGraph_isLink_inr {t : β'} {a b : α ⊕ α'} :
    (φ.sheetGraph z).IsLink (.inr t) a b ↔
      ∃ q r, T.IsLink t q r ∧ a = φ.sheetPoint z q ∧ b = φ.sheetPoint z r :=
  Iff.rfl

theorem vertexSet_sheetGraph :
    V(φ.sheetGraph z) = Sum.inl '' V(G) ∪ Sum.inr '' (V(T) \ φ.gluePoints z) := rfl

theorem sheetGraph_isLink_inl_inl {e : β} {x y : α} :
    (φ.sheetGraph z).IsLink (.inl e) (.inl x) (.inl y) ↔ G.IsLink e x y := by
  rw [sheetGraph_isLink_inl]
  constructor
  · rintro ⟨x', y', h, hx, hy⟩
    rwa [Sum.inl_injective hx, Sum.inl_injective hy]
  · exact fun h ↦ ⟨x, y, h, rfl, rfl⟩

theorem edgeSet_sheetGraph : E(φ.sheetGraph z) = Sum.inl '' E(G) ∪ Sum.inr '' E(T) := by
  ext (e | t)
  · simp only [Set.mem_union, Set.mem_image, Sum.inl.injEq, exists_eq_right, reduceCtorEq,
      and_false, exists_false, or_false]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨a, b, x, y, hl, -, -⟩ := exists_isLink_of_mem_edgeSet h
      exact hl.edge_mem
    · obtain ⟨x, y, hl⟩ := exists_isLink_of_mem_edgeSet h
      exact (φ.sheetGraph z).edge_mem_iff_exists_isLink _ |>.mpr ⟨_, _, x, y, hl, rfl, rfl⟩
  · simp only [Set.mem_union, Set.mem_image, reduceCtorEq, and_false, exists_false,
      Sum.inr.injEq, exists_eq_right, false_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨a, b, q, r, hl, -, -⟩ := exists_isLink_of_mem_edgeSet h
      exact hl.edge_mem
    · obtain ⟨q, r, hl⟩ := exists_isLink_of_mem_edgeSet h
      exact (φ.sheetGraph z).edge_mem_iff_exists_isLink _ |>.mpr ⟨_, _, q, r, hl, rfl, rfl⟩

theorem mem_of_inl_mem_sheetGraph {x : α} (h : Sum.inl x ∈ V(φ.sheetGraph z)) : x ∈ V(G) := by
  rcases h with ⟨x', hx', h⟩ | ⟨_, _, h⟩
  · exact Sum.inl_injective h ▸ hx'
  · exact (Sum.inr_ne_inl h).elim

theorem mem_of_inr_mem_sheetGraph {q : α'} (h : Sum.inr q ∈ V(φ.sheetGraph z)) :
    q ∈ V(T) ∧ q ∉ φ.gluePoints z := by
  rcases h with ⟨_, _, h⟩ | ⟨q', hq', h⟩
  · exact (Sum.inl_ne_inr h).elim
  · exact Sum.inr_injective h ▸ hq'

theorem mem_of_inl_mem_edgeSet_sheetGraph {e : β} (h : Sum.inl e ∈ E(φ.sheetGraph z)) :
    e ∈ E(G) := by
  rw [edgeSet_sheetGraph] at h
  rcases h with ⟨e', he', h⟩ | ⟨_, _, h⟩
  · exact Sum.inl_injective h ▸ he'
  · exact (Sum.inr_ne_inl h).elim

theorem mem_of_inr_mem_edgeSet_sheetGraph {t : β'} (h : Sum.inr t ∈ E(φ.sheetGraph z)) :
    t ∈ E(T) := by
  rw [edgeSet_sheetGraph] at h
  rcases h with ⟨_, _, h⟩ | ⟨t', ht', h⟩
  · exact (Sum.inl_ne_inr h).elim
  · exact Sum.inr_injective h ▸ ht'

variable (hz : Function.Injective fun i ↦ φ.vertexMap (z i))
include hz

theorem sheetPoint_injOn : Set.InjOn (φ.sheetPoint z) V(T) := by
  intro q hq r hr h
  by_cases hq' : q ∈ φ.gluePoints z <;> by_cases hr' : r ∈ φ.gluePoints z
  · obtain ⟨i, rfl⟩ := hq'
    obtain ⟨j, rfl⟩ := hr'
    rw [φ.sheetPoint_of_eq z hz, φ.sheetPoint_of_eq z hz] at h
    have hij : z i = z j := Subtype.ext (Sum.inl_injective h)
    simp only [hij]
  · obtain ⟨i, rfl⟩ := hq'
    rw [φ.sheetPoint_of_eq z hz, φ.sheetPoint_of_notMem z hr'] at h
    exact (Sum.inl_ne_inr h).elim
  · obtain ⟨j, rfl⟩ := hr'
    rw [φ.sheetPoint_of_notMem z hq', φ.sheetPoint_of_eq z hz] at h
    exact (Sum.inr_ne_inl h).elim
  · rw [φ.sheetPoint_of_notMem z hq', φ.sheetPoint_of_notMem z hr'] at h
    exact Sum.inr_injective h

theorem sheetPoint_eq_inl_iff {q : α'} (hq : q ∈ V(T)) {x : α} :
    φ.sheetPoint z q = .inl x ↔ ∃ i, (z i).val = x ∧ (φ.vertexMap (z i)).val = q := by
  constructor
  · intro h
    by_cases hq' : q ∈ φ.gluePoints z
    · obtain ⟨i, rfl⟩ := hq'
      rw [φ.sheetPoint_of_eq z hz] at h
      exact ⟨i, Sum.inl_injective h, rfl⟩
    · rw [φ.sheetPoint_of_notMem z hq'] at h
      exact (Sum.inr_ne_inl h).elim
  · rintro ⟨i, rfl, rfl⟩
    exact φ.sheetPoint_of_eq z hz i

omit hz in
theorem sheetPoint_eq_inr_iff {q r : α'} :
    φ.sheetPoint z q = .inr r ↔ q = r ∧ q ∉ φ.gluePoints z := by
  constructor
  · intro h
    by_cases hq' : q ∈ φ.gluePoints z
    · obtain ⟨i, rfl⟩ := hq'
      unfold sheetPoint at h
      rw [dite_eq_left ⟨i, rfl⟩] at h
      exact (Sum.inl_ne_inr h).elim
    · rw [φ.sheetPoint_of_notMem z hq'] at h
      exact ⟨Sum.inr_injective h, hq'⟩
  · rintro ⟨rfl, hq⟩
    exact φ.sheetPoint_of_notMem z hq

theorem sheetGraph_loopless : (φ.sheetGraph z).Loopless := by
  refine ⟨fun f a h ↦ ?_⟩
  rcases f with e | t
  · obtain ⟨x, y, hl, rfl, hxy⟩ := h
    obtain rfl := Sum.inl_injective hxy
    exact G.not_isLoopAt e x hl
  · obtain ⟨q, r, hl, rfl, hqr⟩ := h
    obtain rfl := sheetPoint_injOn hz hl.right_mem hl.left_mem hqr.symm
    exact T.not_isLoopAt t _ hl

omit hz in
theorem sheetGraph_inc_inl_inl {e : β} {x : α} :
    (φ.sheetGraph z).Inc (.inl e) (.inl x) ↔ G.Inc e x := by
  constructor
  · rintro ⟨b, x', y, hl, hx, -⟩
    obtain rfl := Sum.inl_injective hx
    exact hl.inc_left
  · rintro ⟨y, hl⟩
    exact ⟨_, x, y, hl, rfl, rfl⟩

omit hz in
theorem not_sheetGraph_inc_inl_inr {e : β} {q : α'} : ¬ (φ.sheetGraph z).Inc (.inl e) (.inr q) := by
  rintro ⟨b, x, y, -, hx, -⟩
  exact Sum.inr_ne_inl hx

theorem sheetGraph_inc_inr_inl {t : β'} {x : α} :
    (φ.sheetGraph z).Inc (.inr t) (.inl x) ↔
      ∃ i, (z i).val = x ∧ T.Inc t (φ.vertexMap (z i)).val := by
  constructor
  · rintro ⟨b, q, r, hl, hx, -⟩
    obtain ⟨i, hi, rfl⟩ := (sheetPoint_eq_inl_iff hz hl.left_mem).mp hx.symm
    exact ⟨i, hi, hl.inc_left⟩
  · rintro ⟨i, rfl, r, hl⟩
    exact ⟨_, _, r, hl, (φ.sheetPoint_of_eq z hz i).symm, rfl⟩

omit hz in
theorem sheetGraph_inc_inr_inr {t : β'} {q : α'} :
    (φ.sheetGraph z).Inc (.inr t) (.inr q) ↔ T.Inc t q ∧ q ∉ φ.gluePoints z := by
  constructor
  · rintro ⟨b, q', r, hl, hq, -⟩
    obtain ⟨rfl, hq'⟩ := sheetPoint_eq_inr_iff.mp hq.symm
    exact ⟨hl.inc_left, hq'⟩
  · rintro ⟨⟨r, hl⟩, hq⟩
    exact ⟨_, q, r, hl, (φ.sheetPoint_of_notMem z hq).symm, rfl⟩

/-- The valency of an old vertex grows by the valency of its image if it is a glue vertex. -/
theorem degree_sheetGraph_inl [Finite E(G)] [Finite E(T)] {x : α} :
    (φ.sheetGraph z).degree (.inl x) = G.degree x +
      {t | ∃ i, (z i).val = x ∧ T.Inc t (φ.vertexMap (z i)).val}.ncard := by
  have := sheetGraph_loopless hz
  rw [degree_eq_incidenceCount, degree_eq_incidenceCount, incidenceCount_def, incidenceCount_def]
  have hsplit : (φ.sheetGraph z).incidenceSet (.inl x) = Sum.inl '' G.incidenceSet x ∪
      Sum.inr '' {t | ∃ i, (z i).val = x ∧ T.Inc t (φ.vertexMap (z i)).val} := by
    ext (e | t)
    · simp only [mem_incidenceSet, Set.mem_union, Set.mem_image, Sum.inl.injEq, exists_eq_right,
        reduceCtorEq, and_false, exists_false, or_false]
      exact sheetGraph_inc_inl_inl
    · simp only [mem_incidenceSet, Set.mem_union, Set.mem_image, reduceCtorEq, and_false,
        exists_false, Sum.inr.injEq, exists_eq_right, false_or]
      exact sheetGraph_inc_inr_inl hz
  have hfin : {t | ∃ i, (z i).val = x ∧ T.Inc t (φ.vertexMap (z i)).val}.Finite :=
    (Set.toFinite E(T)).subset fun t ⟨_, _, ht⟩ ↦ ht.edge_mem
  rw [hsplit, Set.ncard_union_eq ?_ ((G.finite_incidenceSet x).image _) (hfin.image _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]
  rw [Set.disjoint_left]
  rintro _ ⟨e, -, rfl⟩ ⟨t, -, h⟩
  exact Sum.inr_ne_inl h

theorem degree_sheetGraph_inr [Finite E(G)] [Finite E(T)] {q : α'} (hq : q ∉ φ.gluePoints z) :
    (φ.sheetGraph z).degree (.inr q) = T.degree q := by
  have := sheetGraph_loopless hz
  rw [degree_eq_incidenceCount, degree_eq_incidenceCount, incidenceCount_def, incidenceCount_def]
  have hsplit : (φ.sheetGraph z).incidenceSet (.inr q) = Sum.inr '' T.incidenceSet q := by
    ext (e | t)
    · simp only [mem_incidenceSet, Set.mem_image, reduceCtorEq, and_false, exists_false,
        iff_false]
      exact not_sheetGraph_inc_inl_inr
    · simp only [mem_incidenceSet, Set.mem_image, Sum.inr.injEq, exists_eq_right]
      rw [sheetGraph_inc_inr_inr]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hq⟩⟩
  rw [hsplit, Set.ncard_image_of_injective _ Sum.inr_injective]

omit hz in
theorem inl_mem_edgeSet_sheetGraph (e : E(G)) : Sum.inl e.val ∈ E(φ.sheetGraph z) := by
  rw [edgeSet_sheetGraph]
  exact Or.inl ⟨e.val, e.prop, rfl⟩

omit hz in
theorem inr_mem_edgeSet_sheetGraph (t : E(T)) : Sum.inr t.val ∈ E(φ.sheetGraph z) := by
  rw [edgeSet_sheetGraph]
  exact Or.inr ⟨t.val, t.prop, rfl⟩

omit hz in
theorem finsum_edgeSet_sheetGraph [Finite E(G)] [Finite E(T)] {M : Type*} [AddCommMonoid M]
    (g : E(φ.sheetGraph z) → M) :
    ∑ᶠ f, g f = (∑ᶠ e : E(G), g ⟨.inl e.val, inl_mem_edgeSet_sheetGraph e⟩) +
      ∑ᶠ t : E(T), g ⟨.inr t.val, inr_mem_edgeSet_sheetGraph t⟩ := by
  classical
  have : Fintype E(G) := Fintype.ofFinite _
  have : Fintype E(T) := Fintype.ofFinite _
  have : Finite E(φ.sheetGraph z) := by
    rw [edgeSet_sheetGraph]
    exact ((Set.toFinite _).image _ |>.union ((Set.toFinite _).image _)).to_subtype
  have : Fintype E(φ.sheetGraph z) := Fintype.ofFinite _
  let eqv : E(G) ⊕ E(T) ≃ E(φ.sheetGraph z) :=
    { toFun := Sum.elim (fun e ↦ ⟨.inl e.val, inl_mem_edgeSet_sheetGraph e⟩)
        (fun t ↦ ⟨.inr t.val, inr_mem_edgeSet_sheetGraph t⟩)
      invFun := fun
        | ⟨.inl e, h⟩ => Sum.inl ⟨e, mem_of_inl_mem_edgeSet_sheetGraph h⟩
        | ⟨.inr t, h⟩ => Sum.inr ⟨t, mem_of_inr_mem_edgeSet_sheetGraph h⟩
      left_inv := by rintro (e | t) <;> rfl
      right_inv := by rintro ⟨e | t, h⟩ <;> rfl }
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Fintype.sum_equiv eqv _ _ fun _ ↦ rfl, Fintype.sum_sum_type]
  rfl

end Sheet

section GlueSheet

variable (φ : DTMorphism G T) {ι : Type*} (z : ι → V(G))
  (hz : Function.Injective fun i ↦ φ.vertexMap (z i))

/-- The vertex map of `DV19.DTMorphism.glueSheet`. -/
def sheetVertexMap : V(φ.sheetGraph z) → V(T) := fun
  | ⟨.inl x, h⟩ => φ.vertexMap ⟨x, mem_of_inl_mem_sheetGraph h⟩
  | ⟨.inr q, h⟩ => ⟨q, (mem_of_inr_mem_sheetGraph h).1⟩

include hz in
theorem val_sheetVertexMap_sheetPoint {q : α'} (hq : q ∈ V(T))
    (h : φ.sheetPoint z q ∈ V(φ.sheetGraph z)) :
    (φ.sheetVertexMap z ⟨φ.sheetPoint z q, h⟩).val = q := by
  suffices ∀ a (ha : a ∈ V(φ.sheetGraph z)), a = φ.sheetPoint z q →
      (φ.sheetVertexMap z ⟨a, ha⟩).val = q from this _ h rfl
  rintro (x | r) ha he
  · obtain ⟨i, rfl, rfl⟩ := (sheetPoint_eq_inl_iff hz hq).mp he.symm
    rfl
  · obtain ⟨rfl, -⟩ := sheetPoint_eq_inr_iff.mp he.symm
    rfl

include hz in
open scoped Classical in
/-- DV19, Def. 10, for [CD18]'s gluing (L790–L811): a new sheet, a copy of `T`, glued to `G` at the
vertices `z i`. Old vertices and edges keep their images and indices, except that a glue vertex
gains 1; the new sheet maps identically with index 1. (`φ.sheetGraph z` is loopless when the
`φ(z i)` are distinct, `DV19.DTMorphism.sheetGraph_loopless`.) -/
noncomputable def glueSheet [Finite E(G)] [Finite E(T)] [(φ.sheetGraph z).Loopless] :
    DTMorphism (φ.sheetGraph z) T where
  vertexMap := φ.sheetVertexMap z
  edgeMap := fun
    | ⟨.inl e, h⟩ => φ.edgeMap ⟨e, mem_of_inl_mem_edgeSet_sheetGraph h⟩
    | ⟨.inr t, h⟩ => ⟨t, mem_of_inr_mem_edgeSet_sheetGraph h⟩
  map_isLink := by
    rintro ⟨e | t, hf⟩ ⟨a, ha⟩ ⟨b, hb⟩ h
    · obtain ⟨x, y, hl, rfl, rfl⟩ := h
      exact φ.map_isLink (e := ⟨e, mem_of_inl_mem_edgeSet_sheetGraph hf⟩)
        (x := ⟨x, mem_of_inl_mem_sheetGraph ha⟩) (y := ⟨y, mem_of_inl_mem_sheetGraph hb⟩) hl
    · obtain ⟨q, r, hl, rfl, rfl⟩ := h
      change T.IsLink t (φ.sheetVertexMap z ⟨_, ha⟩).val (φ.sheetVertexMap z ⟨_, hb⟩).val
      rw [φ.val_sheetVertexMap_sheetPoint z hz hl.left_mem,
        φ.val_sheetVertexMap_sheetPoint z hz hl.right_mem]
      exact hl
  vertexIndex := fun
    | ⟨.inl x, h⟩ => φ.vertexIndex ⟨x, mem_of_inl_mem_sheetGraph h⟩ +
        if ∃ i, (z i).val = x then 1 else 0
    | ⟨.inr _, _⟩ => 1
  edgeIndex := fun
    | ⟨.inl e, h⟩ => φ.edgeIndex ⟨e, mem_of_inl_mem_edgeSet_sheetGraph h⟩
    | ⟨.inr _, _⟩ => 1
  vertexIndex_pos := by
    rintro ⟨x | q, h⟩
    · exact Nat.add_pos_left (φ.vertexIndex_pos _) _
    · exact one_pos
  edgeIndex_pos := by
    rintro ⟨e | t, h⟩
    · exact φ.edgeIndex_pos _
    · exact one_pos
  balancing := by
    classical
    rintro ⟨a, ha⟩ e' he'
    rw [finsum_congr fun f ↦ finsum_eq_if, finsum_edgeSet_sheetGraph]
    rcases a with x | q
    · have hx := mem_of_inl_mem_sheetGraph ha
      have hold := φ.balancing ⟨x, hx⟩ e' he'
      rw [finsum_congr fun f ↦ finsum_eq_if] at hold
      dsimp only
      simp only [sheetGraph_inc_inl_inl, Subtype.coe_eta]
      rw [← hold, finsum_eq_single _ e' fun t ht ↦ ite_eq_right fun h ↦ ht h.2]
      congr 1
      refine if_congr ⟨fun ⟨i, hi⟩ ↦ ⟨(sheetGraph_inc_inr_inl hz).mpr ⟨i, hi, ?_⟩, rfl⟩,
        fun h ↦ ?_⟩ rfl rfl
      · have : z i = ⟨x, hx⟩ := Subtype.ext hi
        rw [this]
        exact he'
      · obtain ⟨i, hi, -⟩ := (sheetGraph_inc_inr_inl hz).mp h.1
        exact ⟨i, hi⟩
    · have hq := mem_of_inr_mem_sheetGraph ha
      dsimp only
      simp only [not_sheetGraph_inc_inl_inr, false_and, ite_false, finsum_zero, zero_add,
        Subtype.coe_eta]
      rw [finsum_eq_single _ e' fun t ht ↦ ite_eq_right fun h ↦ ht h.2,
        ite_eq_left ⟨sheetGraph_inc_inr_inr.mpr ⟨he', hq.2⟩, rfl⟩]
  rh := by
    classical
    rintro ⟨x | q, ha⟩
    · have hx := mem_of_inl_mem_sheetGraph ha
      have h := φ.rh ⟨x, hx⟩
      dsimp only [sheetVertexMap]
      rw [degree_sheetGraph_inl hz]
      by_cases hc : ∃ i, (z i).val = x
      · obtain ⟨i, hi⟩ := hc
        have hzi : z i = ⟨x, hx⟩ := Subtype.ext hi
        have hset : {t | ∃ j, (z j).val = x ∧ T.Inc t (φ.vertexMap (z j)).val} =
            T.incidenceSet (φ.vertexMap ⟨x, hx⟩).val := by
          ext t
          constructor
          · rintro ⟨j, hj, ht⟩
            rwa [show z j = ⟨x, hx⟩ from Subtype.ext hj] at ht
          · intro ht
            exact ⟨i, hi, by rwa [hzi]⟩
        rw [hset, ← incidenceCount_def, ← degree_eq_incidenceCount, ite_eq_left ⟨i, hi⟩]
        push_cast
        ring_nf
        ring_nf at h
        linarith
      · have hset : {t | ∃ j, (z j).val = x ∧ T.Inc t (φ.vertexMap (z j)).val} = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun t ⟨j, hj, _⟩ ↦ hc ⟨j, hj⟩
        rw [hset, Set.ncard_empty, ite_eq_right hc]
        simpa using h
    · have hq := mem_of_inr_mem_sheetGraph ha
      dsimp only [sheetVertexMap]
      rw [degree_sheetGraph_inr hz hq.2]
      simp

omit hz in
instance [Finite V(G)] [Finite V(T)] : Finite V(φ.sheetGraph z) := by
  rw [vertexSet_sheetGraph]
  exact ((Set.toFinite _).image _ |>.union ((Set.toFinite _).image _)).to_subtype

omit hz in
instance [Finite E(G)] [Finite E(T)] : Finite E(φ.sheetGraph z) := by
  rw [edgeSet_sheetGraph]
  exact ((Set.toFinite _).image _ |>.union ((Set.toFinite _).image _)).to_subtype

omit hz in
theorem inl_mem_vertexSet_sheetGraph (x : V(G)) : Sum.inl x.val ∈ V(φ.sheetGraph z) :=
  Or.inl ⟨x.val, x.prop, rfl⟩

omit hz in
theorem inr_mem_vertexSet_sheetGraph (q : ↥(V(T) \ φ.gluePoints z)) :
    Sum.inr q.val ∈ V(φ.sheetGraph z) :=
  Or.inr ⟨q.val, q.prop, rfl⟩

omit hz in
theorem finsum_vertexSet_sheetGraph [Finite V(G)] [Finite V(T)] {M : Type*} [AddCommMonoid M]
    (g : V(φ.sheetGraph z) → M) :
    ∑ᶠ a, g a = (∑ᶠ x : V(G), g ⟨.inl x.val, φ.inl_mem_vertexSet_sheetGraph z x⟩) +
      ∑ᶠ q : ↥(V(T) \ φ.gluePoints z), g ⟨.inr q.val, φ.inr_mem_vertexSet_sheetGraph z q⟩ := by
  classical
  have : Fintype V(G) := Fintype.ofFinite _
  have : Fintype ↥(V(T) \ φ.gluePoints z) := Fintype.ofFinite _
  have : Fintype V(φ.sheetGraph z) := Fintype.ofFinite _
  let eqv : V(G) ⊕ ↥(V(T) \ φ.gluePoints z) ≃ V(φ.sheetGraph z) :=
    { toFun := Sum.elim (fun x ↦ ⟨.inl x.val, φ.inl_mem_vertexSet_sheetGraph z x⟩)
        (fun q ↦ ⟨.inr q.val, φ.inr_mem_vertexSet_sheetGraph z q⟩)
      invFun := fun
        | ⟨.inl x, h⟩ => Sum.inl ⟨x, mem_of_inl_mem_sheetGraph h⟩
        | ⟨.inr q, h⟩ => Sum.inr ⟨q, mem_of_inr_mem_sheetGraph h⟩
      left_inv := by rintro (x | q) <;> rfl
      right_inv := by rintro ⟨x | q, h⟩ <;> rfl }
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Fintype.sum_equiv eqv _ _ fun _ ↦ rfl, Fintype.sum_sum_type]
  rfl

/-- Gluing a sheet raises the degree by 1. -/
theorem glueSheet_hasDegree [Finite V(G)] [Finite E(G)] [Finite V(T)] [Finite E(T)]
    [(φ.sheetGraph z).Loopless] {k : ℕ} (hk : φ.HasDegree k) :
    (φ.glueSheet z hz).HasDegree (k + 1) := by
  classical
  intro v
  have : Fintype V(G) := Fintype.ofFinite _
  have : Fintype ↥(V(T) \ φ.gluePoints z) := Fintype.ofFinite _
  rw [degreeAt, finsum_congr fun A ↦ finsum_eq_if, finsum_vertexSet_sheetGraph]
  have hold := hk v
  rw [degreeAt, finsum_congr fun A ↦ finsum_eq_if, finsum_eq_sum_of_fintype] at hold
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  change (∑ x : V(G), if φ.vertexMap x = v then φ.vertexIndex x +
      (if ∃ i, (z i).val = x.val then 1 else 0) else 0) +
    (∑ q : ↥(V(T) \ φ.gluePoints z), if (⟨q.val, q.prop.1⟩ : V(T)) = v then 1 else 0) = k + 1
  have hsplit : ∀ x : V(G), (if φ.vertexMap x = v then φ.vertexIndex x +
      (if ∃ i, (z i).val = x.val then 1 else 0) else 0) =
      (if φ.vertexMap x = v then φ.vertexIndex x else 0) +
        if φ.vertexMap x = v ∧ ∃ i, (z i).val = x.val then 1 else 0 := by
    intro x
    by_cases h1 : φ.vertexMap x = v <;> by_cases h2 : ∃ i, (z i).val = x.val <;> simp [h1, h2]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← hold, add_assoc]
  congr 1
  by_cases hv : v.val ∈ φ.gluePoints z
  · obtain ⟨i, hi⟩ := hv
    have hvi : φ.vertexMap (z i) = v := Subtype.ext hi
    rw [Finset.sum_eq_single (z i) ?_ (fun h ↦ (h (Finset.mem_univ _)).elim),
      ite_eq_left ⟨hvi, i, rfl⟩, Finset.sum_eq_zero ?_]
    · rfl
    · intro q _
      refine ite_eq_right fun h ↦ q.prop.2 ⟨i, ?_⟩
      rw [hi, ← congrArg Subtype.val h]
    · intro x _ hx
      refine ite_eq_right fun hh ↦ hx ?_
      obtain ⟨h1, j, hj⟩ := hh
      have hzj : z j = x := Subtype.ext hj
      rw [← hzj] at h1 ⊢
      rw [hz (h1.trans hvi.symm)]
  · rw [Finset.sum_eq_zero ?_, Finset.sum_eq_single ⟨v.val, v.prop, hv⟩ ?_
      (fun h ↦ (h (Finset.mem_univ _)).elim), ite_eq_left rfl]
    · intro q _ hq
      refine ite_eq_right fun h ↦ hq (Subtype.ext ?_)
      have h' := congrArg Subtype.val h
      exact h'
    · intro x _
      refine ite_eq_right fun hh ↦ hv ?_
      obtain ⟨h1, j, hj⟩ := hh
      have hzj : z j = x := Subtype.ext hj
      refine ⟨j, ?_⟩
      change (φ.vertexMap (z j)).val = v.val
      rw [hzj, h1]

include hz in
/-- Gluing a sheet to a connected source over a connected target keeps the source connected. -/
theorem connected_sheetGraph [Nonempty ι] (hG : G.Connected) (hT : T.Connected) :
    (φ.sheetGraph z).Connected := by
  rw [connected_iff_forall_reachable]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hlift : ∀ x y, G.Reachable x y → (φ.sheetGraph z).Reachable (.inl x) (.inl y) :=
    fun x y h ↦ h.of_forall_isLink Sum.inl
      (fun e u v huv ↦ (show (φ.sheetGraph z).IsLink (.inl e) (.inl u) (.inl v) from
        ⟨u, v, huv, rfl, rfl⟩).reachable) (Or.inl ⟨x, h.left_mem, rfl⟩)
  have hold : ∀ a ∈ V(φ.sheetGraph z), ∃ x ∈ V(G), (φ.sheetGraph z).Reachable (.inl x) a := by
    rintro a (⟨x, hx, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact ⟨x, hx, Reachable.refl (Or.inl ⟨x, hx, rfl⟩)⟩
    · refine ⟨(z i₀).val, (z i₀).prop, ?_⟩
      have hr := (hT.reachable (φ.vertexMap (z i₀)).prop hq.1).of_forall_isLink (φ.sheetPoint z)
        (fun t u v huv ↦ (show (φ.sheetGraph z).IsLink (.inr t) (φ.sheetPoint z u)
          (φ.sheetPoint z v) from ⟨u, v, huv, rfl, rfl⟩).reachable)
        (φ.sheetPoint_mem z (φ.vertexMap (z i₀)).prop)
      rwa [φ.sheetPoint_of_notMem z hq.2, φ.sheetPoint_of_eq z hz i₀] at hr
  refine ⟨⟨_, Or.inl ⟨(z i₀).val, (z i₀).prop, rfl⟩⟩, fun a b ha hb ↦ ?_⟩
  obtain ⟨x, hx, hxa⟩ := hold a ha
  obtain ⟨y, hy, hyb⟩ := hold b hb
  exact hxa.symm.trans ((hlift x y (hG.reachable hx hy)).trans hyb)

include hz in
/-- The genus after gluing a sheet at `n` points: `g(G) + g(T) + n - 1`. -/
theorem genus_sheetGraph [Finite ι] [Finite V(G)] [Finite E(G)] [Finite V(T)] [Finite E(T)] :
    (φ.sheetGraph z).genus = G.genus + T.genus + Nat.card ι - 1 := by
  have hglue : (φ.gluePoints z).ncard = Nat.card ι :=
    Set.ncard_range_of_injective fun i j h ↦ hz (Subtype.ext h)
  have hsub : φ.gluePoints z ⊆ V(T) := by
    rintro _ ⟨i, rfl⟩
    exact (φ.vertexMap (z i)).prop
  have hV : V(φ.sheetGraph z).ncard = V(G).ncard + (V(T).ncard - Nat.card ι) := by
    rw [vertexSet_sheetGraph, Set.ncard_union_eq ?_ ((Set.toFinite _).image _)
      ((Set.toFinite _).image _), Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_sdiff hsub (Set.finite_range _),
      hglue]
    rw [Set.disjoint_left]
    rintro _ ⟨x, -, rfl⟩ ⟨q, -, h⟩
    exact Sum.inr_ne_inl h
  have hE : E(φ.sheetGraph z).ncard = E(G).ncard + E(T).ncard := by
    rw [edgeSet_sheetGraph, Set.ncard_union_eq ?_ ((Set.toFinite _).image _)
      ((Set.toFinite _).image _), Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective]
    rw [Set.disjoint_left]
    rintro _ ⟨x, -, rfl⟩ ⟨q, -, h⟩
    exact Sum.inr_ne_inl h
  have hle : Nat.card ι ≤ V(T).ncard := hglue ▸ Set.ncard_le_ncard hsub
  rw [genus_def, genus_def, genus_def, hV, hE]
  push_cast [hle]
  ring

end GlueSheet


end DTMorphism

end DV19
