/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Morphism.TypeExists

/-!
# Contracting a DT-morphism along edges of the target

DV19, §5.4: "For a given `ℓ_T` in `ℝ_{≥0}^{E(T)}` contract all the edges of `T` for which
`ℓ_T(e) = 0` to get `M₀`". For a DT-morphism `φ : G → T` and a set `Z` of edges of the target,
with `F` the edges of `G` above `Z`, contracting `F` and `Z` gives a DT-morphism
`φ_Z : G / F → T / Z` (`DV19.DTMorphism.contractMorphism`) when contracting keeps the genera (so
that the classes are trees). A class `C` of `G / F` lies over a class `D` of `T / Z`; its index is
the sum of the indices of its vertices above any vertex of `D` (`DV19.DTMorphism.classSum`,
constant along `D` by balancing). Balancing at `C` holds because an edge of `T / Z` is not a loop;
the RH-condition at `C` is the sum of those at its vertices, the edges of `F` in `C` counting
twice, with `|C| = |F_C| + 1` and `|V(D)| = |E(D)| + 1` (`DV19.DTMorphism.contract_finsum_inc_le`).
The degree does not change (`DV19.DTMorphism.hasDegree_contractMorphism`).

## Main definitions

* `DV19.DTMorphism.edgesOver`, `DV19.DTMorphism.classSum`, `DV19.DTMorphism.contractMorphism`.

## Main statements

* `DV19.DTMorphism.contract_balancing`, `DV19.DTMorphism.contract_finsum_inc_le`,
  `DV19.DTMorphism.hasDegree_contractMorphism`.
-/

@[expose] public section

open Graph

namespace DV19.DTMorphism

variable {α β α' β' : Type*} {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless]
  (φ : DTMorphism G T) (Z : Set β')

/-- The edges of `G` above the edges in `Z`. -/
def edgesOver : Set β := {e | ∃ he : e ∈ E(G), (φ.edgeMap ⟨e, he⟩).val ∈ Z}

/-- The sum of the indices of the vertices of the class `X` of `G / F` above `a`. -/
noncomputable def classSum (X : Quot (G.ContractLink (φ.edgesOver Z))) (a : α') : ℕ :=
  ∑ᶠ (A : V(G)) (_ : Quot.mk _ A.val = X ∧ (φ.vertexMap A).val = a), φ.vertexIndex A

/-- The sum of the indices of the edges above `z` that meet the class `X`. -/
noncomputable def classEdgeSum (X : Quot (G.ContractLink (φ.edgesOver Z))) (z : β') : ℕ :=
  ∑ᶠ (f : E(G)) (_ : (∃ x, G.Inc f.val x ∧ Quot.mk _ x = X) ∧ (φ.edgeMap f).val = z),
    φ.edgeIndex f

variable {φ Z}

open Finset in
/-- For an edge `z` of `T` from `a`, the class sum at `a` is the sum of the indices of the edges
above `z` whose end above `a` lies in the class (balancing at each vertex, and each edge above
`z` has one end above `a`). -/
theorem classSum_eq_finsum [Finite V(G)] [Finite E(G)] (X) {z : β'} {a a' : α'}
    (h : T.IsLink z a a') : φ.classSum Z X a = ∑ᶠ (f : E(G)) (_ : (∃ x : V(G),
      G.Inc f.val x.val ∧ Quot.mk _ x.val = X ∧ (φ.vertexMap x).val = a) ∧
      (φ.edgeMap f).val = z), φ.edgeIndex f := by
  classical
  have := Fintype.ofFinite V(G)
  have := Fintype.ofFinite E(G)
  set z' : E(T) := ⟨z, h.edge_mem⟩
  have hva : a ∈ V(T) := h.left_mem
  rw [classSum, finsum_cond_eq_sum_of_cond_iff _
      (t := {A : V(G) | Quot.mk _ A.val = X ∧ (φ.vertexMap A).val = a}) (by simp),
    finsum_cond_eq_sum_of_cond_iff _ (t := {f : E(G) | (∃ x : V(G), G.Inc f.val x.val ∧
      Quot.mk (G.ContractLink (φ.edgesOver Z)) x.val = X ∧ (φ.vertexMap x).val = a) ∧
      (φ.edgeMap f).val = z}) (by simp)]
  have step : ∀ A ∈ ({A : V(G) | Quot.mk _ A.val = X ∧ (φ.vertexMap A).val = a} : Finset V(G)),
      φ.vertexIndex A = ∑ f ∈ {f : E(G) | G.Inc f.val A.val ∧ φ.edgeMap f = z'}, φ.edgeIndex f := by
    intro A hA
    simp only [mem_filter, mem_univ, true_and] at hA
    exact (φ.sum_edgeIndex_filter A (show T.Inc z' (φ.vertexMap A).val by
      rw [hA.2]; exact h.inc_left)).symm
  rw [sum_congr rfl step, sum_comm' (t' := {f : E(G) | (∃ x : V(G), G.Inc f.val x.val ∧
      Quot.mk (G.ContractLink (φ.edgesOver Z)) x.val = X ∧ (φ.vertexMap x).val = a) ∧
      (φ.edgeMap f).val = z})
    (s' := fun f ↦ {A : V(G) | (φ.vertexMap A).val = a ∧ G.Inc f.val A.val}) ?_]
  · refine sum_congr rfl fun f hf ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at hf
    have hfz : φ.edgeMap f = z' := Subtype.ext hf.2
    have hc := φ.card_filter_vertexMap_inc (v := ⟨a, hva⟩) (w := ⟨a', h.right_mem⟩) h hfz
    have : ({A : V(G) | (φ.vertexMap A).val = a ∧ G.Inc f.val A.val} : Finset V(G)) =
        ({A : V(G) | φ.vertexMap A = ⟨a, hva⟩ ∧ G.Inc f.val A.val} : Finset V(G)) :=
      filter_congr fun A _ ↦ and_congr_left fun _ ↦ ⟨fun h ↦ Subtype.ext h,
        fun h ↦ congrArg Subtype.val h⟩
    rw [sum_const, this, hc, one_smul]
  · intro A f
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hAX, hAa⟩, hfA, hfz⟩
      exact ⟨⟨hAa, hfA⟩, ⟨A, hfA, hAX, hAa⟩, congrArg Subtype.val hfz⟩
    · rintro ⟨⟨hAa, hfA⟩, ⟨x, hfx, hxX, hxa⟩, hfz⟩
      refine ⟨⟨?_, hAa⟩, hfA, Subtype.ext hfz⟩
      -- `x` and `A` are both the end of `f` above `a`
      have hc := φ.card_filter_vertexMap_inc (v := ⟨a, hva⟩) (w := ⟨a', h.right_mem⟩) h
        (e := f) (e' := z') (Subtype.ext hfz)
      rw [Finset.card_eq_one] at hc
      obtain ⟨B, hB⟩ := hc
      have hxB : x ∈ ({A : V(G) | φ.vertexMap A = ⟨a, hva⟩ ∧ G.Inc f.val A.val} :
          Finset V(G)) := by simp [Subtype.ext_iff, hxa, hfx]
      have hAB : A ∈ ({A : V(G) | φ.vertexMap A = ⟨a, hva⟩ ∧ G.Inc f.val A.val} :
          Finset V(G)) := by simp [Subtype.ext_iff, hAa, hfA]
      rw [hB, Finset.mem_singleton] at hxB hAB
      rw [hAB, ← hxB]
      exact hxX

open Finset in
/-- Above an edge `z ∈ Z` from `a`, the class sum at `a` is the sum over the edges above `z`
meeting the class (balancing at each vertex, and each such edge has one end above `a`). -/
theorem classSum_eq_classEdgeSum [Finite V(G)] [Finite E(G)] (X) {z : β'} (hz : z ∈ Z)
    {a a' : α'} (h : T.IsLink z a a') : φ.classSum Z X a = φ.classEdgeSum Z X z := by
  classical
  have := Fintype.ofFinite V(G)
  have := Fintype.ofFinite E(G)
  set z' : E(T) := ⟨z, h.edge_mem⟩
  have hva : a ∈ V(T) := h.left_mem
  rw [classSum, classEdgeSum, finsum_cond_eq_sum_of_cond_iff _
      (t := {A : V(G) | Quot.mk _ A.val = X ∧ (φ.vertexMap A).val = a}) (by simp),
    finsum_cond_eq_sum_of_cond_iff _ (t := {f : E(G) | (∃ x, G.Inc f.val x ∧
      Quot.mk (G.ContractLink (φ.edgesOver Z)) x = X) ∧ (φ.edgeMap f).val = z}) (by simp)]
  have step : ∀ A ∈ ({A : V(G) | Quot.mk _ A.val = X ∧ (φ.vertexMap A).val = a} : Finset V(G)),
      φ.vertexIndex A = ∑ f ∈ {f : E(G) | G.Inc f.val A.val ∧ φ.edgeMap f = z'}, φ.edgeIndex f := by
    intro A hA
    simp only [mem_filter, mem_univ, true_and] at hA
    exact (φ.sum_edgeIndex_filter A (show T.Inc z' (φ.vertexMap A).val by
      rw [hA.2]; exact h.inc_left)).symm
  rw [sum_congr rfl step, sum_comm' (t' := {f : E(G) | (∃ x, G.Inc f.val x ∧
      Quot.mk (G.ContractLink (φ.edgesOver Z)) x = X) ∧ (φ.edgeMap f).val = z})
    (s' := fun f ↦ {A : V(G) | (φ.vertexMap A).val = a ∧ G.Inc f.val A.val}) ?_]
  · refine sum_congr rfl fun f hf ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at hf
    have hfz : φ.edgeMap f = z' := Subtype.ext hf.2
    have hc := φ.card_filter_vertexMap_inc (v := ⟨a, hva⟩) (w := ⟨a', h.right_mem⟩) h hfz
    have : ({A : V(G) | (φ.vertexMap A).val = a ∧ G.Inc f.val A.val} : Finset V(G)) =
        ({A : V(G) | φ.vertexMap A = ⟨a, hva⟩ ∧ G.Inc f.val A.val} : Finset V(G)) :=
      filter_congr fun A _ ↦ and_congr_left fun _ ↦ ⟨fun h ↦ Subtype.ext h,
        fun h ↦ congrArg Subtype.val h⟩
    rw [sum_const, this, hc, one_smul]
  · intro A f
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hAX, hAa⟩, hfA, hfz⟩
      exact ⟨⟨hAa, hfA⟩, ⟨A.val, hfA, hAX⟩, congrArg Subtype.val hfz⟩
    · rintro ⟨⟨hAa, hfA⟩, ⟨x, hfx, hxX⟩, hfz⟩
      refine ⟨⟨?_, hAa⟩, hfA, Subtype.ext hfz⟩
      -- `f` is above `z ∈ Z`, so its ends are in one class
      obtain ⟨y, hy⟩ := hfA
      have hF : f.val ∈ φ.edgesOver Z := ⟨f.prop, by rw [hfz]; exact hz⟩
      rcases hfx.eq_or_eq_of_isLink hy with rfl | rfl
      · exact hxX
      · rw [← hxX]
        exact Quot.sound ⟨f.val, hF, hy⟩

/-- The class sum is constant on a class of `T / Z`. -/
theorem classSum_eq_of_mk_eq [Finite V(G)] [Finite E(G)] (X) {a a' : α'}
    (h : Quot.mk (T.ContractLink Z) a = Quot.mk _ a') : φ.classSum Z X a = φ.classSum Z X a' := by
  have key : ∀ b b', Relation.EqvGen (T.ContractLink Z) b b' →
      φ.classSum Z X b = φ.classSum Z X b' := by
    intro b b' hb
    induction hb with
    | rel b b' hbb =>
      obtain ⟨z, hz, hl⟩ := hbb
      rw [classSum_eq_classEdgeSum X hz hl, classSum_eq_classEdgeSum X hz hl.symm]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact key a a' (Quot.eqvGen_exact h)

/-- An edge above `z ∈ Z` meets the class of `G / F` of one of its ends at both ends. -/
theorem mk_eq_mk_of_mem_edgesOver {z : β'} (hz : z ∈ Z) {f : E(G)} (hf : (φ.edgeMap f).val = z)
    {x y : α} (h : G.IsLink f.val x y) :
    Quot.mk (G.ContractLink (φ.edgesOver Z)) x = Quot.mk _ y :=
  Quot.sound ⟨f.val, ⟨f.prop, by rw [hf]; exact hz⟩, h⟩

/-- The image class in `T / Z` of a vertex of `G`, as an `Option` so that it is defined on all of
`α`; it is constant on the classes of `G / F`. -/
noncomputable def imageClass (Z : Set β') : Quot (G.ContractLink (φ.edgesOver Z)) →
    Option (Quot (T.ContractLink Z)) :=
  open scoped Classical in
  Quot.lift (fun a ↦ if h : a ∈ V(G) then some (Quot.mk _ (φ.vertexMap ⟨a, h⟩).val) else none)
    fun a b ⟨f, ⟨hfG, hfZ⟩, hl⟩ ↦ by
      simp only [hl.left_mem, hl.right_mem, ↓reduceDIte, Option.some.injEq]
      have hm := φ.map_isLink (e := ⟨f, hfG⟩) (x := ⟨a, hl.left_mem⟩) (y := ⟨b, hl.right_mem⟩) hl
      exact Quot.sound ⟨_, hfZ, hm⟩

/-- The image class of the class of a vertex of `G`. -/
theorem imageClass_mk {a : α} (ha : a ∈ V(G)) :
    φ.imageClass Z (Quot.mk _ a) = some (Quot.mk _ (φ.vertexMap ⟨a, ha⟩).val) := by
  simp [imageClass, ha]

/-- Two vertices of `G` in one class of `G / F` have images in one class of `T / Z`. -/
theorem mk_vertexMap_eq_of_mk_eq {a b : α} (ha : a ∈ V(G)) (hb : b ∈ V(G))
    (h : Quot.mk (G.ContractLink (φ.edgesOver Z)) a = Quot.mk _ b) :
    Quot.mk (T.ContractLink Z) (φ.vertexMap ⟨a, ha⟩).val = Quot.mk _ (φ.vertexMap ⟨b, hb⟩).val := by
  have := congrArg (φ.imageClass Z) h
  rw [imageClass_mk ha, imageClass_mk hb] at this
  exact Option.some.inj this

/-- A vertex of `G` in a class of `G / F`. -/
noncomputable def classRep (X : V(G.contract (φ.edgesOver Z))) : V(G) :=
  ⟨X.prop.choose, X.prop.choose_spec.1⟩

/-- The chosen vertex lies in its class. -/
theorem mk_classRep (X : V(G.contract (φ.edgesOver Z))) :
    Quot.mk (G.ContractLink (φ.edgesOver Z)) (φ.classRep X).val = X.val :=
  X.prop.choose_spec.2

/-- The contraction `G / F → T / Z` on vertices. -/
noncomputable def contractVertexMap (X : V(G.contract (φ.edgesOver Z))) : V(T.contract Z) :=
  ⟨Quot.mk _ (φ.vertexMap (φ.classRep X)).val, ⟨_, (φ.vertexMap _).prop, rfl⟩⟩

/-- The image of a class of `G / F` is the class in `T / Z` of the image of any of its
vertices. -/
theorem contractVertexMap_eq (X : V(G.contract (φ.edgesOver Z))) {a : α} (ha : a ∈ V(G))
    (h : Quot.mk (G.ContractLink (φ.edgesOver Z)) a = X.val) :
    (φ.contractVertexMap X).val = Quot.mk _ (φ.vertexMap ⟨a, ha⟩).val :=
  φ.mk_vertexMap_eq_of_mk_eq (φ.classRep X).prop ha ((φ.mk_classRep X).trans h.symm)

/-- The contraction `G / F → T / Z` on edges. -/
def contractEdgeMap (e : E(G.contract (φ.edgesOver Z))) : E(T.contract Z) :=
  ⟨(φ.edgeMap ⟨e.val, e.prop.1⟩).val, (φ.edgeMap _).prop, fun h ↦ e.prop.2 ⟨e.prop.1, h⟩⟩

/-- The contraction maps an edge of `G / F` to an edge of `T / Z` between the images of its
ends. -/
theorem contract_map_isLink {e : E(G.contract (φ.edgesOver Z))}
    {X Y : V(G.contract (φ.edgesOver Z))}
    (h : (G.contract (φ.edgesOver Z)).IsLink e.val X.val Y.val) :
    (T.contract Z).IsLink (φ.contractEdgeMap e).val (φ.contractVertexMap X).val
      (φ.contractVertexMap Y).val := by
  obtain ⟨⟨x, y, hxy, hx, hy⟩, -⟩ := h
  have hl := φ.map_isLink (e := ⟨e.val, e.prop.1⟩) (x := ⟨x, hxy.left_mem⟩)
    (y := ⟨y, hxy.right_mem⟩) hxy
  exact ⟨⟨_, _, hl, (φ.contractVertexMap_eq X hxy.left_mem hx).symm,
    (φ.contractVertexMap_eq Y hxy.right_mem hy).symm⟩, (φ.contractEdgeMap e).prop.2⟩

/-- `G / F` has no loops when `T / Z` has none: they would map to loops. -/
instance [(T.contract Z).Loopless] : (G.contract (φ.edgesOver Z)).Loopless := by
  refine ⟨fun e X h ↦ ?_⟩
  have h' : (G.contract (φ.edgesOver Z)).IsLink e X X := h
  have hX : X ∈ V(G.contract (φ.edgesOver Z)) := h'.left_mem
  exact (T.contract Z).not_isLoopAt _ _
    (φ.contract_map_isLink (e := ⟨e, h'.edge_mem⟩) (X := ⟨X, hX⟩) (Y := ⟨X, hX⟩) h')

/-- The contraction `G / F → T / Z` as a homomorphism. -/
noncomputable def contractHom : (G.contract (φ.edgesOver Z)).Hom (T.contract Z) where
  vertexMap := φ.contractVertexMap
  edgeMap := φ.contractEdgeMap
  map_isLink := fun _ _ _ h ↦ φ.contract_map_isLink h

/-- The index of a vertex of `G / F`: the class sum above any vertex of its image class. -/
noncomputable def contractVertexIndex (X : V(G.contract (φ.edgesOver Z))) : ℕ :=
  φ.classSum Z X.val (φ.vertexMap (φ.classRep X)).val

/-- The index of a class is its class sum above any vertex of its image class. -/
theorem contractVertexIndex_eq [Finite V(G)] [Finite E(G)] (X : V(G.contract (φ.edgesOver Z)))
    {a : α'} (ha : Quot.mk (T.ContractLink Z) a = (φ.contractVertexMap X).val) :
    φ.contractVertexIndex X = φ.classSum Z X.val a :=
  φ.classSum_eq_of_mk_eq X.val ha.symm

/-- The index of a class is positive: it counts the chosen vertex. -/
theorem contractVertexIndex_pos [Finite V(G)] (X : V(G.contract (φ.edgesOver Z))) :
    0 < φ.contractVertexIndex X := by
  classical
  have := Fintype.ofFinite V(G)
  rw [contractVertexIndex, classSum, finsum_cond_eq_sum_of_cond_iff _
    (t := {A : V(G) | Quot.mk _ A.val = X.val ∧ (φ.vertexMap A).val =
      (φ.vertexMap (φ.classRep X)).val}) (by simp)]
  exact (φ.vertexIndex_pos (φ.classRep X)).trans_le (Finset.single_le_sum
    (f := φ.vertexIndex) (fun _ _ ↦ Nat.zero_le _) (by simp [φ.mk_classRep X]))

/-- An edge of `G / F` meets a class when, in `G`, it meets a vertex of the class. -/
theorem contract_inc_iff {X : Quot (G.ContractLink (φ.edgesOver Z))} {e : β} :
    (G.contract (φ.edgesOver Z)).Inc e X ↔ e ∉ φ.edgesOver Z ∧
      ∃ x, G.Inc e x ∧ Quot.mk (G.ContractLink (φ.edgesOver Z)) x = X := by
  constructor
  · rintro ⟨Y, ⟨x, y, hxy, rfl, -⟩, heF⟩
    exact ⟨heF, x, hxy.inc_left, rfl⟩
  · rintro ⟨heF, x, ⟨y, hxy⟩, rfl⟩
    exact ⟨Quot.mk _ y, ⟨x, y, hxy, rfl, rfl⟩, heF⟩

/-- Balancing of the contracted morphism: along an edge `s` of `T / Z` at the image of `X`, with
end `a` in the image class, the edges above `s` at `X` are those at the vertices of `X` above
`a` (`s` is not a loop of `T / Z`). -/
theorem contract_balancing [Finite V(G)] [Finite E(G)] [(T.contract Z).Loopless]
    (X : V(G.contract (φ.edgesOver Z))) (s : E(T.contract Z))
    (hs : (T.contract Z).Inc s.val (φ.contractVertexMap X).val) :
    φ.contractVertexIndex X = ∑ᶠ (e : E(G.contract (φ.edgesOver Z)))
      (_ : (G.contract (φ.edgesOver Z)).Inc e.val X.val ∧ φ.contractEdgeMap e = s),
      φ.edgeIndex ⟨e.val, e.prop.1⟩ := by
  obtain ⟨Y, ⟨a, b, hab, ha, hb⟩, hsZ⟩ := hs
  rw [φ.contractVertexIndex_eq X ha, φ.classSum_eq_finsum X.val hab]
  have hsub : E(G.contract (φ.edgesOver Z)) ⊆ E(G) := fun _ h ↦ h.1
  let P : β → Prop := fun b' ↦ b' ∉ φ.edgesOver Z ∧
    (∃ x, G.Inc b' x ∧ Quot.mk (G.ContractLink (φ.edgesOver Z)) x = X.val) ∧
    ∃ hb' : b' ∈ E(G), (φ.edgeMap ⟨b', hb'⟩).val = s.val
  have h₁ : ∀ e : E(G.contract (φ.edgesOver Z)), (∑ᶠ (_ : (G.contract (φ.edgesOver Z)).Inc
      e.val X.val ∧ φ.contractEdgeMap e = s), φ.edgeIndex ⟨e.val, e.prop.1⟩) =
      ∑ᶠ (_ : P e.val), φ.edgeIndex (Set.inclusion hsub e) := fun e ↦ by
    refine finsum_congr_Prop (propext ?_) fun _ ↦ rfl
    rw [contract_inc_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, e.prop.1, congrArg Subtype.val h3⟩,
      fun ⟨h1, h2, _, h3⟩ ↦ ⟨⟨h1, h2⟩, Subtype.ext h3⟩⟩
  rw [finsum_congr h₁, finsum_subtype_cond_eq_of_subset hsub P (fun b hb (h : P b) ↦ ⟨hb, h.1⟩)]
  refine finsum_congr fun f ↦ finsum_congr_Prop (propext ⟨fun ⟨⟨x, hfx, hxX, _⟩, hfs⟩ ↦
    ⟨fun ⟨_, h⟩ ↦ hsZ (hfs ▸ h), ⟨x.val, hfx, hxX⟩, f.prop, hfs⟩, fun ⟨_, ⟨x, hfx, hxX⟩, _, hfs⟩ ↦
    ⟨⟨⟨x, hfx.vertex_mem⟩, hfx, hxX, ?_⟩, hfs⟩⟩) fun _ ↦ rfl
  -- the end of `f` in `X` lies above `a`, not above `b`: `s` is not a loop of `T / Z`
  have hl := φ.map_inc (e := f) (x := ⟨x, hfx.vertex_mem⟩) hfx
  rw [show (φ.edgeMap f).val = s.val from hfs] at hl
  rcases hl.eq_or_eq_of_isLink hab with h | h
  · exact h
  · exfalso
    have hX := φ.contractVertexMap_eq X hfx.vertex_mem hxX
    rw [h, ← ha] at hX
    exact (T.contract Z).not_isLoopAt s.val (Quot.mk _ a)
      (show (T.contract Z).IsLink s.val (Quot.mk _ a) (Quot.mk _ a) from
        ⟨⟨a, b, hab, rfl, hX.symm⟩, hsZ⟩)

open Finset in
open scoped Classical in
/-- An edge meeting a class of `G / F` has two ends in it if it is in `F`, and one otherwise
(`G / F` has no loops). -/
theorem card_filter_inc_class [Fintype V(G)] [(T.contract Z).Loopless]
    (X : V(G.contract (φ.edgesOver Z))) (e : E(G)) :
    (#{A : V(G) | Quot.mk (G.ContractLink (φ.edgesOver Z)) A.val = X.val ∧ G.Inc e.val A.val} : ℤ) =
      (if e.val ∉ φ.edgesOver Z ∧ ∃ x, G.Inc e.val x ∧ Quot.mk _ x = X.val then 1 else 0) +
      (if e.val ∈ φ.edgesOver Z ∧ ∃ x, G.Inc e.val x ∧ Quot.mk _ x = X.val then 2 else 0) := by
  by_cases hE : ∃ x, G.Inc e.val x ∧ Quot.mk (G.ContractLink (φ.edgesOver Z)) x = X.val
  · obtain ⟨x, ⟨y, hxy⟩, hxX⟩ := hE
    have hne : x ≠ y := fun h ↦ G.not_isLoopAt e.val y (by rw [h] at hxy; exact hxy)
    have hmem : ∀ A : V(G), (Quot.mk (G.ContractLink (φ.edgesOver Z)) A.val = X.val ∧
        G.Inc e.val A.val) ↔ (A.val = x ∨ (A.val = y ∧ Quot.mk _ y = X.val)) := by
      intro A
      constructor
      · rintro ⟨hAX, hA⟩
        rcases hA.eq_or_eq_of_isLink hxy with h | h
        · exact .inl h
        · exact .inr ⟨h, h ▸ hAX⟩
      · rintro (h | ⟨h, hyX⟩)
        · exact ⟨h ▸ hxX, h ▸ hxy.inc_left⟩
        · exact ⟨h ▸ hyX, h ▸ hxy.inc_right⟩
    by_cases hF : e.val ∈ φ.edgesOver Z
    · have hyX : Quot.mk (G.ContractLink (φ.edgesOver Z)) y = X.val :=
        (Quot.sound ⟨e.val, hF, hxy⟩).symm.trans hxX
      have : ({A : V(G) | Quot.mk (G.ContractLink (φ.edgesOver Z)) A.val = X.val ∧
          G.Inc e.val A.val} : Finset V(G)) = {⟨x, hxy.left_mem⟩, ⟨y, hxy.right_mem⟩} := by
        ext A
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, hmem, hyX,
          and_true, Subtype.ext_iff]
      have hE' : ∃ x, G.Inc e.val x ∧ Quot.mk (G.ContractLink (φ.edgesOver Z)) x = X.val :=
        ⟨x, ⟨y, hxy⟩, hxX⟩
      rw [this, card_pair (fun h ↦ hne (congrArg Subtype.val h))]
      simp [hF, hE']
    · have hyX : Quot.mk (G.ContractLink (φ.edgesOver Z)) y ≠ X.val := fun hyX ↦
        (G.contract (φ.edgesOver Z)).not_isLoopAt e.val X.val
          (show (G.contract (φ.edgesOver Z)).IsLink e.val X.val X.val from
            ⟨⟨x, y, hxy, hxX, hyX⟩, hF⟩)
      have : ({A : V(G) | Quot.mk (G.ContractLink (φ.edgesOver Z)) A.val = X.val ∧
          G.Inc e.val A.val} : Finset V(G)) = {⟨x, hxy.left_mem⟩} := by
        ext A
        simp only [mem_filter, mem_univ, true_and, mem_singleton, hmem, hyX, and_false,
          or_false, Subtype.ext_iff]
      rw [this, card_singleton]
      have hE' : ∃ x, G.Inc e.val x ∧ Quot.mk (G.ContractLink (φ.edgesOver Z)) x = X.val :=
        ⟨x, ⟨y, hxy⟩, hxX⟩
      simp [hF, hE']
  · have : ({A : V(G) | Quot.mk (G.ContractLink (φ.edgesOver Z)) A.val = X.val ∧
        G.Inc e.val A.val} : Finset V(G)) = ∅ := by
      ext A
      simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun ⟨hAX, hA⟩ ↦ hE ⟨A.val, hA, hAX⟩
    rw [this]
    simp [hE]

open Finset in
open scoped Classical in
/-- The indices of the vertices of a class of `G / F` add up to `|D| · m(X)`, where `D` is the
class of `T / Z` below it. -/
theorem sum_class_vertexIndex [Fintype V(G)] [Fintype V(T)] [Finite E(G)]
    (X : V(G.contract (φ.edgesOver Z))) :
    ∑ A ∈ {A : V(G) | Quot.mk (G.ContractLink (φ.edgesOver Z)) A.val = X.val}, φ.vertexIndex A =
      #{a : V(T) | Quot.mk (T.ContractLink Z) a.val = (φ.contractVertexMap X).val} *
        φ.contractVertexIndex X := by
  rw [← sum_fiberwise_of_maps_to (g := φ.vertexMap)
    (t := {a : V(T) | Quot.mk (T.ContractLink Z) a.val = (φ.contractVertexMap X).val})
    (fun A hA ↦ by
      simp only [mem_filter, mem_univ, true_and] at hA ⊢
      exact (φ.contractVertexMap_eq X A.prop hA).symm), ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun a ha ↦ ?_
  simp only [mem_filter, mem_univ, true_and] at ha
  rw [φ.contractVertexIndex_eq X ha, classSum, finsum_cond_eq_sum_of_cond_iff _
    (t := {A : V(G) | Quot.mk (G.ContractLink (φ.edgesOver Z)) A.val = X.val ∧
      (φ.vertexMap A).val = a.val}) (by simp), filter_filter]
  refine sum_congr (filter_congr fun A _ ↦ ?_) fun _ _ ↦ rfl
  exact and_congr_right fun _ ↦ ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

open Finset in
open scoped Classical in
/-- The indices of the edges of `F` in a class of `G / F` add up to `|Z_D| · m(X)`, where `Z_D`
are the edges of `Z` in the class `D` of `T / Z` below it. -/
theorem sum_class_edgeIndex [Fintype E(G)] [Fintype E(T)] [Finite V(G)]
    (X : V(G.contract (φ.edgesOver Z))) :
    ∑ f ∈ {f : E(G) | f.val ∈ φ.edgesOver Z ∧
      ∃ x, G.Inc f.val x ∧ Quot.mk (G.ContractLink (φ.edgesOver Z)) x = X.val}, φ.edgeIndex f =
      #{z : E(T) | z.val ∈ Z ∧ ∃ a b, T.IsLink z.val a b ∧
        Quot.mk (T.ContractLink Z) a = (φ.contractVertexMap X).val} * φ.contractVertexIndex X := by
  rw [← sum_fiberwise_of_maps_to (g := φ.edgeMap)
    (t := {z : E(T) | z.val ∈ Z ∧ ∃ a b, T.IsLink z.val a b ∧
      Quot.mk (T.ContractLink Z) a = (φ.contractVertexMap X).val})
    (fun f hf ↦ by
      simp only [mem_filter, mem_univ, true_and] at hf ⊢
      obtain ⟨⟨_, hZ⟩, x, hfx, hxX⟩ := hf
      obtain ⟨b, hb⟩ := φ.map_inc (e := f) (x := ⟨x, hfx.vertex_mem⟩) hfx
      exact ⟨hZ, _, b, hb, (φ.contractVertexMap_eq X hfx.vertex_mem hxX).symm⟩),
    ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun z hz ↦ ?_
  simp only [mem_filter, mem_univ, true_and] at hz
  obtain ⟨hzZ, a, b, hab, ha⟩ := hz
  rw [φ.contractVertexIndex_eq X ha, classSum_eq_classEdgeSum X.val hzZ hab, classEdgeSum,
    finsum_cond_eq_sum_of_cond_iff _ (t := {f : E(G) | (∃ x, G.Inc f.val x ∧
      Quot.mk (G.ContractLink (φ.edgesOver Z)) x = X.val) ∧ (φ.edgeMap f).val = z.val})
      (by simp), filter_filter]
  refine sum_congr (filter_congr fun f _ ↦ ?_) fun _ _ ↦ rfl
  constructor
  · rintro ⟨⟨_, hx⟩, hfz⟩
    exact ⟨hx, congrArg Subtype.val hfz⟩
  · rintro ⟨hx, hfz⟩
    exact ⟨⟨⟨f.prop, by rw [hfz]; exact hzZ⟩, hx⟩, Subtype.ext hfz⟩

open Finset in
open scoped Classical in
/-- A class of `G / F` is a tree when contracting `F` keeps the genus: it has one vertex more than
edges of `F`. -/
theorem card_class [Fintype V(G)] [Fintype E(G)]
    (hgF : (G.contract (φ.edgesOver Z)).genus = G.genus) (X : V(G.contract (φ.edgesOver Z))) :
    #{A : V(G) | Quot.mk (G.ContractLink (φ.edgesOver Z)) A.val = X.val} =
      #{f : E(G) | f.val ∈ φ.edgesOver Z ∧
        ∃ x, G.Inc f.val x ∧ Quot.mk (G.ContractLink (φ.edgesOver Z)) x = X.val} + 1 := by
  rw [Set.card_filter_subtype_eq_ncard V(G) (fun a ↦ Quot.mk _ a = X.val),
    Set.card_filter_subtype_eq_ncard E(G) (fun e ↦ e ∈ φ.edgesOver Z ∧
      ∃ x, G.Inc e x ∧ Quot.mk (G.ContractLink (φ.edgesOver Z)) x = X.val),
    ncard_fiber_eq hgF X.prop]
  congr 2
  ext e
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨he, x, y, hxy, hxX⟩
    exact ⟨he.1, he, x, ⟨y, hxy⟩, hxX⟩
  · rintro ⟨-, he, x, ⟨y, hxy⟩, hxX⟩
    exact ⟨he, x, y, hxy, hxX⟩

open Finset in
open scoped Classical in
/-- The RH-condition of the contracted morphism, in terms of indices (Lemma 13): summing the
RH-conditions of the vertices of a class `C`, the edges of `F` in `C` count twice; `C` and the
class `D` below it are trees, and `Σ_C m = |V(D)| m(X)`, `Σ_{F_C} m = |E(D)| m(X)`. -/
theorem contract_finsum_inc_le [Finite V(G)] [Finite E(G)] [Finite V(T)] [Finite E(T)]
    [(T.contract Z).Loopless] (hgF : (G.contract (φ.edgesOver Z)).genus = G.genus)
    (hgT : (T.contract Z).genus = T.genus) (X : V(G.contract (φ.edgesOver Z))) :
    ∑ᶠ (e : E(G.contract (φ.edgesOver Z))) (_ : (G.contract (φ.edgesOver Z)).Inc e.val X.val),
      ((φ.edgeIndex ⟨e.val, e.prop.1⟩ : ℤ) - 1) ≤ 2 * ((φ.contractVertexIndex X : ℤ) - 1) := by
  have := Fintype.ofFinite V(G)
  have := Fintype.ofFinite E(G)
  have := Fintype.ofFinite V(T)
  have := Fintype.ofFinite E(T)
  let g : E(G) → ℤ := fun e ↦ (φ.edgeIndex e : ℤ) - 1
  let C : Finset V(G) := {A : V(G) | Quot.mk (G.ContractLink (φ.edgesOver Z)) A.val = X.val}
  let Fc : Finset E(G) := {f : E(G) | f.val ∈ (φ.edgesOver Z) ∧
    ∃ x, G.Inc f.val x ∧ Quot.mk (G.ContractLink (φ.edgesOver Z)) x = X.val}
  let Ext : Finset E(G) := {f : E(G) | f.val ∉ (φ.edgesOver Z) ∧
    ∃ x, G.Inc f.val x ∧ Quot.mk (G.ContractLink (φ.edgesOver Z)) x = X.val}
  -- the left side is the sum over the edges of `G` leaving the class
  have hsub : E(G.contract (φ.edgesOver Z)) ⊆ E(G) := fun _ h ↦ h.1
  have hL : ∑ᶠ (e : E(G.contract (φ.edgesOver Z)))
      (_ : (G.contract (φ.edgesOver Z)).Inc e.val X.val),
      ((φ.edgeIndex ⟨e.val, e.prop.1⟩ : ℤ) - 1) = ∑ e ∈ Ext, g e := by
    have h₁ : ∀ e : E(G.contract (φ.edgesOver Z)),
        (∑ᶠ (_ : (G.contract (φ.edgesOver Z)).Inc e.val X.val),
          ((φ.edgeIndex ⟨e.val, e.prop.1⟩ : ℤ) - 1)) = ∑ᶠ (_ : e.val ∉ (φ.edgesOver Z) ∧
          ∃ x, G.Inc e.val x ∧ Quot.mk (G.ContractLink (φ.edgesOver Z)) x = X.val),
            g (Set.inclusion hsub e) :=
      fun e ↦ finsum_congr_Prop (propext contract_inc_iff) fun _ ↦ rfl
    rw [finsum_congr h₁, finsum_subtype_cond_eq_of_subset hsub (fun b ↦ b ∉ (φ.edgesOver Z) ∧
      ∃ x, G.Inc b x ∧ Quot.mk (G.ContractLink (φ.edgesOver Z)) x = X.val) (fun b hb h ↦ ⟨hb, h.1⟩),
      finsum_cond_eq_sum_of_cond_iff _ (t := Ext) (by simp [Ext])]
  -- the RH-condition at each vertex of the class
  have hA : ∀ A ∈ C, ∑ e ∈ ({e : E(G) | G.Inc e.val A.val} : Finset E(G)), g e ≤
      2 * ((φ.vertexIndex A : ℤ) - 1) := by
    intro A _
    have hr := φ.r_nonneg A
    rw [φ.r_eq, finsum_cond_eq_sum_of_cond_iff _ (t := {e : E(G) | G.Inc e.val A.val})
      (by simp)] at hr
    linarith
  -- double counting the ends in the class
  have hdc : ∑ A ∈ C, ∑ e ∈ ({e : E(G) | G.Inc e.val A.val} : Finset E(G)), g e =
      ∑ e ∈ Ext, g e + 2 * ∑ e ∈ Fc, g e := by
    rw [sum_comm' (t' := univ) (s' := fun e ↦ C.filter fun A ↦ G.Inc e.val A.val)
      (fun A e ↦ by simp [C])]
    have : ∀ e : E(G), ∑ A ∈ C.filter (fun A ↦ G.Inc e.val A.val), g e =
        ((if e ∈ Ext then 1 else 0) + (if e ∈ Fc then 2 else 0)) * g e := by
      intro e
      rw [sum_const, nsmul_eq_mul, filter_filter]
      congr 1
      have := φ.card_filter_inc_class X e
      simp only [Ext, Fc, mem_filter, mem_univ, true_and]
      exact this
    rw [sum_congr rfl fun e _ ↦ this e]
    simp only [add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
    rw [mul_sum]
  -- the counts
  have hSC := φ.sum_class_vertexIndex X
  have hSF := φ.sum_class_edgeIndex X
  have hnC := φ.card_class hgF X
  have hD : #{a : V(T) | Quot.mk (T.ContractLink Z) a.val = (φ.contractVertexMap X).val} =
      #{z : E(T) | z.val ∈ Z ∧ ∃ a b, T.IsLink z.val a b ∧
        Quot.mk (T.ContractLink Z) a = (φ.contractVertexMap X).val} + 1 := by
    rw [Set.card_filter_subtype_eq_ncard V(T)
        (fun a ↦ Quot.mk (T.ContractLink Z) a = (φ.contractVertexMap X).val),
      Set.card_filter_subtype_eq_ncard E(T) (fun z ↦ z ∈ Z ∧ ∃ a b, T.IsLink z a b ∧
        Quot.mk (T.ContractLink Z) a = (φ.contractVertexMap X).val),
      ncard_fiber_eq hgT (φ.contractVertexMap X).prop]
    congr 2
    ext z
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨hz, h⟩ ↦ ⟨by obtain ⟨a, b, hab, -⟩ := h; exact hab.edge_mem, hz, h⟩,
      fun ⟨_, hz, h⟩ ↦ ⟨hz, h⟩⟩
  have hgsum : ∑ A ∈ C, 2 * ((φ.vertexIndex A : ℤ) - 1) =
      2 * ((∑ A ∈ C, φ.vertexIndex A : ℕ) : ℤ) - 2 * C.card := by
    rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    push_cast
    ring
  have hgF' : ∑ e ∈ Fc, g e = ((∑ e ∈ Fc, φ.edgeIndex e : ℕ) : ℤ) - Fc.card := by
    simp only [g, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    push_cast
    ring
  have hle := sum_le_sum hA
  rw [hdc, hgsum, hgF'] at hle
  rw [hL]
  have hkey : ((∑ A ∈ C, φ.vertexIndex A : ℕ) : ℤ) - ((∑ e ∈ Fc, φ.edgeIndex e : ℕ) : ℤ) =
      φ.contractVertexIndex X := by
    rw [hSC, hSF, hD]
    push_cast
    ring
  have hcard : (C.card : ℤ) = Fc.card + 1 := by exact_mod_cast hnC
  linarith

/-- DV19, §5.4: the contraction `φ_Z : G / F → T / Z` of `φ` along a set `Z` of edges of the
target, `F` the edges above `Z`, when contracting `F` keeps the genus of `G` and contracting `Z`
the genus of `T`. -/
noncomputable def contractMorphism [Finite V(G)] [Finite E(G)] [Finite V(T)] [Finite E(T)]
    [(T.contract Z).Loopless] (hgF : (G.contract (φ.edgesOver Z)).genus = G.genus)
    (hgT : (T.contract Z).genus = T.genus) :
    DTMorphism (G.contract (φ.edgesOver Z)) (T.contract Z) where
  toHom := φ.contractHom
  vertexIndex := φ.contractVertexIndex
  edgeIndex e := φ.edgeIndex ⟨e.val, e.prop.1⟩
  vertexIndex_pos := φ.contractVertexIndex_pos
  edgeIndex_pos _ := φ.edgeIndex_pos _
  balancing := φ.contract_balancing
  rh X := by
    have h := rh_eq_of_balancing φ.contractHom φ.contractVertexIndex
      (fun e ↦ φ.edgeIndex ⟨e.val, e.prop.1⟩) φ.contract_balancing X
    rw [h]
    linarith [φ.contract_finsum_inc_le hgF hgT X]

/-- The contraction keeps the degree. -/
theorem hasDegree_contractMorphism [Finite V(G)] [Finite E(G)] [Finite V(T)] [Finite E(T)]
    [(T.contract Z).Loopless] (hgF : (G.contract (φ.edgesOver Z)).genus = G.genus)
    (hgT : (T.contract Z).genus = T.genus) (hG : G.Connected) (hT : T.Connected)
    (hg : 1 ≤ G.genus) {d : ℕ} (hd : φ.HasDegree d) :
    (φ.contractMorphism hgF hgT).HasDegree d := by
  -- `G / F` has an edge, since its genus is positive
  obtain ⟨e, he⟩ : (E(G.contract (φ.edgesOver Z))).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hpos := (Set.ncard_pos (s := V(G.contract (φ.edgesOver Z))) (Set.toFinite _)).mpr
      hG.contract.nonempty
    rw [genus_def, h, Set.ncard_empty] at hgF
    omega
  set s := φ.contractEdgeMap ⟨e, he⟩
  obtain ⟨Y, Y', hYY⟩ := exists_isLink_of_mem_edgeSet s.prop
  obtain ⟨a, b, hab, -, -⟩ := hYY.1
  have hsub : E(G.contract (φ.edgesOver Z)) ⊆ E(G) := fun _ h ↦ h.1
  intro X
  rw [(φ.contractMorphism hgF hgT).degreeAt_eq_degreeAt hT.contract X ⟨Y, hYY.left_mem⟩,
    (φ.contractMorphism hgF hgT).degreeAt_eq_finsum_edgeIndex (w := ⟨Y', hYY.right_mem⟩)
      (e' := s) hYY,
    ← hd ⟨a, hab.left_mem⟩, φ.degreeAt_eq_finsum_edgeIndex (w := ⟨b, hab.right_mem⟩)
      (e' := ⟨s.val, hab.edge_mem⟩) hab]
  let P : β → Prop := fun b' ↦ ∃ hb' : b' ∈ E(G), (φ.edgeMap ⟨b', hb'⟩).val = s.val
  have h₁ : ∀ e' : E(G.contract (φ.edgesOver Z)),
      (∑ᶠ (_ : (φ.contractMorphism hgF hgT).edgeMap e' = s),
        (φ.contractMorphism hgF hgT).edgeIndex e') =
      ∑ᶠ (_ : P e'.val), φ.edgeIndex (Set.inclusion hsub e') :=
    fun e' ↦ finsum_congr_Prop (propext ⟨fun h ↦ ⟨e'.prop.1, by
        have := congrArg Subtype.val h
        exact this⟩,
      fun ⟨_, h⟩ ↦ Subtype.ext h⟩) fun _ ↦ rfl
  rw [finsum_congr h₁, finsum_subtype_cond_eq_of_subset hsub P (fun b' hb' ⟨_, h⟩ ↦
    ⟨hb', fun ⟨_, h'⟩ ↦ s.prop.2 (by rw [← h]; exact h')⟩)]
  exact finsum_congr fun e' ↦ finsum_congr_Prop (propext ⟨fun ⟨_, h⟩ ↦ Subtype.ext h,
    fun h ↦ ⟨e'.prop, congrArg Subtype.val h⟩⟩) fun _ ↦ rfl

end DV19.DTMorphism
