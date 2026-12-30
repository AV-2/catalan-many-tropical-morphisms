/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.Contract
public import TauCeti.Combinatorics.Graph.Isomorphism.Basic

/-!
# Contracting non-edges

Contracting a set `S` of labels none of which is an edge of `G` changes only the vertex labels:
`G ≅ G / S` (`Graph.isoContract`). DV19 uses it for `(H, ℓ)` with `ℓ > 0`, whose model in
`DV19.Realization.ofClosedCone` is `H / ∅` up to the labels (proof of Thm 33).

## Main definitions

* `Graph.isoContract`.
* `Graph.Iso.contract`: an isomorphism `f : G ≅ G'` matching `S` with `S'` induces `G / S ≅ G' /
  S'`, with the edge map of `f` (`Quot`, `ContractLink` in Mathlib, Tau Ceti and DV19/: only
  `isoContract` and `IsLimit.contractIso`).
-/

@[expose] public section

namespace Graph

variable {α β : Type*} {G : Graph α β}

/-- If `S` contains no edge of `G`, no two vertices are identified in `G / S`. -/
theorem mk_injective_of_forall_notMem {S : Set β} (hS : ∀ e ∈ S, e ∉ E(G)) :
    Function.Injective (Quot.mk (G.ContractLink S)) := by
  intro a b hab
  have h := Quot.eqvGen_exact hab
  clear hab
  induction h with
  | rel x y h =>
    obtain ⟨e, he, hl⟩ := h
    exact absurd hl.edge_mem (hS e he)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Contracting a set of non-edges of `G` is an isomorphism. -/
noncomputable def isoContract {S : Set β} (hS : ∀ e ∈ S, e ∉ E(G)) : G.Iso (G.contract S) where
  vertexEquiv := Equiv.ofBijective (contractVertex S)
    ⟨fun x y h ↦ Subtype.ext (mk_injective_of_forall_notMem hS (congrArg Subtype.val h)),
      fun Y ↦ by
        obtain ⟨_, x, hx, rfl⟩ := Y
        exact ⟨⟨x, hx⟩, rfl⟩⟩
  edgeEquiv := Equiv.subtypeEquivRight fun e ↦ by
    rw [edgeSet_contract, Set.mem_sdiff, iff_self_and]
    exact fun he hs ↦ hS e hs he
  map_isLink_iff e x y := by
    change (G.contract S).IsLink e.val (Quot.mk _ x.val) (Quot.mk _ y.val) ↔
      G.IsLink e.val x.val y.val
    rw [contract_isLink]
    constructor
    · rintro ⟨⟨u, v, h, hu, hv⟩, -⟩
      rwa [mk_injective_of_forall_notMem hS hu, mk_injective_of_forall_notMem hS hv] at h
    · intro h
      exact ⟨⟨x, y, h, rfl, rfl⟩, fun hs ↦ hS _ hs e.prop⟩

@[simp]
theorem isoContract_edgeEquiv_val {S : Set β} (hS : ∀ e ∈ S, e ∉ E(G)) (e : E(G)) :
    ((isoContract hS).edgeEquiv e).val = e.val := rfl

end Graph

namespace Graph

variable {α β α' β' : Type*} {G : Graph α β} {G' : Graph α' β'} {S : Set β} {S' : Set β'}

/-- An isomorphism `f : G ≅ G'` sending edges of `S` into `S'` sends vertices identified in
`G / S` to vertices identified in `G' / S'`. -/
theorem Iso.mk_vertexEquiv_eq_of_mk_eq (f : G.Iso G')
    (hS : ∀ e : E(G), e.val ∈ S → (f.edgeEquiv e).val ∈ S') {x y : V(G)}
    (h : Quot.mk (G.ContractLink S) x.val = Quot.mk _ y.val) :
    Quot.mk (G'.ContractLink S') (f.vertexEquiv x).val = Quot.mk _ (f.vertexEquiv y).val := by
  have key : ∀ a b, Relation.EqvGen (G.ContractLink S) a b → a = b ∨
      ∃ (ha : a ∈ V(G)) (hb : b ∈ V(G)), Quot.mk (G'.ContractLink S')
        (f.vertexEquiv ⟨a, ha⟩).val = Quot.mk _ (f.vertexEquiv ⟨b, hb⟩).val := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      obtain ⟨e, he, hl⟩ := hab
      exact .inr ⟨hl.left_mem, hl.right_mem,
        Quot.sound ⟨_, hS ⟨e, hl.edge_mem⟩ he, f.map_isLink hl⟩⟩
    | refl => exact .inl rfl
    | symm a b _ ih => exact ih.imp Eq.symm fun ⟨ha, hb, h⟩ ↦ ⟨hb, ha, h.symm⟩
    | trans a b c _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | ⟨ha, hb, h₁⟩
      · exact ih₂
      · rcases ih₂ with rfl | ⟨_, hc, h₂⟩
        · exact .inr ⟨ha, hb, h₁⟩
        · exact .inr ⟨ha, hc, h₁.trans h₂⟩
  rcases key _ _ (Quot.eqvGen_exact h) with hxy | ⟨_, _, h'⟩
  · rw [Subtype.ext hxy]
  · exact h'

/-- If `f : G ≅ G'` matches the edges of `S` with those of `S'`, then `f⁻¹` matches the edges of
`S'` with those of `S`. -/
theorem Iso.symm_edgeEquiv_mem_iff (f : G.Iso G')
    (hS : ∀ e : E(G), e.val ∈ S ↔ (f.edgeEquiv e).val ∈ S') (e : E(G')) :
    e.val ∈ S' ↔ (f.symm.edgeEquiv e).val ∈ S := by
  rw [hS, symm_edgeEquiv, Equiv.apply_symm_apply]

/-- If `f : G ≅ G'` matches the edges of `S` with those of `S'`, two vertices are identified in
`G / S` exactly when their images are identified in `G' / S'`. -/
theorem Iso.mk_vertexEquiv_eq_mk_iff (f : G.Iso G')
    (hS : ∀ e : E(G), e.val ∈ S ↔ (f.edgeEquiv e).val ∈ S') {x y : V(G)} :
    Quot.mk (G'.ContractLink S') (f.vertexEquiv x).val = Quot.mk _ (f.vertexEquiv y).val ↔
      Quot.mk (G.ContractLink S) x.val = Quot.mk _ y.val := by
  refine ⟨fun h ↦ ?_, f.mk_vertexEquiv_eq_of_mk_eq fun e ↦ (hS e).mp⟩
  have h' := f.symm.mk_vertexEquiv_eq_of_mk_eq (S := S') (S' := S)
    (fun e ↦ (f.symm_edgeEquiv_mem_iff hS e).mp) h
  rwa [symm_vertexEquiv, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h'

variable (S S') in
/-- The vertex map `[x] ↦ [f x]` from `G / S` to `G' / S'` of an isomorphism `f : G ≅ G'`, on a
representative chosen in `V(G)`. It is well defined when `f` sends the edges of `S` into `S'`
(`Graph.Iso.contractVertexMap_contractVertex`). -/
noncomputable def Iso.contractVertexMap (f : G.Iso G') (X : V(G.contract S)) :
    V(G'.contract S') :=
  have hX : ∃ x, x ∈ V(G) ∧ Quot.mk _ x = X.val := X.prop
  contractVertex S' (f.vertexEquiv ⟨hX.choose, hX.choose_spec.1⟩)

/-- The vertex map of `G / S → G' / S'` sends `[x]` to `[f x]`. -/
theorem Iso.contractVertexMap_contractVertex (f : G.Iso G')
    (hS : ∀ e : E(G), e.val ∈ S → (f.edgeEquiv e).val ∈ S') (x : V(G)) :
    f.contractVertexMap S S' (contractVertex S x) = contractVertex S' (f.vertexEquiv x) := by
  have hX : ∃ a, a ∈ V(G) ∧ Quot.mk _ a = (contractVertex S x).val := (contractVertex S x).prop
  exact Subtype.ext (f.mk_vertexEquiv_eq_of_mk_eq hS (x := ⟨hX.choose, hX.choose_spec.1⟩)
    hX.choose_spec.2)

/-- DV19, §1.1 and §1.4. An isomorphism `f : G ≅ G'` that matches the edges of `S` with those of
`S'` induces an isomorphism of contractions `G / S ≅ G' / S'`: the vertex `[x]` goes to `[f x]`,
and the edges are mapped by `f`. For instance `S' = f.mapEdgeSet S`
(`Graph.Iso.edgeEquiv_mem_mapEdgeSet_iff`). -/
noncomputable def Iso.contract (f : G.Iso G')
    (hS : ∀ e : E(G), e.val ∈ S ↔ (f.edgeEquiv e).val ∈ S') :
    (G.contract S).Iso (G'.contract S') where
  vertexEquiv :=
    { toFun := f.contractVertexMap S S'
      invFun := f.symm.contractVertexMap S' S
      left_inv X := by
        obtain ⟨_, x, hx, rfl⟩ := X
        change f.symm.contractVertexMap S' S (f.contractVertexMap S S' (contractVertex S ⟨x, hx⟩))
          = contractVertex S ⟨x, hx⟩
        rw [f.contractVertexMap_contractVertex (fun e ↦ (hS e).mp),
          f.symm.contractVertexMap_contractVertex (fun e ↦ (f.symm_edgeEquiv_mem_iff hS e).mp),
          symm_vertexEquiv, Equiv.symm_apply_apply]
      right_inv X := by
        obtain ⟨_, x, hx, rfl⟩ := X
        change f.contractVertexMap S S' (f.symm.contractVertexMap S' S
          (contractVertex S' ⟨x, hx⟩)) = contractVertex S' ⟨x, hx⟩
        rw [f.symm.contractVertexMap_contractVertex (fun e ↦ (f.symm_edgeEquiv_mem_iff hS e).mp),
          f.contractVertexMap_contractVertex (fun e ↦ (hS e).mp), symm_vertexEquiv,
          Equiv.apply_symm_apply] }
  edgeEquiv :=
    { toFun e := ⟨f.edgeEquiv (ofContractEdge e), (f.edgeEquiv _).prop,
        fun h ↦ e.prop.2 ((hS _).mpr h)⟩
      invFun e := ⟨f.edgeEquiv.symm (ofContractEdge e), (f.edgeEquiv.symm _).prop,
        fun h ↦ e.prop.2 (by simpa using (hS _).mp h)⟩
      left_inv e := Subtype.ext
        (congrArg Subtype.val (f.edgeEquiv.symm_apply_apply (ofContractEdge e)) :)
      right_inv e := Subtype.ext
        (congrArg Subtype.val (f.edgeEquiv.apply_symm_apply (ofContractEdge e)) :) }
  map_isLink_iff e X Y := by
    obtain ⟨_, x, hx, rfl⟩ := X
    obtain ⟨_, y, hy, rfl⟩ := Y
    have hS₁ : ∀ e : E(G), e.val ∈ S → (f.edgeEquiv e).val ∈ S' := fun e ↦ (hS e).mp
    change (G'.contract S').IsLink (f.edgeEquiv (ofContractEdge e)).val
        (f.contractVertexMap S S' (contractVertex S ⟨x, hx⟩)).val
        (f.contractVertexMap S S' (contractVertex S ⟨y, hy⟩)).val ↔
      (G.contract S).IsLink e.val (Quot.mk _ x) (Quot.mk _ y)
    rw [f.contractVertexMap_contractVertex hS₁, f.contractVertexMap_contractVertex hS₁,
      contractVertex_val, contractVertex_val, contract_isLink, contract_isLink,
      and_iff_left e.prop.2, and_iff_left fun h ↦ e.prop.2 ((hS _).mpr h)]
    constructor
    · rintro ⟨u', v', hl, hu, hv⟩
      obtain ⟨u, hu'⟩ := f.vertexEquiv.surjective ⟨u', hl.left_mem⟩
      obtain ⟨v, hv'⟩ := f.vertexEquiv.surjective ⟨v', hl.right_mem⟩
      obtain rfl : (f.vertexEquiv u).val = u' := congrArg Subtype.val hu'
      obtain rfl : (f.vertexEquiv v).val = v' := congrArg Subtype.val hv'
      exact ⟨u, v, (f.map_isLink_iff _ u v).mp hl,
        (f.mk_vertexEquiv_eq_mk_iff hS (y := ⟨x, hx⟩)).mp hu,
        (f.mk_vertexEquiv_eq_mk_iff hS (y := ⟨y, hy⟩)).mp hv⟩
    · rintro ⟨u, v, hl, hu, hv⟩
      exact ⟨_, _, f.map_isLink hl,
        (f.mk_vertexEquiv_eq_mk_iff hS (x := ⟨u, hl.left_mem⟩) (y := ⟨x, hx⟩)).mpr hu,
        (f.mk_vertexEquiv_eq_mk_iff hS (x := ⟨v, hl.right_mem⟩) (y := ⟨y, hy⟩)).mpr hv⟩

/-- The vertex map of `Graph.Iso.contract` sends `[x]` to `[f x]`. -/
@[simp]
theorem Iso.contract_vertexEquiv_contractVertex (f : G.Iso G')
    (hS : ∀ e : E(G), e.val ∈ S ↔ (f.edgeEquiv e).val ∈ S') (x : V(G)) :
    (f.contract hS).vertexEquiv (contractVertex S x) = contractVertex S' (f.vertexEquiv x) :=
  f.contractVertexMap_contractVertex (fun e ↦ (hS e).mp) x

/-- The vertex map of `Graph.Iso.contract` on a class `[x]`, in terms of the underlying labels. -/
theorem Iso.contract_vertexEquiv_val (f : G.Iso G')
    (hS : ∀ e : E(G), e.val ∈ S ↔ (f.edgeEquiv e).val ∈ S') {x : α} (hx : x ∈ V(G)) :
    ((f.contract hS).vertexEquiv ⟨Quot.mk _ x, x, hx, rfl⟩).val =
      Quot.mk _ (f.vertexEquiv ⟨x, hx⟩).val :=
  congrArg Subtype.val (f.contract_vertexEquiv_contractVertex hS ⟨x, hx⟩)

/-- The edge map of `Graph.Iso.contract` is that of `f`. -/
@[simp]
theorem Iso.ofContractEdge_contract_edgeEquiv (f : G.Iso G')
    (hS : ∀ e : E(G), e.val ∈ S ↔ (f.edgeEquiv e).val ∈ S') (e : E(G.contract S)) :
    ofContractEdge ((f.contract hS).edgeEquiv e) = f.edgeEquiv (ofContractEdge e) :=
  rfl

/-- The edge map of `Graph.Iso.contract` is that of `f`, on the underlying labels. -/
@[simp]
theorem Iso.contract_edgeEquiv_val (f : G.Iso G')
    (hS : ∀ e : E(G), e.val ∈ S ↔ (f.edgeEquiv e).val ∈ S') (e : E(G.contract S)) :
    ((f.contract hS).edgeEquiv e).val = (f.edgeEquiv (ofContractEdge e)).val :=
  rfl

/-- An isomorphism `f` matches the edges of `F` with those of `f.mapEdgeSet F`, so it induces
`G / F ≅ G' / f(F)` (`Graph.Iso.contract`). -/
theorem Iso.edgeEquiv_mem_mapEdgeSet_iff (f : G.Iso G') (F : Set β) (e : E(G)) :
    e.val ∈ F ↔ (f.edgeEquiv e).val ∈ f.mapEdgeSet F := by
  rw [mem_mapEdgeSet_iff, Equiv.symm_apply_apply]

/-- Sanity check: an isomorphism `G ≅ G'` gives `G / F ≅ G' / f(F)`. -/
example (f : G.Iso G') (F : Set β) : Nonempty ((G.contract F).Iso (G'.contract (f.mapEdgeSet F))) :=
  ⟨f.contract (f.edgeEquiv_mem_mapEdgeSet_iff F)⟩

/-- Sanity check, degenerate: contracting one of two parallel edges, with the identity, keeps
the other edge, now a loop. -/
example : (((Iso.refl (banana (0 : ℕ) 1 ({0, 1} : Set ℕ))).contract (S := {0}) (S' := {0})
    fun _ ↦ by simp [Iso.refl_edgeEquiv]).edgeEquiv ⟨1, by simp⟩).val = 1 := by
  rw [Iso.contract_edgeEquiv_val, Iso.refl_edgeEquiv]
  rfl

end Graph
