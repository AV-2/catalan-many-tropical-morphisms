/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Gluing.Quotient
public import DV19.Morphism.Iso
public import DV19.ForMathlib.Graph.IsoDegree
public import DV19.Gluing.Sheets

/-!
# Gluing datums and DT-morphisms to trees: isomorphism classes

DV19, Construction 43: "Given a degree-`d` DT-morphism `φ : G → T` we construct a gluing datum
`M` with base tree `T` such that `φ` is isomorphic to `φ_M`." The construction walks over `T`
from a leaf, choosing at each element `x` a map `χ_x : φ⁻¹(x) → 𝒫([d])` whose image is a
partition of `[d]`; balancing makes each choice possible. We state its result,
`DV19.DTMorphism.exists_gluingDatum_iso`; the walk is its proof.

DV19, Def. 44 (gluing datum isomorphism): an isomorphism `M → M'` is a graph isomorphism
`τ : T → T'` and a permutation `π_x` of `[d]` for each `x ∈ T`, which are *class-preserving*,
`π_x([x, i]_M) = [τ(x), π_x(i)]_{M'}`, and *incidence-preserving*,
`[t, j]_M ⊆ [v, i]_M ↔ [τ(t), π_t(j)]_{M'} ⊆ [τ(v), π_v(i)]_{M'}` for `t` at `v`. For a permutation,
class-preserving says that `π_x` maps `∼_x` to `∼'_{τ(x)}`, which is how we state it.

DV19, Lemma 46: "The isomorphism classes of gluing datums are in bijection with the isomorphism
classes of DT-morphisms from a graph to a tree." The map is `M ↦ φ_M`; it is well defined and
injective (`DV19.GluingDatum.nonempty_iso_iff`) and surjective (Construction 43). The
isomorphism of datums built from one of DT-morphisms keeps its tree isomorphism
(`DV19.GluingDatum.exists_iso_tree_eq`), so it keeps target lengths (Var26's unmarked count).

## Main definitions

* `DV19.GluingDatum.Iso M M'` (Def. 44), `DV19.GluingDatum.Iso.refl`.
* `DV19.GluingDatum.Iso.toGraphIso`: the isomorphism `W/∼ → W'/∼'` of graphs, as a Tau Ceti
  `Graph.Iso`, `[v, i] ↦ [τ(v), π_v(i)]` and `[t, j] ↦ [τ(t), π_t(j)]`.

## Main statements

* `DV19.DTMorphism.exists_gluingDatum_iso` (Construction 43).
* `DV19.GluingDatum.nonempty_iso_iff` (Lemma 46).
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β α' β' : Type*} {T : Graph α β} {T' : Graph α' β'} {d : ℕ}

/-- DV19, Def. 44. An isomorphism of gluing datums `M = (T, d, ∼) → M' = (T', d, ∼')`: a graph
isomorphism `τ : T → T'` and permutations `π_x` of `[d]`, one for each vertex and each edge of
`T`, that are class-preserving and incidence-preserving. -/
structure Iso (M : GluingDatum T d) (M' : GluingDatum T' d) where
  /-- The isomorphism `τ` of base trees. -/
  tree : T.Iso T'
  /-- The permutation `π_v` for a vertex `v`. -/
  vertexPerm : V(T) → Equiv.Perm (Fin d)
  /-- The permutation `π_t` for an edge `t`. -/
  edgePerm : E(T) → Equiv.Perm (Fin d)
  /-- Class-preserving at vertices: `π_v` maps `∼_v` to `∼'_{τ(v)}`. -/
  vertexRel_iff : ∀ v i j, M.vertexRel v i j ↔
    M'.vertexRel (tree.vertexEquiv v) (vertexPerm v i) (vertexPerm v j)
  /-- Class-preserving at edges: `π_t` maps `∼_t` to `∼'_{τ(t)}`. -/
  edgeRel_iff : ∀ t i j, M.edgeRel t i j ↔
    M'.edgeRel (tree.edgeEquiv t) (edgePerm t i) (edgePerm t j)
  /-- Incidence-preserving: `[t, j] ⊆ [v, i]` if and only if
  `[τ(t), π_t(j)] ⊆ [τ(v), π_v(i)]`, for `t` incident to `v`. -/
  subset_iff : ∀ (v : V(T)) (t : E(T)), T.Inc t.val v.val → ∀ i j,
    {k | M.edgeRel t j k} ⊆ {k | M.vertexRel v i k} ↔
      {k | M'.edgeRel (tree.edgeEquiv t) (edgePerm t j) k} ⊆
        {k | M'.vertexRel (tree.vertexEquiv v) (vertexPerm v i) k}

namespace Iso

variable {M : GluingDatum T d} {M' : GluingDatum T' d}

/-- The identity isomorphism of a gluing datum. -/
def refl (M : GluingDatum T d) : M.Iso M where
  tree := ⟨Equiv.refl _, Equiv.refl _, fun _ _ _ ↦ Iff.rfl⟩
  vertexPerm _ := Equiv.refl _
  edgePerm _ := Equiv.refl _
  vertexRel_iff _ _ _ := Iff.rfl
  edgeRel_iff _ _ _ := Iff.rfl
  subset_iff _ _ _ _ _ := Iff.rfl

/-- An edge class and a vertex class at an incidence share an index exactly when the edge class
lies in the vertex class (refinement). -/
theorem exists_mk_eq_iff_subset (M : GluingDatum T d) {v : V(T)} {t : E(T)}
    (h : T.Inc t.val v.val) (i j : Fin d) :
    (∃ k, Quotient.mk (M.edgeRel t) k = Quotient.mk _ j ∧
        Quotient.mk (M.vertexRel v) k = Quotient.mk _ i) ↔
      {k | M.edgeRel t j k} ⊆ {k | M.vertexRel v i k} := by
  constructor
  · rintro ⟨k, hkt, hkv⟩ l hl
    have hkl : M.edgeRel t k l := (M.edgeRel t).iseqv.trans (Quotient.exact hkt) hl
    exact (M.vertexRel v).iseqv.trans ((M.vertexRel v).iseqv.symm (Quotient.exact hkv))
      (M.refinement v t h hkl)
  · intro hs
    exact ⟨j, rfl, Quotient.sound ((M.vertexRel v).iseqv.symm (hs ((M.edgeRel t).iseqv.refl j)))⟩

/-- One index in the classes of `t`, `v` and `w` exists when the class of `t` meets those of `v`
and `w` separately. -/
theorem exists_mk_eq_three_iff (M : GluingDatum T d) {v w : V(T)} {t : E(T)}
    (hw : T.Inc t.val w.val) (b : Quotient (M.edgeRel t)) (a : Quotient (M.vertexRel v))
    (c : Quotient (M.vertexRel w)) :
    (∃ k, Quotient.mk _ k = b ∧ Quotient.mk _ k = a ∧ Quotient.mk _ k = c) ↔
      (∃ k, Quotient.mk _ k = b ∧ Quotient.mk _ k = a) ∧
        ∃ k, Quotient.mk _ k = b ∧ Quotient.mk _ k = c := by
  refine ⟨fun ⟨k, hb, ha, hc⟩ ↦ ⟨⟨k, hb, ha⟩, k, hb, hc⟩, fun ⟨⟨k, hb, ha⟩, l, hb', hc⟩ ↦ ?_⟩
  refine ⟨k, hb, ha, ?_⟩
  rw [← hc]
  exact M.mk_eq_mk_of_mk_eq_mk hw (hb.trans hb'.symm)

/-- The map `[v, i] ↦ [τ(v), π_v(i)]` on the vertices of `W/∼`. -/
def graphVertex (f : M.Iso M') (A : Σ v : V(T), Quotient (M.vertexRel v)) :
    Σ v : V(T'), Quotient (M'.vertexRel v) :=
  ⟨f.tree.vertexEquiv A.1,
    Quotient.map (f.vertexPerm A.1) (fun i j h ↦ (f.vertexRel_iff A.1 i j).mp h) A.2⟩

/-- The map `[t, j] ↦ [τ(t), π_t(j)]` on the edges of `W/∼`. -/
def graphEdge (f : M.Iso M') (e : Σ t : E(T), Quotient (M.edgeRel t)) :
    Σ t : E(T'), Quotient (M'.edgeRel t) :=
  ⟨f.tree.edgeEquiv e.1,
    Quotient.map (f.edgePerm e.1) (fun i j h ↦ (f.edgeRel_iff e.1 i j).mp h) e.2⟩

@[simp]
theorem graphVertex_mk (f : M.Iso M') (v : V(T)) (i : Fin d) :
    f.graphVertex ⟨v, Quotient.mk _ i⟩ = ⟨f.tree.vertexEquiv v, Quotient.mk _ (f.vertexPerm v i)⟩ :=
  rfl

@[simp]
theorem graphEdge_mk (f : M.Iso M') (t : E(T)) (j : Fin d) :
    f.graphEdge ⟨t, Quotient.mk _ j⟩ = ⟨f.tree.edgeEquiv t, Quotient.mk _ (f.edgePerm t j)⟩ :=
  rfl

theorem graphVertex_bijective (f : M.Iso M') : Function.Bijective f.graphVertex := by
  constructor
  · rintro ⟨v, a⟩ ⟨w, b⟩ h
    obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.mp h
    obtain rfl : v = w := f.tree.vertexEquiv.injective h₁
    obtain ⟨i, rfl⟩ := Quotient.exists_rep a
    obtain ⟨j, rfl⟩ := Quotient.exists_rep b
    have h₂ := eq_of_heq h₂
    simp only [Quotient.map_mk] at h₂
    exact Sigma.ext rfl (heq_of_eq (Quotient.sound
      ((f.vertexRel_iff v i j).mpr (Quotient.exact h₂))))
  · rintro ⟨v', a'⟩
    obtain ⟨v, rfl⟩ := f.tree.vertexEquiv.surjective v'
    obtain ⟨i', rfl⟩ := Quotient.exists_rep a'
    refine ⟨⟨v, Quotient.mk _ ((f.vertexPerm v).symm i')⟩, ?_⟩
    simp

theorem graphEdge_bijective (f : M.Iso M') : Function.Bijective f.graphEdge := by
  constructor
  · rintro ⟨t, a⟩ ⟨s, b⟩ h
    obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.mp h
    obtain rfl : t = s := f.tree.edgeEquiv.injective h₁
    obtain ⟨i, rfl⟩ := Quotient.exists_rep a
    obtain ⟨j, rfl⟩ := Quotient.exists_rep b
    have h₂ := eq_of_heq h₂
    simp only [Quotient.map_mk] at h₂
    exact Sigma.ext rfl (heq_of_eq (Quotient.sound
      ((f.edgeRel_iff t i j).mpr (Quotient.exact h₂))))
  · rintro ⟨t', a'⟩
    obtain ⟨t, rfl⟩ := f.tree.edgeEquiv.surjective t'
    obtain ⟨i', rfl⟩ := Quotient.exists_rep a'
    refine ⟨⟨t, Quotient.mk _ ((f.edgePerm t).symm i')⟩, ?_⟩
    simp

/-- An edge class meets a vertex class in `M` exactly when their images meet in `M'`. -/
theorem exists_mk_eq_iff (f : M.Iso M') {v : V(T)} {t : E(T)} (h : T.Inc t.val v.val)
    (i j : Fin d) :
    (∃ k, Quotient.mk (M'.edgeRel (f.tree.edgeEquiv t)) k = Quotient.mk _ (f.edgePerm t j) ∧
        Quotient.mk (M'.vertexRel (f.tree.vertexEquiv v)) k = Quotient.mk _ (f.vertexPerm v i)) ↔
      ∃ k, Quotient.mk (M.edgeRel t) k = Quotient.mk _ j ∧
        Quotient.mk (M.vertexRel v) k = Quotient.mk _ i := by
  have h' : T'.Inc (f.tree.edgeEquiv t).val (f.tree.vertexEquiv v).val := by
    obtain ⟨y, hy⟩ := h
    have hy' : T.IsLink t.val v.val (⟨y, hy.right_mem⟩ : V(T)).val := hy
    exact ⟨_, (f.tree.map_isLink_iff t v ⟨y, hy.right_mem⟩).mpr hy'⟩
  rw [exists_mk_eq_iff_subset M' h', exists_mk_eq_iff_subset M h, f.subset_iff v t h]

/-- DV19, Def. 44 and the easy half of Lemma 46: an isomorphism of gluing datums gives an
isomorphism `[v, i] ↦ [τ(v), π_v(i)]`, `[t, j] ↦ [τ(t), π_t(j)]` of their graphs `W/∼`. -/
noncomputable def toGraphIso (f : M.Iso M') : M.graph.Iso M'.graph where
  vertexEquiv :=
    { toFun A := ⟨f.graphVertex A.val, M'.mem_vertexSet_graph _⟩
      invFun A := ⟨Function.surjInv f.graphVertex_bijective.2 A.val, M.mem_vertexSet_graph _⟩
      left_inv A := Subtype.ext (Function.leftInverse_surjInv f.graphVertex_bijective A.val)
      right_inv A := Subtype.ext (Function.rightInverse_surjInv f.graphVertex_bijective.2 A.val) }
  edgeEquiv :=
    { toFun e := ⟨f.graphEdge e.val, by simp⟩
      invFun e := ⟨Function.surjInv f.graphEdge_bijective.2 e.val, by simp⟩
      left_inv e := Subtype.ext (Function.leftInverse_surjInv f.graphEdge_bijective e.val)
      right_inv e := Subtype.ext (Function.rightInverse_surjInv f.graphEdge_bijective.2 e.val) }
  map_isLink_iff e x y := by
    rcases e with ⟨⟨t, b⟩, he⟩
    rcases x with ⟨⟨v, a⟩, hx⟩
    rcases y with ⟨⟨w, c⟩, hy⟩
    induction b using Quotient.inductionOn with | h j => ?_
    induction a using Quotient.inductionOn with | h i => ?_
    induction c using Quotient.inductionOn with | h l => ?_
    change M'.graph.IsLink (f.graphEdge ⟨t, Quotient.mk _ j⟩) (f.graphVertex ⟨v, Quotient.mk _ i⟩)
      (f.graphVertex ⟨w, Quotient.mk _ l⟩) ↔ M.graph.IsLink ⟨t, Quotient.mk _ j⟩
      ⟨v, Quotient.mk _ i⟩ ⟨w, Quotient.mk _ l⟩
    simp only [graphEdge_mk, graphVertex_mk, graph_isLink, f.tree.map_isLink_iff]
    refine and_congr_right fun h ↦ ?_
    have h' := (f.tree.map_isLink_iff t v w).mpr h
    rw [exists_mk_eq_three_iff M' h'.inc_right, exists_mk_eq_three_iff M h.inc_right,
      f.exists_mk_eq_iff h.inc_left, f.exists_mk_eq_iff h.inc_right]

@[simp]
theorem refl_graphVertex (M : GluingDatum T d) (A : Σ v : V(T), Quotient (M.vertexRel v)) :
    (refl M).graphVertex A = A := by
  rcases A with ⟨v, a⟩
  induction a using Quotient.inductionOn
  rfl

@[simp]
theorem refl_graphEdge (M : GluingDatum T d) (e : Σ t : E(T), Quotient (M.edgeRel t)) :
    (refl M).graphEdge e = e := by
  rcases e with ⟨t, b⟩
  induction b using Quotient.inductionOn
  rfl

@[simp]
theorem toGraphIso_vertexEquiv_apply (f : M.Iso M') (A : V(M.graph)) :
    (f.toGraphIso.vertexEquiv A).val = f.graphVertex A.val := by
  unfold toGraphIso
  rfl

@[simp]
theorem toGraphIso_edgeEquiv_apply (f : M.Iso M') (e : E(M.graph)) :
    (f.toGraphIso.edgeEquiv e).val = f.graphEdge e.val := by
  unfold toGraphIso
  rfl

/-- An isomorphism of gluing datums preserves the index `|[v, i]|` of each vertex of `W/∼`. -/
theorem vertexIndex_toGraphIso (f : M.Iso M') (A : V(M.graph)) :
    M'.vertexIndex (f.toGraphIso.vertexEquiv A) = M.vertexIndex A := by
  obtain ⟨⟨v, a⟩, hA⟩ := A
  induction a using Quotient.inductionOn with | h i => ?_
  change M'.vertexIndex ⟨⟨f.tree.vertexEquiv v, Quotient.mk _ (f.vertexPerm v i)⟩, _⟩ = _
  erw [vertexIndex_mk M' (f.tree.vertexEquiv v) (f.vertexPerm v i), vertexIndex_mk M v i]
  have : {j | M'.vertexRel (f.tree.vertexEquiv v) (f.vertexPerm v i) j} =
      f.vertexPerm v '' {j | M.vertexRel v i j} := by
    ext j
    obtain ⟨j, rfl⟩ := (f.vertexPerm v).surjective j
    simp [← f.vertexRel_iff]
  rw [this, Set.ncard_image_of_injective _ (f.vertexPerm v).injective]

/-- An isomorphism of gluing datums preserves the index `|[t, j]|` of each edge of `W/∼`. -/
theorem edgeIndex_toGraphIso (f : M.Iso M') (e : E(M.graph)) :
    M'.edgeIndex (f.toGraphIso.edgeEquiv e) = M.edgeIndex e := by
  obtain ⟨⟨t, b⟩, he⟩ := e
  induction b using Quotient.inductionOn with | h j => ?_
  have hv := toGraphIso_edgeEquiv_apply f ⟨⟨t, Quotient.mk _ j⟩, he⟩
  generalize f.toGraphIso.edgeEquiv ⟨⟨t, Quotient.mk _ j⟩, he⟩ = y at hv ⊢
  obtain ⟨y, hy⟩ := y
  simp only [graphEdge_mk] at hv
  subst hv
  unfold edgeIndex
  have : {i | Quotient.mk (M'.edgeRel (f.tree.edgeEquiv t)) i =
      Quotient.mk _ (f.edgePerm t j)} =
      f.edgePerm t '' {i | Quotient.mk (M.edgeRel t) i = Quotient.mk _ j} := by
    ext i
    obtain ⟨i, rfl⟩ := (f.edgePerm t).surjective i
    simp [Quotient.eq, ← f.edgeRel_iff]
  rw [this, Set.ncard_image_of_injective _ (f.edgePerm t).injective]

variable [T.Loopless] [T'.Loopless]

/-- An isomorphism of gluing datums preserves `r_φ` (DV19, Def. 10(d)) at each vertex of `W/∼`. -/
theorem r_toGraphIso (f : M.Iso M') (A : V(M.graph)) :
    M'.toDTMorphism.r (f.toGraphIso.vertexEquiv A) = M.toDTMorphism.r A := by
  unfold DTMorphism.r
  have hT : T'.degree (M'.toDTMorphism.vertexMap (f.toGraphIso.vertexEquiv A)).val =
      T.degree (M.toDTMorphism.vertexMap A).val :=
    f.tree.degree_vertexEquiv (M.toDTMorphism.vertexMap A)
  rw [f.toGraphIso.degree_vertexEquiv, hT]
  congr 2
  exact_mod_cast f.vertexIndex_toGraphIso A

/-- An isomorphism of gluing datums preserves the change: `ch(τ(v)) = ch(v)`. -/
theorem change_vertexEquiv (f : M.Iso M') (v : V(T)) :
    M'.toDTMorphism.change (f.tree.vertexEquiv v) = M.toDTMorphism.change v := by
  unfold DTMorphism.change
  rw [← finsum_comp_equiv f.toGraphIso.vertexEquiv]
  refine finsum_congr fun A ↦ ?_
  have hmap : M'.toDTMorphism.vertexMap (f.toGraphIso.vertexEquiv A) =
      f.tree.vertexEquiv (M.toDTMorphism.vertexMap A) := rfl
  rw [hmap, f.tree.vertexEquiv.injective.eq_iff, f.r_toGraphIso]

end Iso

section Perms

variable [T.Loopless] [T'.Loopless] {M : GluingDatum T d} {M' : GluingDatum T' d}

open scoped Classical in
/-- An isomorphism `f` of the DT-morphisms of two gluing datums gives, over each vertex `v` of
the base tree, a permutation `π` of `[d]` carrying each class `[v, i]` to the class `f([v, i])`
(the classes have the same size, the index). -/
theorem exists_vertexPerm (f : M.toDTMorphism.Iso M'.toDTMorphism) (v : V(T)) :
    ∃ π : Equiv.Perm (Fin d), ∀ i,
      (⟨f.target.vertexEquiv v, Quotient.mk _ (π i)⟩ : Σ v', Quotient (M'.vertexRel v')) =
        (f.source.vertexEquiv ⟨⟨v, Quotient.mk _ i⟩, M.mem_vertexSet_graph _⟩).val := by
  set F₁ : Fin d → Σ v', Quotient (M'.vertexRel v') :=
    fun i ↦ (f.source.vertexEquiv ⟨⟨v, Quotient.mk _ i⟩, M.mem_vertexSet_graph _⟩).val with hF₁
  set F₂ : Fin d → Σ v', Quotient (M'.vertexRel v') :=
    fun i ↦ ⟨f.target.vertexEquiv v, Quotient.mk _ i⟩ with hF₂
  have hcard : ∀ y, Fintype.card {i // F₁ i = y} = Fintype.card {i // F₂ i = y} := by
    rintro ⟨w', q'⟩
    set x := f.source.vertexEquiv.symm ⟨⟨w', q'⟩, M'.mem_vertexSet_graph _⟩ with hx
    have hfx : f.source.vertexEquiv x = ⟨⟨w', q'⟩, M'.mem_vertexSet_graph _⟩ :=
      f.source.vertexEquiv.apply_symm_apply _
    have hcomm := f.comm_vertex x
    rw [hfx] at hcomm
    -- `w' = τ(x.1)`
    have hw' : w' = f.target.vertexEquiv (M.toDTMorphism.vertexMap x) := hcomm.symm
    have h1 : ∀ i, F₁ i = ⟨w', q'⟩ ↔ (⟨v, Quotient.mk _ i⟩ : Σ v, Quotient (M.vertexRel v)) =
        x.val := fun i ↦ by
      rw [hF₁]
      constructor
      · intro h
        have : f.source.vertexEquiv ⟨⟨v, Quotient.mk _ i⟩, M.mem_vertexSet_graph _⟩ =
            f.source.vertexEquiv x := by rw [hfx]; exact Subtype.ext h
        exact congrArg Subtype.val (f.source.vertexEquiv.injective this)
      · intro h
        have : (⟨⟨v, Quotient.mk _ i⟩, M.mem_vertexSet_graph _⟩ : V(M.graph)) = x :=
          Subtype.ext h
        change (f.source.vertexEquiv ⟨⟨v, Quotient.mk _ i⟩, M.mem_vertexSet_graph _⟩).val = _
        rw [this, hfx]
    obtain ⟨⟨w, q⟩, hxm⟩ := x
    by_cases hwv : w = v
    · subst hwv
      have hτ : w' = f.target.vertexEquiv w := hw'
      subst hτ
      rw [Fintype.card_congr (Equiv.subtypeEquivRight h1)]
      have e₁ : {i // (⟨w, Quotient.mk _ i⟩ : Σ v, Quotient (M.vertexRel v)) = ⟨w, q⟩} ≃
          {i // Quotient.mk (M.vertexRel w) i = q} :=
        Equiv.subtypeEquivRight fun i ↦ by simp
      have e₂ : {i // F₂ i = ⟨f.target.vertexEquiv w, q'⟩} ≃
          {i // Quotient.mk (M'.vertexRel (f.target.vertexEquiv w)) i = q'} :=
        Equiv.subtypeEquivRight fun i ↦ by simp [hF₂]
      rw [Fintype.card_congr e₁, Fintype.card_congr e₂, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card]
      change Nat.card ↥{i | Quotient.mk (M.vertexRel w) i = q} =
        Nat.card ↥{i | Quotient.mk (M'.vertexRel (f.target.vertexEquiv w)) i = q'}
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      have hidx := f.vertexIndex_eq ⟨⟨w, q⟩, hxm⟩
      rw [hfx] at hidx
      exact hidx.symm
    · -- both fibres are empty
      have hne1 : ∀ i, ¬ F₁ i = ⟨w', q'⟩ := fun i h ↦ by
        have := (h1 i).mp h
        exact hwv (congrArg Sigma.fst this).symm
      have hne2 : ∀ i, ¬ F₂ i = ⟨w', q'⟩ := fun i h ↦ by
        have h' := congrArg Sigma.fst h
        simp only [hF₂] at h'
        rw [hw'] at h'
        exact hwv (f.target.vertexEquiv.injective h').symm
      rw [Fintype.card_eq_zero_iff.mpr ⟨fun x ↦ hne1 x.val x.prop⟩,
        Fintype.card_eq_zero_iff.mpr ⟨fun x ↦ hne2 x.val x.prop⟩]
  obtain ⟨π, hπ⟩ : ∃ π : Fin d ≃ Fin d, ∀ i, F₂ (π i) = F₁ i :=
    ⟨Equiv.ofFiberEquiv (f := F₁) (g := F₂) fun y ↦ Fintype.equivOfCardEq (hcard y),
      fun i ↦ Equiv.ofFiberEquiv_map _ i⟩
  exact ⟨π, hπ⟩

open scoped Classical in
/-- An isomorphism `f` of the DT-morphisms of two gluing datums gives, over each edge `t` of
the base tree, a permutation `π` of `[d]` carrying each class `[t, i]` to the class `f([t, i])`. -/
theorem exists_edgePerm (f : M.toDTMorphism.Iso M'.toDTMorphism) (v : E(T)) :
    ∃ π : Equiv.Perm (Fin d), ∀ i,
      (⟨f.target.edgeEquiv v, Quotient.mk _ (π i)⟩ : Σ v', Quotient (M'.edgeRel v')) =
        (f.source.edgeEquiv ⟨⟨v, Quotient.mk _ i⟩, by simp⟩).val := by
  set F₁ : Fin d → Σ v', Quotient (M'.edgeRel v') :=
    fun i ↦ (f.source.edgeEquiv ⟨⟨v, Quotient.mk _ i⟩, by simp⟩).val with hF₁
  set F₂ : Fin d → Σ v', Quotient (M'.edgeRel v') :=
    fun i ↦ ⟨f.target.edgeEquiv v, Quotient.mk _ i⟩ with hF₂
  have hcard : ∀ y, Fintype.card {i // F₁ i = y} = Fintype.card {i // F₂ i = y} := by
    rintro ⟨w', q'⟩
    set x := f.source.edgeEquiv.symm ⟨⟨w', q'⟩, by simp⟩ with hx
    have hfx : f.source.edgeEquiv x = ⟨⟨w', q'⟩, by simp⟩ :=
      f.source.edgeEquiv.apply_symm_apply _
    have hcomm := f.comm_edge x
    rw [hfx] at hcomm
    -- `w' = τ(x.1)`
    have hw' : w' = f.target.edgeEquiv (M.toDTMorphism.edgeMap x) := hcomm.symm
    have h1 : ∀ i, F₁ i = ⟨w', q'⟩ ↔ (⟨v, Quotient.mk _ i⟩ : Σ v, Quotient (M.edgeRel v)) =
        x.val := fun i ↦ by
      rw [hF₁]
      constructor
      · intro h
        have : f.source.edgeEquiv ⟨⟨v, Quotient.mk _ i⟩, by simp⟩ =
            f.source.edgeEquiv x := by rw [hfx]; exact Subtype.ext h
        exact congrArg Subtype.val (f.source.edgeEquiv.injective this)
      · intro h
        have : (⟨⟨v, Quotient.mk _ i⟩, by simp⟩ : E(M.graph)) = x :=
          Subtype.ext h
        change (f.source.edgeEquiv ⟨⟨v, Quotient.mk _ i⟩, by simp⟩).val = _
        rw [this, hfx]
    obtain ⟨⟨w, q⟩, hxm⟩ := x
    by_cases hwv : w = v
    · subst hwv
      have hτ : w' = f.target.edgeEquiv w := hw'
      subst hτ
      rw [Fintype.card_congr (Equiv.subtypeEquivRight h1)]
      have e₁ : {i // (⟨w, Quotient.mk _ i⟩ : Σ v, Quotient (M.edgeRel v)) = ⟨w, q⟩} ≃
          {i // Quotient.mk (M.edgeRel w) i = q} :=
        Equiv.subtypeEquivRight fun i ↦ by simp
      have e₂ : {i // F₂ i = ⟨f.target.edgeEquiv w, q'⟩} ≃
          {i // Quotient.mk (M'.edgeRel (f.target.edgeEquiv w)) i = q'} :=
        Equiv.subtypeEquivRight fun i ↦ by simp [hF₂]
      rw [Fintype.card_congr e₁, Fintype.card_congr e₂, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card]
      change Nat.card ↥{i | Quotient.mk (M.edgeRel w) i = q} =
        Nat.card ↥{i | Quotient.mk (M'.edgeRel (f.target.edgeEquiv w)) i = q'}
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      have hidx := f.edgeIndex_eq ⟨⟨w, q⟩, hxm⟩
      rw [hfx] at hidx
      exact hidx.symm
    · -- both fibres are empty
      have hne1 : ∀ i, ¬ F₁ i = ⟨w', q'⟩ := fun i h ↦ by
        have := (h1 i).mp h
        exact hwv (congrArg Sigma.fst this).symm
      have hne2 : ∀ i, ¬ F₂ i = ⟨w', q'⟩ := fun i h ↦ by
        have h' := congrArg Sigma.fst h
        simp only [hF₂] at h'
        rw [hw'] at h'
        exact hwv (f.target.edgeEquiv.injective h').symm
      rw [Fintype.card_eq_zero_iff.mpr ⟨fun x ↦ hne1 x.val x.prop⟩,
        Fintype.card_eq_zero_iff.mpr ⟨fun x ↦ hne2 x.val x.prop⟩]
  obtain ⟨π, hπ⟩ : ∃ π : Fin d ≃ Fin d, ∀ i, F₂ (π i) = F₁ i :=
    ⟨Equiv.ofFiberEquiv (f := F₁) (g := F₂) fun y ↦ Fintype.equivOfCardEq (hcard y),
      fun i ↦ Equiv.ofFiberEquiv_map _ i⟩
  exact ⟨π, hπ⟩

end Perms

/-- DV19, Lemma 46, keeping the tree isomorphism: an isomorphism `f` of the DT-morphisms of two
gluing datums gives an isomorphism of the datums whose isomorphism of base trees is `f`'s
(Construction: `π_x` from `DV19.GluingDatum.exists_vertexPerm`, `exists_edgePerm`). -/
theorem exists_iso_tree_eq [T.Loopless] [T'.Loopless] {M : GluingDatum T d}
    {M' : GluingDatum T' d} (f : M.toDTMorphism.Iso M'.toDTMorphism) :
    ∃ ψ : M.Iso M', ψ.tree = f.target := by
  choose πV hπV using exists_vertexPerm f
  choose πE hπE using exists_edgePerm f
  refine ⟨⟨f.target, πV, πE, fun v i j ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩,
    fun t i j ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun v t h i j ↦ ?_⟩, rfl⟩
  · have hq : Quotient.mk (M.vertexRel v) i = Quotient.mk _ j := Quotient.sound h
    have hx : (⟨⟨v, Quotient.mk _ i⟩, M.mem_vertexSet_graph _⟩ : V(M.graph)) =
        ⟨⟨v, Quotient.mk _ j⟩, M.mem_vertexSet_graph _⟩ := Subtype.ext (by rw [hq])
    have H : (⟨f.target.vertexEquiv v, Quotient.mk _ (πV v i)⟩ :
        Σ v', Quotient (M'.vertexRel v')) = ⟨f.target.vertexEquiv v, Quotient.mk _ (πV v j)⟩ := by
      rw [hπV v i, hπV v j, hx]
    exact Quotient.exact (eq_of_heq (Sigma.mk.inj H).2)
  · have h' : (⟨f.target.vertexEquiv v, Quotient.mk _ (πV v i)⟩ :
        Σ v', Quotient (M'.vertexRel v')) = ⟨f.target.vertexEquiv v, Quotient.mk _ (πV v j)⟩ := by
      rw [Quotient.sound h]
    rw [hπV v i, hπV v j] at h'
    have H := congrArg Subtype.val (f.source.vertexEquiv.injective (Subtype.ext h'))
    exact Quotient.exact (eq_of_heq (Sigma.mk.inj H).2)
  · have hq : Quotient.mk (M.edgeRel t) i = Quotient.mk _ j := Quotient.sound h
    have hx : (⟨⟨t, Quotient.mk _ i⟩, by simp⟩ : E(M.graph)) =
        ⟨⟨t, Quotient.mk _ j⟩, by simp⟩ := Subtype.ext (by rw [hq])
    have H : (⟨f.target.edgeEquiv t, Quotient.mk _ (πE t i)⟩ :
        Σ t', Quotient (M'.edgeRel t')) = ⟨f.target.edgeEquiv t, Quotient.mk _ (πE t j)⟩ := by
      rw [hπE t i, hπE t j, hx]
    exact Quotient.exact (eq_of_heq (Sigma.mk.inj H).2)
  · have h' : (⟨f.target.edgeEquiv t, Quotient.mk _ (πE t i)⟩ :
        Σ t', Quotient (M'.edgeRel t')) = ⟨f.target.edgeEquiv t, Quotient.mk _ (πE t j)⟩ := by
      rw [Quotient.sound h]
    rw [hπE t i, hπE t j] at h'
    have H := congrArg Subtype.val (f.source.edgeEquiv.injective (Subtype.ext h'))
    exact Quotient.exact (eq_of_heq (Sigma.mk.inj H).2)
  · have hτ : T'.Inc (f.target.edgeEquiv t).val (f.target.vertexEquiv v).val :=
      (f.target.map_inc_iff t v).mpr h
    rw [← Iso.exists_mk_eq_iff_subset M h, ← Iso.exists_mk_eq_iff_subset M' hτ]
    have hM := M.graph_inc (e := ⟨t, Quotient.mk _ j⟩) (x := ⟨v, Quotient.mk _ i⟩)
    have hM' := M'.graph_inc (e := ⟨f.target.edgeEquiv t, Quotient.mk _ (πE t j)⟩)
      (x := ⟨f.target.vertexEquiv v, Quotient.mk _ (πV v i)⟩)
    have hinc := f.source.map_inc_iff ⟨⟨t, Quotient.mk _ j⟩, by simp⟩
      ⟨⟨v, Quotient.mk _ i⟩, M.mem_vertexSet_graph _⟩
    have he : f.source.edgeEquiv ⟨⟨t, Quotient.mk _ j⟩, by simp⟩ =
        ⟨⟨f.target.edgeEquiv t, Quotient.mk _ (πE t j)⟩, by simp⟩ := Subtype.ext (hπE t j).symm
    have hv : f.source.vertexEquiv ⟨⟨v, Quotient.mk _ i⟩, M.mem_vertexSet_graph _⟩ =
        ⟨⟨f.target.vertexEquiv v, Quotient.mk _ (πV v i)⟩, M'.mem_vertexSet_graph _⟩ :=
      Subtype.ext (hπV v i).symm
    rw [he, hv] at hinc
    simp only [hM, hM', h, hτ, true_and] at hinc
    exact hinc.symm

/-- DV19, Lemma 46 (injectivity and well-definedness). Two gluing datums over loopless trees are
isomorphic if and only if their DT-morphisms are. -/
theorem nonempty_iso_iff [T.Loopless] [T'.Loopless] (M : GluingDatum T d)
    (M' : GluingDatum T' d) :
    Nonempty (M.Iso M') ↔ Nonempty (M.toDTMorphism.Iso M'.toDTMorphism) := by
  constructor
  · rintro ⟨f⟩
    exact ⟨⟨f.toGraphIso, f.tree, fun _ ↦ rfl, fun _ ↦ rfl, f.vertexIndex_toGraphIso,
      f.edgeIndex_toGraphIso⟩⟩
  rintro ⟨f⟩
  exact ⟨(exists_iso_tree_eq f).choose⟩

end GluingDatum

namespace DTMorphism

variable {α β α' β' : Type*} {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless]

/-- DV19, Construction 43 (and Lemma 46, surjectivity). A DT-morphism of degree `d > 0` from a
finite connected graph to a finite tree is isomorphic to `φ_M` for a gluing datum `M` with base
tree `T`. -/
theorem exists_gluingDatum_iso [Finite V(G)] [Finite E(G)] [Finite V(T)] [Finite E(T)]
    (φ : DTMorphism G T) (hG : G.Connected) (hT : T.IsTree) {d : ℕ} (hd : φ.HasDegree d)
    (hd₀ : 0 < d) : ∃ M : GluingDatum T d, Nonempty (φ.Iso M.toDTMorphism) := by
  obtain ⟨ψV, ψE, hψ⟩ := φ.exists_sheets_of_le hd _ T le_rfl hT.2 hT.1 rfl
  exact ⟨φ.sheetDatum hT hd₀ ψV ψE hψ hG, φ.nonempty_iso_sheetDatum hT hd₀ ψV ψE hψ hG⟩

end DTMorphism

end DV19
