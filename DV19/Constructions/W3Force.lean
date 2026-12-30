/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.W4Force
public import DV19.Constructions.W3

/-!
# Case {w3}: the relations of a member are forced

DV19, §6.7, Case {w3}, uniqueness of members ("`T^(q)` and the position determine `M^(q)`").
Through the isomorphism `f : M₀ ≅ N.limit` of limits, off the class `A₀` with `r₀(A₀) = 1` the
relations of a member with side `{α}` at the end `x` of its contracted edge are those of the slot
members of Constructions/W3Members: `∼x = ∼α` and `∼y = ∼w₀`, for the limit pulled back to `T₀`.

## Main statements

* `DV19.GluingDatum.W3.dangling_or_twoDir_or_whole`: the classes with `r₀ = 0` above `w₀`.
* `DV19.GluingDatum.W3.vertexRel_x_iff_of_ne`, `.vertexRel_y_iff_of_ne`: the relations off `A₀`.
* `DV19.GluingDatum.W3.vertexRel_x_iff_of_r_eq_zero`, `.vertexRel_y_iff_of_r_eq_zero`,
  `.vertexRel_x_iff_eq_of_r_eq_zero`: the same on any class with `r₀ = 0`, also for Case {w2}.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

namespace W3

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u v : V(T)} {m : ℕ} {L : M.Labelling m m}

/-- DV19, §6.7, Case {w3-r0}: a class `[w₀, i]` with `r₀ = 0` is dangling, or has two directions
above edges of `X`, or a direction above an edge of `X` with the size of the class, when `X` holds
every edge at `w₀` but `a` (distinct directions lie above distinct edges, and with two directions
both have the size of the class). -/
theorem dangling_or_twoDir_or_whole (h : M₀.IsLimit M) (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (i : Fin d) (hr : M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩,
      M₀.mem_vertexSet_graph _⟩ = 0)
    (a : E(T.contract {t.val})) (X : Set β)
    (hX : ∀ s ∈ W4.edgesAt t u, s ≠ a → s.val ∈ X) :
    M₀.graph.IsDanglingVertex (⟨contractVertex {t.val} u, Quotient.mk _ i⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) ∨
      TwoDir (M₀ := M₀) (contractVertex {t.val} u).prop X i ∨
      ∃ ε ∈ M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i⟩ :
          Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)),
        (M₀.toDTMorphism.edgeMap ε).val ∈ X ∧
        M₀.edgeIndex ε = M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩,
          M₀.mem_vertexSet_graph _⟩ := by
  classical
  obtain ⟨hinj, -, hnd3, hidx⟩ :=
    W4.class_facts_of_r_eq_zero h hM hg _ (h.ndDegree_mem hM hg hH _) hr
  dsimp only at hinj hnd3 hidx
  set W := contractVertex {t.val} u
  set A₁ : Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x) := ⟨W, Quotient.mk _ i⟩
  by_cases hd : M₀.graph.IsDanglingVertex A₁
  · exact .inl hd
  refine .inr ?_
  have h2 := two_le_ndDegree_of_not_isDanglingVertex M₀.connected_graph
    (M₀.mem_vertexSet_graph _) hd
  have hat : ∀ ε ∈ M₀.graph.ndEdges A₁, M₀.toDTMorphism.edgeMap ε ∈ W4.edgesAt t u :=
    fun ε hε ↦ M₀.toDTMorphism.map_inc (x := ⟨A₁, M₀.mem_vertexSet_graph _⟩) hε.1
  -- at most one direction lies above `a`
  have hA : {ε | ε ∈ M₀.graph.ndEdges A₁ ∧ M₀.toDTMorphism.edgeMap ε = a}.ncard ≤ 1 :=
    (Set.ncard_le_one (Set.toFinite _)).mpr fun ε₁ h₁ ε₂ h₂ ↦ hinj h₁.1 h₂.1 (h₁.2.trans h₂.2.symm)
  have hcover : M₀.graph.ndEdges A₁ ⊆ dirsOn (M₀ := M₀) W.prop X i ∪
      {ε | ε ∈ M₀.graph.ndEdges A₁ ∧ M₀.toDTMorphism.edgeMap ε = a} := fun ε hε ↦ by
    by_cases hεa : M₀.toDTMorphism.edgeMap ε = a
    · exact .inr ⟨hε, hεa⟩
    · exact .inl ⟨hε, hX _ (hat ε hε) hεa⟩
  have hle := (Set.ncard_le_ncard hcover (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  rw [← ndDegree_eq_ncard_ndEdges] at hle
  by_cases h3 : M₀.graph.ndDegree A₁ = 3
  · refine .inl ?_
    unfold TwoDir
    omega
  · refine .inr ?_
    have h2' : M₀.graph.ndDegree A₁ = 2 := by omega
    obtain ⟨ε, hε⟩ : (dirsOn (M₀ := M₀) W.prop X i).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]; omega
    exact ⟨ε, hε.1, hε.2, hidx h2' ε hε.1⟩

/-- DV19, §6.7, Cases {w3-r0} and {w2-r0}: on a class `[w₀, i]` with `r₀ = 0`, a member with side
`{a}` at the end `x` of its contracted edge relates the sheets over `x` by `∼a` of the limit pulled
back to `T₀`. -/
theorem vertexRel_x_iff_of_r_eq_zero (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    (hf : CompatibleVia L N.labelling f) {x y : V(N.tree)}
    (hxy : N.tree.IsLink N.edge.val x.val y.val) {a : E(T.contract {t.val})}
    (ha : N.side f x ∩ W4.edgesAt t u = {a}) (j k : Fin d)
    (hr0 : M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u,
      Quotient.mk _ ((f.vertexPerm (contractVertex {t.val} u)).symm j)⟩,
      M₀.mem_vertexSet_graph _⟩ = 0) :
    N.datum.vertexRel x j k ↔ (N.limit.comap f.tree M₀.isTree).edgeRel a j k := by
  classical
  set W := contractVertex {t.val} u
  set i := (f.vertexPerm W).symm j
  set M₁ := N.limit.comap f.tree M₀.isTree
  set S := Subtype.val '' N.side f x
  have haS : ∀ s : E(T.contract {t.val}), s.val ∈ S → (T.contract {t.val}).Inc s.val W.val →
      s = a := fun s hs hsW ↦ by
    have : s ∈ N.side f x ∩ W4.edgesAt t u := ⟨W4.mem_side_of_mem_image hs, hsW⟩
    rw [ha] at this
    exact this
  have ha' : a ∈ N.side f x ∩ W4.edgesAt t u := by rw [ha]; exact Set.mem_singleton a
  -- no two directions on the side of `x`
  have hnt : ¬ TwoDir (M₀ := M₁) W.prop S j := by
    have h2 := twoDir_iff_of_iso' f.toComap f.toComap_tree_vertexEquiv f.toComap_tree_edgeEquiv
      W.prop S i
    rw [Iso.toComap_vertexPerm, Equiv.apply_symm_apply] at h2
    rw [← h2]
    obtain ⟨hinj, -⟩ := W4.class_facts_of_r_eq_zero h hM hg _ (h.ndDegree_mem hM hg hH _) hr0
    have hmap : ∀ ε ∈ dirsOn (M₀ := M₀) W.prop S i, M₀.toDTMorphism.edgeMap ε = a :=
      fun ε hε ↦ haS _ hε.2 (M₀.toDTMorphism.map_inc (x := ⟨_, M₀.mem_vertexSet_graph _⟩) hε.1.1)
    have : (dirsOn (M₀ := M₀) W.prop S i).ncard ≤ 1 :=
      (Set.ncard_le_one (Set.toFinite _)).mpr fun ε₁ h₁ ε₂ h₂ ↦
        hinj h₁.1 h₂.1 ((hmap ε₁ h₁).trans (hmap ε₂ h₂).symm)
    unfold TwoDir
    omega
  have hJ : edgeJoin M₁ (w := W.val) S = M₁.edgeRel a :=
    le_antisymm (iSup_le fun e ↦ by rw [haS e.val e.prop.2 e.prop.1])
      (le_edgeJoin ha'.2 ⟨a, ha'.1, rfl⟩)
  rw [W4.vertexRel_iff_sideRel h huv hM hg N hN f hf hxy j k
    (h.ndDegree_mem hM hg hH _) hr0, W4.sideRel_iff W.prop, hJ]
  exact ⟨fun ⟨_, h'⟩ ↦ h'.resolve_left hnt, fun h' ↦ ⟨M₁.refinement W a ha'.2 h', .inr h'⟩⟩

/-- DV19, §6.7, Case {w3-r0}: off the class `A₀` with `r₀(A₀) = 1`, a member with side `{a}` at the
end `x` of its contracted edge relates the sheets over `x` by `∼a` of the limit pulled back to
`T₀`. -/
theorem vertexRel_x_iff_of_ne (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    {A₀ : V(M₀.graph)} (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    (hf : CompatibleVia L N.labelling f) {x y : V(N.tree)}
    (hxy : N.tree.IsLink N.edge.val x.val y.val) {a : E(T.contract {t.val})}
    (ha : N.side f x ∩ W4.edgesAt t u = {a}) (j k : Fin d)
    (hj : (⟨⟨contractVertex {t.val} u,
      Quotient.mk _ ((f.vertexPerm (contractVertex {t.val} u)).symm j)⟩,
      M₀.mem_vertexSet_graph _⟩ : V(M₀.graph)) ≠ A₀) :
    N.datum.vertexRel x j k ↔ (N.limit.comap f.tree M₀.isTree).edgeRel a j k :=
  vertexRel_x_iff_of_r_eq_zero h huv hM hg hH N hN f hf hxy ha j k
    (r_eq_zero_of_ne h huv hM.isChangeMinimal hg hw hA₀ hr rfl hj)

/-- DV19, §6.7, Cases {w3-r0} and {w2-r0}: on a class `[w₀, i]` with `r₀ = 0`, a member whose end
`y` of its contracted edge gets every edge at `w₀` but `a` relates the sheets over `y` as the limit
does over `w₀`. -/
theorem vertexRel_y_iff_of_r_eq_zero (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    (hf : CompatibleVia L N.labelling f) {x y : V(N.tree)}
    (hxy : N.tree.IsLink N.edge.val x.val y.val) {a : E(T.contract {t.val})}
    (hXy : ∀ s ∈ W4.edgesAt t u, s ≠ a → s ∈ N.side f y) (j k : Fin d)
    (hr0 : M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u,
      Quotient.mk _ ((f.vertexPerm (contractVertex {t.val} u)).symm j)⟩,
      M₀.mem_vertexSet_graph _⟩ = 0) :
    N.datum.vertexRel y j k ↔
      (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) j k := by
  classical
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  have hcmN := hN.1.2.2.1
  have hdngM₀ : M₀.toDTMorphism.DanglingNoGlue :=
    h.danglingNoGlue hg (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.2.1
  have hfw := N.vertexEquiv_eq_contractVertex h huv hg hcmM hcmN f hxy
  set W := contractVertex {t.val} u
  set i := (f.vertexPerm W).symm j
  set M₁ := N.limit.comap f.tree M₀.isTree
  set S := Subtype.val '' N.side f y
  have hsup : N.limit.vertexRel (f.tree.vertexEquiv W) =
      N.datum.vertexRel x ⊔ N.datum.vertexRel y := by
    rw [hfw, N.isLimit.vertexRel_eq, iSup_contractVertex_eq_sup _ hxy]
  constructor
  · intro hjk
    change N.limit.vertexRel (f.tree.vertexEquiv W) j k
    rw [hsup]
    exact le_sup_right (a := N.datum.vertexRel x) hjk
  intro hjk
  rw [W4.vertexRel_iff_sideRel h huv hM hg N hN f hf hxy.symm j k
    (h.ndDegree_mem hM hg hH _) hr0, W4.sideRel_iff W.prop]
  refine ⟨hjk, ?_⟩
  have hX : ∀ s ∈ W4.edgesAt t u, s ≠ a → s.val ∈ S := fun s hs hsa ↦ ⟨s, hXy s hs hsa, rfl⟩
  rcases dangling_or_twoDir_or_whole h hM hg hH i hr0 a S hX with hd | ht | ⟨ε, hε, hεS, hidx⟩
  · -- a dangling class is the single sheet `j`
    have hjk0 : M₀.vertexRel W i ((f.vertexPerm W).symm k) := by
      rw [f.vertexRel_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hjk
    have hkj : k = j := (f.vertexPerm W).symm.injective
      (eq_of_vertexRel_of_isDanglingVertex M₀ hdngM₀ hd hjk0)
    subst hkj
    exact .inr ((edgeJoin _ (w := W.val) S).iseqv.refl _)
  · refine .inl ?_
    have h2 := twoDir_iff_of_iso' f.toComap f.toComap_tree_vertexEquiv f.toComap_tree_edgeEquiv
      W.prop S i
    rw [Iso.toComap_vertexPerm, Equiv.apply_symm_apply] at h2
    exact h2.mp ht
  · -- a direction on the side of `y` fills the class
    refine .inr ?_
    rcases ε with ⟨⟨a', c⟩, hεm⟩
    have hinc := hε.1
    have ha' : (T.contract {t.val}).Inc a'.val W.val := (M₀.graph_inc.mp hinc).1
    have hall := edgeRel_of_edgeIndex_eq_vertexIndex (M₀ := M₀) (hw := W.prop) ha' hinc hidx
    refine le_edgeJoin (M₀ := M₁) ha' hεS ?_
    -- move `j`, `k` back to `M₀` along `f`
    have hback : ∀ q, N.limit.vertexRel (f.tree.vertexEquiv W) j q →
        M₀.vertexRel W i ((f.edgePerm a').symm q) := fun q hq ↦ by
      rw [f.vertexRel_iff, Equiv.apply_symm_apply]
      have := (f.subset_iff W a' ha' ((f.edgePerm a').symm q) ((f.edgePerm a').symm q)).mp
        ((M₀.setOf_edgeRel_subset_iff ha' _ _).mpr ((M₀.vertexRel W).iseqv.refl _))
      rw [N.limit.setOf_edgeRel_subset_iff ((f.tree.map_inc_iff a' W).mpr ha'),
        Equiv.apply_symm_apply] at this
      exact (N.limit.vertexRel _).iseqv.trans hq ((N.limit.vertexRel _).iseqv.symm this)
    have := (f.edgeRel_iff a' _ _).mp (hall _ _ (hback j ((N.limit.vertexRel _).iseqv.refl j))
      (hback k hjk))
    rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this

/-- DV19, §6.7, Case {w3-r0}: off the class `A₀` with `r₀(A₀) = 1`, a member with side `{a}` at the
end `x` of its contracted edge relates the sheets over the other end `y` as the limit does over
`w₀`. -/
theorem vertexRel_y_iff_of_ne (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    {A₀ : V(M₀.graph)} (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    (hf : CompatibleVia L N.labelling f) {x y : V(N.tree)}
    (hxy : N.tree.IsLink N.edge.val x.val y.val) {a : E(T.contract {t.val})}
    (ha : N.side f x ∩ W4.edgesAt t u = {a}) (j k : Fin d)
    (hj : (⟨⟨contractVertex {t.val} u,
      Quotient.mk _ ((f.vertexPerm (contractVertex {t.val} u)).symm j)⟩,
      M₀.mem_vertexSet_graph _⟩ : V(M₀.graph)) ≠ A₀) :
    N.datum.vertexRel y j k ↔
      (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) j k :=
  vertexRel_y_iff_of_r_eq_zero h huv hM hg hH N hN f hf hxy (a := a) (fun s hs hsa ↦
    (N.mem_side_iff_not_mem_side h huv hg hM.isChangeMinimal hN.1.2.2.1 f hxy hs).mpr fun hsx ↦
      hsa (by
        have : s ∈ N.side f x ∩ W4.edgesAt t u := ⟨hsx, hs⟩
        rw [ha] at this
        exact this)) j k (r_eq_zero_of_ne h huv hM.isChangeMinimal hg hw hA₀ hr rfl hj)

/-- DV19, §6.7, Case {w2-r0} (`T_∅`): on a class `[w₀, i]` with `r₀ = 0`, a member whose end `x`
of its contracted edge gets no edge at `w₀` (a leaf) has only dangling sheets over `x`: its
relation there is equality. -/
theorem vertexRel_x_iff_eq_of_r_eq_zero (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    (hf : CompatibleVia L N.labelling f) {x y : V(N.tree)}
    (hxy : N.tree.IsLink N.edge.val x.val y.val) (hS0 : N.side f x ∩ W4.edgesAt t u = ∅)
    (j k : Fin d)
    (hr0 : M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u,
      Quotient.mk _ ((f.vertexPerm (contractVertex {t.val} u)).symm j)⟩,
      M₀.mem_vertexSet_graph _⟩ = 0) :
    N.datum.vertexRel x j k ↔ j = k := by
  classical
  set W := contractVertex {t.val} u
  set M₁ := N.limit.comap f.tree M₀.isTree
  set S := Subtype.val '' N.side f x
  have hnone : ∀ s : E(T.contract {t.val}), s.val ∈ S →
      ¬ (T.contract {t.val}).Inc s.val W.val := by
    rintro s ⟨s', hs', hss⟩ hsW
    have hs's : s' = s := Subtype.ext hss
    subst hs's
    have : s' ∈ N.side f x ∩ W4.edgesAt t u := ⟨hs', hsW⟩
    rw [hS0] at this
    exact this
  rw [W4.vertexRel_iff_sideRel h huv hM hg N hN f hf hxy j k
    (h.ndDegree_mem hM hg hH _) hr0, W4.sideRel_iff W.prop]
  constructor
  · rintro ⟨-, ht | hjk⟩
    · exfalso
      have hdirs : dirsOn (M₀ := M₁) W.prop S j = ∅ := by
        ext ε
        simp only [Set.mem_empty_iff_false, iff_false]
        exact fun hε ↦ hnone _ hε.2
          (M₁.toDTMorphism.map_inc (x := ⟨_, M₁.mem_vertexSet_graph _⟩) hε.1.1)
      unfold TwoDir at ht
      rw [hdirs, Set.ncard_empty] at ht
      omega
    · have hle : edgeJoin M₁ (w := W.val) S ≤ ⊥ :=
        iSup_le fun e ↦ absurd e.prop.1 (hnone e.val e.prop.2)
      exact hle hjk
  · rintro rfl
    exact ⟨(M₁.vertexRel _).iseqv.refl _, .inr ((edgeJoin _ (w := W.val) S).iseqv.refl _)⟩

/-- DV19, §6.7, Case {w3-r1-nd3-t2}, the structure behind `T2.picture_cases`: for an enumeration
`B`, `e₀` of the non-dangling vertices and edges of the fibre of a member at the `r₀ = 1` vertex
`A₀` (as in a picture), Position II has one edge from `B kx` above `x` (at `e_a`) to `B ky` above
`y` (at `e_b`, `e_c`), with the sizes of II.a or II.b; Position I has two edges, the middle
vertex `B kx` above `x` at `e_a`, the ends `B kb`, `B kc` above `y` at `e_b`, `e_c`, of sizes
`|e_b|`, `|e_c|`. The proof is that of `T2.picture_cases`, with the vertices kept. -/
theorem T2.picture_struct (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 3)
    (ea eb ec : M₀.graph.ndEdges A₀.val) (he : ea ≠ eb ∧ ea ≠ ec ∧ eb ≠ ec)
    (ht : M₀.toDTMorphism.edgeMap ea ≠ M₀.toDTMorphism.edgeMap eb ∧
      M₀.toDTMorphism.edgeMap ea ≠ M₀.toDTMorphism.edgeMap ec ∧
      M₀.toDTMorphism.edgeMap eb ≠ M₀.toDTMorphism.edgeMap ec)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    {x y : V(N.tree)} (hxy : N.tree.IsLink N.edge.val x.val y.val)
    (hα : N.side f x ∩ W4.edgesAt t u = {M₀.toDTMorphism.edgeMap ea})
    {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P)
    (B : Fin (P.length + 1) → V(N.datum.graph)) (e₀ : Fin P.length → E(N.datum.graph))
    (hBi : Function.Injective B) (hei : Function.Injective e₀)
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingVertex A.val)
    (her : ∀ z, z ∈ Set.range e₀ ↔ z ∈ N.edgesAboveInto (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingEdge z.val)
    (hlink : ∀ i, N.datum.graph.IsLink (e₀ i).val (B i.castSucc).val (B i.succ).val) :
    (P.length = 1 ∧ ∃ kx ky : Fin (P.length + 1), kx ≠ ky ∧ (B kx).val.1 = x ∧
      (B ky).val.1 = y ∧ (∀ k, k = kx ∨ k = ky) ∧
      N.datum.graph.Inc (N.isLimit.edgeOver (f.toGraphIso.edgeEquiv ea.val).val) (B kx).val ∧
      N.datum.graph.Inc (N.isLimit.edgeOver (f.toGraphIso.edgeEquiv eb.val).val) (B ky).val ∧
      N.datum.graph.Inc (N.isLimit.edgeOver (f.toGraphIso.edgeEquiv ec.val).val) (B ky).val ∧
      (∀ i, N.datum.graph.Inc (e₀ i).val (B kx).val ∧ N.datum.graph.Inc (e₀ i).val (B ky).val) ∧
      ((∀ i, N.datum.edgeIndex (e₀ i) = M₀.edgeIndex ea.val + 1) ∧
          N.datum.vertexIndex (B kx) = M₀.edgeIndex ea.val + 1 ∧
          N.datum.vertexIndex (B ky) = M₀.vertexIndex A₀ ∨
        (∀ i, N.datum.edgeIndex (e₀ i) + 1 = M₀.edgeIndex ea.val) ∧
          N.datum.vertexIndex (B kx) = M₀.edgeIndex ea.val ∧
          N.datum.vertexIndex (B ky) + 1 = M₀.vertexIndex A₀)) ∨
    (P.length = 2 ∧ ∃ kx kb kc : Fin (P.length + 1), kx ≠ kb ∧ kx ≠ kc ∧ kb ≠ kc ∧
      (∀ k, k = kx ∨ k = kb ∨ k = kc) ∧
      (B kx).val.1 = x ∧ (B kb).val.1 = y ∧ (B kc).val.1 = y ∧
      N.datum.graph.Inc (N.isLimit.edgeOver (f.toGraphIso.edgeEquiv ea.val).val) (B kx).val ∧
      N.datum.graph.Inc (N.isLimit.edgeOver (f.toGraphIso.edgeEquiv eb.val).val) (B kb).val ∧
      N.datum.graph.Inc (N.isLimit.edgeOver (f.toGraphIso.edgeEquiv ec.val).val) (B kc).val ∧
      N.datum.vertexIndex (B kb) = M₀.edgeIndex eb.val ∧
      N.datum.vertexIndex (B kc) = M₀.edgeIndex ec.val ∧
      M₀.edgeIndex ea.val = M₀.edgeIndex eb.val + M₀.edgeIndex ec.val ∧
      M₀.vertexIndex A₀ = M₀.edgeIndex ea.val) := by
  classical
  have hx1 : (N.side f x ∩ W4.edgesAt t u).ncard = 1 := by
    rw [hα, Set.ncard_singleton]
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  have hcmN : N.datum.toDTMorphism.IsChangeMinimal := hN.1.2.2.1
  have hdngN := hN.1.2.2.2.1
  have hgN := N.genus_limit hM hg hN f
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
  have : Finite E(N.datum.graph) := by rw [edgeSet_graph]; infer_instance
  set A' := f.toGraphIso.vertexEquiv A₀ with hA'def
  have hA' : N.limit.toDTMorphism.vertexMap A' = contractVertex {N.edge.val} x := by
    rw [N.vertexMap_vertexEquiv, hA₀, N.vertexEquiv_eq_contractVertex h huv hg hcmM hcmN f hxy]
  have hrA' : N.limit.toDTMorphism.r A' = 1 := by rw [f.r_toGraphIso]; exact hr
  have hndA' : N.limit.graph.ndDegree A'.val = 3 := by rw [N.ndDegree_vertexEquiv]; exact hnd
  have hndgA' : ¬ N.limit.graph.IsDanglingVertex A'.val := fun hd ↦ by
    have := ndDegree_eq_zero_of_isDanglingVertex hd
    omega
  have hBfib : ∀ k, (B k).val ∈ V(ndFibre N.limit N.datum A') := fun k ↦ by
    obtain ⟨hc, hd⟩ := (hBr (B k)).mp ⟨k, rfl⟩
    exact ⟨hd, (B k).prop, hc⟩
  have hrB : ∀ k, N.datum.toDTMorphism.r (B k) ≤ 1 := fun k ↦ by
    have h1 : N.datum.toDTMorphism.r (B k) ≤ _ :=
      N.isLimit.r_le_of_contractsTo hxy hgN _ hA' (hBfib k).2.2
    omega
  have hndB : ∀ k, 2 ≤ N.datum.graph.ndDegree (B k).val ∧
      N.datum.graph.ndDegree (B k).val ≤ 3 := fun k ↦ by
    have h1 := ndDegree_le_of_mem_ndFibre N.isLimit hgN _ hndgA' (hBfib k)
    have h2 := two_le_ndDegree_of_not_isDanglingVertex N.datum.connected_graph (B k).prop
      (hBfib k).1
    omega
  -- Lemma 86: at most two edges
  have hlen : P.length ≤ 2 := by
    obtain ⟨-, hE, hrr⟩ := card_edgeSet_ndFibre_le N.isLimit hxy hgN hcmN hdngN _ hA' hndgA'
      (by omega)
    rw [Nat.card_coe_set_eq, hP.ncard_ndFibre.1] at hE
    omega
  -- Lemma 85: at most one vertex of the fibre has `nd = 3`
  have hV : V(ndFibre N.limit N.datum A') = Set.range fun k ↦ (B k).val := by
    ext A
    constructor
    · rintro ⟨hd, hA, hc⟩
      obtain ⟨k, hk⟩ := (hBr ⟨A, hA⟩).mpr ⟨hc, hd⟩
      exact ⟨k, congrArg Subtype.val hk⟩
    · rintro ⟨k, rfl⟩
      exact hBfib k
  have hsum : ∑ k, ((N.datum.graph.ndDegree (B k).val : ℤ) - 2) = 1 := by
    have h85 := ndDegree_eq_finsum N.isLimit hgN A' hndgA'
    rw [hV, finsum_mem_range (fun k k' hkk ↦ hBi (Subtype.ext hkk)),
      finsum_eq_sum_of_fintype, hndA'] at h85
    push_cast at h85
    omega
  have huniq : ∀ k k', N.datum.graph.ndDegree (B k).val = 3 →
      N.datum.graph.ndDegree (B k').val = 3 → k = k' := by
    intro k k' h1 h2
    by_contra hne
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {k, k'})
      (f := fun j ↦ ((N.datum.graph.ndDegree (B j).val : ℤ) - 2))
      fun j _ _ ↦ by have := (hndB j).1; omega
    rw [Finset.sum_pair hne] at hle
    rw [h1, h2] at hle
    push_cast at hle
    omega
  -- the member's edges over `f(ε)`, `ε ∈ Neigh_nd(A₀)`
  set g : M₀.graph.ndEdges A₀.val → E(N.datum.graph) := fun ε ↦
    ⟨N.isLimit.edgeOver (f.toGraphIso.edgeEquiv ε.val).val, N.datum.mem_edgeSet_graph' _⟩
    with hgdef
  have hgsize : ∀ ε : M₀.graph.ndEdges A₀.val, N.datum.edgeIndex (g ε) = M₀.edgeIndex ε.val :=
    fun ε ↦ (N.isLimit.edgeIndex_edgeOver _).trans (f.edgeIndex_toGraphIso ε.val)
  have hginj : Function.Injective g := fun ε ε' h' ↦ Subtype.ext (f.toGraphIso.edgeEquiv.injective
    (Subtype.ext (N.isLimit.edgeOver_injective (congrArg Subtype.val h'))))
  have hgnd : ∀ ε : M₀.graph.ndEdges A₀.val, ¬ N.datum.graph.IsDanglingEdge (g ε).val :=
    fun ε hd ↦ ε.prop.2 ((f.toGraphIso.isDanglingEdge_edgeEquiv_iff M₀.connected_graph ε.val).mp
      ((N.isLimit.isDanglingEdge_edgeOver_iff hgN _).mp hd))
  have hgt : ∀ ε, (g ε).val.1 ≠ N.edge := fun ε h' ↦ (f.tree.edgeEquiv ε.val.val.1).prop.2
    (Set.mem_singleton_iff.mpr (congrArg Subtype.val h'))
  have he₀t : ∀ i, (e₀ i).val.1 = N.edge := fun i ↦ ((her (e₀ i)).mp ⟨i, rfl⟩).1.1
  have hnd0 : ∀ i, ¬ N.datum.graph.IsDanglingEdge (e₀ i).val := fun i ↦ ((her (e₀ i)).mp ⟨i, rfl⟩).2
  have hne0g : ∀ i ε, e₀ i ≠ g ε := fun i ε h' ↦ hgt ε (h' ▸ he₀t i)
  have hover : ∀ ε : M₀.graph.ndEdges A₀.val, ∃ k : Fin (P.length + 1),
      N.datum.graph.Inc (g ε).val (B k).val := by
    intro ε
    have hinc' : N.limit.graph.Inc (f.toGraphIso.edgeEquiv ε.val).val A'.val :=
      (f.toGraphIso.map_inc_iff ε.val A₀).mpr ε.prop.1
    obtain ⟨C, hC, hCinc⟩ := N.isLimit.exists_inc_edgeOver hinc'
    have hmemE : (g ε).val ∈ E(N.datum.graph.deleteDangling) := by
      rw [edgeSet_deleteDangling]; exact ⟨hCinc.edge_mem, hgnd ε⟩
    obtain ⟨k, hk⟩ : C ∈ Set.range B :=
      (hBr C).mpr ⟨hC, not_isDanglingVertex_of_inc hmemE hCinc⟩
    exact ⟨k, hk ▸ hCinc⟩
  -- sides
  have hside : ∀ (ε : M₀.graph.ndEdges A₀.val) (k : Fin (P.length + 1)),
      N.datum.graph.Inc (g ε).val (B k).val → M₀.toDTMorphism.edgeMap ε ∈ N.side f (B k).val.1 :=
    fun ε k hk ↦ (N.datum.graph_inc.mp hk).1
  have hat : ∀ ε : M₀.graph.ndEdges A₀.val, M₀.toDTMorphism.edgeMap ε ∈ W4.edgesAt t u := by
    intro ε
    have := M₀.toDTMorphism.map_inc ε.prop.1
    rw [hA₀] at this
    exact this
  have hxy' : ∀ k : Fin (P.length + 1), (B k).val.1 = x ∨ (B k).val.1 = y := fun k ↦
    IsLimit.fst_eq_or_eq_of_contractsTo hxy hA' ((hBr (B k)).mp ⟨k, rfl⟩).1
  have hxney : x ≠ y := fun h' ↦ hxy.ne (congrArg Subtype.val h')
  have hnotx : ∀ (ε : M₀.graph.ndEdges A₀.val) (k : Fin (P.length + 1)),
      N.datum.graph.Inc (g ε).val (B k).val → (B k).val.1 = y →
      M₀.toDTMorphism.edgeMap ε ∉ N.side f x := fun ε k hk hky ↦
    (N.mem_side_iff_not_mem_side h huv hg hcmM hcmN f hxy (hat ε)).mp (hky ▸ hside ε k hk)
  have hsidex : ∀ (ε : M₀.graph.ndEdges A₀.val) (k : Fin (P.length + 1)),
      N.datum.graph.Inc (g ε).val (B k).val → (B k).val.1 = x →
      N.side f x ∩ W4.edgesAt t u = {M₀.toDTMorphism.edgeMap ε} := by
    intro ε k hk hkx
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hx1
    have hmem : M₀.toDTMorphism.edgeMap ε ∈ N.side f x ∩ W4.edgesAt t u :=
      ⟨hkx ▸ hside ε k hk, hat ε⟩
    rw [ha] at hmem ⊢
    rw [Set.mem_singleton_iff.mp hmem]
  -- `r = 0` above `y`; injectivity at vertices above `y` and at vertices with `nd = 2`
  have hry : ∀ k : Fin (P.length + 1), (B k).val.1 = y → N.datum.toDTMorphism.r (B k) = 0 :=
    fun k hk ↦ r_eq_zero_of_fst_eq h huv hcmM hg hw N hcmN f hxy hx1 hk
  have hinj : ∀ k, ((B k).val.1 = y ∨ N.datum.graph.ndDegree (B k).val = 2) →
      Set.InjOn N.datum.toDTMorphism.edgeMap (N.datum.graph.ndEdges (B k).val) := by
    intro k hk
    have h23 := hndB k
    rcases hk with hky | h2
    · have hr0 := hry k hky
      rcases (show N.datum.graph.ndDegree (B k).val = 2 ∨
          N.datum.graph.ndDegree (B k).val = 3 by omega) with h2 | h3
      · exact (DTMorphism.local_r0_nd2 hcmN hdngN hr0 h2).1
      · exact (DTMorphism.local_r0_nd3 hcmN hdngN hr0 h3).1
    · have := hrB k
      have := N.datum.toDTMorphism.r_nonneg (B k)
      rcases (show N.datum.toDTMorphism.r (B k) = 0 ∨ N.datum.toDTMorphism.r (B k) = 1 by
          omega) with h0 | h1
      · exact (DTMorphism.local_r0_nd2 hcmN hdngN h0 h2).1
      · exact (DTMorphism.local_r1_nd2 hcmN hdngN h1 h2).1
  have hmapg : ∀ ε ε' : M₀.graph.ndEdges A₀.val, M₀.toDTMorphism.edgeMap ε =
      M₀.toDTMorphism.edgeMap ε' →
      N.datum.toDTMorphism.edgeMap (g ε) = N.datum.toDTMorphism.edgeMap (g ε') := by
    intro ε ε' h'
    change ofContractEdge (f.tree.edgeEquiv ε.val.val.1) =
      ofContractEdge (f.tree.edgeEquiv ε'.val.val.1)
    rw [show ε.val.val.1 = ε'.val.val.1 from h']
  have hmap0 : ∀ i i', N.datum.toDTMorphism.edgeMap (e₀ i) =
      N.datum.toDTMorphism.edgeMap (e₀ i') := fun i i' ↦ (he₀t i).trans (he₀t i').symm
  -- counting non-dangling edges at a vertex
  have hc3 : ∀ k (a b c : E(N.datum.graph)), a ∈ N.datum.graph.ndEdges (B k).val →
      b ∈ N.datum.graph.ndEdges (B k).val → c ∈ N.datum.graph.ndEdges (B k).val →
      a ≠ b → a ≠ c → b ≠ c → 3 ≤ N.datum.graph.ndDegree (B k).val := by
    intro k a b c ha hb hc hab hac hbc
    rw [ndDegree_eq_ncard_ndEdges]
    have h3 : ({a, b, c} : Set E(N.datum.graph)) ⊆ N.datum.graph.ndEdges (B k).val := by
      rw [Set.insert_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨ha, hb, hc⟩
    have := Set.ncard_le_ncard h3 (Set.toFinite _)
    rwa [Set.ncard_eq_three.mpr ⟨_, _, _, hab, hac, hbc, rfl⟩] at this
  have hc4 : ∀ k (a b c d' : E(N.datum.graph)), a ∈ N.datum.graph.ndEdges (B k).val →
      b ∈ N.datum.graph.ndEdges (B k).val → c ∈ N.datum.graph.ndEdges (B k).val →
      d' ∈ N.datum.graph.ndEdges (B k).val → a ≠ b → a ≠ c → a ≠ d' → b ≠ c → b ≠ d' →
      c ≠ d' → False := by
    intro k a b c d' ha hb hc hd hab hac had hbc hbd hcd
    have h4 : ({a, b, c, d'} : Set E(N.datum.graph)) ⊆ N.datum.graph.ndEdges (B k).val := by
      rw [Set.insert_subset_iff, Set.insert_subset_iff, Set.insert_subset_iff,
        Set.singleton_subset_iff]
      exact ⟨ha, hb, hc, hd⟩
    have := Set.ncard_le_ncard h4 (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac, had]),
      Set.ncard_eq_three.mpr ⟨_, _, _, hbc, hbd, hcd, rfl⟩, ← ndDegree_eq_ncard_ndEdges] at this
    have := (hndB k).2
    omega
  -- a vertex above `y` with `nd = 2`, at the picture edge `e₀ i` and at `g ε`: sizes
  have hpe : ∀ (i : Fin P.length) (k : Fin (P.length + 1)) (ε : M₀.graph.ndEdges A₀.val),
      (B k).val.1 = y → N.datum.graph.ndDegree (B k).val = 2 →
      N.datum.graph.Inc (e₀ i).val (B k).val → N.datum.graph.Inc (g ε).val (B k).val →
      N.datum.edgeIndex (e₀ i) = M₀.edgeIndex ε.val ∧
        N.datum.vertexIndex (B k) = M₀.edgeIndex ε.val := by
    intro i k ε hky hk2 hi hε
    have hsz := (DTMorphism.local_r0_nd2 hcmN hdngN (hry k hky) hk2).2.2
    rw [← hgsize ε]
    exact ⟨(hsz (e₀ i) ⟨hi, hnd0 i⟩).trans (hsz (g ε) ⟨hε, hgnd ε⟩).symm,
      (hsz (g ε) ⟨hε, hgnd ε⟩).symm⟩
  have hends : ∀ i : Fin P.length, (B i.castSucc).val.1 ≠ (B i.succ).val.1 := by
    intro i h'
    have hl' := (N.datum.graph_isLink.mp (hlink i)).1
    rw [he₀t i, h'] at hl'
    exact hl'.ne rfl
  have hcl : ∀ k (a b : E(N.datum.graph)),
      ((B k).val.1 = y ∨ N.datum.graph.ndDegree (B k).val = 2) →
      a ∈ N.datum.graph.ndEdges (B k).val → b ∈ N.datum.graph.ndEdges (B k).val →
      N.datum.toDTMorphism.edgeMap a = N.datum.toDTMorphism.edgeMap b → a ≠ b → False :=
    fun k a b hk ha hb hab hne ↦ hne (hinj k hk ha hb hab)
  have hin0 : ∀ i k, N.datum.graph.Inc (e₀ i).val (B k).val →
      e₀ i ∈ N.datum.graph.ndEdges (B k).val := fun i k hk ↦ ⟨hk, hnd0 i⟩
  have hing : ∀ ε k, N.datum.graph.Inc (g ε).val (B k).val →
      g ε ∈ N.datum.graph.ndEdges (B k).val := fun ε k hk ↦ ⟨hk, hgnd ε⟩
  -- with one edge `e₀ i`: the two vertices, on different sides
  have hone : P.length = 1 → ∃ i : Fin P.length, (∀ k, k = i.castSucc ∨ k = i.succ) ∧
      ∀ k k', (B k).val.1 = (B k').val.1 → k = k' := by
    intro hl
    refine ⟨⟨0, by omega⟩, fun k ↦ ?_, fun k k' hkk ↦ ?_⟩
    · rcases Nat.lt_or_ge k.val 1 with hk | hk
      · exact .inl (Fin.ext (by rw [Fin.val_castSucc]; change k.val = 0; omega))
      · exact .inr (Fin.ext (by rw [Fin.val_succ]; change k.val = 0 + 1; have := k.isLt; omega))
    · have h01 : ∀ k : Fin (P.length + 1), k.val = 0 ∨ k.val = 1 := fun k ↦ by
        have := k.isLt; omega
      by_contra hne
      have hends0 := hends ⟨0, by omega⟩
      rcases h01 k with h0 | h1 <;> rcases h01 k' with h0' | h1'
      · exact hne (Fin.ext (h0.trans h0'.symm))
      · rw [show k = Fin.castSucc ⟨0, by omega⟩ from Fin.ext h0,
          show k' = Fin.succ ⟨0, by omega⟩ from Fin.ext h1'] at hkk
        exact hends0 hkk
      · rw [show k = Fin.succ ⟨0, by omega⟩ from Fin.ext h1,
          show k' = Fin.castSucc ⟨0, by omega⟩ from Fin.ext h0'] at hkk
        exact hends0 hkk.symm
      · exact hne (Fin.ext (h1.trans h1'.symm))
  -- with two edges `e₀ i₀`, `e₀ i₁`: the middle vertex is above `x`, the ends above `y`
  have htwo : P.length = 2 → ∃ i₀ i₁ : Fin P.length, i₀ ≠ i₁ ∧ i₁.castSucc = i₀.succ ∧
      (∀ k, k = i₀.castSucc ∨ k = i₀.succ ∨ k = i₁.succ) ∧ i₀.castSucc ≠ i₀.succ ∧
      i₀.castSucc ≠ i₁.succ ∧ i₀.succ ≠ i₁.succ ∧ e₀ i₀ ≠ e₀ i₁ ∧
      (B i₀.succ).val.1 = x ∧ (B i₀.castSucc).val.1 = y ∧ (B i₁.succ).val.1 = y := by
    intro hl
    set i₀ : Fin P.length := ⟨0, by omega⟩
    set i₁ : Fin P.length := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := fun h' ↦ absurd (congrArg Fin.val h') (by simp [i₀, i₁])
    have hv1 : i₁.castSucc = i₀.succ := Fin.ext rfl
    have he01 : e₀ i₀ ≠ e₀ i₁ := fun h' ↦ h01 (hei h')
    have hin1 : e₀ i₁ ∈ N.datum.graph.ndEdges (B i₀.succ).val :=
      hin0 i₁ _ (hv1 ▸ (hlink i₁).inc_left)
    have h1x : (B i₀.succ).val.1 = x := (hxy' _).resolve_right fun h1y ↦
      hcl i₀.succ (e₀ i₀) (e₀ i₁) (.inl h1y) (hin0 i₀ _ (hlink i₀).inc_right) hin1
        (hmap0 i₀ i₁) he01
    refine ⟨i₀, i₁, h01, hv1, fun k ↦ ?_, fun h' ↦ absurd (congrArg Fin.val h') (by simp [i₀]),
      fun h' ↦ absurd (congrArg Fin.val h') (by simp [i₀, i₁]),
      fun h' ↦ absurd (congrArg Fin.val h') (by simp [i₀, i₁]), he01, h1x,
      (hxy' _).resolve_left fun h' ↦ hends i₀ (h'.trans h1x.symm),
      (hxy' _).resolve_left fun h' ↦ hends i₁ (by rw [hv1, h1x, h'])⟩
    rcases (show k.val = 0 ∨ k.val = 1 ∨ k.val = 2 by have := k.isLt; omega) with h' | h' | h'
    · exact .inl (Fin.ext h')
    · exact .inr (.inl (Fin.ext h'))
    · exact .inr (.inr (Fin.ext h'))
  -- Lemma 54 at `A₀`: `2|A₀| = |e_a| + |e_b| + |e_c|`
  have hdngM₀ : M₀.toDTMorphism.DanglingNoGlue :=
    h.danglingNoGlue hg (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.2.1
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have hab : ea.val ≠ eb.val := fun h' ↦ he.1 (Subtype.ext h')
  have hac : ea.val ≠ ec.val := fun h' ↦ he.2.1 (Subtype.ext h')
  have hbc : eb.val ≠ ec.val := fun h' ↦ he.2.2 (Subtype.ext h')
  have hA3 : M₀.graph.ndEdges A₀.val = {ea.val, eb.val, ec.val} := by
    symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · exact Set.insert_subset_iff.mpr ⟨ea.prop, Set.insert_subset_iff.mpr ⟨eb.prop,
        Set.singleton_subset_iff.mpr ec.prop⟩⟩
    · rw [← ndDegree_eq_ncard_ndEdges, hnd, Set.ncard_eq_three.mpr ⟨_, _, _, hab, hac, hbc, rfl⟩]
  have h54 := M₀.toDTMorphism.r_eq_of_ndEdges_eq_triple hdngM₀ hab hac hbc hA3
  have hEI₀ : M₀.toDTMorphism.edgeIndex = M₀.edgeIndex := rfl
  have hVI₀ : M₀.toDTMorphism.vertexIndex = M₀.vertexIndex := rfl
  have hEI : N.datum.toDTMorphism.edgeIndex = N.datum.edgeIndex := rfl
  have hVI : N.datum.toDTMorphism.vertexIndex = N.datum.vertexIndex := rfl
  rw [hr, hEI₀, hVI₀] at h54
  -- balancing: one edge, or two edges above one edge of the tree, at a vertex
  have hbal1 : ∀ k (z : E(N.datum.graph)), N.datum.graph.Inc z.val (B k).val →
      N.datum.edgeIndex z ≤ N.datum.vertexIndex (B k) := fun k z hz ↦ by
    have := N.datum.toDTMorphism.sum_edgeIndex_le_vertexIndex
      (t := N.datum.toDTMorphism.edgeMap z) (N.datum.toDTMorphism.map_inc hz) {z}
      fun e he ↦ by rw [Finset.mem_singleton.mp he]; exact ⟨hz, rfl⟩
    rw [Finset.sum_singleton] at this
    exact this
  have hbal2 : ∀ k (z z' : E(N.datum.graph)), z ≠ z' → N.datum.graph.Inc z.val (B k).val →
      N.datum.graph.Inc z'.val (B k).val →
      N.datum.toDTMorphism.edgeMap z = N.datum.toDTMorphism.edgeMap z' →
      N.datum.edgeIndex z + N.datum.edgeIndex z' ≤ N.datum.vertexIndex (B k) := by
    intro k z z' hne hz hz' hzz
    have := N.datum.toDTMorphism.sum_edgeIndex_le_vertexIndex
      (t := N.datum.toDTMorphism.edgeMap z) (N.datum.toDTMorphism.map_inc hz) {z, z'}
      fun e he ↦ by
        rcases Finset.mem_insert.mp he with rfl | he
        · exact ⟨hz, rfl⟩
        · rw [Finset.mem_singleton.mp he]; exact ⟨hz', hzz.symm⟩
    rwa [Finset.sum_pair hne] at this
  -- `e_a` meets a vertex above `x`, `e_b` and `e_c` vertices above `y`
  obtain ⟨ka, hka⟩ := hover ea
  obtain ⟨kb, hkb⟩ := hover eb
  obtain ⟨kc, hkc⟩ := hover ec
  have hmema : M₀.toDTMorphism.edgeMap ea ∈ N.side f x ∩ W4.edgesAt t u := by
    rw [hα]; exact Set.mem_singleton _
  have hkax : (B ka).val.1 = x := (hxy' ka).resolve_right fun h' ↦ hnotx ea ka hka h' hmema.1
  have hyε : ∀ (ε : M₀.graph.ndEdges A₀.val) (k : Fin (P.length + 1)),
      M₀.toDTMorphism.edgeMap ε ≠ M₀.toDTMorphism.edgeMap ea →
      N.datum.graph.Inc (g ε).val (B k).val → (B k).val.1 = y := fun ε k hne hk ↦
    (hxy' k).resolve_left fun h' ↦
      hne (Set.singleton_eq_singleton_iff.mp ((hsidex ε k hk h').symm.trans hα))
  have hkby := hyε eb kb (Ne.symm ht.1) hkb
  have hkcy := hyε ec kc (Ne.symm ht.2.1) hkc
  have hgbc : g eb ≠ g ec := fun h' ↦ he.2.2 (hginj h')
  rcases (show P.length = 0 ∨ P.length = 1 ∨ P.length = 2 by omega) with hl | hl | hl
  · exfalso
    have : ka = kb := Fin.ext (by have := ka.isLt; have := kb.isLt; omega)
    rw [this] at hkax
    exact hxney (hkax.symm.trans hkby)
  · -- Position II: one edge `e₀ i` from `B ka` (above `x`, `nd = 2`) to `B kb` (above `y`,
    -- `nd = 3`, at `e_b` and `e_c`)
    left
    obtain ⟨i, hk01, hsame⟩ := hone hl
    have hinc0 : ∀ k, N.datum.graph.Inc (e₀ i).val (B k).val := fun k ↦ by
      rcases hk01 k with rfl | rfl
      · exact (hlink i).inc_left
      · exact (hlink i).inc_right
    have hcb : kc = kb := hsame kc kb (hkcy.trans hkby.symm)
    have hkab : ka ≠ kb := fun h' ↦ by
      rw [h'] at hkax
      exact hxney (hkax.symm.trans hkby)
    have hYnd : N.datum.graph.ndDegree (B kb).val = 3 := by
      have := hc3 kb (e₀ i) (g eb) (g ec) (hin0 i kb (hinc0 kb)) (hing eb kb hkb)
        (hing ec kb (hcb ▸ hkc)) (hne0g _ _) (hne0g _ _) hgbc
      have := (hndB kb).2
      omega
    have hXnd : N.datum.graph.ndDegree (B ka).val = 2 := by
      have := hndB ka
      have : N.datum.graph.ndDegree (B ka).val ≠ 3 := fun h3 ↦ hkab (huniq ka kb h3 hYnd)
      omega
    have hYE : N.datum.graph.ndEdges (B kb).val = {e₀ i, g eb, g ec} := by
      symm
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
      · exact Set.insert_subset_iff.mpr ⟨hin0 i kb (hinc0 kb), Set.insert_subset_iff.mpr
          ⟨hing eb kb hkb, Set.singleton_subset_iff.mpr (hing ec kb (hcb ▸ hkc))⟩⟩
      · rw [← ndDegree_eq_ncard_ndEdges, hYnd,
          Set.ncard_eq_three.mpr ⟨_, _, _, hne0g _ _, hne0g _ _, hgbc, rfl⟩]
    have hXE : N.datum.graph.ndEdges (B ka).val = {e₀ i, g ea} := by
      symm
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
      · exact Set.insert_subset_iff.mpr ⟨hin0 i ka (hinc0 ka),
          Set.singleton_subset_iff.mpr (hing ea ka hka)⟩
      · rw [← ndDegree_eq_ncard_ndEdges, hXnd, Set.ncard_pair (hne0g _ _)]
    have hrY := N.datum.toDTMorphism.r_eq_of_ndEdges_eq_triple hdngN (hne0g _ _) (hne0g _ _)
      hgbc hYE
    have hrX := N.datum.toDTMorphism.r_eq_of_ndEdges_eq_pair hdngN (hne0g _ _) hXE
    rw [hry kb hkby, hEI, hVI] at hrY
    rw [hEI, hVI] at hrX
    have hrX1 := hrB ka
    have hrX0 := N.datum.toDTMorphism.r_nonneg (B ka)
    have b1 := hbal1 ka (e₀ i) (hinc0 ka)
    have b2 := hbal1 ka (g ea) hka
    have b3 := hbal1 kb (e₀ i) (hinc0 kb)
    have b4 := hbal1 kb (g eb) hkb
    have b5 := hbal1 kb (g ec) (hcb ▸ hkc)
    have sa := hgsize ea
    have sb := hgsize eb
    have sc := hgsize ec
    have key : (N.datum.edgeIndex (e₀ i) = M₀.edgeIndex ea.val + 1 ∧
        N.datum.vertexIndex (B ka) = M₀.edgeIndex ea.val + 1 ∧
        N.datum.vertexIndex (B kb) = M₀.vertexIndex A₀) ∨
        (N.datum.edgeIndex (e₀ i) + 1 = M₀.edgeIndex ea.val ∧
        N.datum.vertexIndex (B ka) = M₀.edgeIndex ea.val ∧
        N.datum.vertexIndex (B kb) + 1 = M₀.vertexIndex A₀) := by
      omega
    have hii : ∀ i' : Fin P.length, i' = i := fun i' ↦
      Fin.ext (by have := i'.isLt; have := i.isLt; omega)
    refine ⟨hl, ka, kb, hkab, hkax, hkby, fun k ↦ ?_, hka, hkb, hcb ▸ hkc,
      fun i' ↦ by rw [hii i']; exact ⟨hinc0 ka, hinc0 kb⟩, ?_⟩
    · have h1 := k.isLt
      have h2 := ka.isLt
      have h3 := kb.isLt
      have h4 : ka.val ≠ kb.val := fun h' ↦ hkab (Fin.ext h')
      rcases (show k.val = ka.val ∨ k.val = kb.val by omega) with h' | h'
      exacts [.inl (Fin.ext h'), .inr (Fin.ext h')]
    · rcases key with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩
      · exact .inl ⟨fun i' ↦ by rw [hii i']; exact k1, k2, k3⟩
      · exact .inr ⟨fun i' ↦ by rw [hii i']; exact k1, k2, k3⟩
  · -- Position I: two edges, the middle vertex above `x` at `e_a`, the ends at `e_b`, `e_c`
    right
    obtain ⟨i₀, i₁, h01, hv1, hv, hv01, hv02, hv12, he01, h1x, h0y, h2y⟩ := htwo hl
    have hxv : ∀ k, (B k).val.1 = x → k = i₀.succ := fun k hk ↦ by
      rcases hv k with rfl | rfl | rfl
      · exact absurd (h0y.symm.trans hk) hxney.symm
      · rfl
      · exact absurd (h2y.symm.trans hk) hxney.symm
    have hka1 := hxv ka hkax
    rw [hka1] at hka
    have hin1 : e₀ i₁ ∈ N.datum.graph.ndEdges (B i₀.succ).val :=
      hin0 i₁ _ (hv1 ▸ (hlink i₁).inc_left)
    have hXnd : N.datum.graph.ndDegree (B i₀.succ).val = 3 := by
      have := hc3 i₀.succ (e₀ i₀) (e₀ i₁) (g ea) (hin0 i₀ _ (hlink i₀).inc_right) hin1
        (hing ea _ hka) he01 (hne0g _ _) (hne0g _ _)
      have := (hndB i₀.succ).2
      omega
    have hXE : N.datum.graph.ndEdges (B i₀.succ).val = {e₀ i₀, e₀ i₁, g ea} := by
      symm
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
      · exact Set.insert_subset_iff.mpr ⟨hin0 i₀ _ (hlink i₀).inc_right,
          Set.insert_subset_iff.mpr ⟨hin1, Set.singleton_subset_iff.mpr (hing ea _ hka)⟩⟩
      · rw [← ndDegree_eq_ncard_ndEdges, hXnd,
          Set.ncard_eq_three.mpr ⟨_, _, _, he01, hne0g _ _, hne0g _ _, rfl⟩]
    have hnd02 : ∀ k, k ≠ i₀.succ → N.datum.graph.ndDegree (B k).val = 2 := fun k hk ↦ by
      have := hndB k
      have : N.datum.graph.ndDegree (B k).val ≠ 3 := fun h3 ↦ hk (huniq k _ h3 hXnd)
      omega
    have hyv : ∀ k, (B k).val.1 = y → k = i₀.castSucc ∨ k = i₁.succ := fun k hk ↦ by
      rcases hv k with h' | h' | h'
      · exact .inl h'
      · rw [h'] at hk
        exact absurd (h1x.symm.trans hk) hxney
      · exact .inr h'
    have hrX := N.datum.toDTMorphism.r_eq_of_ndEdges_eq_triple hdngN he01 (hne0g _ _)
      (hne0g _ _) hXE
    rw [hEI, hVI] at hrX
    have hrX1 := hrB i₀.succ
    have b1 := hbal2 i₀.succ (e₀ i₀) (e₀ i₁) he01 (hlink i₀).inc_right
      (hv1 ▸ (hlink i₁).inc_left) (hmap0 i₀ i₁)
    have b2 := hbal1 i₀.succ (g ea) hka
    have sa := hgsize ea
    rcases hyv kb hkby with hb | hb <;> rcases hyv kc hkcy with hc | hc
    · exfalso
      rw [hb, ← hc] at hkb
      have := hc3 kc (e₀ i₀) (g eb) (g ec) (hin0 i₀ _ (hc ▸ (hlink i₀).inc_left))
        (hing eb _ hkb) (hing ec _ hkc) (hne0g _ _) (hne0g _ _) hgbc
      have := hnd02 kc (by rw [hc]; exact hv01)
      omega
    · obtain ⟨hs0, hvb⟩ := hpe i₀ i₀.castSucc eb h0y (hnd02 _ hv01) (hlink i₀).inc_left
        (hb ▸ hkb)
      obtain ⟨hs1, hvc⟩ := hpe i₁ i₁.succ ec h2y (hnd02 _ hv12.symm) (hlink i₁).inc_right
        (hc ▸ hkc)
      have key : M₀.edgeIndex ea.val = M₀.edgeIndex eb.val + M₀.edgeIndex ec.val ∧
          M₀.vertexIndex A₀ = M₀.edgeIndex ea.val := by omega
      refine ⟨hl, i₀.succ, kb, kc, by rw [hb]; exact hv01.symm, by rw [hc]; exact hv12,
        by rw [hb, hc]; exact hv02, fun k ↦ ?_, h1x, hkby, hkcy, hka, hkb, hkc,
        by rw [hb]; exact hvb, by rw [hc]; exact hvc, key.1, key.2⟩
      rcases hv k with h' | h' | h'
      · exact .inr (.inl (h'.trans hb.symm))
      · exact .inl h'
      · exact .inr (.inr (h'.trans hc.symm))
    · obtain ⟨hs0, hvc⟩ := hpe i₀ i₀.castSucc ec h0y (hnd02 _ hv01) (hlink i₀).inc_left
        (hc ▸ hkc)
      obtain ⟨hs1, hvb⟩ := hpe i₁ i₁.succ eb h2y (hnd02 _ hv12.symm) (hlink i₁).inc_right
        (hb ▸ hkb)
      have key : M₀.edgeIndex ea.val = M₀.edgeIndex eb.val + M₀.edgeIndex ec.val ∧
          M₀.vertexIndex A₀ = M₀.edgeIndex ea.val := by omega
      refine ⟨hl, i₀.succ, kb, kc, by rw [hb]; exact hv12, by rw [hc]; exact hv01.symm,
        by rw [hb, hc]; exact hv02.symm, fun k ↦ ?_, h1x, hkby, hkcy, hka, hkb, hkc,
        by rw [hb]; exact hvb, by rw [hc]; exact hvc, key.1, key.2⟩
      rcases hv k with h' | h' | h'
      · exact .inr (.inr (h'.trans hc.symm))
      · exact .inl h'
      · exact .inr (.inl (h'.trans hb.symm))
    · exfalso
      rw [hb, ← hc] at hkb
      have := hc3 kc (e₀ i₁) (g eb) (g ec) (hin0 i₁ _ (hc ▸ (hlink i₁).inc_right))
        (hing eb _ hkb) (hing ec _ hkc) (hne0g _ _) (hne0g _ _) hgbc
      have := hnd02 kc (by rw [hc]; exact hv12.symm)
      omega

omit [T.Loopless] [Fintype E(T)] in
/-- An edge `[e, p]` at a vertex `[z, q]` of `W/∼` lies inside it: the class of `p` under `∼e` is
in the class of `q` under `∼z`. -/
theorem vertexRel_of_inc_mk {M' : GluingDatum T d} {e : E(T)} {z : V(T)} {p q : Fin d}
    (hinc : M'.graph.Inc ⟨e, Quotient.mk _ p⟩ ⟨z, Quotient.mk _ q⟩) {l : Fin d}
    (hl : M'.edgeRel e p l) : M'.vertexRel z q l := by
  obtain ⟨hT, k, h1, h2⟩ := M'.graph_inc.mp hinc
  exact (Iso.exists_mk_eq_iff_subset M' hT q p).mp ⟨k, h1, h2⟩ hl

omit [T.Loopless] [Fintype E(T)] in
/-- A sheet alone in its class under `r` and under `s` is alone in its class under `r ⊔ s`. -/
theorem eq_of_sup_of_forall_eq {r s : Setoid (Fin d)} {j₁ l : Fin d}
    (hr : ∀ k, r j₁ k → k = j₁) (hs : ∀ k, s j₁ k → k = j₁) (h : (r ⊔ s) j₁ l) : l = j₁ := by
  rw [Setoid.sup_eq_eqvGen] at h
  have key : ∀ p q, Relation.EqvGen (fun x y ↦ r x y ∨ s x y) p q → (p = j₁ ↔ q = j₁) := by
    intro p q hpq
    induction hpq with
    | rel p q hpq =>
      constructor
      · rintro rfl
        rcases hpq with h' | h'
        exacts [hr q h', hs q h']
      · rintro rfl
        rcases hpq with h' | h'
        exacts [hr p (r.iseqv.symm h'), hs p (s.iseqv.symm h')]
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (key j₁ l h).mp rfl

/-- DV19, §6.7, Case {w3-r1-nd3-t2} (L3181–3313), the member at `A₀ = [w₀, i₀]` as sets of
sheets, in the coordinates of the limit: `A = {j | R j₀ j}` is the class of `f(A₀)`, and
`E_s = {j | R_s p_s j}` the class of `f` of the direction above `s`. Position II.a: `∼y` whole on
`A`, `∼x` with the one class `E_a ∪ {j₁}`; Position II.b: `∼x` with the one class `E_a`, `∼y` with
the classes `A ∖ {j₁}` and `{j₁}` for some `j₁ ∈ E_a ∖ (E_b ∪ E_c)`; Position I: `∼x` whole, `∼y`
with the classes `E_b`, `E_c`, a partition of `A`. The other classes in `A` are single sheets
(dangling vertices). -/
theorem T2.shape (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (i₀ : Fin d)
    (hr : M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩ = 1)
    (hnd : M₀.graph.ndDegree (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) = 3)
    {a b c : E(T.contract {t.val})} {ja jb jc : Fin d}
    (hea : (⟨⟨a, Quotient.mk _ ja⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)))
    (heb : (⟨⟨b, Quotient.mk _ jb⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)))
    (hec : (⟨⟨c, Quotient.mk _ jc⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    {x y : V(N.tree)} (hxy : N.tree.IsLink N.edge.val x.val y.val)
    (hα : N.side f x ∩ W4.edgesAt t u = {a})
    {P : LocalPicture M₀ ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩ m} (hP : N.HasPictureVia f _ P)
    {R Ra Rb Rc : Setoid (Fin d)} {j₀ pa pb pc : Fin d}
    (hR : R = N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u)))
    (hj₀ : j₀ = f.vertexPerm (contractVertex {t.val} u) i₀)
    (hRa : Ra = N.limit.edgeRel (f.tree.edgeEquiv a)) (hpa : pa = f.edgePerm a ja)
    (hRb : Rb = N.limit.edgeRel (f.tree.edgeEquiv b)) (hpb : pb = f.edgePerm b jb)
    (hRc : Rc = N.limit.edgeRel (f.tree.edgeEquiv c)) (hpc : pc = f.edgePerm c jc) :
    (P.length = 1 ∧
      (∀ i, P.edgeSize i = M₀.edgeIndex ⟨_, hea.1.edge_mem⟩ + 1) ∧
      (∀ j k, R j₀ j → R j₀ k → N.datum.vertexRel y j k) ∧
      ∃ j₁, R j₀ j₁ ∧ ¬ Ra pa j₁ ∧ ∀ j k, R j₀ j → R j₀ k →
        (N.datum.vertexRel x j k ↔
          j = k ∨ ((Ra pa j ∨ j = j₁) ∧ (Ra pa k ∨ k = j₁)))) ∨
    (P.length = 1 ∧ (∀ i, P.edgeSize i + 1 = M₀.edgeIndex ⟨_, hea.1.edge_mem⟩) ∧
      (∀ j k, R j₀ j → R j₀ k →
        (N.datum.vertexRel x j k ↔ j = k ∨ (Ra pa j ∧ Ra pa k))) ∧
      ∃ j₁, R j₀ j₁ ∧ Ra pa j₁ ∧ ¬ Rb pb j₁ ∧ ¬ Rc pc j₁ ∧ ∀ j k, R j₀ j → R j₀ k →
        (N.datum.vertexRel y j k ↔ j = k ∨ (j ≠ j₁ ∧ k ≠ j₁))) ∨
    (P.length = 2 ∧ (∀ j k, R j₀ j → R j₀ k → N.datum.vertexRel x j k) ∧
      (∀ j, R j₀ j → (Rb pb j ↔ ¬ Rc pc j)) ∧
      ∀ j k, R j₀ j → R j₀ k → (N.datum.vertexRel y j k ↔ (Rb pb j ↔ Rb pb k))) := by
  classical
  subst hR hj₀ hRa hpa hRb hpb hRc hpc
  obtain ⟨B, e₀, hBi, hei, hBr, her, hlink, -, hes, -, -⟩ := id hP
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  have hcmN := hN.1.2.2.1
  have hdngN := hN.1.2.2.2.1
  have hfw := N.vertexEquiv_eq_contractVertex h huv hg hcmM hcmN f hxy
  have hsup : N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u)) =
      N.datum.vertexRel x ⊔ N.datum.vertexRel y := by
    rw [hfw, N.isLimit.vertexRel_eq, iSup_contractVertex_eq_sup _ hxy]
  have hlex : ∀ j k, N.datum.vertexRel x j k →
      N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u)) j k := fun j k h' ↦ by
    rw [hsup]; exact le_sup_left (a := N.datum.vertexRel x) h'
  have hley : ∀ j k, N.datum.vertexRel y j k →
      N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u)) j k := fun j k h' ↦ by
    rw [hsup]; exact le_sup_right (b := N.datum.vertexRel y) h'
  set R := N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u)) with hRdef
  set j₀ := f.vertexPerm (contractVertex {t.val} u) i₀
  have hyx : contractVertex {N.edge.val} y = contractVertex {N.edge.val} x :=
    Subtype.ext ((mk_eq_mk_iff_of_isLink hxy).mpr (.inr rfl))
  have hxney : x ≠ y := fun h' ↦ hxy.ne (congrArg Subtype.val h')
  -- the vertices `[z, l]` over the ends that contract to `f(A₀)`
  have hcon : ∀ z : V(N.tree), (z = x ∨ z = y) → ∀ l : Fin d,
      N.limit.ContractsTo N.datum ⟨⟨z, Quotient.mk _ l⟩, N.datum.mem_vertexSet_graph _⟩
        (f.toGraphIso.vertexEquiv ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
          M₀.mem_vertexSet_graph _⟩) ↔ R j₀ l := by
    intro z hz l
    have hz' : contractVertex {N.edge.val} z = f.tree.vertexEquiv (contractVertex {t.val} u) := by
      rcases hz with rfl | rfl
      · exact hfw.symm
      · rw [hyx, hfw]
    have hle : ∀ j k, N.datum.vertexRel z j k → R j k := by
      rcases hz with rfl | rfl
      exacts [hlex, hley]
    constructor
    · rintro ⟨-, h2⟩
      exact R.iseqv.symm (Quotient.exact (h2 l rfl))
    · intro hl
      exact ⟨hz', fun i hi ↦ Quotient.sound
        (R.iseqv.trans (hle _ _ (Quotient.exact hi)) (R.iseqv.symm hl))⟩
  -- a vertex of the picture over an end, by a sheet
  have hrep : ∀ (k : Fin (P.length + 1)) (z : V(N.tree)), (B k).val.1 = z →
      ∃ q, B k = ⟨⟨z, Quotient.mk _ q⟩, N.datum.mem_vertexSet_graph _⟩ := by
    intro k z hkz
    rcases hB : B k with ⟨⟨z', cz⟩, hm⟩
    rw [hB] at hkz
    change z' = z at hkz
    subst hkz
    obtain ⟨q, rfl⟩ := Quotient.exists_rep cz
    exact ⟨q, rfl⟩
  -- its sheets lie in `A`
  have hinA : ∀ (k : Fin (P.length + 1)) (z : V(N.tree)) (q : Fin d), (z = x ∨ z = y) →
      B k = ⟨⟨z, Quotient.mk _ q⟩, N.datum.mem_vertexSet_graph _⟩ →
      ∀ l, N.datum.vertexRel z q l → R j₀ l := by
    intro k z q hz hBk l hl
    have hc := ((hBr (B k)).mp ⟨k, rfl⟩).1
    rw [hBk, hcon z hz q] at hc
    have hle : ∀ j k, N.datum.vertexRel z j k → R j k := by
      rcases hz with rfl | rfl
      exacts [hlex, hley]
    exact R.iseqv.trans hc (hle _ _ hl)
  -- a non-dangling vertex over an end in `A` is a vertex of the picture
  have hpic : ∀ (z : V(N.tree)), (z = x ∨ z = y) → ∀ l, R j₀ l →
      ¬ N.datum.graph.IsDanglingVertex ⟨z, Quotient.mk _ l⟩ →
      ∃ k, B k = ⟨⟨z, Quotient.mk _ l⟩, N.datum.mem_vertexSet_graph _⟩ := fun z hz l hl hnd ↦
    (hBr _).mpr ⟨(hcon z hz l).mpr hl, hnd⟩
  have hmk : ∀ {k : Fin (P.length + 1)} {z : V(N.tree)} {q l : Fin d},
      B k = ⟨⟨z, Quotient.mk _ q⟩, N.datum.mem_vertexSet_graph _⟩ →
      B k = ⟨⟨z, Quotient.mk _ l⟩, N.datum.mem_vertexSet_graph _⟩ → N.datum.vertexRel z q l := by
    intro k z q l h₁ h₂
    have h' := congrArg Subtype.val (h₁.symm.trans h₂)
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h'
    exact Quotient.exact h'
  -- the lifted directions lie in the vertices they meet
  have hlift : ∀ (s : E(T.contract {t.val})) (js : Fin d) (k : Fin (P.length + 1))
      (z : V(N.tree)) (q : Fin d),
      B k = ⟨⟨z, Quotient.mk _ q⟩, N.datum.mem_vertexSet_graph _⟩ →
      N.datum.graph.Inc ⟨ofContractEdge (f.tree.edgeEquiv s), Quotient.mk _ (f.edgePerm s js)⟩
        (B k).val →
      ∀ l, N.limit.edgeRel (f.tree.edgeEquiv s) (f.edgePerm s js) l → N.datum.vertexRel z q l := by
    intro s js k z q hBk hinc l hl
    rw [hBk] at hinc
    rw [N.isLimit.edgeRel_eq] at hl
    exact vertexRel_of_inc_mk hinc hl
  -- the sizes
  have hszA : M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩ = {l | R j₀ l}.ncard := by
    rw [← f.vertexIndex_toGraphIso]
    exact vertexIndex_mk _ _ _ _
  have hszE : ∀ (s : E(T.contract {t.val})) (js : Fin d)
      (hs : (⟨s, Quotient.mk _ js⟩ : Σ e : E(T.contract {t.val}), Quotient (M₀.edgeRel e)) ∈
        E(M₀.graph)),
      M₀.edgeIndex ⟨_, hs⟩ =
        {l | N.limit.edgeRel (f.tree.edgeEquiv s) (f.edgePerm s js) l}.ncard := by
    intro s js hs
    rw [← f.edgeIndex_toGraphIso]
    exact edgeIndex_mk _ _ _
  have hszB : ∀ (k : Fin (P.length + 1)) (z : V(N.tree)) (q : Fin d),
      B k = ⟨⟨z, Quotient.mk _ q⟩, N.datum.mem_vertexSet_graph _⟩ →
      N.datum.vertexIndex (B k) = {l | N.datum.vertexRel z q l}.ncard := by
    intro k z q hBk
    rw [hBk]
    exact vertexIndex_mk _ _ _ _
  -- the structure of the fibre
  have hst := T2.picture_struct h huv hM hg hw ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
    M₀.mem_vertexSet_graph _⟩ rfl hr hnd ⟨_, hea⟩ ⟨_, heb⟩ ⟨_, hec⟩
    ⟨fun h' ↦ hab (congrArg (fun e : M₀.graph.ndEdges _ ↦ e.val.val.1) h'),
      fun h' ↦ hac (congrArg (fun e : M₀.graph.ndEdges _ ↦ e.val.val.1) h'),
      fun h' ↦ hbc (congrArg (fun e : M₀.graph.ndEdges _ ↦ e.val.val.1) h')⟩
    ⟨hab, hac, hbc⟩ N hN f hxy hα hP B e₀ hBi hei hBr her hlink
  have hA0 : R j₀ j₀ := R.iseqv.refl j₀
  rcases hst with ⟨hl1, kx, ky, hkxy, hkx, hky, hcov, hga, hgb, hgc, he0, hsz⟩ |
    ⟨hl2, kx, kb, kc, hxb, hxc, hbc', hcov, hkx, hkb, hkc, hga, hgb, hgc, hszb, hszc, hka, hkA⟩
  · -- Position II: one edge from `B kx` over `x` to `B ky` over `y`
    obtain ⟨qx, hBx⟩ := hrep kx x hkx
    obtain ⟨qy, hBy⟩ := hrep ky y hky
    have hXA := hinA kx x qx (.inl rfl) hBx
    have hYA := hinA ky y qy (.inr rfl) hBy
    have hEaX := hlift a ja kx x qx hBx hga
    have hEbY := hlift b jb ky y qy hBy hgb
    have hEcY := hlift c jc ky y qy hBy hgc
    -- the non-dangling vertices over `x` and over `y` in `A`
    have hndx : ∀ l, R j₀ l → ¬ N.datum.graph.IsDanglingVertex ⟨x, Quotient.mk _ l⟩ →
        N.datum.vertexRel x qx l := fun l hl hnd ↦ by
      obtain ⟨k, hk⟩ := hpic x (.inl rfl) l hl hnd
      rcases hcov k with rfl | rfl
      · exact hmk hBx hk
      · exact absurd (hky.symm.trans (by rw [hk])) hxney.symm
    have hndy : ∀ l, R j₀ l → ¬ N.datum.graph.IsDanglingVertex ⟨y, Quotient.mk _ l⟩ →
        N.datum.vertexRel y qy l := fun l hl hnd ↦ by
      obtain ⟨k, hk⟩ := hpic y (.inr rfl) l hl hnd
      rcases hcov k with rfl | rfl
      · exact absurd (hkx.symm.trans (by rw [hk])) hxney
      · exact hmk hBy hk
    have hszX := hszB kx x qx hBx
    have hszY := hszB ky y qy hBy
    have hszEa := hszE a ja (M₀.mem_edgeSet_graph' _)
    have hqy : qy ∈ {l | N.datum.vertexRel y qy l} := (N.datum.vertexRel y).iseqv.refl qy
    have hYpos : 0 < {l | N.datum.vertexRel y qy l}.ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨qy, hqy⟩
    rcases hsz with ⟨hs1, hs2, hs3⟩ | ⟨hs1, hs2, hs3⟩
    · -- Position II.a
      left
      refine ⟨hl1, fun i ↦ (hes i).symm.trans (hs1 i), ?_, ?_⟩
      · have hYeq : {l | N.datum.vertexRel y qy l} = {l | R j₀ l} :=
          Set.eq_of_subset_of_ncard_le (fun l hl ↦ hYA l hl)
            (by rw [← hszA, ← hs3, hszY]) (Set.toFinite _)
        intro j k hj hk
        have hj' : N.datum.vertexRel y qy j := (Set.ext_iff.mp hYeq j).mpr hj
        have hk' : N.datum.vertexRel y qy k := (Set.ext_iff.mp hYeq k).mpr hk
        exact (N.datum.vertexRel y).iseqv.trans ((N.datum.vertexRel y).iseqv.symm hj') hk'
      · have hcard : {l | N.datum.vertexRel x qx l}.ncard =
            {l | N.limit.edgeRel (f.tree.edgeEquiv a) (f.edgePerm a ja) l}.ncard + 1 := by
          rw [← hszX, hs2, hszEa]
        have hdiff : ({l | N.datum.vertexRel x qx l} \
            {l | N.limit.edgeRel (f.tree.edgeEquiv a) (f.edgePerm a ja) l}).ncard = 1 := by
          rw [Set.ncard_sdiff (fun l hl ↦ hEaX l hl) (Set.toFinite _)]
          omega
        obtain ⟨j₁, hj₁⟩ := Set.ncard_eq_one.mp hdiff
        have hj₁m := Set.ext_iff.mp hj₁ j₁
        simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true] at hj₁m
        have memX : ∀ l, N.datum.vertexRel x qx l ↔
            (N.limit.edgeRel (f.tree.edgeEquiv a) (f.edgePerm a ja) l ∨ l = j₁) := fun l ↦ by
          refine ⟨fun hl ↦ ?_, fun hl ↦ hl.elim (hEaX l) fun h' ↦ h' ▸ hj₁m.1⟩
          by_cases hla : N.limit.edgeRel (f.tree.edgeEquiv a) (f.edgePerm a ja) l
          · exact .inl hla
          · have := Set.ext_iff.mp hj₁ l
            simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff] at this
            exact .inr (this.mp ⟨hl, hla⟩)
        refine ⟨j₁, hXA j₁ hj₁m.1, hj₁m.2, fun j k hj hk ↦ ⟨fun hjk ↦ ?_, fun hjk ↦ ?_⟩⟩
        · by_cases hd : N.datum.graph.IsDanglingVertex ⟨x, Quotient.mk _ j⟩
          · exact .inl (eq_of_vertexRel_of_isDanglingVertex N.datum hdngN hd hjk).symm
          · have hqj := hndx j hj hd
            exact .inr ⟨(memX j).mp hqj, (memX k).mp ((N.datum.vertexRel x).iseqv.trans hqj hjk)⟩
        · rcases hjk with rfl | ⟨hj', hk'⟩
          · exact (N.datum.vertexRel x).iseqv.refl j
          · exact (N.datum.vertexRel x).iseqv.trans
              ((N.datum.vertexRel x).iseqv.symm ((memX j).mpr hj')) ((memX k).mpr hk')
    · -- Position II.b
      right; left
      have hXeq : {l | N.limit.edgeRel (f.tree.edgeEquiv a) (f.edgePerm a ja) l} =
          {l | N.datum.vertexRel x qx l} :=
        Set.eq_of_subset_of_ncard_le (fun l hl ↦ hEaX l hl)
          (by rw [← hszX, hs2, hszEa]) (Set.toFinite _)
      have memX : ∀ l, N.datum.vertexRel x qx l ↔
          N.limit.edgeRel (f.tree.edgeEquiv a) (f.edgePerm a ja) l := fun l ↦
        (Set.ext_iff.mp hXeq l).symm
      refine ⟨hl1, fun i ↦ by rw [← hes i]; exact hs1 i, ?_, ?_⟩
      · intro j k hj hk
        refine ⟨fun hjk ↦ ?_, fun hjk ↦ ?_⟩
        · by_cases hd : N.datum.graph.IsDanglingVertex ⟨x, Quotient.mk _ j⟩
          · exact .inl (eq_of_vertexRel_of_isDanglingVertex N.datum hdngN hd hjk).symm
          · have hqj := hndx j hj hd
            exact .inr ⟨(memX j).mp hqj, (memX k).mp ((N.datum.vertexRel x).iseqv.trans hqj hjk)⟩
        · rcases hjk with rfl | ⟨hj', hk'⟩
          · exact (N.datum.vertexRel x).iseqv.refl j
          · exact (N.datum.vertexRel x).iseqv.trans
              ((N.datum.vertexRel x).iseqv.symm ((memX j).mpr hj')) ((memX k).mpr hk')
      · have hcard : {l | R j₀ l}.ncard = {l | N.datum.vertexRel y qy l}.ncard + 1 := by
          rw [← hszA, ← hs3, hszY]
        have hdiff : ({l | R j₀ l} \ {l | N.datum.vertexRel y qy l}).ncard = 1 := by
          rw [Set.ncard_sdiff (fun l hl ↦ hYA l hl) (Set.toFinite _)]
          omega
        obtain ⟨j₁, hj₁⟩ := Set.ncard_eq_one.mp hdiff
        have hj₁m := Set.ext_iff.mp hj₁ j₁
        simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true] at hj₁m
        have memY : ∀ l, R j₀ l → (N.datum.vertexRel y qy l ↔ l ≠ j₁) := fun l hl ↦ by
          have := Set.ext_iff.mp hj₁ l
          simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff] at this
          refine ⟨fun h₁ h₂ ↦ hj₁m.2 (h₂ ▸ h₁), fun h₁ ↦ ?_⟩
          by_contra h₂
          exact h₁ (this.mp ⟨hl, h₂⟩)
        -- `j₁` lies in `E_a`: else it would be alone over both ends, and `A = {j₁}`
        have hj₁a : N.limit.edgeRel (f.tree.edgeEquiv a) (f.edgePerm a ja) j₁ := by
          by_contra hna
          have hdx : N.datum.graph.IsDanglingVertex ⟨x, Quotient.mk _ j₁⟩ := by
            by_contra hnd
            exact hna ((memX j₁).mp (hndx j₁ hj₁m.1 hnd))
          have hdy : N.datum.graph.IsDanglingVertex ⟨y, Quotient.mk _ j₁⟩ := by
            by_contra hnd
            exact hj₁m.2 (hndy j₁ hj₁m.1 hnd)
          have hone : ∀ l, R j₁ l → l = j₁ := fun l hl ↦ by
            have hl' : (N.datum.vertexRel x ⊔ N.datum.vertexRel y) j₁ l := by
              rw [← hsup]; exact hl
            exact eq_of_sup_of_forall_eq
              (fun k hk ↦ eq_of_vertexRel_of_isDanglingVertex N.datum hdngN hdx hk)
              (fun k hk ↦ eq_of_vertexRel_of_isDanglingVertex N.datum hdngN hdy hk) hl'
          have hsub : {l | R j₀ l} ⊆ {j₁} := fun l hl ↦
            hone l (R.iseqv.trans (R.iseqv.symm hj₁m.1) hl)
          have := Set.ncard_le_ncard hsub (Set.toFinite _)
          rw [Set.ncard_singleton] at this
          omega
        refine ⟨j₁, hj₁m.1, hj₁a, fun h' ↦ hj₁m.2 (hEbY j₁ h'), fun h' ↦ hj₁m.2 (hEcY j₁ h'),
          fun j k hj hk ↦ ⟨fun hjk ↦ ?_, fun hjk ↦ ?_⟩⟩
        · by_cases hd : N.datum.graph.IsDanglingVertex ⟨y, Quotient.mk _ j⟩
          · exact .inl (eq_of_vertexRel_of_isDanglingVertex N.datum hdngN hd hjk).symm
          · have hqj := hndy j hj hd
            exact .inr ⟨(memY j hj).mp hqj,
              (memY k hk).mp ((N.datum.vertexRel y).iseqv.trans hqj hjk)⟩
        · rcases hjk with rfl | ⟨hj', hk'⟩
          · exact (N.datum.vertexRel y).iseqv.refl j
          · exact (N.datum.vertexRel y).iseqv.trans
              ((N.datum.vertexRel y).iseqv.symm ((memY j hj).mpr hj')) ((memY k hk).mpr hk')
  · -- Position I: `B kx` over `x` at `e_a`, `B kb`, `B kc` over `y` at `e_b`, `e_c`
    right; right
    obtain ⟨qx, hBx⟩ := hrep kx x hkx
    obtain ⟨qb, hBb⟩ := hrep kb y hkb
    obtain ⟨qc, hBc⟩ := hrep kc y hkc
    have hXA := hinA kx x qx (.inl rfl) hBx
    have hbA := hinA kb y qb (.inr rfl) hBb
    have hcA := hinA kc y qc (.inr rfl) hBc
    have hEaX := hlift a ja kx x qx hBx hga
    have hEbY := hlift b jb kb y qb hBb hgb
    have hEcY := hlift c jc kc y qc hBc hgc
    have hszEa := hszE a ja (M₀.mem_edgeSet_graph' _)
    have hszEb := hszE b jb (M₀.mem_edgeSet_graph' _)
    have hszEc := hszE c jc (M₀.mem_edgeSet_graph' _)
    -- `E_a = A`, so `∼x` is whole on `A`
    have hEaA : {l | N.limit.edgeRel (f.tree.edgeEquiv a) (f.edgePerm a ja) l} = {l | R j₀ l} :=
      Set.eq_of_subset_of_ncard_le (fun l hl ↦ hXA l (hEaX l hl))
        (by rw [← hszA, ← hszEa, hkA]) (Set.toFinite _)
    have hxA : ∀ l, R j₀ l → N.datum.vertexRel x qx l := fun l hl ↦
      hEaX l ((Set.ext_iff.mp hEaA l).mpr hl)
    -- `B kb = E_b` and `B kc = E_c`
    have hYb : {l | N.limit.edgeRel (f.tree.edgeEquiv b) (f.edgePerm b jb) l} =
        {l | N.datum.vertexRel y qb l} :=
      Set.eq_of_subset_of_ncard_le (fun l hl ↦ hEbY l hl)
        (by rw [← hszB kb y qb hBb, hszb, hszEb]) (Set.toFinite _)
    have hYc : {l | N.limit.edgeRel (f.tree.edgeEquiv c) (f.edgePerm c jc) l} =
        {l | N.datum.vertexRel y qc l} :=
      Set.eq_of_subset_of_ncard_le (fun l hl ↦ hEcY l hl)
        (by rw [← hszB kc y qc hBc, hszc, hszEc]) (Set.toFinite _)
    have memb : ∀ l, N.datum.vertexRel y qb l ↔
        N.limit.edgeRel (f.tree.edgeEquiv b) (f.edgePerm b jb) l := fun l ↦
      (Set.ext_iff.mp hYb l).symm
    have memc : ∀ l, N.datum.vertexRel y qc l ↔
        N.limit.edgeRel (f.tree.edgeEquiv c) (f.edgePerm c jc) l := fun l ↦
      (Set.ext_iff.mp hYc l).symm
    -- the two vertices over `y` are disjoint and fill `A`
    have hdisj : ∀ l, N.datum.vertexRel y qb l → ¬ N.datum.vertexRel y qc l := fun l hb hc ↦
      hbc' (hBi (by
        rw [hBb, hBc]
        exact Subtype.ext (congrArg (Sigma.mk y) (Quotient.sound ((N.datum.vertexRel y).iseqv.trans
          hb ((N.datum.vertexRel y).iseqv.symm hc))))))
    have hunion : {l | N.datum.vertexRel y qb l} ∪ {l | N.datum.vertexRel y qc l} =
        {l | R j₀ l} := by
      refine Set.eq_of_subset_of_ncard_le (Set.union_subset (fun l hl ↦ hbA l hl)
        (fun l hl ↦ hcA l hl)) ?_ (Set.toFinite _)
      rw [Set.ncard_union_eq (Set.disjoint_left.mpr fun l hb hc ↦ hdisj l hb hc)
        (Set.toFinite _) (Set.toFinite _), ← hszB kb y qb hBb, ← hszB kc y qc hBc, hszb, hszc,
        ← hszA, hkA, hka]
    have hpart : ∀ l, R j₀ l → (N.datum.vertexRel y qb l ↔ ¬ N.datum.vertexRel y qc l) :=
      fun l hl ↦ by
        have := (Set.ext_iff.mp hunion l).mpr hl
        exact ⟨hdisj l, fun hc ↦ this.resolve_right hc⟩
    refine ⟨hl2, fun j k hj hk ↦ (N.datum.vertexRel x).iseqv.trans
      ((N.datum.vertexRel x).iseqv.symm (hxA j hj)) (hxA k hk), fun j hj ↦ ?_,
      fun j k hj hk ↦ ⟨fun hjk ↦ ?_, fun hjk ↦ ?_⟩⟩
    · rw [← memb, ← memc]
      exact hpart j hj
    · rw [← memb, ← memb]
      by_cases hjb : N.datum.vertexRel y qb j
      · exact iff_of_true hjb ((N.datum.vertexRel y).iseqv.trans hjb hjk)
      · have hjc := not_not.mp (mt (hpart j hj).mpr hjb)
        exact iff_of_false hjb fun hkb ↦ hdisj k hkb ((N.datum.vertexRel y).iseqv.trans hjc hjk)
    · rw [← memb, ← memb] at hjk
      by_cases hjb : N.datum.vertexRel y qb j
      · exact (N.datum.vertexRel y).iseqv.trans ((N.datum.vertexRel y).iseqv.symm hjb)
          (hjk.mp hjb)
      · have hjc := not_not.mp (mt (hpart j hj).mpr hjb)
        have hkc := not_not.mp (mt (hpart k hk).mpr (mt hjk.mpr hjb))
        exact (N.datum.vertexRel y).iseqv.trans ((N.datum.vertexRel y).iseqv.symm hjc) hkc

/-- DV19, §6.7, Case {w3-r1-nd3-t3}, the structure behind `T3.picture_mem`: for an enumeration
`B`, `e₀` of the fibre of a member at the `r₀ = 1` vertex `A₀` (as in a picture), either the side
is `{φ₀(e₂)}` and one edge of size `|e₄|` joins `B kx` above `x` (at `e₂`) to `B ky` above `y`
(at `e₄`), or the side is `{φ₀(e₄)}` and `B kx` above `x` is at `e₄`, while `e₂`, `e₃` meet
distinct vertices `B k₂`, `B k₃` above `y`, of sizes `|e₂|`, `|e₃|`. The proof is that of
`T3.picture_mem`, with the vertices kept. -/
theorem T3.picture_struct (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 3)
    (e₂ e₃ e₄ : M₀.graph.ndEdges A₀.val) (he : e₂ ≠ e₃ ∧ e₂ ≠ e₄ ∧ e₃ ≠ e₄)
    (ht : M₀.toDTMorphism.edgeMap e₂ = M₀.toDTMorphism.edgeMap e₃ ∧
      M₀.toDTMorphism.edgeMap e₃ ≠ M₀.toDTMorphism.edgeMap e₄)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    {x y : V(N.tree)} (hxy : N.tree.IsLink N.edge.val x.val y.val)
    (hx1 : (N.side f x ∩ W4.edgesAt t u).ncard = 1)
    {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P)
    (B : Fin (P.length + 1) → V(N.datum.graph)) (e₀ : Fin P.length → E(N.datum.graph))
    (hBi : Function.Injective B) (hei : Function.Injective e₀)
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingVertex A.val)
    (her : ∀ z, z ∈ Set.range e₀ ↔ z ∈ N.edgesAboveInto (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingEdge z.val)
    (hlink : ∀ i, N.datum.graph.IsLink (e₀ i).val (B i.castSucc).val (B i.succ).val) :
    (N.side f x ∩ W4.edgesAt t u = {M₀.toDTMorphism.edgeMap e₃} ∧
      ∃ kx ky : Fin (P.length + 1), (B kx).val.1 = x ∧ (B ky).val.1 = y ∧
      N.datum.graph.Inc (N.isLimit.edgeOver (f.toGraphIso.edgeEquiv e₂.val).val) (B kx).val ∧
      N.datum.graph.Inc (N.isLimit.edgeOver (f.toGraphIso.edgeEquiv e₄.val).val) (B ky).val ∧
      ∃ i : Fin P.length, N.datum.graph.Inc (e₀ i).val (B kx).val ∧
        N.datum.edgeIndex (e₀ i) = M₀.edgeIndex e₄.val) ∨
    (N.side f x ∩ W4.edgesAt t u = {M₀.toDTMorphism.edgeMap e₄} ∧
      ∃ kx k₂ k₃ : Fin (P.length + 1), k₂ ≠ k₃ ∧ (B kx).val.1 = x ∧ (B k₂).val.1 = y ∧
      (B k₃).val.1 = y ∧
      N.datum.graph.Inc (N.isLimit.edgeOver (f.toGraphIso.edgeEquiv e₄.val).val) (B kx).val ∧
      N.datum.graph.Inc (N.isLimit.edgeOver (f.toGraphIso.edgeEquiv e₂.val).val) (B k₂).val ∧
      N.datum.graph.Inc (N.isLimit.edgeOver (f.toGraphIso.edgeEquiv e₃.val).val) (B k₃).val ∧
      N.datum.vertexIndex (B k₂) = M₀.edgeIndex e₂.val ∧
      N.datum.vertexIndex (B k₃) = M₀.edgeIndex e₃.val) := by
  classical
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  have hcmN : N.datum.toDTMorphism.IsChangeMinimal := hN.1.2.2.1
  have hdngN := hN.1.2.2.2.1
  have hgN := N.genus_limit hM hg hN f
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
  have : Finite E(N.datum.graph) := by rw [edgeSet_graph]; infer_instance
  set A' := f.toGraphIso.vertexEquiv A₀ with hA'def
  have hA' : N.limit.toDTMorphism.vertexMap A' = contractVertex {N.edge.val} x := by
    rw [N.vertexMap_vertexEquiv, hA₀, N.vertexEquiv_eq_contractVertex h huv hg hcmM hcmN f hxy]
  have hrA' : N.limit.toDTMorphism.r A' = 1 := by rw [f.r_toGraphIso]; exact hr
  have hndA' : N.limit.graph.ndDegree A'.val = 3 := by rw [N.ndDegree_vertexEquiv]; exact hnd
  have hndgA' : ¬ N.limit.graph.IsDanglingVertex A'.val := fun hd ↦ by
    have := ndDegree_eq_zero_of_isDanglingVertex hd
    omega
  have hBfib : ∀ k, (B k).val ∈ V(ndFibre N.limit N.datum A') := fun k ↦ by
    obtain ⟨hc, hd⟩ := (hBr (B k)).mp ⟨k, rfl⟩
    exact ⟨hd, (B k).prop, hc⟩
  have hrB : ∀ k, N.datum.toDTMorphism.r (B k) ≤ 1 := fun k ↦ by
    have h1 : N.datum.toDTMorphism.r (B k) ≤ _ :=
      N.isLimit.r_le_of_contractsTo hxy hgN _ hA' (hBfib k).2.2
    omega
  have hndB : ∀ k, 2 ≤ N.datum.graph.ndDegree (B k).val ∧
      N.datum.graph.ndDegree (B k).val ≤ 3 := fun k ↦ by
    have h1 := ndDegree_le_of_mem_ndFibre N.isLimit hgN _ hndgA' (hBfib k)
    have h2 := two_le_ndDegree_of_not_isDanglingVertex N.datum.connected_graph (B k).prop
      (hBfib k).1
    omega
  -- Lemma 86: at most two edges
  have hlen : P.length ≤ 2 := by
    obtain ⟨-, hE, hrr⟩ := card_edgeSet_ndFibre_le N.isLimit hxy hgN hcmN hdngN _ hA' hndgA'
      (by omega)
    rw [Nat.card_coe_set_eq, hP.ncard_ndFibre.1] at hE
    omega
  -- Lemma 85: at most one vertex of the fibre has `nd = 3`
  have hV : V(ndFibre N.limit N.datum A') = Set.range fun k ↦ (B k).val := by
    ext A
    constructor
    · rintro ⟨hd, hA, hc⟩
      obtain ⟨k, hk⟩ := (hBr ⟨A, hA⟩).mpr ⟨hc, hd⟩
      exact ⟨k, congrArg Subtype.val hk⟩
    · rintro ⟨k, rfl⟩
      exact hBfib k
  have hsum : ∑ k, ((N.datum.graph.ndDegree (B k).val : ℤ) - 2) = 1 := by
    have h85 := ndDegree_eq_finsum N.isLimit hgN A' hndgA'
    rw [hV, finsum_mem_range (fun k k' hkk ↦ hBi (Subtype.ext hkk)),
      finsum_eq_sum_of_fintype, hndA'] at h85
    push_cast at h85
    omega
  have huniq : ∀ k k', N.datum.graph.ndDegree (B k).val = 3 →
      N.datum.graph.ndDegree (B k').val = 3 → k = k' := by
    intro k k' h1 h2
    by_contra hne
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {k, k'})
      (f := fun j ↦ ((N.datum.graph.ndDegree (B j).val : ℤ) - 2))
      fun j _ _ ↦ by have := (hndB j).1; omega
    rw [Finset.sum_pair hne] at hle
    rw [h1, h2] at hle
    push_cast at hle
    omega
  -- the member's edges over `f(ε)`, `ε ∈ Neigh_nd(A₀)`
  set g : M₀.graph.ndEdges A₀.val → E(N.datum.graph) := fun ε ↦
    ⟨N.isLimit.edgeOver (f.toGraphIso.edgeEquiv ε.val).val, N.datum.mem_edgeSet_graph' _⟩
    with hgdef
  have hgsize : ∀ ε : M₀.graph.ndEdges A₀.val, N.datum.edgeIndex (g ε) = M₀.edgeIndex ε.val :=
    fun ε ↦ (N.isLimit.edgeIndex_edgeOver _).trans (f.edgeIndex_toGraphIso ε.val)
  have hginj : Function.Injective g := fun ε ε' h' ↦ Subtype.ext (f.toGraphIso.edgeEquiv.injective
    (Subtype.ext (N.isLimit.edgeOver_injective (congrArg Subtype.val h'))))
  have hgnd : ∀ ε : M₀.graph.ndEdges A₀.val, ¬ N.datum.graph.IsDanglingEdge (g ε).val :=
    fun ε hd ↦ ε.prop.2 ((f.toGraphIso.isDanglingEdge_edgeEquiv_iff M₀.connected_graph ε.val).mp
      ((N.isLimit.isDanglingEdge_edgeOver_iff hgN _).mp hd))
  have hgt : ∀ ε, (g ε).val.1 ≠ N.edge := fun ε h' ↦ (f.tree.edgeEquiv ε.val.val.1).prop.2
    (Set.mem_singleton_iff.mpr (congrArg Subtype.val h'))
  have he₀t : ∀ i, (e₀ i).val.1 = N.edge := fun i ↦ ((her (e₀ i)).mp ⟨i, rfl⟩).1.1
  have hnd0 : ∀ i, ¬ N.datum.graph.IsDanglingEdge (e₀ i).val := fun i ↦ ((her (e₀ i)).mp ⟨i, rfl⟩).2
  have hne0g : ∀ i ε, e₀ i ≠ g ε := fun i ε h' ↦ hgt ε (h' ▸ he₀t i)
  have hover : ∀ ε : M₀.graph.ndEdges A₀.val, ∃ k : Fin (P.length + 1),
      N.datum.graph.Inc (g ε).val (B k).val := by
    intro ε
    have hinc' : N.limit.graph.Inc (f.toGraphIso.edgeEquiv ε.val).val A'.val :=
      (f.toGraphIso.map_inc_iff ε.val A₀).mpr ε.prop.1
    obtain ⟨C, hC, hCinc⟩ := N.isLimit.exists_inc_edgeOver hinc'
    have hmemE : (g ε).val ∈ E(N.datum.graph.deleteDangling) := by
      rw [edgeSet_deleteDangling]; exact ⟨hCinc.edge_mem, hgnd ε⟩
    obtain ⟨k, hk⟩ : C ∈ Set.range B :=
      (hBr C).mpr ⟨hC, not_isDanglingVertex_of_inc hmemE hCinc⟩
    exact ⟨k, hk ▸ hCinc⟩
  -- sides
  have hside : ∀ (ε : M₀.graph.ndEdges A₀.val) (k : Fin (P.length + 1)),
      N.datum.graph.Inc (g ε).val (B k).val → M₀.toDTMorphism.edgeMap ε ∈ N.side f (B k).val.1 :=
    fun ε k hk ↦ (N.datum.graph_inc.mp hk).1
  have hat : ∀ ε : M₀.graph.ndEdges A₀.val, M₀.toDTMorphism.edgeMap ε ∈ W4.edgesAt t u := by
    intro ε
    have := M₀.toDTMorphism.map_inc ε.prop.1
    rw [hA₀] at this
    exact this
  have hxy' : ∀ k : Fin (P.length + 1), (B k).val.1 = x ∨ (B k).val.1 = y := fun k ↦
    IsLimit.fst_eq_or_eq_of_contractsTo hxy hA' ((hBr (B k)).mp ⟨k, rfl⟩).1
  have hxney : x ≠ y := fun h' ↦ hxy.ne (congrArg Subtype.val h')
  have hnotx : ∀ (ε : M₀.graph.ndEdges A₀.val) (k : Fin (P.length + 1)),
      N.datum.graph.Inc (g ε).val (B k).val → (B k).val.1 = y →
      M₀.toDTMorphism.edgeMap ε ∉ N.side f x := fun ε k hk hky ↦
    (N.mem_side_iff_not_mem_side h huv hg hcmM hcmN f hxy (hat ε)).mp (hky ▸ hside ε k hk)
  have hsidex : ∀ (ε : M₀.graph.ndEdges A₀.val) (k : Fin (P.length + 1)),
      N.datum.graph.Inc (g ε).val (B k).val → (B k).val.1 = x →
      N.side f x ∩ W4.edgesAt t u = {M₀.toDTMorphism.edgeMap ε} := by
    intro ε k hk hkx
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hx1
    have hmem : M₀.toDTMorphism.edgeMap ε ∈ N.side f x ∩ W4.edgesAt t u :=
      ⟨hkx ▸ hside ε k hk, hat ε⟩
    rw [ha] at hmem ⊢
    rw [Set.mem_singleton_iff.mp hmem]
  -- `r = 0` above `y`; injectivity at vertices above `y` and at vertices with `nd = 2`
  have hry : ∀ k : Fin (P.length + 1), (B k).val.1 = y → N.datum.toDTMorphism.r (B k) = 0 :=
    fun k hk ↦ r_eq_zero_of_fst_eq h huv hcmM hg hw N hcmN f hxy hx1 hk
  have hinj : ∀ k, ((B k).val.1 = y ∨ N.datum.graph.ndDegree (B k).val = 2) →
      Set.InjOn N.datum.toDTMorphism.edgeMap (N.datum.graph.ndEdges (B k).val) := by
    intro k hk
    have h23 := hndB k
    rcases hk with hky | h2
    · have hr0 := hry k hky
      rcases (show N.datum.graph.ndDegree (B k).val = 2 ∨
          N.datum.graph.ndDegree (B k).val = 3 by omega) with h2 | h3
      · exact (DTMorphism.local_r0_nd2 hcmN hdngN hr0 h2).1
      · exact (DTMorphism.local_r0_nd3 hcmN hdngN hr0 h3).1
    · have := hrB k
      have := N.datum.toDTMorphism.r_nonneg (B k)
      rcases (show N.datum.toDTMorphism.r (B k) = 0 ∨ N.datum.toDTMorphism.r (B k) = 1 by
          omega) with h0 | h1
      · exact (DTMorphism.local_r0_nd2 hcmN hdngN h0 h2).1
      · exact (DTMorphism.local_r1_nd2 hcmN hdngN h1 h2).1
  have hmapg : ∀ ε ε' : M₀.graph.ndEdges A₀.val, M₀.toDTMorphism.edgeMap ε =
      M₀.toDTMorphism.edgeMap ε' →
      N.datum.toDTMorphism.edgeMap (g ε) = N.datum.toDTMorphism.edgeMap (g ε') := by
    intro ε ε' h'
    change ofContractEdge (f.tree.edgeEquiv ε.val.val.1) =
      ofContractEdge (f.tree.edgeEquiv ε'.val.val.1)
    rw [show ε.val.val.1 = ε'.val.val.1 from h']
  have hmap0 : ∀ i i', N.datum.toDTMorphism.edgeMap (e₀ i) =
      N.datum.toDTMorphism.edgeMap (e₀ i') := fun i i' ↦ (he₀t i).trans (he₀t i').symm
  -- counting non-dangling edges at a vertex
  have hc3 : ∀ k (a b c : E(N.datum.graph)), a ∈ N.datum.graph.ndEdges (B k).val →
      b ∈ N.datum.graph.ndEdges (B k).val → c ∈ N.datum.graph.ndEdges (B k).val →
      a ≠ b → a ≠ c → b ≠ c → 3 ≤ N.datum.graph.ndDegree (B k).val := by
    intro k a b c ha hb hc hab hac hbc
    rw [ndDegree_eq_ncard_ndEdges]
    have h3 : ({a, b, c} : Set E(N.datum.graph)) ⊆ N.datum.graph.ndEdges (B k).val := by
      rw [Set.insert_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨ha, hb, hc⟩
    have := Set.ncard_le_ncard h3 (Set.toFinite _)
    rwa [Set.ncard_eq_three.mpr ⟨_, _, _, hab, hac, hbc, rfl⟩] at this
  have hc4 : ∀ k (a b c d' : E(N.datum.graph)), a ∈ N.datum.graph.ndEdges (B k).val →
      b ∈ N.datum.graph.ndEdges (B k).val → c ∈ N.datum.graph.ndEdges (B k).val →
      d' ∈ N.datum.graph.ndEdges (B k).val → a ≠ b → a ≠ c → a ≠ d' → b ≠ c → b ≠ d' →
      c ≠ d' → False := by
    intro k a b c d' ha hb hc hd hab hac had hbc hbd hcd
    have h4 : ({a, b, c, d'} : Set E(N.datum.graph)) ⊆ N.datum.graph.ndEdges (B k).val := by
      rw [Set.insert_subset_iff, Set.insert_subset_iff, Set.insert_subset_iff,
        Set.singleton_subset_iff]
      exact ⟨ha, hb, hc, hd⟩
    have := Set.ncard_le_ncard h4 (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac, had]),
      Set.ncard_eq_three.mpr ⟨_, _, _, hbc, hbd, hcd, rfl⟩, ← ndDegree_eq_ncard_ndEdges] at this
    have := (hndB k).2
    omega
  -- a vertex above `y` with `nd = 2`, at the picture edge `e₀ i` and at `g ε`: size and label
  have hpe : ∀ (i : Fin P.length) (k : Fin (P.length + 1)) (ε : M₀.graph.ndEdges A₀.val),
      (B k).val.1 = y → N.datum.graph.ndDegree (B k).val = 2 →
      N.datum.graph.Inc (e₀ i).val (B k).val → N.datum.graph.Inc (g ε).val (B k).val →
      N.datum.edgeIndex (e₀ i) = M₀.edgeIndex ε.val ∧
        N.datum.vertexIndex (B k) = M₀.edgeIndex ε.val := by
    intro i k ε hky hk2 hi hε
    have hsz := (DTMorphism.local_r0_nd2 hcmN hdngN (hry k hky) hk2).2.2
    rw [← hgsize ε]
    exact ⟨(hsz (e₀ i) ⟨hi, hnd0 i⟩).trans (hsz (g ε) ⟨hε, hgnd ε⟩).symm,
      (hsz (g ε) ⟨hε, hgnd ε⟩).symm⟩
  have hends : ∀ i : Fin P.length, (B i.castSucc).val.1 ≠ (B i.succ).val.1 := by
    intro i h'
    have hl' := (N.datum.graph_isLink.mp (hlink i)).1
    rw [he₀t i, h'] at hl'
    exact hl'.ne rfl
  have hne23 : g e₂ ≠ g e₃ := fun h' ↦ he.1 (hginj h')
  obtain ⟨k2, hk2⟩ := hover e₂
  obtain ⟨k3, hk3⟩ := hover e₃
  obtain ⟨k4, hk4⟩ := hover e₄
  have hφ24 : M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₄ := ht.1 ▸ ht.2
  have hcl : ∀ k (a b : E(N.datum.graph)),
      ((B k).val.1 = y ∨ N.datum.graph.ndDegree (B k).val = 2) →
      a ∈ N.datum.graph.ndEdges (B k).val → b ∈ N.datum.graph.ndEdges (B k).val →
      N.datum.toDTMorphism.edgeMap a = N.datum.toDTMorphism.edgeMap b → a ≠ b → False :=
    fun k a b hk ha hb hab hne ↦ hne (hinj k hk ha hb hab)
  have hin0 : ∀ i k, N.datum.graph.Inc (e₀ i).val (B k).val →
      e₀ i ∈ N.datum.graph.ndEdges (B k).val := fun i k hk ↦ ⟨hk, hnd0 i⟩
  have hing : ∀ ε k, N.datum.graph.Inc (g ε).val (B k).val →
      g ε ∈ N.datum.graph.ndEdges (B k).val := fun ε k hk ↦ ⟨hk, hgnd ε⟩
  -- with one edge `e₀ i`: the two vertices, on different sides
  have hone : P.length = 1 → ∃ i : Fin P.length, (∀ k, k = i.castSucc ∨ k = i.succ) ∧
      ∀ k k', (B k).val.1 = (B k').val.1 → k = k' := by
    intro hl
    refine ⟨⟨0, by omega⟩, fun k ↦ ?_, fun k k' hkk ↦ ?_⟩
    · rcases Nat.lt_or_ge k.val 1 with hk | hk
      · exact .inl (Fin.ext (by rw [Fin.val_castSucc]; change k.val = 0; omega))
      · exact .inr (Fin.ext (by rw [Fin.val_succ]; change k.val = 0 + 1; have := k.isLt; omega))
    · have h01 : ∀ k : Fin (P.length + 1), k.val = 0 ∨ k.val = 1 := fun k ↦ by
        have := k.isLt; omega
      by_contra hne
      have hends0 := hends ⟨0, by omega⟩
      rcases h01 k with h0 | h1 <;> rcases h01 k' with h0' | h1'
      · exact hne (Fin.ext (h0.trans h0'.symm))
      · rw [show k = Fin.castSucc ⟨0, by omega⟩ from Fin.ext h0,
          show k' = Fin.succ ⟨0, by omega⟩ from Fin.ext h1'] at hkk
        exact hends0 hkk
      · rw [show k = Fin.succ ⟨0, by omega⟩ from Fin.ext h1,
          show k' = Fin.castSucc ⟨0, by omega⟩ from Fin.ext h0'] at hkk
        exact hends0 hkk.symm
      · exact hne (Fin.ext (h1.trans h1'.symm))
  -- with two edges `e₀ i₀`, `e₀ i₁`: the middle vertex is above `x`, the ends above `y`
  have htwo : P.length = 2 → ∃ i₀ i₁ : Fin P.length, i₀ ≠ i₁ ∧ i₁.castSucc = i₀.succ ∧
      (∀ k, k = i₀.castSucc ∨ k = i₀.succ ∨ k = i₁.succ) ∧ i₀.castSucc ≠ i₀.succ ∧
      i₀.castSucc ≠ i₁.succ ∧ i₀.succ ≠ i₁.succ ∧ e₀ i₀ ≠ e₀ i₁ ∧
      (B i₀.succ).val.1 = x ∧ (B i₀.castSucc).val.1 = y ∧ (B i₁.succ).val.1 = y := by
    intro hl
    set i₀ : Fin P.length := ⟨0, by omega⟩
    set i₁ : Fin P.length := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := fun h' ↦ absurd (congrArg Fin.val h') (by simp [i₀, i₁])
    have hv1 : i₁.castSucc = i₀.succ := Fin.ext rfl
    have he01 : e₀ i₀ ≠ e₀ i₁ := fun h' ↦ h01 (hei h')
    have hin1 : e₀ i₁ ∈ N.datum.graph.ndEdges (B i₀.succ).val :=
      hin0 i₁ _ (hv1 ▸ (hlink i₁).inc_left)
    have h1x : (B i₀.succ).val.1 = x := (hxy' _).resolve_right fun h1y ↦
      hcl i₀.succ (e₀ i₀) (e₀ i₁) (.inl h1y) (hin0 i₀ _ (hlink i₀).inc_right) hin1
        (hmap0 i₀ i₁) he01
    refine ⟨i₀, i₁, h01, hv1, fun k ↦ ?_, fun h' ↦ absurd (congrArg Fin.val h') (by simp [i₀]),
      fun h' ↦ absurd (congrArg Fin.val h') (by simp [i₀, i₁]),
      fun h' ↦ absurd (congrArg Fin.val h') (by simp [i₀, i₁]), he01, h1x,
      (hxy' _).resolve_left fun h' ↦ hends i₀ (h'.trans h1x.symm),
      (hxy' _).resolve_left fun h' ↦ hends i₁ (by rw [hv1, h1x, h'])⟩
    rcases (show k.val = 0 ∨ k.val = 1 ∨ k.val = 2 by have := k.isLt; omega) with h' | h' | h'
    · exact .inl (Fin.ext h')
    · exact .inr (.inl (Fin.ext h'))
    · exact .inr (.inr (Fin.ext h'))
  rcases hxy' k2 with hk2x | hk2y
  · -- `α = φ₀(e₂) = φ₀(e₃)`: `e₂`, `e₃` above `x`, `e₄` above `y`; one edge, at `e₄`
    left
    have hsx := hsidex e₂ k2 hk2 hk2x
    have hmem2 : M₀.toDTMorphism.edgeMap e₂ ∈ N.side f x := hk2x ▸ hside e₂ k2 hk2
    have hk3x : (B k3).val.1 = x := (hxy' k3).resolve_right fun h3 ↦
      hnotx e₃ k3 hk3 h3 (ht.1 ▸ hmem2)
    have hk4y : (B k4).val.1 = y := (hxy' k4).resolve_left fun h4 ↦
      hφ24 (Set.singleton_eq_singleton_iff.mp ((hsidex e₄ k4 hk4 h4).symm.trans hsx)).symm
    refine ⟨by rw [hsx, ht.1], ?_⟩
    rcases (show P.length = 0 ∨ P.length = 1 ∨ P.length = 2 by omega) with hl | hl | hl
    · exfalso
      have : k2 = k4 := Fin.ext (by have := k2.isLt; have := k4.isLt; omega)
      rw [this] at hk2x
      exact hxney (hk2x.symm.trans hk4y)
    · obtain ⟨i, hk01, hsame⟩ := hone hl
      have hinc0 : ∀ k, N.datum.graph.Inc (e₀ i).val (B k).val := fun k ↦ by
        rcases hk01 k with rfl | rfl
        · exact (hlink i).inc_left
        · exact (hlink i).inc_right
      have h32 : k3 = k2 := hsame k3 k2 (hk3x.trans hk2x.symm)
      have hnd2 : N.datum.graph.ndDegree (B k2).val = 3 := by
        have := hc3 k2 (e₀ i) (g e₂) (g e₃) (hin0 i k2 (hinc0 k2)) (hing e₂ k2 hk2)
          (hing e₃ k2 (h32 ▸ hk3)) (hne0g _ _) (hne0g _ _) hne23
        have := (hndB k2).2
        omega
      have hnd4 : N.datum.graph.ndDegree (B k4).val = 2 := by
        have := hndB k4
        have : N.datum.graph.ndDegree (B k4).val ≠ 3 := fun h3 ↦ by
          have := huniq k4 k2 h3 hnd2
          rw [this] at hk4y
          exact hxney (hk2x.symm.trans hk4y)
        omega
      obtain ⟨hsz, -⟩ := hpe i k4 e₄ hk4y hnd4 (hinc0 k4) hk4
      exact ⟨k2, k4, hk2x, hk4y, hk2, hk4, i, hinc0 k2, hsz⟩
    · exfalso
      obtain ⟨i₀, i₁, h01, hv1, hv, -, -, -, he01, h1x, h0y, h2y⟩ := htwo hl
      have hxv : ∀ k, (B k).val.1 = x → k = i₀.succ := fun k hk ↦ by
        rcases hv k with rfl | rfl | rfl
        · exact absurd (h0y.symm.trans hk) hxney.symm
        · rfl
        · exact absurd (h2y.symm.trans hk) hxney.symm
      have h2 := hxv k2 hk2x
      have h3 := hxv k3 hk3x
      exact hc4 i₀.succ (e₀ i₀) (e₀ i₁) (g e₂) (g e₃) (hin0 i₀ _ (hlink i₀).inc_right)
        (hin0 i₁ _ (hv1 ▸ (hlink i₁).inc_left)) (hing e₂ _ (h2 ▸ hk2)) (hing e₃ _ (h3 ▸ hk3))
        he01 (hne0g _ _) (hne0g _ _) (hne0g _ _) (hne0g _ _) hne23
  · -- `e₂`, `e₃` above `y`, at different vertices: two edges, the middle vertex above `x`
    have hk3y : (B k3).val.1 = y := (hxy' k3).resolve_left fun h3 ↦
      hnotx e₂ k2 hk2 hk2y (by rw [ht.1]; exact h3 ▸ hside e₃ k3 hk3)
    have hk23 : k2 ≠ k3 := fun h' ↦ hcl k2 (g e₂) (g e₃) (.inl hk2y) (hing e₂ k2 hk2)
      (hing e₃ k2 (h' ▸ hk3)) (hmapg e₂ e₃ ht.1) hne23
    rcases (show P.length = 0 ∨ P.length = 1 ∨ P.length = 2 by omega) with hl | hl | hl
    · exact absurd (Fin.ext (by have := k2.isLt; have := k3.isLt; omega)) hk23
    · obtain ⟨i, -, hsame⟩ := hone hl
      exact absurd (hsame k2 k3 (hk2y.trans hk3y.symm)) hk23
    obtain ⟨i₀, i₁, h01, hv1, hv, hv01, hv02, hv12, he01, h1x, h0y, h2y⟩ := htwo hl
    have hin1 : e₀ i₁ ∈ N.datum.graph.ndEdges (B i₀.succ).val :=
      hin0 i₁ _ (hv1 ▸ (hlink i₁).inc_left)
    have hnd1 : N.datum.graph.ndDegree (B i₀.succ).val = 3 := by
      have := hndB i₀.succ
      have : N.datum.graph.ndDegree (B i₀.succ).val ≠ 2 := fun h2 ↦
        hcl i₀.succ (e₀ i₀) (e₀ i₁) (.inr h2) (hin0 i₀ _ (hlink i₀).inc_right) hin1
          (hmap0 i₀ i₁) he01
      omega
    have hnd02 : ∀ k, k ≠ i₀.succ → N.datum.graph.ndDegree (B k).val = 2 := fun k hk ↦ by
      have := hndB k
      have : N.datum.graph.ndDegree (B k).val ≠ 3 := fun h3 ↦ hk (huniq k _ h3 hnd1)
      omega
    have hyv : ∀ k, (B k).val.1 = y → k = i₀.castSucc ∨ k = i₁.succ := fun k hk ↦ by
      rcases hv k with h' | h' | h'
      · exact .inl h'
      · rw [h'] at hk
        exact absurd (h1x.symm.trans hk) hxney
      · exact .inr h'
    have hyne : ∀ k, (B k).val.1 = y → k ≠ i₀.succ := fun k hk h' ↦ by
      rw [h'] at hk
      exact hxney (h1x.symm.trans hk)
    rcases hxy' k4 with hk4x | hk4y
    · -- `α = φ₀(e₄)`: the ends carry `e₂` and `e₃`
      right
      refine ⟨hsidex e₄ k4 hk4 hk4x, ?_⟩
      rcases hyv k2 hk2y with h2 | h2 <;> rcases hyv k3 hk3y with h3 | h3
      · exact absurd (h2.trans h3.symm) hk23
      · obtain ⟨-, hv2⟩ := hpe i₀ i₀.castSucc e₂ h0y (hnd02 _ hv01) (hlink i₀).inc_left
          (h2 ▸ hk2)
        obtain ⟨-, hv3⟩ := hpe i₁ i₁.succ e₃ h2y (hnd02 _ hv12.symm) (hlink i₁).inc_right
          (h3 ▸ hk3)
        exact ⟨k4, k2, k3, hk23, hk4x, hk2y, hk3y, hk4, hk2, hk3, by rw [h2]; exact hv2,
          by rw [h3]; exact hv3⟩
      · obtain ⟨-, hv3⟩ := hpe i₀ i₀.castSucc e₃ h0y (hnd02 _ hv01) (hlink i₀).inc_left
          (h3 ▸ hk3)
        obtain ⟨-, hv2⟩ := hpe i₁ i₁.succ e₂ h2y (hnd02 _ hv12.symm) (hlink i₁).inc_right
          (h2 ▸ hk2)
        exact ⟨k4, k2, k3, hk23, hk4x, hk2y, hk3y, hk4, hk2, hk3, by rw [h2]; exact hv2,
          by rw [h3]; exact hv3⟩
      · exact absurd (h2.trans h3.symm) hk23
    · -- the third edge at `w₀`: `e₄` shares an end with `e₂` or `e₃`, three edges there
      exfalso
      have hfib : ∀ k, (B k).val.1 = y → ∃ i, e₀ i ∈ N.datum.graph.ndEdges (B k).val :=
        fun k hk ↦ by
          rcases hyv k hk with rfl | rfl
          · exact ⟨i₀, hin0 i₀ _ (hlink i₀).inc_left⟩
          · exact ⟨i₁, hin0 i₁ _ (hlink i₁).inc_right⟩
      obtain ⟨i, hi⟩ := hfib k4 hk4y
      have h4 := hnd02 k4 (hyne k4 hk4y)
      have hk : k4 = k2 ∨ k4 = k3 := by
        rcases hyv k4 hk4y with h4' | h4' <;> rcases hyv k2 hk2y with h2 | h2 <;>
          rcases hyv k3 hk3y with h3 | h3
        all_goals first
          | exact absurd (h2.trans h3.symm) hk23
          | exact .inl (h4'.trans h2.symm)
          | exact .inr (h4'.trans h3.symm)
      rcases hk with rfl | rfl
      · have := hc3 k4 (e₀ i) (g e₄) (g e₂) hi (hing e₄ _ hk4) (hing e₂ _ hk2) (hne0g _ _)
          (hne0g _ _) fun h' ↦ he.2.1 (hginj h').symm
        omega
      · have := hc3 k4 (e₀ i) (g e₄) (g e₃) hi (hing e₄ _ hk4) (hing e₃ _ hk3) (hne0g _ _)
          (hne0g _ _) fun h' ↦ he.2.2 (hginj h').symm
        omega

/-- DV19, §6.7, Case {w3-r1-nd2}, the structure behind `Nd2.picture_mem`: for an enumeration `B`,
`e₀` of the fibre of a member at the `r₀ = 1` vertex `A₀` with `nd(A₀) = 2` (directions `e`,
`e'`, `|e| ≤ |e'|`), the picture has one edge `e₀ i` from `B kx` above `x` to `B ky` above `y`;
either the side is `{φ₀(e)}`, `e` meets `B kx`, `e'` meets `B ky` and `|e₀ i| = |e'|`, or the
side is `{φ₀(e')}`, `e'` meets `B kx`, `e` meets `B ky` and `|B ky| = |e|`. The proof is that of
`Nd2.picture_mem`, with the vertices kept. -/
theorem Nd2.picture_struct (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 2)
    (e e' : M₀.graph.ndEdges A₀.val) (hee : e ≠ e')
    (hle : M₀.edgeIndex e.val ≤ M₀.edgeIndex e'.val)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    {x y : V(N.tree)} (hxy : N.tree.IsLink N.edge.val x.val y.val)
    (hx1 : (N.side f x ∩ W4.edgesAt t u).ncard = 1)
    {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P)
    (B : Fin (P.length + 1) → V(N.datum.graph)) (e₀ : Fin P.length → E(N.datum.graph))
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingVertex A.val)
    (her : ∀ z, z ∈ Set.range e₀ ↔ z ∈ N.edgesAboveInto (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingEdge z.val)
    (hlink : ∀ i, N.datum.graph.IsLink (e₀ i).val (B i.castSucc).val (B i.succ).val) :
    (N.side f x ∩ W4.edgesAt t u = {M₀.toDTMorphism.edgeMap e} ∧
      ∃ kx ky : Fin (P.length + 1), (B kx).val.1 = x ∧ (B ky).val.1 = y ∧
      N.datum.graph.Inc (N.isLimit.edgeOver (f.toGraphIso.edgeEquiv e.val).val) (B kx).val ∧
      N.datum.graph.Inc (N.isLimit.edgeOver (f.toGraphIso.edgeEquiv e'.val).val) (B ky).val ∧
      ∃ i : Fin P.length, N.datum.graph.Inc (e₀ i).val (B kx).val ∧
        N.datum.edgeIndex (e₀ i) = M₀.edgeIndex e'.val) ∨
    (N.side f x ∩ W4.edgesAt t u = {M₀.toDTMorphism.edgeMap e'} ∧
      ∃ kx ky : Fin (P.length + 1), (B kx).val.1 = x ∧ (B ky).val.1 = y ∧
      N.datum.graph.Inc (N.isLimit.edgeOver (f.toGraphIso.edgeEquiv e'.val).val) (B kx).val ∧
      N.datum.graph.Inc (N.isLimit.edgeOver (f.toGraphIso.edgeEquiv e.val).val) (B ky).val ∧
      N.datum.vertexIndex (B ky) = M₀.edgeIndex e.val) := by
  -- The fibre above `A₀` is a path of vertices with `nd = 2` and at most one edge (Lemma 86).
  -- Above the end `y` with two edges at `w₀` the vertices have `r = 0` (Prop. 57 (r0-nd2)), so
  -- one vertex of the fibre cannot carry both `e`, `e'` (`|e| ≠ |e'|`, or both on the side of
  -- `x`), and with one edge `e₁` its end above `y` gives `|e₁| = |e_y|`, `h(e₁) = h(e_y)`.
  classical
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  have hcmN : N.datum.toDTMorphism.IsChangeMinimal := hN.1.2.2.1
  have hdngN := hN.1.2.2.2.1
  have hgN := N.genus_limit hM hg hN f
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
  have : Finite E(N.datum.graph) := by rw [edgeSet_graph]; infer_instance
  set A' := f.toGraphIso.vertexEquiv A₀ with hA'def
  have hA' : N.limit.toDTMorphism.vertexMap A' = contractVertex {N.edge.val} x := by
    rw [N.vertexMap_vertexEquiv, hA₀, N.vertexEquiv_eq_contractVertex h huv hg hcmM hcmN f hxy]
  have hrA' : N.limit.toDTMorphism.r A' = 1 := by rw [f.r_toGraphIso]; exact hr
  have hndA' : N.limit.graph.ndDegree A'.val = 2 := by rw [N.ndDegree_vertexEquiv]; exact hnd
  have hndgA' : ¬ N.limit.graph.IsDanglingVertex A'.val := fun hd ↦ by
    have := ndDegree_eq_zero_of_isDanglingVertex hd
    omega
  obtain ⟨hφ, -, hsize⟩ := Nd2.sizes h hM hg A₀ hr hnd e e' hee hle
  have hBfib : ∀ i, (B i).val ∈ V(ndFibre N.limit N.datum A') := fun i ↦ by
    obtain ⟨hc, hd⟩ := (hBr (B i)).mp ⟨i, rfl⟩
    exact ⟨hd, (B i).prop, hc⟩
  have hndB : ∀ i, N.datum.graph.ndDegree (B i).val = 2 := fun i ↦ by
    have h1 := ndDegree_le_of_mem_ndFibre N.isLimit hgN _ hndgA' (hBfib i)
    have h2 := two_le_ndDegree_of_not_isDanglingVertex N.datum.connected_graph (B i).prop
      (hBfib i).1
    omega
  -- (i) at most one edge (Lemma 86: no vertex of the fibre is in case (r1-nd3) or (r2-nd2))
  have hlen : P.length ≤ 1 := by
    obtain ⟨-, hE, -⟩ := card_edgeSet_ndFibre_le N.isLimit hxy hgN hcmN hdngN _ hA' hndgA'
      (by omega)
    have hr0 : {A : V(N.datum.graph) | ContractsTo N.limit N.datum A A' ∧
        ((N.datum.toDTMorphism.r A = 1 ∧ N.datum.graph.ndDegree A.val = 3) ∨
          (N.datum.toDTMorphism.r A = 2 ∧ N.datum.graph.ndDegree A.val = 2))}.ncard = 0 := by
      rw [Set.ncard_eq_zero (Set.toFinite _)]
      refine Set.eq_empty_of_forall_notMem fun A ⟨hA, hcase⟩ ↦ ?_
      have hAd : ¬ N.datum.graph.IsDanglingVertex A.val := fun hd ↦ by
        have := ndDegree_eq_zero_of_isDanglingVertex hd
        omega
      have hAfib : A.val ∈ V(ndFibre N.limit N.datum A') := ⟨hAd, A.prop, hA⟩
      have h1 := ndDegree_le_of_mem_ndFibre N.isLimit hgN _ hndgA' hAfib
      have h2 := N.isLimit.r_le_of_contractsTo hxy hgN _ hA' hA
      omega
    rw [hr0, Nat.card_coe_set_eq, hP.ncard_ndFibre.1] at hE
    omega
  -- the edge of `G^(q)` over `f(ε)`, for `ε ∈ Neigh_nd(A₀)`, and the vertex of the picture at it
  have hover : ∀ ε ∈ M₀.graph.ndEdges A₀.val, ∃ k : Fin (P.length + 1),
      N.datum.graph.Inc (N.isLimit.edgeOver (f.toGraphIso.edgeEquiv ε).val) (B k).val ∧
      ¬ N.datum.graph.IsDanglingEdge (N.isLimit.edgeOver (f.toGraphIso.edgeEquiv ε).val) := by
    intro ε hε
    have hinc' : N.limit.graph.Inc (f.toGraphIso.edgeEquiv ε).val A'.val :=
      (f.toGraphIso.map_inc_iff ε A₀).mpr hε.1
    obtain ⟨C, hC, hCinc⟩ := N.isLimit.exists_inc_edgeOver hinc'
    have hnde : ¬ N.datum.graph.IsDanglingEdge
        (N.isLimit.edgeOver (f.toGraphIso.edgeEquiv ε).val) :=
      fun hd ↦ hε.2 ((f.toGraphIso.isDanglingEdge_edgeEquiv_iff M₀.connected_graph ε).mp
        ((N.isLimit.isDanglingEdge_edgeOver_iff hgN _).mp hd))
    have hmemE : N.isLimit.edgeOver (f.toGraphIso.edgeEquiv ε).val ∈
        E(N.datum.graph.deleteDangling) := by
      rw [edgeSet_deleteDangling]; exact ⟨hCinc.edge_mem, hnde⟩
    obtain ⟨k, hk⟩ : C ∈ Set.range B :=
      (hBr C).mpr ⟨hC, not_isDanglingVertex_of_inc hmemE hCinc⟩
    exact ⟨k, hk ▸ hCinc, hnde⟩
  -- the member's edges over `f(e)`, `f(e')` as edges of `G^(q)`
  set g : M₀.graph.ndEdges A₀.val → E(N.datum.graph) := fun ε ↦
    ⟨N.isLimit.edgeOver (f.toGraphIso.edgeEquiv ε.val).val, N.datum.mem_edgeSet_graph' _⟩
    with hgdef
  have hgsize : ∀ ε : M₀.graph.ndEdges A₀.val, N.datum.edgeIndex (g ε) = M₀.edgeIndex ε.val :=
    fun ε ↦ (N.isLimit.edgeIndex_edgeOver _).trans (f.edgeIndex_toGraphIso ε.val)
  have hgne : g e ≠ g e' := fun h' ↦ hee (Subtype.ext (f.toGraphIso.edgeEquiv.injective
    (Subtype.ext (N.isLimit.edgeOver_injective (congrArg Subtype.val h')))))
  have hgnd : ∀ ε : M₀.graph.ndEdges A₀.val, ¬ N.datum.graph.IsDanglingEdge (g ε).val :=
    fun ε hd ↦ ε.prop.2 ((f.toGraphIso.isDanglingEdge_edgeEquiv_iff M₀.connected_graph ε.val).mp
      ((N.isLimit.isDanglingEdge_edgeOver_iff hgN _).mp hd))
  have hgt : ∀ ε, (g ε).val.1 ≠ N.edge := fun ε h' ↦ (f.tree.edgeEquiv ε.val.val.1).prop.2
    (Set.mem_singleton_iff.mpr (congrArg Subtype.val h'))
  have he₀t : ∀ i, (e₀ i).val.1 = N.edge := fun i ↦ ((her (e₀ i)).mp ⟨i, rfl⟩).1.1
  -- the tree side of the vertex at `g ε`
  have hside : ∀ (ε : M₀.graph.ndEdges A₀.val) (k : Fin (P.length + 1)),
      N.datum.graph.Inc (g ε).val (B k).val → M₀.toDTMorphism.edgeMap ε ∈ N.side f (B k).val.1 :=
    fun ε k hk ↦ (N.datum.graph_inc.mp hk).1
  have hat : ∀ ε : M₀.graph.ndEdges A₀.val, M₀.toDTMorphism.edgeMap ε ∈ W4.edgesAt t u := by
    intro ε
    have := M₀.toDTMorphism.map_inc ε.prop.1
    rw [hA₀] at this
    exact this
  have hxy' : ∀ k : Fin (P.length + 1), (B k).val.1 = x ∨ (B k).val.1 = y := fun k ↦
    IsLimit.fst_eq_or_eq_of_contractsTo hxy hA' ((hBr (B k)).mp ⟨k, rfl⟩).1
  have hnotx : ∀ (ε : M₀.graph.ndEdges A₀.val) (k : Fin (P.length + 1)),
      N.datum.graph.Inc (g ε).val (B k).val → (B k).val.1 = y →
      M₀.toDTMorphism.edgeMap ε ∉ N.side f x := fun ε k hk hky ↦
    (N.mem_side_iff_not_mem_side h huv hg hcmM hcmN f hxy (hat ε)).mp (hky ▸ hside ε k hk)
  -- `r = 0` above `y`
  have hry : ∀ k : Fin (P.length + 1), (B k).val.1 = y → N.datum.toDTMorphism.r (B k) = 0 :=
    fun k hk ↦ r_eq_zero_of_fst_eq h huv hcmM hg hw N hcmN f hxy hx1 hk
  -- the size of an edge of `G^(q)` at a vertex `B k` above `y` is `|B k|`
  have hsz : ∀ (k : Fin (P.length + 1)) (z : E(N.datum.graph)), (B k).val.1 = y →
      N.datum.graph.Inc z.val (B k).val → ¬ N.datum.graph.IsDanglingEdge z.val →
      N.datum.edgeIndex z = N.datum.vertexIndex (B k) := fun k z hky hz hzd ↦
    (DTMorphism.local_r0_nd2 hcmN hdngN (hry k hky) (hndB k)).2.2 z ⟨hz, hzd⟩
  obtain ⟨ke, hke, hnde⟩ := hover e.val e.prop
  obtain ⟨ke', hke', hnde'⟩ := hover e'.val e'.prop
  have hsizeR : (M₀.edgeIndex e'.val : ℕ) ≠ M₀.edgeIndex e.val := by omega
  rcases Nat.lt_or_ge P.length 1 with hl0 | hl1
  · -- no edge: one vertex carries both `e` and `e'`
    exfalso
    have hkk : ke = ke' := Fin.ext (by have := ke.isLt; have := ke'.isLt; omega)
    rw [← hkk] at hke'
    rcases hxy' ke with hkx | hky
    · have h2 : ({M₀.toDTMorphism.edgeMap e, M₀.toDTMorphism.edgeMap e'} :
          Set E(T.contract {t.val})) ⊆ N.side f x ∩ W4.edgesAt t u := by
        rw [Set.insert_subset_iff, Set.singleton_subset_iff]
        exact ⟨⟨hkx ▸ hside e ke hke, hat e⟩, ⟨hkx ▸ hside e' ke hke', hat e'⟩⟩
      have := Set.ncard_le_ncard h2 (Set.toFinite _)
      rw [Set.ncard_pair hφ, hx1] at this
      omega
    · have h1 := hsz ke (g e) hky hke hnde
      have h2 := hsz ke (g e') hky hke' hnde'
      rw [hgsize] at h1 h2
      exact hsizeR (h2.trans h1.symm)
  · -- one edge `e₀ i` from `B i.castSucc` to `B i.succ`
    have hl : P.length = 1 := by omega
    set i : Fin P.length := ⟨0, by omega⟩
    have hk01 : ∀ k : Fin (P.length + 1), k = i.castSucc ∨ k = i.succ := fun k ↦ by
      rcases Nat.lt_or_ge k.val 1 with hk | hk
      · exact .inl (Fin.ext (by rw [Fin.val_castSucc]; change k.val = 0; omega))
      · exact .inr (Fin.ext (by rw [Fin.val_succ]; change k.val = 0 + 1; have := k.isLt; omega))
    have hinc0 : ∀ k : Fin (P.length + 1), N.datum.graph.Inc (e₀ i).val (B k).val := fun k ↦ by
      rcases hk01 k with rfl | rfl
      · exact (hlink i).inc_left
      · exact (hlink i).inc_right
    have hnd0 : ¬ N.datum.graph.IsDanglingEdge (e₀ i).val := ((her (e₀ i)).mp ⟨i, rfl⟩).2
    -- `e` and `e'` meet different vertices
    have hkne : ke ≠ ke' := by
      intro hkk
      rw [← hkk] at hke'
      have h3 : ({e₀ i, g e, g e'} : Set E(N.datum.graph)) ⊆ N.datum.graph.ndEdges (B ke).val := by
        rw [Set.insert_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
        exact ⟨⟨hinc0 ke, hnd0⟩, ⟨hke, hnde⟩, ⟨hke', hnde'⟩⟩
      have hne1 : e₀ i ≠ g e := fun h' ↦ hgt e (h' ▸ he₀t i)
      have hne2 : e₀ i ≠ g e' := fun h' ↦ hgt e' (h' ▸ he₀t i)
      have := Set.ncard_le_ncard h3 (Set.toFinite _)
      rw [Set.ncard_eq_three.mpr ⟨_, _, _, hne1, hne2, hgne, rfl⟩, ← ndDegree_eq_ncard_ndEdges,
        hndB] at this
      omega
    -- the two vertices lie above different ends
    have hends : (B i.castSucc).val.1 ≠ (B i.succ).val.1 := by
      intro h'
      have hl' := (N.datum.graph_isLink.mp (hlink i)).1
      rw [he₀t i, h'] at hl'
      exact hl'.ne rfl
    have hsidex : ∀ (ε : M₀.graph.ndEdges A₀.val) (k : Fin (P.length + 1)),
        N.datum.graph.Inc (g ε).val (B k).val → (B k).val.1 = x →
        N.side f x ∩ W4.edgesAt t u = {M₀.toDTMorphism.edgeMap ε} := by
      intro ε k hk hkx
      obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hx1
      have hmem : M₀.toDTMorphism.edgeMap ε ∈ N.side f x ∩ W4.edgesAt t u :=
        ⟨hkx ▸ hside ε k hk, hat ε⟩
      rw [ha] at hmem ⊢
      rw [Set.mem_singleton_iff.mp hmem]
    have hdiff : (B ke).val.1 ≠ (B ke').val.1 := by
      rcases hk01 ke with h0 | h0 <;> rcases hk01 ke' with h1 | h1
      · exact absurd (h0.trans h1.symm) hkne
      · rw [h0, h1]; exact hends
      · rw [h0, h1]; exact fun h' ↦ hends h'.symm
      · exact absurd (h0.trans h1.symm) hkne
    rcases hxy' ke with hkx | hky
    · have hy2 : (B ke').val.1 = y := (hxy' ke').resolve_left fun h' ↦ hdiff (hkx.trans h'.symm)
      left
      refine ⟨hsidex e ke hke hkx, ke, ke', hkx, hy2, hke, hke', i, hinc0 ke, ?_⟩
      have hsz0 := hsz ke' (e₀ i) hy2 (hinc0 ke') hnd0
      have hszy := hsz ke' (g e') hy2 hke' (hgnd e')
      rw [hgsize] at hszy
      rw [hsz0, ← hszy]
    · have hx2 : (B ke').val.1 = x := (hxy' ke').resolve_right fun h' ↦ hdiff (hky.trans h'.symm)
      right
      refine ⟨hsidex e' ke' hke' hx2, ke', ke, hx2, hky, hke', hke, ?_⟩
      have hszy := hsz ke (g e) hky hke (hgnd e)
      rw [hgsize] at hszy
      exact hszy.symm

/-- DV19, §6.7, Case {w3-r1-nd3-t3} (L3417–3499), the member at `A₀ = [w₀, i₀]` as sets of
sheets: with the directions `e₂`, `e₃` above `s` and `e₄` above `p`, either the side is `{s}` and
`∼x`, `∼y` are whole on `A`, or the side is `{p}`, `∼x` is whole on `A` and `∼y` is `∼s` there. -/
theorem T3.shape (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (i₀ : Fin d) (hr : M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩ = 1)
    (hnd : M₀.graph.ndDegree (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) = 3)
    {s p : E(T.contract {t.val})} {j₂ j₃ j₄ : Fin d}
    (he₂ : (⟨⟨s, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)))
    (he₃ : (⟨⟨s, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)))
    (he₄ : (⟨⟨p, Quotient.mk _ j₄⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)))
    (h23 : (Quotient.mk (M₀.edgeRel s) j₂) ≠ Quotient.mk _ j₃) (hsp : s ≠ p)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    {x y : V(N.tree)} (hxy : N.tree.IsLink N.edge.val x.val y.val)
    (hx1 : (N.side f x ∩ W4.edgesAt t u).ncard = 1)
    {P : LocalPicture M₀ ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩ m} (hP : N.HasPictureVia f _ P)
    {R Rs : Setoid (Fin d)} {j₀ : Fin d}
    (hR : R = N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u)))
    (hj₀ : j₀ = f.vertexPerm (contractVertex {t.val} u) i₀)
    (hRs : Rs = N.limit.edgeRel (f.tree.edgeEquiv s)) :
    (N.side f x ∩ W4.edgesAt t u = {s} ∧
      (∀ j k, R j₀ j → R j₀ k → N.datum.vertexRel x j k) ∧
      (∀ j k, R j₀ j → R j₀ k → N.datum.vertexRel y j k)) ∨
    (N.side f x ∩ W4.edgesAt t u = {p} ∧
      (∀ j k, R j₀ j → R j₀ k → N.datum.vertexRel x j k) ∧
      (∀ j k, R j₀ j → R j₀ k → (N.datum.vertexRel y j k ↔ Rs j k))) := by
  classical
  subst hR hj₀ hRs
  obtain ⟨B, e₀, hBi, hei, hBr, her, hlink, -, hes, -, -⟩ := id hP
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  have hcmN := hN.1.2.2.1
  have hdngN := hN.1.2.2.2.1
  have hfw := N.vertexEquiv_eq_contractVertex h huv hg hcmM hcmN f hxy
  have hsup : N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u)) =
      N.datum.vertexRel x ⊔ N.datum.vertexRel y := by
    rw [hfw, N.isLimit.vertexRel_eq, iSup_contractVertex_eq_sup _ hxy]
  have hlex : ∀ j k, N.datum.vertexRel x j k →
      N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u)) j k := fun j k h' ↦ by
    rw [hsup]; exact le_sup_left (a := N.datum.vertexRel x) h'
  have hley : ∀ j k, N.datum.vertexRel y j k →
      N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u)) j k := fun j k h' ↦ by
    rw [hsup]; exact le_sup_right (b := N.datum.vertexRel y) h'
  set R := N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u)) with hRdef
  set j₀ := f.vertexPerm (contractVertex {t.val} u) i₀
  have hyx : contractVertex {N.edge.val} y = contractVertex {N.edge.val} x :=
    Subtype.ext ((mk_eq_mk_iff_of_isLink hxy).mpr (.inr rfl))
  have hxney : x ≠ y := fun h' ↦ hxy.ne (congrArg Subtype.val h')
  -- the vertices `[z, l]` over the ends that contract to `f(A₀)`
  have hcon : ∀ z : V(N.tree), (z = x ∨ z = y) → ∀ l : Fin d,
      N.limit.ContractsTo N.datum ⟨⟨z, Quotient.mk _ l⟩, N.datum.mem_vertexSet_graph _⟩
        (f.toGraphIso.vertexEquiv ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
          M₀.mem_vertexSet_graph _⟩) ↔ R j₀ l := by
    intro z hz l
    have hz' : contractVertex {N.edge.val} z = f.tree.vertexEquiv (contractVertex {t.val} u) := by
      rcases hz with rfl | rfl
      · exact hfw.symm
      · rw [hyx, hfw]
    have hle : ∀ j k, N.datum.vertexRel z j k → R j k := by
      rcases hz with rfl | rfl
      exacts [hlex, hley]
    constructor
    · rintro ⟨-, h2⟩
      exact R.iseqv.symm (Quotient.exact (h2 l rfl))
    · intro hl
      exact ⟨hz', fun i hi ↦ Quotient.sound
        (R.iseqv.trans (hle _ _ (Quotient.exact hi)) (R.iseqv.symm hl))⟩
  -- a vertex of the picture over an end, by a sheet
  have hrep : ∀ (k : Fin (P.length + 1)) (z : V(N.tree)), (B k).val.1 = z →
      ∃ q, B k = ⟨⟨z, Quotient.mk _ q⟩, N.datum.mem_vertexSet_graph _⟩ := by
    intro k z hkz
    rcases hB : B k with ⟨⟨z', cz⟩, hm⟩
    rw [hB] at hkz
    change z' = z at hkz
    subst hkz
    obtain ⟨q, rfl⟩ := Quotient.exists_rep cz
    exact ⟨q, rfl⟩
  -- its sheets lie in `A`
  have hinA : ∀ (k : Fin (P.length + 1)) (z : V(N.tree)) (q : Fin d), (z = x ∨ z = y) →
      B k = ⟨⟨z, Quotient.mk _ q⟩, N.datum.mem_vertexSet_graph _⟩ →
      ∀ l, N.datum.vertexRel z q l → R j₀ l := by
    intro k z q hz hBk l hl
    have hc := ((hBr (B k)).mp ⟨k, rfl⟩).1
    rw [hBk, hcon z hz q] at hc
    have hle : ∀ j k, N.datum.vertexRel z j k → R j k := by
      rcases hz with rfl | rfl
      exacts [hlex, hley]
    exact R.iseqv.trans hc (hle _ _ hl)
  -- a non-dangling vertex over an end in `A` is a vertex of the picture
  have hpic : ∀ (z : V(N.tree)), (z = x ∨ z = y) → ∀ l, R j₀ l →
      ¬ N.datum.graph.IsDanglingVertex ⟨z, Quotient.mk _ l⟩ →
      ∃ k, B k = ⟨⟨z, Quotient.mk _ l⟩, N.datum.mem_vertexSet_graph _⟩ := fun z hz l hl hnd ↦
    (hBr _).mpr ⟨(hcon z hz l).mpr hl, hnd⟩
  have hmk : ∀ {k : Fin (P.length + 1)} {z : V(N.tree)} {q l : Fin d},
      B k = ⟨⟨z, Quotient.mk _ q⟩, N.datum.mem_vertexSet_graph _⟩ →
      B k = ⟨⟨z, Quotient.mk _ l⟩, N.datum.mem_vertexSet_graph _⟩ → N.datum.vertexRel z q l := by
    intro k z q l h₁ h₂
    have h' := congrArg Subtype.val (h₁.symm.trans h₂)
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h'
    exact Quotient.exact h'
  -- the lifted directions lie in the vertices they meet
  have hlift : ∀ (s : E(T.contract {t.val})) (js : Fin d) (k : Fin (P.length + 1))
      (z : V(N.tree)) (q : Fin d),
      B k = ⟨⟨z, Quotient.mk _ q⟩, N.datum.mem_vertexSet_graph _⟩ →
      N.datum.graph.Inc ⟨ofContractEdge (f.tree.edgeEquiv s), Quotient.mk _ (f.edgePerm s js)⟩
        (B k).val →
      ∀ l, N.limit.edgeRel (f.tree.edgeEquiv s) (f.edgePerm s js) l → N.datum.vertexRel z q l := by
    intro s js k z q hBk hinc l hl
    rw [hBk] at hinc
    rw [N.isLimit.edgeRel_eq] at hl
    exact vertexRel_of_inc_mk hinc hl
  -- the sizes
  have hszA : M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩ = {l | R j₀ l}.ncard := by
    rw [← f.vertexIndex_toGraphIso]
    exact vertexIndex_mk _ _ _ _
  have hszE : ∀ (s : E(T.contract {t.val})) (js : Fin d)
      (hs : (⟨s, Quotient.mk _ js⟩ : Σ e : E(T.contract {t.val}), Quotient (M₀.edgeRel e)) ∈
        E(M₀.graph)),
      M₀.edgeIndex ⟨_, hs⟩ =
        {l | N.limit.edgeRel (f.tree.edgeEquiv s) (f.edgePerm s js) l}.ncard := by
    intro s js hs
    rw [← f.edgeIndex_toGraphIso]
    exact edgeIndex_mk _ _ _
  have hszB : ∀ (k : Fin (P.length + 1)) (z : V(N.tree)) (q : Fin d),
      B k = ⟨⟨z, Quotient.mk _ q⟩, N.datum.mem_vertexSet_graph _⟩ →
      N.datum.vertexIndex (B k) = {l | N.datum.vertexRel z q l}.ncard := by
    intro k z q hBk
    rw [hBk]
    exact vertexIndex_mk _ _ _ _
  -- a set of sheets of `A` of the size of `A` is `A`
  have hfill : ∀ (X : Set (Fin d)), X ⊆ {l | R j₀ l} →
      M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ ≤
        X.ncard → ∀ l, R j₀ l → l ∈ X := fun X hX hc l hl ↦ by
    have := Set.eq_of_subset_of_ncard_le hX (by rw [← hszA]; exact hc) (Set.toFinite _)
    rw [this]; exact hl
  -- an end whose class in `A` holds all of `A` relates any two sheets of `A`
  have hwhole : ∀ (z : V(N.tree)) (q : Fin d), (∀ l, R j₀ l → N.datum.vertexRel z q l) →
      ∀ j k, R j₀ j → R j₀ k → N.datum.vertexRel z j k := fun z q hq j k hj hk ↦
    (N.datum.vertexRel z).iseqv.trans ((N.datum.vertexRel z).iseqv.symm (hq j hj)) (hq k hk)
  have hdngM₀ : M₀.toDTMorphism.DanglingNoGlue :=
    h.danglingNoGlue hg (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.2.1
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  -- the sizes at `A₀`: `|e₄| = |A₀| = |e₂| + |e₃|`
  have hv23 : (⟨⟨s, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ≠
      ⟨⟨s, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ := fun h' ↦ h23 (by
    have h'' := congrArg Subtype.val h'
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h''
    exact h'')
  have hv24 : (⟨⟨s, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ≠
      ⟨⟨p, Quotient.mk _ j₄⟩, M₀.mem_edgeSet_graph' _⟩ := fun h' ↦
    hsp (congrArg (fun e : E(M₀.graph) ↦ e.val.1) h')
  have hv34 : (⟨⟨s, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ≠
      ⟨⟨p, Quotient.mk _ j₄⟩, M₀.mem_edgeSet_graph' _⟩ := fun h' ↦
    hsp (congrArg (fun e : E(M₀.graph) ↦ e.val.1) h')
  have hA3 : M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
      Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) =
      {⟨⟨s, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩,
        ⟨⟨s, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩,
        ⟨⟨p, Quotient.mk _ j₄⟩, M₀.mem_edgeSet_graph' _⟩} := by
    symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro e (rfl | rfl | rfl)
      exacts [he₂, he₃, he₄]
    · rw [← ndDegree_eq_ncard_ndEdges, hnd,
        Set.ncard_eq_three.mpr ⟨_, _, _, hv23, hv24, hv34, rfl⟩]
  have h54 := M₀.toDTMorphism.r_eq_of_ndEdges_eq_triple
    (A := ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩) hdngM₀ hv23
    hv24 hv34 hA3
  have hbal := M₀.toDTMorphism.sum_edgeIndex_le_vertexIndex (t := s)
    (A := ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩)
    (M₀.toDTMorphism.map_inc
      (x := ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩)
      (e := ⟨⟨s, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩) he₂.1)
    {⟨⟨s, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩,
      ⟨⟨s, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩} fun e he ↦ by
      rcases Finset.mem_insert.mp he with rfl | he
      · exact ⟨he₂.1, rfl⟩
      · rw [Finset.mem_singleton.mp he]; exact ⟨he₃.1, rfl⟩
  rw [Finset.sum_pair hv23] at hbal
  have hb4 := M₀.toDTMorphism.edgeIndex_le_vertexIndex
    (A := ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩) he₄.1
  have hEI₀ : M₀.toDTMorphism.edgeIndex = M₀.edgeIndex := rfl
  have hVI₀ : M₀.toDTMorphism.vertexIndex = M₀.vertexIndex := rfl
  rw [hr, hEI₀, hVI₀] at h54
  rw [hEI₀, hVI₀] at hbal hb4
  have hszE₂ := hszE s j₂ (M₀.mem_edgeSet_graph' _)
  have hszE₃ := hszE s j₃ (M₀.mem_edgeSet_graph' _)
  have hszE₄ := hszE p j₄ (M₀.mem_edgeSet_graph' _)
  have hst := T3.picture_struct h huv hM hg hw ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
    M₀.mem_vertexSet_graph _⟩ rfl hr hnd ⟨_, he₂⟩ ⟨_, he₃⟩ ⟨_, he₄⟩
    ⟨fun h' ↦ hv23 (congrArg Subtype.val h'), fun h' ↦ hv24 (congrArg Subtype.val h'),
      fun h' ↦ hv34 (congrArg Subtype.val h')⟩ ⟨rfl, hsp⟩ N hN f hxy hx1 hP B e₀ hBi hei hBr
    her hlink
  rcases hst with ⟨hside, kx, ky, hkx, hky, hg2, hg4, i, he0x, hsz0⟩ |
    ⟨hside, kx, k2, k3, hk23, hkx, hk2, hk3, hg4, hg2, hg3, hv2, hv3⟩
  · -- the side `{s}`: both relations whole on `A`
    left
    dsimp only at hsz0
    obtain ⟨qx, hBx⟩ := hrep kx x hkx
    obtain ⟨qy, hBy⟩ := hrep ky y hky
    have hXA := hinA kx x qx (.inl rfl) hBx
    have hYA := hinA ky y qy (.inr rfl) hBy
    have hE4Y := hlift p j₄ ky y qy hBy hg4
    obtain ⟨p0, hp0⟩ : ∃ p0, e₀ i = ⟨⟨N.edge, Quotient.mk _ p0⟩, N.datum.mem_edgeSet_graph' _⟩ := by
      have h0 := ((her (e₀ i)).mp ⟨i, rfl⟩).1.1
      rcases he : e₀ i with ⟨⟨t', ct⟩, hm⟩
      rw [he] at h0
      change t' = N.edge at h0
      subst h0
      obtain ⟨p0, rfl⟩ := Quotient.exists_rep ct
      exact ⟨p0, rfl⟩
    have hE0X : ∀ l, N.datum.edgeRel N.edge p0 l → N.datum.vertexRel x qx l := fun l hl ↦ by
      have hinc := he0x
      rw [hp0, hBx] at hinc
      exact vertexRel_of_inc_mk hinc hl
    have hsz0' : N.datum.edgeIndex (e₀ i) = {l | N.datum.edgeRel N.edge p0 l}.ncard := by
      rw [hp0]; exact edgeIndex_mk _ _ _
    refine ⟨hside, hwhole x qx fun l hl ↦ hE0X l ?_, hwhole y qy fun l hl ↦ hE4Y l ?_⟩
    · exact hfill {l | N.datum.edgeRel N.edge p0 l} (fun l hl ↦ hXA l (hE0X l hl))
        (by rw [← hsz0', hsz0]; omega) l hl
    · exact hfill _ (fun l hl ↦ hYA l (hE4Y l hl)) (by rw [← hszE₄]; omega) l hl
  · -- the side `{p}`: `∼x` whole, `∼y` is `∼s` on `A`
    right
    dsimp only at hv2 hv3
    obtain ⟨qx, hBx⟩ := hrep kx x hkx
    obtain ⟨q₂, hB₂⟩ := hrep k2 y hk2
    obtain ⟨q₃, hB₃⟩ := hrep k3 y hk3
    have hXA := hinA kx x qx (.inl rfl) hBx
    have h2A := hinA k2 y q₂ (.inr rfl) hB₂
    have h3A := hinA k3 y q₃ (.inr rfl) hB₃
    have hE4X := hlift p j₄ kx x qx hBx hg4
    have hE2Y := hlift s j₂ k2 y q₂ hB₂ hg2
    have hE3Y := hlift s j₃ k3 y q₃ hB₃ hg3
    have hY₂ : {l | N.limit.edgeRel (f.tree.edgeEquiv s) (f.edgePerm s j₂) l} =
        {l | N.datum.vertexRel y q₂ l} :=
      Set.eq_of_subset_of_ncard_le (fun l hl ↦ hE2Y l hl)
        (by rw [← hszB k2 y q₂ hB₂, hv2, hszE₂]) (Set.toFinite _)
    have hY₃ : {l | N.limit.edgeRel (f.tree.edgeEquiv s) (f.edgePerm s j₃) l} =
        {l | N.datum.vertexRel y q₃ l} :=
      Set.eq_of_subset_of_ncard_le (fun l hl ↦ hE3Y l hl)
        (by rw [← hszB k3 y q₃ hB₃, hv3, hszE₃]) (Set.toFinite _)
    have hdisj : ∀ l, N.datum.vertexRel y q₂ l → ¬ N.datum.vertexRel y q₃ l := fun l h₂ h₃ ↦
      hk23 (hBi (by
        rw [hB₂, hB₃]
        exact Subtype.ext (congrArg (Sigma.mk y) (Quotient.sound ((N.datum.vertexRel y).iseqv.trans
          h₂ ((N.datum.vertexRel y).iseqv.symm h₃))))))
    have hunion : {l | N.datum.vertexRel y q₂ l} ∪ {l | N.datum.vertexRel y q₃ l} =
        {l | R j₀ l} := by
      refine Set.eq_of_subset_of_ncard_le (Set.union_subset (fun l hl ↦ h2A l hl)
        (fun l hl ↦ h3A l hl)) ?_ (Set.toFinite _)
      rw [Set.ncard_union_eq (Set.disjoint_left.mpr fun l h₂ h₃ ↦ hdisj l h₂ h₃)
        (Set.toFinite _) (Set.toFinite _), ← hszB k2 y q₂ hB₂, ← hszB k3 y q₃ hB₃, hv2, hv3,
        ← hszA]
      omega
    -- `∼y` on a class `Y_i = E_i`
    have hcls : ∀ (q js : Fin d), {l | N.limit.edgeRel (f.tree.edgeEquiv s) (f.edgePerm s js) l} =
        {l | N.datum.vertexRel y q l} → ∀ j k, N.datum.vertexRel y q j →
        (N.datum.vertexRel y j k ↔ N.limit.edgeRel (f.tree.edgeEquiv s) j k) := by
      intro q js hY j k hj
      have memY : ∀ l, N.datum.vertexRel y q l ↔
          N.limit.edgeRel (f.tree.edgeEquiv s) (f.edgePerm s js) l := fun l ↦
        (Set.ext_iff.mp hY l).symm
      have hjs := (memY j).mp hj
      constructor
      · intro hjk
        exact (N.limit.edgeRel _).iseqv.trans ((N.limit.edgeRel _).iseqv.symm hjs)
          ((memY k).mp ((N.datum.vertexRel y).iseqv.trans hj hjk))
      · intro hjk
        exact (N.datum.vertexRel y).iseqv.trans ((N.datum.vertexRel y).iseqv.symm hj)
          ((memY k).mpr ((N.limit.edgeRel _).iseqv.trans hjs hjk))
    refine ⟨hside, hwhole x qx fun l hl ↦ hE4X l ?_, fun j k hj hk ↦ ?_⟩
    · exact hfill _ (fun l hl ↦ hXA l (hE4X l hl)) (by rw [← hszE₄]; omega) l hl
    · have hj' := (Set.ext_iff.mp hunion j).mpr hj
      rcases hj' with hj₂ | hj₃
      · exact hcls q₂ j₂ hY₂ j k hj₂
      · exact hcls q₃ j₃ hY₃ j k hj₃

/-- DV19, §6.7, Case {w3-r1-nd2} (L3504–3568), the member at `A₀ = [w₀, i₀]` as sets of sheets:
with the directions `e` above `s` and `e'` above `p`, `|e| ≤ |e'|`, either the side is `{s}` and
`∼x`, `∼y` are whole on `A`, or the side is `{p}`, `∼x` is whole on `A` and `∼y` is `∼s` there. -/
theorem Nd2.shape (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (i₀ : Fin d) (hr : M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩ = 1)
    (hnd : M₀.graph.ndDegree (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) = 2)
    {s p : E(T.contract {t.val})} {j j' : Fin d}
    (he : (⟨⟨s, Quotient.mk _ j⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)))
    (he' : (⟨⟨p, Quotient.mk _ j'⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)))
    (hsp : s ≠ p)
    (hle : M₀.edgeIndex ⟨⟨s, Quotient.mk _ j⟩, M₀.mem_edgeSet_graph' _⟩ ≤
      M₀.edgeIndex ⟨⟨p, Quotient.mk _ j'⟩, M₀.mem_edgeSet_graph' _⟩)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    {x y : V(N.tree)} (hxy : N.tree.IsLink N.edge.val x.val y.val)
    (hx1 : (N.side f x ∩ W4.edgesAt t u).ncard = 1)
    {P : LocalPicture M₀ ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩ m} (hP : N.HasPictureVia f _ P)
    {R Rs : Setoid (Fin d)} {j₀ : Fin d}
    (hR : R = N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u)))
    (hj₀ : j₀ = f.vertexPerm (contractVertex {t.val} u) i₀)
    (hRs : Rs = N.limit.edgeRel (f.tree.edgeEquiv s)) :
    (N.side f x ∩ W4.edgesAt t u = {s} ∧
      (∀ j k, R j₀ j → R j₀ k → N.datum.vertexRel x j k) ∧
      (∀ j k, R j₀ j → R j₀ k → N.datum.vertexRel y j k)) ∨
    (N.side f x ∩ W4.edgesAt t u = {p} ∧
      (∀ j k, R j₀ j → R j₀ k → N.datum.vertexRel x j k) ∧
      (∀ j k, R j₀ j → R j₀ k → (N.datum.vertexRel y j k ↔ Rs j k))) := by
  classical
  subst hR hj₀ hRs
  obtain ⟨B, e₀, hBi, hei, hBr, her, hlink, -, hes, -, -⟩ := id hP
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  have hcmN := hN.1.2.2.1
  have hdngN := hN.1.2.2.2.1
  have hfw := N.vertexEquiv_eq_contractVertex h huv hg hcmM hcmN f hxy
  have hsup : N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u)) =
      N.datum.vertexRel x ⊔ N.datum.vertexRel y := by
    rw [hfw, N.isLimit.vertexRel_eq, iSup_contractVertex_eq_sup _ hxy]
  have hlex : ∀ j k, N.datum.vertexRel x j k →
      N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u)) j k := fun j k h' ↦ by
    rw [hsup]; exact le_sup_left (a := N.datum.vertexRel x) h'
  have hley : ∀ j k, N.datum.vertexRel y j k →
      N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u)) j k := fun j k h' ↦ by
    rw [hsup]; exact le_sup_right (b := N.datum.vertexRel y) h'
  set R := N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u)) with hRdef
  set j₀ := f.vertexPerm (contractVertex {t.val} u) i₀
  have hyx : contractVertex {N.edge.val} y = contractVertex {N.edge.val} x :=
    Subtype.ext ((mk_eq_mk_iff_of_isLink hxy).mpr (.inr rfl))
  have hxney : x ≠ y := fun h' ↦ hxy.ne (congrArg Subtype.val h')
  -- the vertices `[z, l]` over the ends that contract to `f(A₀)`
  have hcon : ∀ z : V(N.tree), (z = x ∨ z = y) → ∀ l : Fin d,
      N.limit.ContractsTo N.datum ⟨⟨z, Quotient.mk _ l⟩, N.datum.mem_vertexSet_graph _⟩
        (f.toGraphIso.vertexEquiv ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
          M₀.mem_vertexSet_graph _⟩) ↔ R j₀ l := by
    intro z hz l
    have hz' : contractVertex {N.edge.val} z = f.tree.vertexEquiv (contractVertex {t.val} u) := by
      rcases hz with rfl | rfl
      · exact hfw.symm
      · rw [hyx, hfw]
    have hle : ∀ j k, N.datum.vertexRel z j k → R j k := by
      rcases hz with rfl | rfl
      exacts [hlex, hley]
    constructor
    · rintro ⟨-, h2⟩
      exact R.iseqv.symm (Quotient.exact (h2 l rfl))
    · intro hl
      exact ⟨hz', fun i hi ↦ Quotient.sound
        (R.iseqv.trans (hle _ _ (Quotient.exact hi)) (R.iseqv.symm hl))⟩
  -- a vertex of the picture over an end, by a sheet
  have hrep : ∀ (k : Fin (P.length + 1)) (z : V(N.tree)), (B k).val.1 = z →
      ∃ q, B k = ⟨⟨z, Quotient.mk _ q⟩, N.datum.mem_vertexSet_graph _⟩ := by
    intro k z hkz
    rcases hB : B k with ⟨⟨z', cz⟩, hm⟩
    rw [hB] at hkz
    change z' = z at hkz
    subst hkz
    obtain ⟨q, rfl⟩ := Quotient.exists_rep cz
    exact ⟨q, rfl⟩
  -- its sheets lie in `A`
  have hinA : ∀ (k : Fin (P.length + 1)) (z : V(N.tree)) (q : Fin d), (z = x ∨ z = y) →
      B k = ⟨⟨z, Quotient.mk _ q⟩, N.datum.mem_vertexSet_graph _⟩ →
      ∀ l, N.datum.vertexRel z q l → R j₀ l := by
    intro k z q hz hBk l hl
    have hc := ((hBr (B k)).mp ⟨k, rfl⟩).1
    rw [hBk, hcon z hz q] at hc
    have hle : ∀ j k, N.datum.vertexRel z j k → R j k := by
      rcases hz with rfl | rfl
      exacts [hlex, hley]
    exact R.iseqv.trans hc (hle _ _ hl)
  -- a non-dangling vertex over an end in `A` is a vertex of the picture
  have hpic : ∀ (z : V(N.tree)), (z = x ∨ z = y) → ∀ l, R j₀ l →
      ¬ N.datum.graph.IsDanglingVertex ⟨z, Quotient.mk _ l⟩ →
      ∃ k, B k = ⟨⟨z, Quotient.mk _ l⟩, N.datum.mem_vertexSet_graph _⟩ := fun z hz l hl hnd ↦
    (hBr _).mpr ⟨(hcon z hz l).mpr hl, hnd⟩
  have hmk : ∀ {k : Fin (P.length + 1)} {z : V(N.tree)} {q l : Fin d},
      B k = ⟨⟨z, Quotient.mk _ q⟩, N.datum.mem_vertexSet_graph _⟩ →
      B k = ⟨⟨z, Quotient.mk _ l⟩, N.datum.mem_vertexSet_graph _⟩ → N.datum.vertexRel z q l := by
    intro k z q l h₁ h₂
    have h' := congrArg Subtype.val (h₁.symm.trans h₂)
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h'
    exact Quotient.exact h'
  -- the lifted directions lie in the vertices they meet
  have hlift : ∀ (s : E(T.contract {t.val})) (js : Fin d) (k : Fin (P.length + 1))
      (z : V(N.tree)) (q : Fin d),
      B k = ⟨⟨z, Quotient.mk _ q⟩, N.datum.mem_vertexSet_graph _⟩ →
      N.datum.graph.Inc ⟨ofContractEdge (f.tree.edgeEquiv s), Quotient.mk _ (f.edgePerm s js)⟩
        (B k).val →
      ∀ l, N.limit.edgeRel (f.tree.edgeEquiv s) (f.edgePerm s js) l → N.datum.vertexRel z q l := by
    intro s js k z q hBk hinc l hl
    rw [hBk] at hinc
    rw [N.isLimit.edgeRel_eq] at hl
    exact vertexRel_of_inc_mk hinc hl
  -- the sizes
  have hszA : M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩ = {l | R j₀ l}.ncard := by
    rw [← f.vertexIndex_toGraphIso]
    exact vertexIndex_mk _ _ _ _
  have hszE : ∀ (s : E(T.contract {t.val})) (js : Fin d)
      (hs : (⟨s, Quotient.mk _ js⟩ : Σ e : E(T.contract {t.val}), Quotient (M₀.edgeRel e)) ∈
        E(M₀.graph)),
      M₀.edgeIndex ⟨_, hs⟩ =
        {l | N.limit.edgeRel (f.tree.edgeEquiv s) (f.edgePerm s js) l}.ncard := by
    intro s js hs
    rw [← f.edgeIndex_toGraphIso]
    exact edgeIndex_mk _ _ _
  have hszB : ∀ (k : Fin (P.length + 1)) (z : V(N.tree)) (q : Fin d),
      B k = ⟨⟨z, Quotient.mk _ q⟩, N.datum.mem_vertexSet_graph _⟩ →
      N.datum.vertexIndex (B k) = {l | N.datum.vertexRel z q l}.ncard := by
    intro k z q hBk
    rw [hBk]
    exact vertexIndex_mk _ _ _ _
  -- a set of sheets of `A` of the size of `A` is `A`
  have hfill : ∀ (X : Set (Fin d)), X ⊆ {l | R j₀ l} →
      M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ ≤
        X.ncard → ∀ l, R j₀ l → l ∈ X := fun X hX hc l hl ↦ by
    have := Set.eq_of_subset_of_ncard_le hX (by rw [← hszA]; exact hc) (Set.toFinite _)
    rw [this]; exact hl
  -- an end whose class in `A` holds all of `A` relates any two sheets of `A`
  have hwhole : ∀ (z : V(N.tree)) (q : Fin d), (∀ l, R j₀ l → N.datum.vertexRel z q l) →
      ∀ j k, R j₀ j → R j₀ k → N.datum.vertexRel z j k := fun z q hq j k hj hk ↦
    (N.datum.vertexRel z).iseqv.trans ((N.datum.vertexRel z).iseqv.symm (hq j hj)) (hq k hk)
  have hszE₁ := hszE s j (M₀.mem_edgeSet_graph' _)
  have hszE₂ := hszE p j' (M₀.mem_edgeSet_graph' _)
  have hee : (⟨_, he⟩ : M₀.graph.ndEdges _) ≠ ⟨_, he'⟩ := fun h' ↦
    hsp (congrArg (fun e : M₀.graph.ndEdges _ ↦ e.val.val.1) h')
  obtain ⟨-, hsA, hs1⟩ := Nd2.sizes h hM hg ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
    M₀.mem_vertexSet_graph _⟩ hr hnd ⟨_, he⟩ ⟨_, he'⟩ hee hle
  dsimp only at hsA hs1
  have hst := Nd2.picture_struct h huv hM hg hw ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
    M₀.mem_vertexSet_graph _⟩ rfl hr hnd ⟨_, he⟩ ⟨_, he'⟩ hee hle N hN f hxy hx1 hP B e₀ hBr her
    hlink
  rcases hst with ⟨hside, kx, ky, hkx, hky, hg1, hg2, i, he0x, hsz0⟩ |
    ⟨hside, kx, ky, hkx, hky, hg2, hg1, hvy⟩
  · -- the side `{s}`: both relations whole on `A`
    left
    dsimp only at hsz0
    obtain ⟨qx, hBx⟩ := hrep kx x hkx
    obtain ⟨qy, hBy⟩ := hrep ky y hky
    have hXA := hinA kx x qx (.inl rfl) hBx
    have hYA := hinA ky y qy (.inr rfl) hBy
    have hE2Y := hlift p j' ky y qy hBy hg2
    obtain ⟨p0, hp0⟩ : ∃ p0, e₀ i = ⟨⟨N.edge, Quotient.mk _ p0⟩, N.datum.mem_edgeSet_graph' _⟩ := by
      have h0 := ((her (e₀ i)).mp ⟨i, rfl⟩).1.1
      rcases he : e₀ i with ⟨⟨t', ct⟩, hm⟩
      rw [he] at h0
      change t' = N.edge at h0
      subst h0
      obtain ⟨p0, rfl⟩ := Quotient.exists_rep ct
      exact ⟨p0, rfl⟩
    have hE0X : ∀ l, N.datum.edgeRel N.edge p0 l → N.datum.vertexRel x qx l := fun l hl ↦ by
      have hinc := he0x
      rw [hp0, hBx] at hinc
      exact vertexRel_of_inc_mk hinc hl
    have hsz0' : N.datum.edgeIndex (e₀ i) = {l | N.datum.edgeRel N.edge p0 l}.ncard := by
      rw [hp0]; exact edgeIndex_mk _ _ _
    refine ⟨hside, hwhole x qx fun l hl ↦ hE0X l ?_, hwhole y qy fun l hl ↦ hE2Y l ?_⟩
    · exact hfill {l | N.datum.edgeRel N.edge p0 l} (fun l hl ↦ hXA l (hE0X l hl))
        (by rw [← hsz0', hsz0]; omega) l hl
    · exact hfill _ (fun l hl ↦ hYA l (hE2Y l hl)) (by rw [← hszE₂]; omega) l hl
  · -- the side `{p}`: `∼x` whole, `∼y` is `∼s` on `A`
    right
    dsimp only at hvy
    obtain ⟨qx, hBx⟩ := hrep kx x hkx
    obtain ⟨qy, hBy⟩ := hrep ky y hky
    have hXA := hinA kx x qx (.inl rfl) hBx
    have hYA := hinA ky y qy (.inr rfl) hBy
    have hE2X := hlift p j' kx x qx hBx hg2
    have hE1Y := hlift s j ky y qy hBy hg1
    have hY : {l | N.limit.edgeRel (f.tree.edgeEquiv s) (f.edgePerm s j) l} =
        {l | N.datum.vertexRel y qy l} :=
      Set.eq_of_subset_of_ncard_le (fun l hl ↦ hE1Y l hl)
        (by rw [← hszB ky y qy hBy, hvy, hszE₁]) (Set.toFinite _)
    have memY : ∀ l, N.datum.vertexRel y qy l ↔
        N.limit.edgeRel (f.tree.edgeEquiv s) (f.edgePerm s j) l := fun l ↦
      (Set.ext_iff.mp hY l).symm
    -- the one sheet of `A` off `E_s`
    have hdiff : ({l | R j₀ l} \
        {l | N.limit.edgeRel (f.tree.edgeEquiv s) (f.edgePerm s j) l}).ncard = 1 := by
      rw [Set.ncard_sdiff (fun l hl ↦ hYA l ((memY l).mpr hl)) (Set.toFinite _), ← hszA,
        ← hszE₁]
      omega
    obtain ⟨j₁, hj₁⟩ := Set.ncard_eq_one.mp hdiff
    have hone : ∀ l, R j₀ l → ¬ N.limit.edgeRel (f.tree.edgeEquiv s) (f.edgePerm s j) l →
        l = j₁ := fun l hl hle' ↦ by
      have := Set.ext_iff.mp hj₁ l
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff] at this
      exact this.mp ⟨hl, hle'⟩
    refine ⟨hside, hwhole x qx fun l hl ↦ hE2X l ?_, fun j₂ k hj hk ↦ ?_⟩
    · exact hfill _ (fun l hl ↦ hXA l (hE2X l hl)) (by rw [← hszE₂]; omega) l hl
    · by_cases hjE : N.limit.edgeRel (f.tree.edgeEquiv s) (f.edgePerm s j) j₂
      · have hj := (memY j₂).mpr hjE
        constructor
        · intro hjk
          exact (N.limit.edgeRel _).iseqv.trans ((N.limit.edgeRel _).iseqv.symm hjE)
            ((memY k).mp ((N.datum.vertexRel y).iseqv.trans hj hjk))
        · intro hjk
          exact (N.datum.vertexRel y).iseqv.trans ((N.datum.vertexRel y).iseqv.symm hj)
            ((memY k).mpr ((N.limit.edgeRel _).iseqv.trans hjE hjk))
      · have hj1 := hone j₂ hj hjE
        constructor
        · intro hjk
          have hkE : ¬ N.limit.edgeRel (f.tree.edgeEquiv s) (f.edgePerm s j) k := fun hkE ↦
            hjE ((memY j₂).mp ((N.datum.vertexRel y).iseqv.trans ((memY k).mpr hkE)
              ((N.datum.vertexRel y).iseqv.symm hjk)))
          rw [hj1, hone k hk hkE]
        · intro hjk
          have hkE : ¬ N.limit.edgeRel (f.tree.edgeEquiv s) (f.edgePerm s j) k := fun hkE ↦
            hjE ((N.limit.edgeRel _).iseqv.trans hkE ((N.limit.edgeRel _).iseqv.symm hjk))
          rw [hj1, hone k hk hkE]

end W3

end GluingDatum

end DV19
