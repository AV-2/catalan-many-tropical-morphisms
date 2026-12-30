/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Gluing.Iso
public import DV19.Background.DanglingIso
public import DV19.ForMathlib.Graph.Beyond

/-!
# Composing isomorphisms of gluing datums; relabelling a branch

Two tools for building members of `P*(M₀)` (DV19, §6.7) up to isomorphism.

* `DV19.GluingDatum.Iso.trans`, `DV19.GluingDatum.Iso.symm`: the composite and the inverse of
  isomorphisms of gluing datums (Def. 44).
* `DV19.GluingDatum.relabelBranch`: for an edge `t = wy` of the base tree and a permutation `σ` of
  the sheets that keeps each class of `∼_w`, the gluing datum with the sheets permuted by `σ` over
  every cell beyond `t` (reachable from `y` without `t`, `t` included).
  - It is isomorphic to `M` (`relabelBranchIso`).
  - It keeps the relations at `w` and at the other edges at `w`
    (`relabelBranch_vertexRel_left`, `relabelBranch_edgeRel_of_inc`).
  - It moves the classes of `∼_t` by `σ` (`relabelBranch_edgeRel_self`).

  The paper treats classes as subsets of `[d]` up to such relabellings. For instance, Positions I
  and II.b of Case {w3-r1-nd3-t2} need different overlaps of the classes of the edges at `w₀`.

Not in Mathlib or Tau Ceti (gluing datums are DV19's, Gluing/Basic). Beyond an edge
(`Graph.Beyond`, ForMathlib/Graph/Beyond) is reachability in `T` with the edge deleted; it uses
that every edge of a tree is a bridge (Tau Ceti's `IsForest.isBridge`).
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

namespace Iso

variable {α β α' β' α'' β'' : Type*} {T : Graph α β} {T' : Graph α' β'} {T'' : Graph α'' β''}
  {d : ℕ} {M : GluingDatum T d} {M' : GluingDatum T' d} {M'' : GluingDatum T'' d}

/-- The composite of two isomorphisms of gluing datums. -/
def trans (f : M.Iso M') (g : M'.Iso M'') : M.Iso M'' where
  tree := f.tree.trans g.tree
  vertexPerm v := (f.vertexPerm v).trans (g.vertexPerm (f.tree.vertexEquiv v))
  edgePerm e := (f.edgePerm e).trans (g.edgePerm (f.tree.edgeEquiv e))
  vertexRel_iff v i j := by
    rw [f.vertexRel_iff, g.vertexRel_iff, Graph.Iso.trans_vertexEquiv]
    rfl
  edgeRel_iff e i j := by
    rw [f.edgeRel_iff, g.edgeRel_iff, Graph.Iso.trans_edgeEquiv]
    rfl
  subset_iff v e h i j := by
    rw [f.subset_iff v e h, g.subset_iff _ _ ((f.tree.map_inc_iff e v).mpr h),
      Graph.Iso.trans_vertexEquiv, Graph.Iso.trans_edgeEquiv]
    rfl

/-- The inverse of an isomorphism of gluing datums. -/
def symm (f : M.Iso M') : M'.Iso M where
  tree := f.tree.symm
  vertexPerm v := (f.vertexPerm (f.tree.vertexEquiv.symm v)).symm
  edgePerm e := (f.edgePerm (f.tree.edgeEquiv.symm e)).symm
  vertexRel_iff v i j := by
    rw [Graph.Iso.symm_vertexEquiv, f.vertexRel_iff, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  edgeRel_iff e i j := by
    rw [Graph.Iso.symm_edgeEquiv, f.edgeRel_iff, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  subset_iff v e h i j := by
    have hinc : T.Inc (f.tree.edgeEquiv.symm e).val (f.tree.vertexEquiv.symm v).val := by
      refine (f.tree.map_inc_iff _ _).mp ?_
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact h
    rw [Graph.Iso.symm_vertexEquiv, Graph.Iso.symm_edgeEquiv, f.subset_iff _ _ hinc,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]

@[simp]
theorem symm_tree (f : M.Iso M') : f.symm.tree = f.tree.symm := rfl

/-- The vertex map of a composite isomorphism of gluing datums. -/
theorem graphVertex_trans (f : M.Iso M') (f' : M'.Iso M'')
    (A : Σ v : V(T), Quotient (M.vertexRel v)) :
    (f.trans f').graphVertex A = f'.graphVertex (f.graphVertex A) := by
  obtain ⟨v, a⟩ := A
  obtain ⟨i, rfl⟩ := Quotient.exists_rep a
  have key : ∀ (X Y : V(T'')), X = Y → ∀ a : Fin d,
      (⟨X, Quotient.mk (M''.vertexRel X) a⟩ : Σ v : V(T''), Quotient (M''.vertexRel v)) =
        ⟨Y, Quotient.mk _ a⟩ := by
    rintro X _ rfl a
    rfl
  exact key _ _ (by
    change (f.tree.trans f'.tree).vertexEquiv v = f'.tree.vertexEquiv (f.tree.vertexEquiv v)
    rw [Graph.Iso.trans_vertexEquiv]
    rfl) _

/-- An isomorphism on an edge `[τ, j]`, when it sends `τ` to `τ'` (`graphEdge_mk` with the image
edge named). -/
theorem graphEdge_mk_of_eq (f : M.Iso M') {τ : E(T)} {τ' : E(T')} (h : f.tree.edgeEquiv τ = τ')
    (j : Fin d) : f.graphEdge ⟨τ, Quotient.mk _ j⟩ = ⟨τ', Quotient.mk _ (f.edgePerm τ j)⟩ := by
  subst h
  rfl

/-- An isomorphism on a vertex `[v, i]`, when it sends `v` to `v'` (`graphVertex_mk` with the
image vertex named). -/
theorem graphVertex_mk_of_eq (f : M.Iso M') {v : V(T)} {v' : V(T')} (h : f.tree.vertexEquiv v = v')
    (i : Fin d) :
    f.graphVertex ⟨v, Quotient.mk _ i⟩ = ⟨v', Quotient.mk _ (f.vertexPerm v i)⟩ := by
  subst h
  rfl

end Iso

section Relabel

variable {α β : Type*} {T : Graph α β} {d : ℕ}

open scoped Classical in
/-- The permutation of the sheets over a vertex `x`: `σ` beyond `t`, the identity elsewhere. -/
noncomputable def branchVertexPerm (t : β) (y : α) (σ : Equiv.Perm (Fin d)) (x : V(T)) :
    Equiv.Perm (Fin d) :=
  if Beyond T t y x.val then σ else 1

open scoped Classical in
/-- The permutation of the sheets over an edge `e`: `σ` beyond `t` (`t` included), the identity
elsewhere. -/
noncomputable def branchEdgePerm (t : β) (y : α) (σ : Equiv.Perm (Fin d)) (e : E(T)) :
    Equiv.Perm (Fin d) :=
  if ∃ x : V(T), T.Inc e.val x.val ∧ Beyond T t y x.val then σ else 1

variable {t : E(T)} {w y : V(T)} {σ : Equiv.Perm (Fin d)}

/-- At an incidence other than `t` at `w`, the two permutations agree. -/
theorem branchEdgePerm_eq (hwy : T.IsLink t.val w.val y.val) {e : E(T)}
    {x : V(T)} (h : T.Inc e.val x.val) (hs : ¬ (e = t ∧ x = w)) :
    branchEdgePerm t.val y.val σ e = branchVertexPerm t.val y.val σ x := by
  classical
  unfold branchEdgePerm branchVertexPerm
  by_cases het : e = t
  · subst het
    have hxy : x = y := by
      rcases h.eq_or_eq_of_isLink hwy with h' | h'
      · exact absurd ⟨rfl, Subtype.ext h'⟩ hs
      · exact Subtype.ext h'
    subst hxy
    have hb : Beyond T e.val x.val x.val := beyond_self x.prop
    simp only [hb, ↓reduceIte]
    exact ite_eq_left ⟨x, h, hb⟩
  · obtain ⟨z, hz⟩ := h
    have hiff := beyond_iff_of_isLink (y := y.val) (fun h' ↦ het (Subtype.ext h')) hz
    by_cases hb : Beyond T t.val y.val x.val
    · simp only [hb, ↓reduceIte]
      exact ite_eq_left ⟨x, hz.inc_left, hb⟩
    · simp only [hb, ↓reduceIte]
      refine ite_eq_right ?_
      rintro ⟨x', hx', hb'⟩
      rcases hx'.eq_or_eq_of_isLink hz with h' | h'
      · exact hb (by rw [← h']; exact hb')
      · exact hb (hiff.mpr (by rw [← h']; exact hb'))

/-- Over `t` the permutation is `σ`. -/
theorem branchEdgePerm_self (hwy : T.IsLink t.val w.val y.val) :
    branchEdgePerm t.val y.val σ t = σ := by
  classical
  unfold branchEdgePerm
  exact ite_eq_left ⟨y, hwy.inc_right, beyond_self y.prop⟩

/-- Over `w` the permutation is the identity: `t` is a bridge. -/
theorem branchVertexPerm_left (hT : T.IsTree) (hwy : T.IsLink t.val w.val y.val) :
    branchVertexPerm t.val y.val σ w = 1 := by
  classical
  unfold branchVertexPerm
  exact ite_eq_right (not_beyond_of_isBridge (hT.isForest.isBridge t.prop) hwy)

/-- The number of classes of `r` met by `C` does not change when everything is moved by `π`. -/
theorem ncard_image_mk_comap (r : Setoid (Fin d)) (π : Equiv.Perm (Fin d)) (C : Set (Fin d)) :
    (Quotient.mk (r.comap π.symm) '' (π '' C)).ncard = (Quotient.mk r '' C).ncard := by
  let e : Quotient r ≃ Quotient (r.comap π.symm) :=
    Quotient.congr π fun a b ↦ by simp [Setoid.comap_rel]
  have : Quotient.mk (r.comap π.symm) '' (π '' C) = e '' (Quotient.mk r '' C) := by
    rw [Set.image_image, Set.image_image]
    rfl
  rw [this, Set.ncard_image_of_injective _ e.injective]

/-- As `ncard_image_mk_comap`, for a set that `π` maps onto itself. -/
theorem ncard_image_mk_comap_of_image_eq (r : Setoid (Fin d)) (π : Equiv.Perm (Fin d))
    (C : Set (Fin d)) (h : π '' C = C) :
    (Quotient.mk (r.comap π.symm) '' C).ncard = (Quotient.mk r '' C).ncard := by
  conv_lhs => rw [← h]
  exact ncard_image_mk_comap r π C

variable (M : GluingDatum T d)

/-- DV19, §6.7 (relabelling a limit before regrowing it): `M` with its sheets permuted by `σ` over
every cell beyond the edge `t = wy` (seen from `w`), `t` included. If `σ` keeps each class of
`∼_w`, this is a gluing datum isomorphic to `M` (`relabelBranchIso`); it moves the classes of
`∼_t` inside the classes of `∼_w`, and keeps everything else at `w`. -/
noncomputable def relabelBranch (hwy : T.IsLink t.val w.val y.val)
    (hσ : ∀ i, M.vertexRel w i (σ i)) : GluingDatum T d where
  vertexRel x := (M.vertexRel x).comap (branchVertexPerm t.val y.val σ x).symm
  edgeRel e := (M.edgeRel e).comap (branchEdgePerm t.val y.val σ e).symm
  isTree := M.isTree
  finite_vertexSet := M.finite_vertexSet
  finite_edgeSet := M.finite_edgeSet
  pos := M.pos
  refinement x e h := by
    by_cases hs : e = t ∧ x = w
    · obtain ⟨rfl, rfl⟩ := hs
      rw [branchEdgePerm_self hwy, branchVertexPerm_left M.isTree hwy]
      intro i j hij
      rw [Setoid.comap_rel] at hij
      change M.vertexRel x i j
      have hi := hσ (σ.symm i)
      have hj := hσ (σ.symm j)
      simp only [Equiv.apply_symm_apply] at hi hj
      exact (M.vertexRel x).iseqv.trans ((M.vertexRel x).iseqv.symm hi)
        ((M.vertexRel x).iseqv.trans (M.refinement x e h hij) hj)
    · rw [branchEdgePerm_eq hwy h hs]
      intro i j hij
      simp only [Setoid.comap_rel] at hij ⊢
      exact M.refinement x e h hij
  connectedness := by
    set Rel := GluingStep T (fun x ↦ (M.vertexRel x).comap (branchVertexPerm t.val y.val σ x).symm)
      (fun e ↦ (M.edgeRel e).comap (branchEdgePerm t.val y.val σ e).symm)
    set π : V(T) ⊕ E(T) → Equiv.Perm (Fin d) :=
      Sum.elim (branchVertexPerm t.val y.val σ) (branchEdgePerm t.val y.val σ)
    set Ψ : (V(T) ⊕ E(T)) × Fin d → (V(T) ⊕ E(T)) × Fin d := fun p ↦ (p.1, π p.1 p.2)
    have hΨ : Function.Surjective Ψ := fun p ↦ ⟨(p.1, (π p.1).symm p.2), by simp [Ψ]⟩
    have svv : ∀ (x : V(T)) (i j : Fin d), M.vertexRel x i j →
        Relation.EqvGen Rel (Ψ (.inl x, i)) (Ψ (.inl x, j)) := fun x i j h ↦
      .rel _ _ ⟨rfl, by simpa [π, Setoid.comap_rel] using h⟩
    have stt : ∀ (e : E(T)) (i j : Fin d), M.edgeRel e i j →
        Relation.EqvGen Rel (Ψ (.inr e, i)) (Ψ (.inr e, j)) := fun e i j h ↦
      .rel _ _ ⟨rfl, by simpa [π, Setoid.comap_rel] using h⟩
    have sinc : ∀ (x : V(T)) (e : E(T)) (i : Fin d), T.Inc e.val x.val →
        Relation.EqvGen Rel (Ψ (.inl x, i)) (Ψ (.inr e, i)) := by
      intro x e i h
      by_cases hs : e = t ∧ x = w
      · obtain ⟨rfl, rfl⟩ := hs
        have hΨx : Ψ (.inl x, i) = (.inl x, i) := by
          simp [Ψ, π, branchVertexPerm_left M.isTree hwy]
        have hΨe : Ψ (.inr e, i) = (.inr e, σ i) := by
          simp [Ψ, π, branchEdgePerm_self hwy]
        rw [hΨx, hΨe]
        have h1 : Rel (Sum.inl x, i) (Sum.inl x, σ i) :=
          ⟨rfl, by rw [Setoid.comap_rel, branchVertexPerm_left M.isTree hwy]; exact hσ i⟩
        have h2 : Rel (Sum.inl x, σ i) (Sum.inr e, σ i) := ⟨h, rfl⟩
        exact .trans _ _ _ (.rel _ _ h1) (.rel _ _ h2)
      · have he := branchEdgePerm_eq (σ := σ) hwy h hs
        exact .rel _ _ ⟨h, by simp [π, he]⟩
    have key : ∀ p q, Relation.EqvGen (GluingStep T M.vertexRel M.edgeRel) p q →
        Relation.EqvGen Rel (Ψ p) (Ψ q) := by
      intro p q hpq
      induction hpq with
      | rel a b h =>
        rcases a with ⟨x | e, i⟩ <;> rcases b with ⟨x' | e', j⟩
        · obtain ⟨rfl, h⟩ := h
          exact svv x i j h
        · obtain ⟨h, rfl⟩ := h
          exact sinc x e' i h
        · obtain ⟨h, rfl⟩ := h
          exact .symm _ _ (sinc x' e i h)
        · obtain ⟨rfl, h⟩ := h
          exact stt e i j h
      | refl a => exact .refl _
      | symm a b _ ih => exact .symm _ _ ih
      | trans a b c _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    intro p q
    obtain ⟨p', rfl⟩ := hΨ p
    obtain ⟨q', rfl⟩ := hΨ q
    exact key p' q' (M.connectedness p' q')
  rh x i := by
    classical
    have h := M.rh x ((branchVertexPerm t.val y.val σ x).symm i)
    have hC : {j | ((M.vertexRel x).comap (branchVertexPerm t.val y.val σ x).symm) i j} =
        (branchVertexPerm t.val y.val σ x) ''
          {j | M.vertexRel x ((branchVertexPerm t.val y.val σ x).symm i) j} := by
      ext j
      simp only [Set.mem_ofPred_eq, Setoid.comap_rel, Set.mem_image]
      constructor
      · intro hj
        exact ⟨_, hj, Equiv.apply_symm_apply _ j⟩
      · rintro ⟨k, hk, rfl⟩
        simpa using hk
    rw [hC, Set.ncard_image_of_injective _ (branchVertexPerm t.val y.val σ x).injective]
    convert h using 3
    refine finsum_congr fun e ↦ finsum_congr fun he ↦ ?_
    by_cases hs : e = t ∧ x = w
    · obtain ⟨rfl, rfl⟩ := hs
      have hσC : ∀ i', σ '' {j | M.vertexRel x i' j} = {j | M.vertexRel x i' j} := by
        intro i'
        ext k
        constructor
        · rintro ⟨j, hj, rfl⟩
          exact (M.vertexRel x).iseqv.trans hj (hσ j)
        · intro hk
          refine ⟨σ.symm k, (M.vertexRel x).iseqv.trans hk ?_, Equiv.apply_symm_apply _ k⟩
          have := hσ (σ.symm k)
          rw [Equiv.apply_symm_apply] at this
          exact (M.vertexRel x).iseqv.symm this
      rw [branchVertexPerm_left M.isTree hwy, branchEdgePerm_self hwy]
      simp only [Equiv.Perm.coe_one, Set.image_id]
      exact ncard_image_mk_comap_of_image_eq _ _ _ (hσC _)
    · rw [branchEdgePerm_eq hwy he hs, ncard_image_mk_comap]

variable {M} (hwy : T.IsLink t.val w.val y.val) (hσ : ∀ i, M.vertexRel w i (σ i))

/-- Above `w` the relabelled datum has the relation of `M`. -/
theorem relabelBranch_vertexRel_left : (M.relabelBranch hwy hσ).vertexRel w = M.vertexRel w := by
  ext i j
  change M.vertexRel w ((branchVertexPerm t.val y.val σ w).symm i)
    ((branchVertexPerm t.val y.val σ w).symm j) ↔ _
  rw [branchVertexPerm_left M.isTree hwy]
  rfl

/-- Above `t` the relabelled datum has the relation of `M` moved by `σ`. -/
theorem relabelBranch_edgeRel_self :
    (M.relabelBranch hwy hσ).edgeRel t = (M.edgeRel t).comap σ.symm := by
  ext i j
  change M.edgeRel t ((branchEdgePerm t.val y.val σ t).symm i)
    ((branchEdgePerm t.val y.val σ t).symm j) ↔ _
  rw [branchEdgePerm_self hwy]
  rfl

/-- Above the other edges at `w` the relabelled datum has the relations of `M`. -/
theorem relabelBranch_edgeRel_of_inc {e : E(T)} (he : T.Inc e.val w.val) (het : e ≠ t) :
    (M.relabelBranch hwy hσ).edgeRel e = M.edgeRel e := by
  ext i j
  change M.edgeRel e ((branchEdgePerm t.val y.val σ e).symm i)
    ((branchEdgePerm t.val y.val σ e).symm j) ↔ _
  rw [branchEdgePerm_eq hwy he (fun h' ↦ het h'.1), branchVertexPerm_left M.isTree hwy]
  rfl

/-- The relabelled datum is isomorphic to `M`: the identity of `T`, and the permutations `σ`
beyond `t`. -/
noncomputable def relabelBranchIso : M.Iso (M.relabelBranch hwy hσ) where
  tree := Graph.Iso.refl T
  vertexPerm x := branchVertexPerm t.val y.val σ x
  edgePerm e := branchEdgePerm t.val y.val σ e
  vertexRel_iff x i j := by
    rw [Graph.Iso.refl_vertexEquiv, Equiv.refl_apply]
    change _ ↔ M.vertexRel x ((branchVertexPerm t.val y.val σ x).symm _)
      ((branchVertexPerm t.val y.val σ x).symm _)
    simp only [Equiv.symm_apply_apply]
  edgeRel_iff e i j := by
    rw [Graph.Iso.refl_edgeEquiv, Equiv.refl_apply]
    change _ ↔ M.edgeRel e ((branchEdgePerm t.val y.val σ e).symm _)
      ((branchEdgePerm t.val y.val σ e).symm _)
    simp only [Equiv.symm_apply_apply]
  subset_iff x e h i j := by
    rw [Graph.Iso.refl_vertexEquiv, Graph.Iso.refl_edgeEquiv, Equiv.refl_apply, Equiv.refl_apply]
    change _ ↔ {k | M.edgeRel e ((branchEdgePerm t.val y.val σ e).symm
        (branchEdgePerm t.val y.val σ e j)) ((branchEdgePerm t.val y.val σ e).symm k)} ⊆
      {k | M.vertexRel x ((branchVertexPerm t.val y.val σ x).symm
        (branchVertexPerm t.val y.val σ x i)) ((branchVertexPerm t.val y.val σ x).symm k)}
    simp only [Equiv.symm_apply_apply]
    by_cases hs : e = t ∧ x = w
    · obtain ⟨rfl, rfl⟩ := hs
      rw [branchEdgePerm_self hwy, branchVertexPerm_left M.isTree hwy]
      change _ ↔ {k | M.edgeRel e j (σ.symm k)} ⊆ {k | M.vertexRel x i k}
      constructor
      · intro hsub k hk
        have := hσ (σ.symm k)
        rw [Equiv.apply_symm_apply] at this
        exact (M.vertexRel x).iseqv.trans (hsub hk) this
      · intro hsub k hk
        have h1 : M.vertexRel x i (σ k) :=
          hsub (show M.edgeRel e j (σ.symm (σ k)) by simpa using hk)
        exact (M.vertexRel x).iseqv.trans h1 ((M.vertexRel x).iseqv.symm (hσ k))
    · rw [branchEdgePerm_eq hwy h hs]
      constructor
      · intro hsub k hk
        exact hsub hk
      · intro hsub k hk
        have := hsub (show M.edgeRel e j ((branchVertexPerm t.val y.val σ x).symm
          (branchVertexPerm t.val y.val σ x k)) by simpa using hk)
        simpa using this


/-- `relabelBranchIso` is the identity on the vertices of `T`. -/
@[simp]
theorem relabelBranchIso_tree_vertexEquiv (x : V(T)) :
    (relabelBranchIso hwy hσ).tree.vertexEquiv x = x := by
  change (Graph.Iso.refl T).vertexEquiv x = x
  rw [Graph.Iso.refl_vertexEquiv]
  rfl

/-- `relabelBranchIso` is the identity on the edges of `T`. -/
@[simp]
theorem relabelBranchIso_tree_edgeEquiv (e : E(T)) :
    (relabelBranchIso hwy hσ).tree.edgeEquiv e = e := by
  change (Graph.Iso.refl T).edgeEquiv e = e
  rw [Graph.Iso.refl_edgeEquiv]
  rfl

/-- `relabelBranchIso` moves the sheets above `t` by `σ`. -/
theorem relabelBranchIso_edgePerm_self : (relabelBranchIso hwy hσ).edgePerm t = σ :=
  branchEdgePerm_self hwy

/-- `relabelBranchIso` fixes the sheets above the other edges at `w`. -/
theorem relabelBranchIso_edgePerm_of_inc {e : E(T)} (he : T.Inc e.val w.val) (het : e ≠ t) :
    (relabelBranchIso hwy hσ).edgePerm e = 1 := by
  change branchEdgePerm t.val y.val σ e = 1
  rw [branchEdgePerm_eq hwy he (fun h' ↦ het h'.1), branchVertexPerm_left M.isTree hwy]

/-- `relabelBranchIso` fixes the sheets at `w`. -/
theorem relabelBranchIso_vertexPerm_left : (relabelBranchIso hwy hσ).vertexPerm w = 1 :=
  branchVertexPerm_left M.isTree hwy

/-- `relabelBranchIso` fixes the vertices `[w, i]` of `W/∼`. -/
theorem relabelBranchIso_graphVertex_left (i : Fin d) :
    (relabelBranchIso hwy hσ).graphVertex ⟨w, Quotient.mk _ i⟩ = ⟨w, Quotient.mk _ i⟩ := by
  rw [Iso.graphVertex_mk_of_eq _ (relabelBranchIso_tree_vertexEquiv hwy hσ w),
    relabelBranchIso_vertexPerm_left]
  rfl

/-- `M₀` relabelled beyond every edge `e` at `w` by `σ e` (through the sheets of `∼_w`). -/
theorem exists_relabel_all (M₀ : GluingDatum T d) (w : V(T)) (σ : E(T) → Equiv.Perm (Fin d))
    (hσ : ∀ e i, M₀.vertexRel w i (σ e i)) (s : Finset E(T))
    (hs : ∀ e ∈ s, T.Inc e.val w.val) :
    ∃ (M₁ : GluingDatum T d) (φ : M₀.Iso M₁), (∀ x, φ.tree.vertexEquiv x = x) ∧
      (∀ e, φ.tree.edgeEquiv e = e) ∧ M₁.vertexRel w = M₀.vertexRel w ∧
      (∀ e ∈ s, φ.edgePerm e = σ e ∧ M₁.edgeRel e = (M₀.edgeRel e).comap (σ e).symm) ∧
      (∀ e : E(T), T.Inc e.val w.val → e ∉ s → φ.edgePerm e = 1 ∧
        M₁.edgeRel e = M₀.edgeRel e) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨M₀, Iso.refl M₀, fun _ ↦ rfl, fun _ ↦ rfl, rfl, by simp,
      fun _ _ _ ↦ ⟨rfl, rfl⟩⟩
  | insert e₀ s he₀ ih =>
    obtain ⟨M₁, φ, hφv, hφe, hv₁, hin, hout⟩ := ih fun e he ↦ hs e (Finset.mem_insert_of_mem he)
    have hI : T.Inc e₀.val w.val := hs e₀ (Finset.mem_insert_self _ _)
    obtain ⟨b', hb'⟩ := hI
    have hwy : T.IsLink e₀.val w.val (⟨b', hb'.right_mem⟩ : V(T)).val := hb'
    have hσ₁ : ∀ i, M₁.vertexRel w i (σ e₀ i) := fun i ↦ by rw [hv₁]; exact hσ e₀ i
    set M₂ := M₁.relabelBranch hwy hσ₁ with hM₂
    set ψ : M₁.Iso M₂ := relabelBranchIso hwy hσ₁ with hψ
    have hψv : ∀ x, ψ.tree.vertexEquiv x = x := relabelBranchIso_tree_vertexEquiv hwy hσ₁
    have hψe : ∀ e, ψ.tree.edgeEquiv e = e := relabelBranchIso_tree_edgeEquiv hwy hσ₁
    have hperm : ∀ e, (φ.trans ψ).edgePerm e = (φ.edgePerm e).trans (ψ.edgePerm e) := fun e ↦ by
      change (φ.edgePerm e).trans (ψ.edgePerm (φ.tree.edgeEquiv e)) = _
      rw [hφe]
    refine ⟨M₂, φ.trans ψ, fun x ↦ ?_, fun e ↦ ?_, ?_, ?_, ?_⟩
    · change (φ.tree.trans ψ.tree).vertexEquiv x = x
      simp [hφv, hψv]
    · change (φ.tree.trans ψ.tree).edgeEquiv e = e
      simp [hφe, hψe]
    · rw [hM₂, relabelBranch_vertexRel_left, hv₁]
    · intro e he
      by_cases hee : e = e₀
      · subst hee
        have h0 := hout e (⟨b', hb'⟩ : T.Inc e.val w.val) he₀
        refine ⟨?_, ?_⟩
        · rw [hperm, h0.1, relabelBranchIso_edgePerm_self hwy hσ₁]
          rfl
        · rw [hM₂, relabelBranch_edgeRel_self, h0.2]
      · have hes : e ∈ s := (Finset.mem_insert.mp he).resolve_left hee
        have h1 := hin e hes
        refine ⟨?_, ?_⟩
        · rw [hperm, h1.1, relabelBranchIso_edgePerm_of_inc hwy hσ₁ (hs e he) hee]
          rfl
        · rw [hM₂, relabelBranch_edgeRel_of_inc hwy hσ₁ (hs e he) hee, h1.2]
    · intro e hI he
      have hee : e ≠ e₀ := fun h ↦ he (h ▸ Finset.mem_insert_self _ _)
      have hes : e ∉ s := fun h ↦ he (Finset.mem_insert_of_mem h)
      have h1 := hout e hI hes
      refine ⟨?_, ?_⟩
      · rw [hperm, h1.1, relabelBranchIso_edgePerm_of_inc hwy hσ₁ hI hee]
        rfl
      · rw [hM₂, relabelBranch_edgeRel_of_inc hwy hσ₁ hI hee, h1.2]

end Relabel

end GluingDatum

end DV19

/-! ### Sanity examples -/

namespace DV19

namespace GluingDatum

variable {α β : Type*} {T : Graph α β} {d : ℕ} {M : GluingDatum T d}

/-- Composing the identity with itself. -/
example : M.Iso M := (Iso.refl M).trans (Iso.refl M)

/-- The inverse of the identity is an isomorphism of `M` with itself. -/
example : M.Iso M := (Iso.refl M).symm

/-- Relabelling a branch by the identity keeps the relation at `w`. -/
example {t : E(T)} {w y : V(T)} (hwy : T.IsLink t.val w.val y.val) :
    (M.relabelBranch (σ := 1) hwy fun i ↦ (M.vertexRel w).iseqv.refl i).vertexRel w =
      M.vertexRel w :=
  relabelBranch_vertexRel_left hwy _

end GluingDatum

end DV19
