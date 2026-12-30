/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.Regrow
public import DV19.Gluing.Iso
public import DV19.Background.DanglingIso
public import DV19.ForMathlib.Graph.IsoDegree
public import DV19.Deformation.Limit
public import DV19.Constructions.Balancing

/-!
# Regrowing a gluing datum: the members of `P*(M₀)` on `T_S`

DV19, §6.4 (L2867) and the constructions of §6.7. A member of `P*(M₀)` lives on a tree `T_S`
that contracts to `T₀` (`Graph.regrow`, Constructions/Regrow). Its gluing relations agree with
those of `M₀` away from `w₀`, and above the ends `u`, `v` of the new edge `t₁` and above `t₁`
they are partitions of `[d]` that the paper draws in its figures.

`GluingDatum.regrowDatum` builds the member from these three partitions (`RegrowSetoids`). Its
limit at `t₁` is `M₀`, pulled back to `T_S / t₁ ≅ T₀` (`regrowLimit`, `isLimit_regrowLimit`,
`regrowLimitIso`). This is the common part of the E rows (`members_exist`) of §6.7; design.

Neither Mathlib nor Tau Ceti has gluing data. The pull-back `GluingDatum.comap` along a tree
isomorphism is general; `GluingDatum.Iso` (Def. 44) relates the two.

## Main definitions and results

* `GluingDatum.comap`, `GluingDatum.comapIso`, `GluingDatum.isoComap`: a gluing datum pulled back
  along `T' ≅ T`, and the isomorphisms between them.
* `GluingDatum.RegrowSetoids`: `∼u`, `∼v`, `∼t₁` with refinement, `∼u ⊔ ∼v = ∼w₀` and
  Riemann–Hurwitz at `u`, `v`.
* `GluingDatum.regrowDatum`: the gluing datum on `T_S`.
* `GluingDatum.regrowLimit`, `GluingDatum.isLimit_regrowLimit`, `GluingDatum.regrowLimitIso`: its
  limit at `t₁` is (isomorphic to) `M₀`; `GluingDatum.inPStar_regrowDatum`: a possibly
  full-dimensional regrown member lies in `P*(M₀)`.
* `GluingDatum.regrowEdgeEquivOption`, `GluingDatum.edgeEquivOptionContract`: `E(T_S)` and `E(T)` as
  `Option E(T₀)` (for the tree labels of a member).
* `GluingDatum.finsum_inc_regrow_none`, `.finsum_inc_regrow_some_self`: sums over the edges of
  `T_S` at the new vertices; `GluingDatum.ncard_image_eq_of_iff`, `.card_quotient_eq_add`: class
  counts.
* `GluingDatum.CompatibleMember.regrow`, `.regrow_spec`: a possibly full-dimensional regrown member
  with a compatible labelling (Remark 72) as a member compatible with `L`, in `P*(M₀)`.
* `GluingDatum.isPossiblyFullDim_regrowDatum`: Def. 82 for a regrown member from its genus,
  change-minimality, dangling-no-glue, no-return and `|E(H)|` (the rest comes from `M`).
* `GluingDatum.CompatibleMember.self`: `M` itself as a member, the slot of `M` in the lists of §6.7.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β α' β' : Type*} {T : Graph α β} {T' : Graph α' β'} {d : ℕ}

/-- The gluing datum `M` on `T` pulled back along an isomorphism of trees `τ : T' ≅ T`: the
relation above a cell of `T'` is that of `M` above its image. -/
def comap (M : GluingDatum T d) (τ : T'.Iso T) (hT' : T'.IsTree) : GluingDatum T' d where
  vertexRel v := M.vertexRel (τ.vertexEquiv v)
  edgeRel e := M.edgeRel (τ.edgeEquiv e)
  isTree := hT'
  finite_vertexSet := by
    have : Finite V(T) := M.finite_vertexSet.to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ τ.vertexEquiv.symm)
  finite_edgeSet := by
    have : Finite E(T) := M.finite_edgeSet.to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ τ.edgeEquiv.symm)
  pos := M.pos
  refinement v t h := M.refinement _ _ ((τ.map_inc_iff t v).mpr h)
  connectedness p q := by
    set Ψ : (V(T) ⊕ E(T)) × Fin d → (V(T') ⊕ E(T')) × Fin d :=
      Prod.map (Sum.map τ.vertexEquiv.symm τ.edgeEquiv.symm) id
    set Φ : (V(T') ⊕ E(T')) × Fin d → (V(T) ⊕ E(T)) × Fin d :=
      Prod.map (Sum.map τ.vertexEquiv τ.edgeEquiv) id
    have hΨΦ : ∀ p, Ψ (Φ p) = p := by
      rintro ⟨a | a, i⟩ <;> simp [Ψ, Φ]
    have hstep : ∀ x y, GluingStep T M.vertexRel M.edgeRel x y →
        GluingStep T' (fun v ↦ M.vertexRel (τ.vertexEquiv v))
          (fun e ↦ M.edgeRel (τ.edgeEquiv e)) (Ψ x) (Ψ y) := by
      rintro ⟨a | a, i⟩ ⟨b | b, j⟩ h
      · obtain ⟨rfl, h⟩ := h
        refine ⟨rfl, ?_⟩
        change M.vertexRel (τ.vertexEquiv (τ.vertexEquiv.symm a)) i j
        rwa [Equiv.apply_symm_apply]
      · obtain ⟨h, rfl⟩ := h
        refine ⟨?_, rfl⟩
        have := (τ.map_inc_iff (τ.edgeEquiv.symm b) (τ.vertexEquiv.symm a)).mp
        simp only [Equiv.apply_symm_apply] at this
        exact this h
      · obtain ⟨h, rfl⟩ := h
        refine ⟨?_, rfl⟩
        have := (τ.map_inc_iff (τ.edgeEquiv.symm a) (τ.vertexEquiv.symm b)).mp
        simp only [Equiv.apply_symm_apply] at this
        exact this h
      · obtain ⟨rfl, h⟩ := h
        refine ⟨rfl, ?_⟩
        change M.edgeRel (τ.edgeEquiv (τ.edgeEquiv.symm a)) i j
        rwa [Equiv.apply_symm_apply]
    have key : ∀ x y, Relation.EqvGen (GluingStep T M.vertexRel M.edgeRel) x y →
        Relation.EqvGen (GluingStep T' (fun v ↦ M.vertexRel (τ.vertexEquiv v))
          (fun e ↦ M.edgeRel (τ.edgeEquiv e))) (Ψ x) (Ψ y) := by
      intro x y hxy
      induction hxy with
      | rel x y h => exact .rel _ _ (hstep x y h)
      | refl x => exact .refl _
      | symm x y _ ih => exact .symm _ _ ih
      | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    rw [← hΨΦ p, ← hΨΦ q]
    exact key _ _ (M.connectedness _ _)
  rh v i := by
    classical
    have h := M.rh (τ.vertexEquiv v) i
    rw [Iso.degree_vertexEquiv] at h
    convert h using 4
    rw [← finsum_comp_equiv τ.edgeEquiv]
    refine finsum_congr fun t ↦ ?_
    rw [finsum_eq_if, finsum_eq_if]
    simp only [τ.map_inc_iff]

theorem comap_vertexRel (M : GluingDatum T d) (τ : T'.Iso T) (hT' : T'.IsTree) (v : V(T')) :
    (M.comap τ hT').vertexRel v = M.vertexRel (τ.vertexEquiv v) := rfl

theorem comap_edgeRel (M : GluingDatum T d) (τ : T'.Iso T) (hT' : T'.IsTree) (e : E(T')) :
    (M.comap τ hT').edgeRel e = M.edgeRel (τ.edgeEquiv e) := rfl

/-- The pulled-back gluing datum is isomorphic to `M` through `τ`, with identity permutations. -/
def comapIso (M : GluingDatum T d) (τ : T'.Iso T) (hT' : T'.IsTree) : (M.comap τ hT').Iso M where
  tree := τ
  vertexPerm _ := Equiv.refl _
  edgePerm _ := Equiv.refl _
  vertexRel_iff _ _ _ := Iff.rfl
  edgeRel_iff _ _ _ := Iff.rfl
  subset_iff _ _ _ _ _ := Iff.rfl

/-- `M` is isomorphic to its pull-back along `τ : T' ≅ T`, through `τ⁻¹`, with identity
permutations. -/
def isoComap (M : GluingDatum T d) (τ : T'.Iso T) (hT' : T'.IsTree) : M.Iso (M.comap τ hT') where
  tree := τ.symm
  vertexPerm _ := Equiv.refl _
  edgePerm _ := Equiv.refl _
  vertexRel_iff v i j := by
    change _ ↔ M.vertexRel (τ.vertexEquiv (τ.symm.vertexEquiv v)) i j
    rw [Graph.Iso.symm_vertexEquiv, Equiv.apply_symm_apply]
  edgeRel_iff t i j := by
    change _ ↔ M.edgeRel (τ.edgeEquiv (τ.symm.edgeEquiv t)) i j
    rw [Graph.Iso.symm_edgeEquiv, Equiv.apply_symm_apply]
  subset_iff v t _ i j := by
    change _ ↔ {k | M.edgeRel (τ.edgeEquiv (τ.symm.edgeEquiv t)) j k} ⊆
      {k | M.vertexRel (τ.vertexEquiv (τ.symm.vertexEquiv v)) i k}
    rw [Graph.Iso.symm_vertexEquiv, Graph.Iso.symm_edgeEquiv, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]

section Regrow

variable {α β : Type*} {T₀ : Graph α β} {d : ℕ} (M₀ : GluingDatum T₀ d) (w : α) (S : Set β)

open scoped Classical in
/-- DV19, §6.4. The relations above the vertices of `T_S` (`Graph.regrow`): `∼u` above
`u = some w`, `∼v` above `v = none`, and those of `M₀` above the other vertices. -/
noncomputable def regrowVertexRel (ru rv : Setoid (Fin d)) :
    V(T₀.regrow w S) → Setoid (Fin d)
  | ⟨none, _⟩ => rv
  | ⟨some a, _⟩ => if h : a ∈ V(T₀) ∧ a ≠ w then M₀.vertexRel ⟨a, h.1⟩ else ru

open scoped Classical in
/-- DV19, §6.4. The relations above the edges of `T_S`: `∼t₁` above the new edge `t₁ = none`, and
those of `M₀` above the others. -/
noncomputable def regrowEdgeRel (rt : Setoid (Fin d)) : E(T₀.regrow w S) → Setoid (Fin d)
  | ⟨none, _⟩ => rt
  | ⟨some b, _⟩ => if h : b ∈ E(T₀) then M₀.edgeRel ⟨b, h⟩ else rt

variable {M₀ w S}

@[simp]
theorem regrowVertexRel_none (ru rv : Setoid (Fin d)) (h : none ∈ V(T₀.regrow w S)) :
    regrowVertexRel M₀ w S ru rv ⟨none, h⟩ = rv := rfl

@[simp]
theorem regrowVertexRel_self (ru rv : Setoid (Fin d)) (h : some w ∈ V(T₀.regrow w S)) :
    regrowVertexRel M₀ w S ru rv ⟨some w, h⟩ = ru := by
  simp [regrowVertexRel]

theorem regrowVertexRel_of_ne (ru rv : Setoid (Fin d)) {a : α} (ha : a ∈ V(T₀)) (hne : a ≠ w)
    (h : some a ∈ V(T₀.regrow w S)) :
    regrowVertexRel M₀ w S ru rv ⟨some a, h⟩ = M₀.vertexRel ⟨a, ha⟩ := by
  simp [regrowVertexRel, ha, hne]

@[simp]
theorem regrowEdgeRel_none (rt : Setoid (Fin d)) (h : none ∈ E(T₀.regrow w S)) :
    regrowEdgeRel M₀ w S rt ⟨none, h⟩ = rt := rfl

theorem regrowEdgeRel_some (rt : Setoid (Fin d)) {b : β} (hb : b ∈ E(T₀))
    (h : some b ∈ E(T₀.regrow w S)) :
    regrowEdgeRel M₀ w S rt ⟨some b, h⟩ = M₀.edgeRel ⟨b, hb⟩ := by
  simp [regrowEdgeRel, hb]

variable (M₀ w S) in
/-- DV19, §6.4 (L2867). The gluing relations of a member on `T_S` above the ends `u = some w`,
`v = none` of the new edge `t₁` and above `t₁`, with the conditions that make them, together with
`M₀`'s relations elsewhere, a gluing datum whose limit at `t₁` is `M₀`: `∼t₁` refines `∼u` and
`∼v`, `∼u ⊔ ∼v = ∼w`, the edges of `S` at `w` refine `∼u` and the others `∼v`, and the
Riemann–Hurwitz condition holds at `u` and `v`. -/
structure RegrowSetoids (hw : w ∈ V(T₀)) where
  /-- `∼u`, above `u = some w`. -/
  ru : Setoid (Fin d)
  /-- `∼v`, above `v = none`. -/
  rv : Setoid (Fin d)
  /-- `∼t₁`, above the new edge `t₁ = none`. -/
  rt : Setoid (Fin d)
  rt_le_u : rt ≤ ru
  rt_le_v : rt ≤ rv
  sup_eq : ru ⊔ rv = M₀.vertexRel ⟨w, hw⟩
  le_u : ∀ e : E(T₀), T₀.Inc e.val w → e.val ∈ S → M₀.edgeRel e ≤ ru
  le_v : ∀ e : E(T₀), T₀.Inc e.val w → e.val ∉ S → M₀.edgeRel e ≤ rv
  rh_u : ∀ i, ((∑ᶠ (t : E(T₀.regrow w S)) (_ : (T₀.regrow w S).Inc t.val (some w)),
      (Quotient.mk (regrowEdgeRel M₀ w S rt t) '' {j | ru i j}).ncard : ℕ) : ℤ) - 2 ≥
    ({j | ru i j}.ncard : ℤ) * (((T₀.regrow w S).degree (some w) : ℤ) - 2)
  rh_v : ∀ i, ((∑ᶠ (t : E(T₀.regrow w S)) (_ : (T₀.regrow w S).Inc t.val none),
      (Quotient.mk (regrowEdgeRel M₀ w S rt t) '' {j | rv i j}).ncard : ℕ) : ℤ) - 2 ≥
    ({j | rv i j}.ncard : ℤ) * (((T₀.regrow w S).degree none : ℤ) - 2)

variable {hw : w ∈ V(T₀)}

theorem some_mem_vertexSet_regrow {a : α} : some a ∈ V(T₀.regrow w S) ↔ a ∈ V(T₀) := by
  rw [vertexSet_regrow]
  simp

theorem some_mem_edgeSet_regrow (hw : w ∈ V(T₀)) {b : β} :
    some b ∈ E(T₀.regrow w S) ↔ b ∈ E(T₀) := by
  rw [edgeSet_regrow hw]
  simp

/-- DV19, §6.4 (L2867). The gluing datum on `T_S` with the relations `R` above `u`, `v`, `t₁` and
those of `M₀` elsewhere: the member regrown from `M₀`. -/
noncomputable def regrowDatum (R : RegrowSetoids M₀ w S hw) : GluingDatum (T₀.regrow w S) d where
  vertexRel := regrowVertexRel M₀ w S R.ru R.rv
  edgeRel := regrowEdgeRel M₀ w S R.rt
  isTree := M₀.isTree.regrow hw
  finite_vertexSet := by
    rw [vertexSet_regrow]; exact (M₀.finite_vertexSet.image _).insert none
  finite_edgeSet := by
    rw [edgeSet_regrow hw]; exact (M₀.finite_edgeSet.image _).insert none
  pos := M₀.pos
  refinement := by
    rintro ⟨_ | a, hv⟩ ⟨_ | b, ht⟩ hinc
    · exact R.rt_le_v
    · obtain ⟨hbw, hbS⟩ := regrow_inc_some_none.mp hinc
      rw [regrowEdgeRel_some _ hbw.edge_mem, regrowVertexRel_none]
      exact R.le_v ⟨b, hbw.edge_mem⟩ hbw hbS
    · obtain ⟨-, ha | ha⟩ := regrow_inc_none.mp hinc
      · cases ha
        rw [regrowEdgeRel_none, regrowVertexRel_self]
        exact R.rt_le_u
      · cases ha
    · obtain ⟨hba, hS⟩ := regrow_inc_some_some.mp hinc
      rw [regrowEdgeRel_some _ hba.edge_mem]
      by_cases haw : a = w
      · subst haw
        rw [regrowVertexRel_self]
        exact R.le_u ⟨b, hba.edge_mem⟩ hba (hS rfl)
      · rw [regrowVertexRel_of_ne _ _ hba.vertex_mem haw]
        exact M₀.refinement ⟨a, hba.vertex_mem⟩ ⟨b, hba.edge_mem⟩ hba
  connectedness := by
    set T' := T₀.regrow w S
    set Rel := GluingStep T' (regrowVertexRel M₀ w S R.ru R.rv) (regrowEdgeRel M₀ w S R.rt)
    have hwV : some w ∈ V(T') := some_mem_vertexSet_regrow.mpr hw
    have hnV : none ∈ V(T') := by rw [vertexSet_regrow]; exact Set.mem_insert _ _
    have hnE : none ∈ E(T') := by rw [edgeSet_regrow hw]; exact Set.mem_insert _ _
    have hu : T'.Inc none (some w) := regrow_inc_none.mpr ⟨hw, .inl rfl⟩
    have hv : T'.Inc none none := regrow_inc_none.mpr ⟨hw, .inr rfl⟩
    have svt : ∀ (x : V(T')) (t : E(T')) (i : Fin d), T'.Inc t.val x.val →
        Relation.EqvGen Rel (.inl x, i) (.inr t, i) := fun x t i h ↦ .rel _ _ ⟨h, rfl⟩
    have svv : ∀ (x : V(T')) (i j : Fin d), regrowVertexRel M₀ w S R.ru R.rv x i j →
        Relation.EqvGen Rel (.inl x, i) (.inl x, j) := fun x i j h ↦ .rel _ _ ⟨rfl, h⟩
    have stt : ∀ (t : E(T')) (i j : Fin d), regrowEdgeRel M₀ w S R.rt t i j →
        Relation.EqvGen Rel (.inr t, i) (.inr t, j) := fun t i j h ↦ .rel _ _ ⟨rfl, h⟩
    -- `u` and `v` are joined through `t₁`
    have cross : ∀ i, Relation.EqvGen Rel (.inl ⟨some w, hwV⟩, i) (.inl ⟨none, hnV⟩, i) :=
      fun i ↦ .trans _ _ _ (svt ⟨some w, hwV⟩ ⟨none, hnE⟩ i hu)
        (.symm _ _ (svt ⟨none, hnV⟩ ⟨none, hnE⟩ i hv))
    have hsup : ∀ i j, (R.ru ⊔ R.rv) i j →
        Relation.EqvGen Rel (.inl ⟨some w, hwV⟩, i) (.inl ⟨some w, hwV⟩, j) := by
      intro i j h
      have h' : Relation.EqvGen (fun x y ↦ R.ru x y ∨ R.rv x y) i j := by
        rw [Setoid.sup_eq_eqvGen] at h; exact h
      clear h
      induction h' with
      | rel a b hab =>
        rcases hab with hr | hs
        · exact svv _ a b (by rw [regrowVertexRel_self]; exact hr)
        · exact .trans _ _ _ (cross a) (.trans _ _ _ (svv ⟨none, hnV⟩ a b hs)
            (.symm _ _ (cross b)))
      | refl a => exact .refl _
      | symm a b _ ih => exact .symm _ _ ih
      | trans a b c _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    -- the cells of `T₀` as cells of `T_S`
    set Ψ : (V(T₀) ⊕ E(T₀)) × Fin d → (V(T') ⊕ E(T')) × Fin d := fun x ↦
      match x with
      | (.inl a, i) => (.inl ⟨some a.val, some_mem_vertexSet_regrow.mpr a.prop⟩, i)
      | (.inr b, i) => (.inr ⟨some b.val, (some_mem_edgeSet_regrow hw).mpr b.prop⟩, i)
    have hinc : ∀ (a : V(T₀)) (b : E(T₀)) (i : Fin d), T₀.Inc b.val a.val →
        Relation.EqvGen Rel (Ψ (.inl a, i)) (Ψ (.inr b, i)) := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ i h
      by_cases haw : a = w
      · subst haw
        by_cases hbS : b ∈ S
        · exact svt _ _ i (regrow_inc_some_some.mpr ⟨h, fun _ ↦ hbS⟩)
        · exact .trans _ _ _ (cross i) (svt _ _ i (regrow_inc_some_none.mpr ⟨h, hbS⟩))
      · exact svt _ _ i (regrow_inc_some_some.mpr ⟨h, fun h' ↦ absurd h' haw⟩)
    have hstep : ∀ x y, GluingStep T₀ M₀.vertexRel M₀.edgeRel x y →
        Relation.EqvGen Rel (Ψ x) (Ψ y) := by
      rintro ⟨⟨a, ha⟩ | ⟨b, hb⟩, i⟩ ⟨⟨a', ha'⟩ | ⟨b', hb'⟩, j⟩ h
      · obtain ⟨hh, h⟩ := h
        cases hh
        by_cases haw : a = w
        · subst haw
          exact hsup i j (R.sup_eq ▸ h)
        · exact svv _ i j (by rw [regrowVertexRel_of_ne _ _ ha haw]; exact h)
      · obtain ⟨h, rfl⟩ := h
        exact hinc ⟨a, ha⟩ ⟨b', hb'⟩ i h
      · obtain ⟨h, rfl⟩ := h
        exact .symm _ _ (hinc ⟨a', ha'⟩ ⟨b, hb⟩ i h)
      · obtain ⟨hh, h⟩ := h
        cases hh
        exact stt _ i j (by rw [regrowEdgeRel_some _ hb]; exact h)
    have hmap : ∀ x y, Relation.EqvGen (GluingStep T₀ M₀.vertexRel M₀.edgeRel) x y →
        Relation.EqvGen Rel (Ψ x) (Ψ y) := by
      intro x y hxy
      induction hxy with
      | rel x y h => exact hstep x y h
      | refl x => exact .refl _
      | symm x y _ ih => exact .symm _ _ ih
      | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    have hreach : ∀ p, ∃ x, Relation.EqvGen Rel p (Ψ x) := by
      rintro ⟨⟨_ | a, ha⟩ | ⟨_ | b, hb⟩, i⟩
      · exact ⟨(.inl ⟨w, hw⟩, i), .symm _ _ (cross i)⟩
      · exact ⟨(.inl ⟨a, some_mem_vertexSet_regrow.mp ha⟩, i), .refl _⟩
      · exact ⟨(.inl ⟨w, hw⟩, i), .symm _ _ (svt ⟨some w, hwV⟩ ⟨none, hnE⟩ i hu)⟩
      · exact ⟨(.inr ⟨b, (some_mem_edgeSet_regrow hw).mp hb⟩, i), .refl _⟩
    intro p q
    obtain ⟨x, hx⟩ := hreach p
    obtain ⟨y, hy⟩ := hreach q
    exact .trans _ _ _ hx (.trans _ _ _ (hmap x y (M₀.connectedness x y)) (.symm _ _ hy))
  rh := by
    rintro ⟨_ | a, hv⟩ i
    · exact R.rh_v i
    · by_cases haw : a = w
      · subst haw
        rw [regrowVertexRel_self]
        exact R.rh_u i
      · have ha : a ∈ V(T₀) := some_mem_vertexSet_regrow.mp hv
        rw [regrowVertexRel_of_ne _ _ ha haw, degree_regrow_some_of_ne haw]
        convert M₀.rh ⟨a, ha⟩ i using 4
        set ι : E(T₀) → E(T₀.regrow w S) := fun e ↦
          ⟨some e.val, (some_mem_edgeSet_regrow hw).mpr e.prop⟩
        have hι : Function.Injective ι := fun e e' h' ↦
          Subtype.ext (Option.some_injective _ (congrArg Subtype.val h'))
        have himg : ι '' {e | T₀.Inc e.val a} = {t | (T₀.regrow w S).Inc t.val (some a)} := by
          ext ⟨_ | b, hb⟩
          · simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.ext_iff, ι, reduceCtorEq,
              and_false, exists_false, false_iff]
            intro h
            obtain ⟨-, h | h⟩ := regrow_inc_none.mp h
            · exact haw (Option.some_injective _ h)
            · cases h
          · simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.ext_iff, ι, Option.some.injEq,
              regrow_inc_some_some]
            constructor
            · rintro ⟨e, he, rfl⟩
              exact ⟨he, fun h' ↦ absurd h' haw⟩
            · rintro ⟨h, -⟩
              exact ⟨⟨b, h.edge_mem⟩, h, rfl⟩
        calc _ = ∑ᶠ t ∈ ι '' {e | T₀.Inc e.val a},
              (Quotient.mk (regrowEdgeRel M₀ w S R.rt t) '' {j | M₀.vertexRel ⟨a, ha⟩ i j}).ncard :=
            by rw [himg]; rfl
          _ = ∑ᶠ e ∈ {e | T₀.Inc e.val a},
              (Quotient.mk (regrowEdgeRel M₀ w S R.rt (ι e)) ''
                {j | M₀.vertexRel ⟨a, ha⟩ i j}).ncard := finsum_mem_image hι.injOn
          _ = _ := finsum_congr fun e ↦ by
            rw [show regrowEdgeRel M₀ w S R.rt (ι e) = M₀.edgeRel e from
              regrowEdgeRel_some _ e.prop _]
            rfl

variable (S) in
/-- The new edge `t₁ = none` of `T_S`. -/
def regrowNewEdge (hw : w ∈ V(T₀)) : E(T₀.regrow w S) :=
  ⟨none, by rw [edgeSet_regrow hw]; exact Set.mem_insert _ _⟩

theorem finite_vertexSet_regrow (M₀ : GluingDatum T₀ d) : V(T₀.regrow w S).Finite := by
  rw [vertexSet_regrow]; exact (M₀.finite_vertexSet.image _).insert none

theorem finite_edgeSet_regrow (M₀ : GluingDatum T₀ d) (hw : w ∈ V(T₀)) :
    E(T₀.regrow w S).Finite := by
  rw [edgeSet_regrow hw]; exact (M₀.finite_edgeSet.image _).insert none

/-- `T_S` has one edge more than `T₀`: the new edge `t₁`. -/
theorem ncard_edgeSet_regrow [Finite E(T₀)] (hw : w ∈ V(T₀)) :
    E(T₀.regrow w S).ncard = E(T₀).ncard + 1 := by
  rw [edgeSet_regrow hw, Set.ncard_insert_of_notMem (by simp),
    Set.ncard_image_of_injective _ (Option.some_injective _)]

/-- `T_S / t₁` is a tree. -/
theorem isTree_contract_regrow (M₀ : GluingDatum T₀ d) (hw : w ∈ V(T₀)) :
    ((T₀.regrow w S).contract {(regrowNewEdge S hw).val}).IsTree := by
  have := (finite_vertexSet_regrow (w := w) (S := S) M₀).to_subtype
  have := (finite_edgeSet_regrow (S := S) M₀ hw).to_subtype
  exact (M₀.isTree.regrow hw).contract_singleton none

variable (M₀ S) in
/-- DV19, §6.4: the limit of a member regrown from `M₀` at its new edge `t₁`: `M₀` itself, on
`T_S / t₁ ≅ T₀` (`Graph.contractRegrowIso`). -/
noncomputable def regrowLimit (hw : w ∈ V(T₀)) :
    GluingDatum ((T₀.regrow w S).contract {(regrowNewEdge S hw).val}) d :=
  M₀.comap (contractRegrowIso hw) (isTree_contract_regrow M₀ hw)

/-- The limit of a regrown member is isomorphic to `M₀`. -/
noncomputable def regrowLimitIso (hw : w ∈ V(T₀)) : (M₀.regrowLimit S hw).Iso M₀ :=
  M₀.comapIso _ _

/-- DV19, §6.4: `M₀` (on `T_S / t₁`) is the limit at `t₁` of the member regrown from it. -/
theorem isLimit_regrowLimit (R : RegrowSetoids M₀ w S hw) :
    (M₀.regrowLimit S hw).IsLimit (regrowDatum R) := by
  refine ⟨fun x ↦ ?_, fun e ↦ ?_⟩
  · obtain ⟨_, ⟨y₀, hy₀, rfl⟩⟩ := x
    have hτ : ∀ (y : Option α) (hy : y ∈ V(T₀.regrow w S)),
        (M₀.regrowLimit S hw).vertexRel ⟨Quot.mk _ y, y, hy, rfl⟩ =
          M₀.vertexRel ⟨y.getD w, by
            rcases y with _ | a
            · exact hw
            · exact some_mem_vertexSet_regrow.mp hy⟩ := fun _ _ ↦ rfl
    have hmk : ∀ (y : Option α) (hy : y ∈ V(T₀.regrow w S)),
        (contractVertex {(regrowNewEdge S hw).val} ⟨y, hy⟩ :
          V((T₀.regrow w S).contract {(regrowNewEdge S hw).val})) =
          ⟨Quot.mk _ (some (y.getD w)), some (y.getD w), by
            rcases y with _ | a
            · exact some_mem_vertexSet_regrow.mpr hw
            · exact hy, rfl⟩ := fun y hy ↦ Subtype.ext (mk_eq_mk_some_getD hw y)
    have hwV : some w ∈ V(T₀.regrow w S) := some_mem_vertexSet_regrow.mpr hw
    have hnV : none ∈ V(T₀.regrow w S) := by rw [vertexSet_regrow]; exact Set.mem_insert _ _
    rw [hτ y₀ hy₀]
    refine le_antisymm ?_ (iSup₂_le fun y hy ↦ ?_)
    · by_cases hw' : y₀.getD w = w
      · rw [show (⟨y₀.getD w, _⟩ : V(T₀)) = ⟨w, hw⟩ from Subtype.ext hw', ← R.sup_eq]
        have hx : contractVertex {(regrowNewEdge S hw).val} ⟨y₀, hy₀⟩ =
            contractVertex {(regrowNewEdge S hw).val} ⟨some w, hwV⟩ := by
          rw [hmk, hmk]
          simp only [hw', Option.getD_some]
        have hx' : contractVertex {(regrowNewEdge S hw).val} ⟨none, hnV⟩ =
            contractVertex {(regrowNewEdge S hw).val} ⟨some w, hwV⟩ := by
          rw [hmk, hmk]
          simp
        refine sup_le (le_iSup₂_of_le ⟨some w, hwV⟩ ?_ ?_) (le_iSup₂_of_le ⟨none, hnV⟩ ?_ ?_)
        · exact hx.symm
        · change R.ru ≤ regrowVertexRel M₀ w S R.ru R.rv ⟨some w, hwV⟩
          rw [regrowVertexRel_self]
        · exact hx'.trans hx.symm
        · exact le_rfl
      · obtain _ | a := y₀
        · exact absurd rfl hw'
        · refine le_iSup₂_of_le ⟨some a, hy₀⟩ rfl (le_of_eq ?_)
          exact (regrowVertexRel_of_ne (M₀ := M₀) (S := S) R.ru R.rv
            (some_mem_vertexSet_regrow.mp hy₀) hw' hy₀).symm
    · obtain ⟨y, hy'⟩ := y
      have hyy : y.getD w = y₀.getD w := by
        have := congrArg (fun z ↦ contractRegrowVertex z.val) hy
        simp only [contractVertex_val] at this
        exact this
      rw [show (⟨y₀.getD w, _⟩ : V(T₀)) = ⟨y.getD w, by
          rcases y with _ | a
          · exact hw
          · exact some_mem_vertexSet_regrow.mp hy'⟩ from Subtype.ext hyy.symm]
      change regrowVertexRel M₀ w S R.ru R.rv ⟨y, hy'⟩ ≤ _
      rcases y with _ | a
      · rw [regrowVertexRel_none, show (⟨(none : Option α).getD w, _⟩ : V(T₀)) = ⟨w, hw⟩ from rfl,
          ← R.sup_eq]
        exact le_sup_right
      · by_cases haw : a = w
        · subst haw
          rw [regrowVertexRel_self, show (⟨(some a).getD a, _⟩ : V(T₀)) = ⟨a, hw⟩ from rfl,
            ← R.sup_eq]
          exact le_sup_left
        · exact le_of_eq (regrowVertexRel_of_ne _ _ _ haw hy')
  · obtain ⟨_ | b, he⟩ := e
    · exact absurd rfl he.2
    · have hb' : some b ∈ E(T₀.regrow w S) := he.1
      have hb : b ∈ E(T₀) := (some_mem_edgeSet_regrow hw).mp hb'
      change M₀.edgeRel ⟨b, hb⟩ = regrowEdgeRel M₀ w S R.rt ⟨some b, hb'⟩
      rw [regrowEdgeRel_some _ hb]

/-- `M₀` is isomorphic to the limit of a member regrown from it. -/
noncomputable def isoRegrowLimit (hw : w ∈ V(T₀)) : M₀.Iso (M₀.regrowLimit S hw) :=
  M₀.isoComap _ _

/-- DV19, §6.1, L2729: a regrown member that is possibly full-dimensional lies in `P*(M₀)`; its
limit at the new edge is `M₀`. -/
theorem inPStar_regrowDatum [T₀.Loopless] [Fintype E(T₀.regrow w S)] {g : ℤ}
    (R : RegrowSetoids M₀ w S hw) (hP : (regrowDatum R).IsPossiblyFullDim g) :
    (regrowDatum R).InPStar g M₀ :=
  ⟨hP, regrowNewEdge S hw, M₀.regrowLimit S hw, isLimit_regrowLimit R, ⟨regrowLimitIso hw⟩⟩

end Regrow

section Equivs

variable {α β : Type*} {T₀ : Graph α β} {w : α} {S : Set β}

/-- The edges of `T_S` are the new edge `t₁ = none` and the edges of `T₀`. -/
def regrowEdgeEquivOption (hw : w ∈ V(T₀)) : E(T₀.regrow w S) ≃ Option E(T₀) where
  toFun
    | ⟨none, _⟩ => none
    | ⟨some b, hb⟩ => some ⟨b, (some_mem_edgeSet_regrow hw).mp hb⟩
  invFun
    | none => regrowNewEdge S hw
    | some b => ⟨some b.val, (some_mem_edgeSet_regrow hw).mpr b.prop⟩
  left_inv := by rintro ⟨_ | b, hb⟩ <;> rfl
  right_inv := by rintro (_ | b) <;> rfl

@[simp]
theorem regrowEdgeEquivOption_some (hw : w ∈ V(T₀)) {b : β} (hb : some b ∈ E(T₀.regrow w S)) :
    regrowEdgeEquivOption hw ⟨some b, hb⟩ = some ⟨b, (some_mem_edgeSet_regrow hw).mp hb⟩ := rfl

@[simp]
theorem regrowEdgeEquivOption_newEdge (hw : w ∈ V(T₀)) :
    regrowEdgeEquivOption hw (regrowNewEdge S hw) = none := rfl

variable {T : Graph α β}

open scoped Classical in
/-- The edges of `T` are `t` and the edges of `T / t`. -/
noncomputable def edgeEquivOptionContract (t : E(T)) : E(T) ≃ Option E(T.contract {t.val}) where
  toFun e := if h : e = t then none else some ⟨e.val, e.prop, fun h' ↦ h (Subtype.ext h')⟩
  invFun
    | none => t
    | some e => ofContractEdge e
  left_inv e := by
    by_cases h : e = t
    · simp [h]
    · simp only [h, ↓reduceDIte]
      rfl
  right_inv := by
    rintro (_ | e)
    · simp
    · have : ofContractEdge e ≠ t := fun h' ↦ e.prop.2 (congrArg Subtype.val h')
      simp only [this, ↓reduceDIte]
      rfl

@[simp]
theorem edgeEquivOptionContract_symm_none (t : E(T)) :
    (edgeEquivOptionContract t).symm none = t := rfl

@[simp]
theorem edgeEquivOptionContract_symm_some (t : E(T)) (e : E(T.contract {t.val})) :
    (edgeEquivOptionContract t).symm (some e) = ofContractEdge e := rfl

end Equivs

section RegrowSums

variable {α β : Type*} {T₀ : Graph α β} {w : α} {S : Set β} {X : Type*} [AddCommMonoid X]

/-- A sum over the edges of `T_S` at `v = none`: the new edge `t₁` and the edges at `w` outside
`S`. -/
theorem finsum_inc_regrow_none [Finite E(T₀)] (hw : w ∈ V(T₀)) (F : E(T₀.regrow w S) → X) :
    ∑ᶠ (t : E(T₀.regrow w S)) (_ : (T₀.regrow w S).Inc t.val none), F t =
      F (regrowNewEdge S hw) + ∑ᶠ (e : E(T₀)) (_ : T₀.Inc e.val w ∧ e.val ∉ S),
        F ⟨some e.val, (some_mem_edgeSet_regrow hw).mpr e.prop⟩ := by
  classical
  have : Finite E(T₀.regrow w S) := by
    rw [edgeSet_regrow hw]; exact ((Set.toFinite E(T₀)).image _).insert none |>.to_subtype
  set ι : E(T₀) → E(T₀.regrow w S) := fun e ↦ ⟨some e.val, (some_mem_edgeSet_regrow hw).mpr e.prop⟩
  have hι : Function.Injective ι := fun e e' h ↦
    Subtype.ext (Option.some_injective _ (congrArg Subtype.val h))
  have hset : {t : E(T₀.regrow w S) | (T₀.regrow w S).Inc t.val none} =
      insert (regrowNewEdge S hw) (ι '' {e | T₀.Inc e.val w ∧ e.val ∉ S}) := by
    ext ⟨_ | b, hb⟩
    · simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image]
      exact ⟨fun _ ↦ .inl rfl, fun _ ↦ regrow_inc_none.mpr ⟨hw, .inr rfl⟩⟩
    · simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image, regrow_inc_some_none]
      constructor
      · intro h
        exact .inr ⟨⟨b, h.1.edge_mem⟩, h, rfl⟩
      · rintro (h | ⟨e, he, h⟩)
        · cases congrArg Subtype.val h
        · cases congrArg Subtype.val h
          exact he
  change ∑ᶠ t ∈ {t : E(T₀.regrow w S) | (T₀.regrow w S).Inc t.val none}, F t = _
  rw [hset, finsum_mem_insert _ (by
    rintro ⟨e, -, h⟩
    cases congrArg Subtype.val h) (Set.toFinite _), finsum_mem_image hι.injOn]
  rfl

/-- A sum over the edges of `T_S` at `u = some w`: the new edge `t₁` and the edges at `w` in
`S`. -/
theorem finsum_inc_regrow_some_self [Finite E(T₀)] (hw : w ∈ V(T₀)) (F : E(T₀.regrow w S) → X) :
    ∑ᶠ (t : E(T₀.regrow w S)) (_ : (T₀.regrow w S).Inc t.val (some w)), F t =
      F (regrowNewEdge S hw) + ∑ᶠ (e : E(T₀)) (_ : T₀.Inc e.val w ∧ e.val ∈ S),
        F ⟨some e.val, (some_mem_edgeSet_regrow hw).mpr e.prop⟩ := by
  classical
  have : Finite E(T₀.regrow w S) := by
    rw [edgeSet_regrow hw]; exact ((Set.toFinite E(T₀)).image _).insert none |>.to_subtype
  set ι : E(T₀) → E(T₀.regrow w S) := fun e ↦ ⟨some e.val, (some_mem_edgeSet_regrow hw).mpr e.prop⟩
  have hι : Function.Injective ι := fun e e' h ↦
    Subtype.ext (Option.some_injective _ (congrArg Subtype.val h))
  have hset : {t : E(T₀.regrow w S) | (T₀.regrow w S).Inc t.val (some w)} =
      insert (regrowNewEdge S hw) (ι '' {e | T₀.Inc e.val w ∧ e.val ∈ S}) := by
    ext ⟨_ | b, hb⟩
    · simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image]
      exact ⟨fun _ ↦ .inl rfl, fun _ ↦ regrow_inc_none.mpr ⟨hw, .inl rfl⟩⟩
    · simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image, regrow_inc_some_some]
      constructor
      · intro h
        exact .inr ⟨⟨b, h.1.edge_mem⟩, ⟨h.1, by simpa using h.2⟩, rfl⟩
      · rintro (h | ⟨e, he, h⟩)
        · cases congrArg Subtype.val h
        · cases congrArg Subtype.val h
          exact ⟨he.1, fun _ ↦ he.2⟩
  change ∑ᶠ t ∈ {t : E(T₀.regrow w S) | (T₀.regrow w S).Inc t.val (some w)}, F t = _
  rw [hset, finsum_mem_insert _ (by
    rintro ⟨e, -, h⟩
    cases congrArg Subtype.val h) (Set.toFinite _), finsum_mem_image hι.injOn]
  rfl

end RegrowSums

section ClassCounts

variable {d : ℕ}

/-- Two maps that identify the same elements of `C` have images of the same size. -/
theorem ncard_image_eq_of_iff {Y Z : Type*} {p : Fin d → Y} {q : Fin d → Z} {C : Set (Fin d)}
    (h : ∀ a ∈ C, ∀ b ∈ C, p a = p b ↔ q a = q b) : (p '' C).ncard = (q '' C).ncard := by
  classical
  refine Set.ncard_congr (fun y hy ↦ q hy.choose) (fun y hy ↦ ⟨_, hy.choose_spec.1, rfl⟩)
    (fun y y' hy hy' hyy ↦ ?_) (fun z hz ↦ ?_)
  · rw [← hy.choose_spec.2, ← hy'.choose_spec.2]
    exact (h _ hy.choose_spec.1 _ hy'.choose_spec.1).mpr hyy
  · obtain ⟨a, ha, rfl⟩ := hz
    refine ⟨p a, ⟨a, ha, rfl⟩, ?_⟩
    have hy : p a ∈ p '' C := ⟨a, ha, rfl⟩
    exact (h _ hy.choose_spec.1 _ ha).mp hy.choose_spec.2

/-- The classes of `r`, inside and outside an `r`-closed set. -/
theorem card_quotient_eq_add (r : Setoid (Fin d)) (A : Set (Fin d))
    (hA : ∀ i j, r i j → (i ∈ A ↔ j ∈ A)) :
    Nat.card (Quotient r) = (Quotient.mk r '' A).ncard + (Quotient.mk r '' Aᶜ).ncard := by
  classical
  rw [← Set.ncard_univ, ← Set.image_univ_of_surjective Quotient.mk_surjective,
    ← Set.union_compl_self A, Set.image_union]
  refine Set.ncard_union_eq (Set.disjoint_left.mpr ?_) (Set.toFinite _) (Set.toFinite _)
  rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, h⟩
  exact hj ((hA i j (Quotient.exact h.symm)).mp hi)

end ClassCounts

end GluingDatum

namespace GluingDatum

section SelfMember

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d}

/-- `M` itself, with its labelling `L` and its limit `M₀` at `t`, as a member compatible with `L`
at `t`: the slot of `M` in the lists of members of §6.7. -/
def CompatibleMember.self (L : M.Labelling m m) (h : M₀.IsLimit M)
    (hm : m ≤ Nat.card E(combinatorialType M₀.graph) + 1) : CompatibleMember L M₀ where
  V := α
  E := β
  tree := T
  datum := M
  labelling := L
  edge := t
  limit := M₀
  compatibleAt := CompatibleAt.refl L h hm

end SelfMember

end GluingDatum

namespace GluingDatum

section RegrowMember

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {w : Quot (T.ContractLink {t.val})}
  {S : Set β} {hw : w ∈ V(T.contract {t.val})}

/-- `T_S / t₁ ≅ T₀` is loopless. -/
instance loopless_contract_regrow (hw : w ∈ V(T.contract {t.val})) :
    (((T.contract {t.val}).regrow w S).contract {(regrowNewEdge S hw).val}).Loopless :=
  (contractRegrowIso hw).loopless

/-- DV19, §6.4 and Remark 72: a regrown member that is possibly full-dimensional of genus `g` has a
labelling compatible with `L` at its new edge, through `isoRegrowLimit`
(`Labelling.exists_compatibleAt_via`). -/
theorem exists_labelling_regrowDatum [Fintype E((T.contract {t.val}).regrow w S)]
    (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (R : RegrowSetoids M₀ w S hw) (hP : (regrowDatum R).IsPossiblyFullDim g) :
    ∃ L' : (regrowDatum R).Labelling m m, CompatibleAt L L' M₀ (M₀.regrowLimit S hw) ∧
      CompatibleVia L L' (isoRegrowLimit (M₀ := M₀) hw) := by
  refine Labelling.exists_compatibleAt_via L h (isLimit_regrowLimit R) (isoRegrowLimit hw) hg ?_
    (by omega) ?_
  · rw [hP.2.1, (isoRegrowLimit hw).toGraphIso.genus_eq, hg, hM.2.2]
  · have h1 := hP.2.2.2.2.2.2
    have h2 := (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.2.2.2.2
    have h3 : Nat.card E(combinatorialType M.graph) = m := by
      simpa using Nat.card_congr L.source
    omega

/-- DV19, §6.4: a possibly full-dimensional member regrown from `M₀`, with the labelling of
`exists_labelling_regrowDatum`, as a member compatible with `L` at `t`. -/
noncomputable def CompatibleMember.regrow [Fintype E((T.contract {t.val}).regrow w S)]
    (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (R : RegrowSetoids M₀ w S hw) (hP : (regrowDatum R).IsPossiblyFullDim g) :
    CompatibleMember L M₀ where
  V := Option (Quot (T.ContractLink {t.val}))
  E := Option β
  tree := (T.contract {t.val}).regrow w S
  datum := regrowDatum R
  labelling := (exists_labelling_regrowDatum L hM h hg hH R hP).choose
  edge := regrowNewEdge S hw
  limit := M₀.regrowLimit S hw
  compatibleAt := (exists_labelling_regrowDatum L hM h hg hH R hP).choose_spec.1

/-- The regrown member is in `P*(M₀)` and its labelling is compatible with `L` through
`isoRegrowLimit`. -/
theorem CompatibleMember.regrow_spec [Fintype E((T.contract {t.val}).regrow w S)]
    (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (R : RegrowSetoids M₀ w S hw) (hP : (regrowDatum R).IsPossiblyFullDim g) :
    (CompatibleMember.regrow L hM h hg hH R hP).datum.InPStar g M₀ ∧
      CompatibleVia L (CompatibleMember.regrow L hM h hg hH R hP).labelling
        (isoRegrowLimit (M₀ := M₀) hw) :=
  ⟨inPStar_regrowDatum R hP, (exists_labelling_regrowDatum L hM h hg hH R hP).choose_spec.2⟩

end RegrowMember

section PFD

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {w : Quot (T.ContractLink {t.val})}
  {S : Set β} {hw : w ∈ V(T.contract {t.val})}

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- `T_S` has as many edges as `T`: both are `T₀` with one edge more. -/
theorem card_edgeSet_regrow [Fintype E((T.contract {t.val}).regrow w S)]
    (hw : w ∈ V(T.contract {t.val})) :
    Fintype.card E((T.contract {t.val}).regrow w S) = Fintype.card E(T) := by
  have : Finite E(T.contract {t.val}) := by
    rw [edgeSet_contract]; exact (Set.toFinite E(T)).sdiff.to_subtype
  rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, ncard_edgeSet_regrow hw, edgeSet_contract,
    Set.ncard_sdiff_singleton_of_mem t.prop, Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
  have : 0 < E(T).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨t.val, t.prop⟩
  omega

/-- DV19, Def. 82, for a regrown member: the parity of `g` and the count `|E(T_S)| = 3g - 3` come
from `M`; the genus, change-minimality, dangling-no-glue, no-return and `|E(H)| = 3g - 3` are the
conditions to check for the slot. -/
theorem isPossiblyFullDim_regrowDatum [Fintype E((T.contract {t.val}).regrow w S)]
    (hM : M.IsFD g) {M₁ : GluingDatum (T.contract {t.val}) d} (h : M₁.IsLimit M)
    (R : RegrowSetoids M₀ w S hw) (hgen : (regrowDatum R).graph.genus = g)
    (hcm : (regrowDatum R).toDTMorphism.IsChangeMinimal)
    (hdng : (regrowDatum R).toDTMorphism.DanglingNoGlue)
    (hnr : (regrowDatum R).toDTMorphism.NoReturn)
    (hH : (Nat.card E(combinatorialType (regrowDatum R).graph) : ℤ) = 3 * g - 3) :
    (regrowDatum R).IsPossiblyFullDim g := by
  have hPM := (InCStar.inPStar ⟨hM, t, M₁, h, ⟨Iso.refl M₁⟩⟩).1
  refine ⟨hPM.1, hgen, hcm, hdng, hnr, ?_, hH⟩
  rw [card_edgeSet_regrow hw]
  exact hPM.2.2.2.2.2.1

end PFD

end GluingDatum

/-! ### Sanity examples -/

namespace GluingDatum

section Examples

variable {α β : Type*} {T₀ : Graph α β} {d : ℕ} {M₀ : GluingDatum T₀ d} {w : α} {S : Set β}
  {hw : w ∈ V(T₀)}

/-- Pulling back along the identity keeps the relations. -/
example (v : V(T₀)) : (M₀.comap (Graph.Iso.refl T₀) M₀.isTree).vertexRel v = M₀.vertexRel v := by
  rw [comap_vertexRel, Graph.Iso.refl_vertexEquiv, Equiv.refl_apply]

/-- Above the new vertex `v = none`, the regrown member has `∼v`. -/
example (R : RegrowSetoids M₀ w S hw) (h : none ∈ V(T₀.regrow w S)) :
    (regrowDatum R).vertexRel ⟨none, h⟩ = R.rv := rfl

/-- Above the new edge `t₁ = none`, the regrown member has `∼t₁`. -/
example (R : RegrowSetoids M₀ w S hw) :
    (regrowDatum R).edgeRel (regrowNewEdge S hw) = R.rt := rfl

end Examples

end GluingDatum

end DV19
