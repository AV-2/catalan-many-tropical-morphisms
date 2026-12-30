/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.RegrowFD
public import DV19.Constructions.RegrowLocal

/-!
# The members of Case {w4} as regrown gluing datums

DV19, §6.7, Case {w4}: the existence row. With `val w₀ = 4` every vertex `A₀` above `w₀` has
`r₀(A₀) = 0`, and the member for a split `S | E₄ \ S` of the four edges at `w₀` is regrown from
`M₀` class by class: a class of `∼w₀` goes whole to a side that carries two of its directions,
and otherwise as the classes of the side's edge relations; above `t₁` it is the meet of the two.

## Main definitions

* `DV19.wholeOr r P J`: the relation `r` on the classes where `P` holds, `J ≤ r` on the others
  (`DV19.wholeOrDiscrete`: `J` the identity).
* `DV19.GluingDatum.w4ru`, `w4rv`, `w4rt`: a class of `∼w₀` whole on a side with two directions,
  the join of the side's edge relations otherwise; `∼t₁ = ∼u ⊓ ∼v`.
* `DV19.GluingDatum.w4RegrowSetoids`: these as the relations of a regrown member.
-/

@[expose] public section

open Graph

namespace DV19

variable {d : ℕ}

/-- The relation `r` on the classes of `r` where `P` holds, and the identity on the others (`P`
constant on the classes of `r`). -/
def wholeOrDiscrete (r : Setoid (Fin d)) (P : Fin d → Prop) (hP : ∀ i j, r i j → (P i ↔ P j)) :
    Setoid (Fin d) where
  r i j := r i j ∧ (i = j ∨ P i)
  iseqv := by
    refine ⟨fun i ↦ ⟨r.iseqv.refl i, .inl rfl⟩, fun {i j} ⟨hij, h⟩ ↦ ⟨r.iseqv.symm hij, ?_⟩,
      fun {i j k} ⟨hij, h₁⟩ ⟨hjk, h₂⟩ ↦ ⟨r.iseqv.trans hij hjk, ?_⟩⟩
    · rcases h with rfl | h
      · exact .inl rfl
      · exact .inr ((hP i j hij).mp h)
    · rcases h₁ with rfl | h₁
      · rcases h₂ with rfl | h₂
        · exact .inl rfl
        · exact .inr h₂
      · exact .inr h₁

theorem wholeOrDiscrete_iff {r : Setoid (Fin d)} {P : Fin d → Prop}
    {hP : ∀ i j, r i j → (P i ↔ P j)} {i j : Fin d} :
    wholeOrDiscrete r P hP i j ↔ r i j ∧ (i = j ∨ P i) := Iff.rfl

theorem wholeOrDiscrete_le (r : Setoid (Fin d)) (P : Fin d → Prop)
    (hP : ∀ i j, r i j → (P i ↔ P j)) : wholeOrDiscrete r P hP ≤ r := fun _ _ h ↦ h.1

theorem wholeOrDiscrete_mono {r : Setoid (Fin d)} {P Q : Fin d → Prop}
    {hP : ∀ i j, r i j → (P i ↔ P j)} {hQ : ∀ i j, r i j → (Q i ↔ Q j)} (h : ∀ i, P i → Q i) :
    wholeOrDiscrete r P hP ≤ wholeOrDiscrete r Q hQ := fun _ _ ⟨hij, h'⟩ ↦
  ⟨hij, h'.imp_right (h _)⟩

/-- The relation `r` on the classes of `r` where `P` holds, and `J ≤ r` on the others (`P`
constant on the classes of `r`). `wholeOrDiscrete` is the case `J = ⊥`. -/
def wholeOr (r : Setoid (Fin d)) (P : Fin d → Prop) (hP : ∀ i j, r i j → (P i ↔ P j))
    (J : Setoid (Fin d)) : Setoid (Fin d) where
  r i j := r i j ∧ (P i ∨ J i j)
  iseqv := by
    refine ⟨fun i ↦ ⟨r.iseqv.refl i, .inr (J.iseqv.refl i)⟩,
      fun {i j} ⟨hij, h⟩ ↦ ⟨r.iseqv.symm hij, ?_⟩,
      fun {i j k} ⟨hij, h₁⟩ ⟨hjk, h₂⟩ ↦ ⟨r.iseqv.trans hij hjk, ?_⟩⟩
    · rcases h with h | h
      · exact .inl ((hP i j hij).mp h)
      · exact .inr (J.iseqv.symm h)
    · rcases h₁ with h₁ | h₁
      · exact .inl h₁
      · rcases h₂ with h₂ | h₂
        · exact .inl ((hP i j hij).mpr h₂)
        · exact .inr (J.iseqv.trans h₁ h₂)

theorem wholeOr_le (r : Setoid (Fin d)) (P : Fin d → Prop) (hP : ∀ i j, r i j → (P i ↔ P j))
    (J : Setoid (Fin d)) : wholeOr r P hP J ≤ r := fun _ _ h ↦ h.1

theorem le_wholeOr (r : Setoid (Fin d)) (P : Fin d → Prop) (hP : ∀ i j, r i j → (P i ↔ P j))
    (J : Setoid (Fin d)) (hJ : J ≤ r) : J ≤ wholeOr r P hP J := fun _ _ h ↦ ⟨hJ h, .inr h⟩

/-- A relation that joins all of a nonempty `C` has one class on `C`. -/
theorem ncard_image_mk_eq_one {r : Setoid (Fin d)} {C : Set (Fin d)} (hC : C.Nonempty)
    (h : ∀ j ∈ C, ∀ k ∈ C, r j k) : (Quotient.mk r '' C).ncard = 1 := by
  obtain ⟨i, hi⟩ := hC
  refine Set.ncard_eq_one.mpr ⟨Quotient.mk r i, ?_⟩
  ext q
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact Quotient.sound (h j hj i hi)
  · rintro rfl
    exact ⟨i, hi, rfl⟩

/-- A relation that is the identity on `C` has `|C|` classes on `C`. -/
theorem ncard_image_mk_eq_ncard {r : Setoid (Fin d)} {C : Set (Fin d)}
    (h : ∀ j ∈ C, ∀ k ∈ C, r j k → j = k) : (Quotient.mk r '' C).ncard = C.ncard :=
  Set.InjOn.ncard_image fun j hj k hk hjk ↦ h j hj k hk (Quotient.exact hjk)

/-- On a single sheet every relation has one class. -/
theorem ncard_image_mk_singleton (r : Setoid (Fin d)) (i : Fin d) :
    (Quotient.mk r '' {i}).ncard = 1 := by
  rw [Set.image_singleton, Set.ncard_singleton]

/-- For `r ≤ s`, the classes of `r` number the sum, over the classes of `s`, of the classes of
`r` inside each. -/
theorem card_quotient_eq_sum_of_le {r s : Setoid (Fin d)} (h : r ≤ s) :
    Nat.card (Quotient r) =
      ∑ᶠ q : Quotient s, (Quotient.mk r '' {j | Quotient.mk s j = q}).ncard := by
  classical
  rw [finsum_eq_sum_of_fintype]
  set f : Quotient r → Quotient s := Quotient.map id fun _ _ hab ↦ h hab
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  obtain ⟨j, rfl⟩ := Quotient.exists_rep x
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · intro hx
    exact ⟨j, hx, rfl⟩
  · rintro ⟨k, hk, hkj⟩
    rw [← hkj]
    exact hk

namespace GluingDatum

variable {α β : Type*} {T₀ : Graph α β} [T₀.Loopless] {M₀ : GluingDatum T₀ d} {w : α}
  (hw : w ∈ V(T₀))

/-- The class `[w, i]` of `∼w` has a direction (a non-dangling edge of `G₀` at `[w, i]`) above an
edge of `A`. -/
def HasDir (A : Set β) (i : Fin d) : Prop :=
  ∃ e ∈ M₀.graph.ndEdges (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)),
    (M₀.toDTMorphism.edgeMap e).val ∈ A

variable {hw} in
theorem hasDir_congr (A : Set β) {i j : Fin d} (h : M₀.vertexRel ⟨w, hw⟩ i j) :
    HasDir (M₀ := M₀) hw A i ↔ HasDir (M₀ := M₀) hw A j := by
  unfold HasDir
  rw [show (Quotient.mk (M₀.vertexRel ⟨w, hw⟩) i) = Quotient.mk _ j from Quotient.sound h]

/-- The directions of the class `[w, i]` above edges of `A`. -/
def dirsOn (A : Set β) (i : Fin d) : Set E(M₀.graph) :=
  {e | e ∈ M₀.graph.ndEdges (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)) ∧
    (M₀.toDTMorphism.edgeMap e).val ∈ A}

/-- The class `[w, i]` has at least two directions above edges of `A`. -/
def TwoDir (A : Set β) (i : Fin d) : Prop := 2 ≤ (dirsOn (M₀ := M₀) hw A i).ncard

variable {hw} in
theorem twoDir_congr (A : Set β) {i j : Fin d} (h : M₀.vertexRel ⟨w, hw⟩ i j) :
    TwoDir (M₀ := M₀) hw A i ↔ TwoDir (M₀ := M₀) hw A j := by
  unfold TwoDir dirsOn
  rw [show (Quotient.mk (M₀.vertexRel ⟨w, hw⟩) i) = Quotient.mk _ j from Quotient.sound h]

variable (M₀) in
/-- The join of the relations of the edges of `A` at `w`. -/
def edgeJoin (A : Set β) : Setoid (Fin d) :=
  ⨆ e : {e : E(T₀) // T₀.Inc e.val w ∧ e.val ∈ A}, M₀.edgeRel e.val

omit [T₀.Loopless] in
theorem edgeJoin_le (A : Set β) : edgeJoin M₀ (w := w) A ≤ M₀.vertexRel ⟨w, hw⟩ :=
  iSup_le fun e ↦ M₀.refinement ⟨w, hw⟩ e.val e.prop.1

omit [T₀.Loopless] in
theorem le_edgeJoin {A : Set β} {e : E(T₀)} (he : T₀.Inc e.val w) (heA : e.val ∈ A) :
    M₀.edgeRel e ≤ edgeJoin M₀ (w := w) A :=
  le_iSup (fun e : {e : E(T₀) // T₀.Inc e.val w ∧ e.val ∈ A} ↦ M₀.edgeRel e.val) ⟨e, he, heA⟩

omit [T₀.Loopless] in
/-- On the class `[w, i]`, the join of the edge relations of `A` lies in a setoid `R` if each of
them does there. -/
theorem edgeJoin_le_on (A : Set β) {i : Fin d} (R : Setoid (Fin d))
    (h : ∀ e : E(T₀), T₀.Inc e.val w → e.val ∈ A → ∀ j k, M₀.vertexRel ⟨w, hw⟩ i j →
      M₀.edgeRel e j k → R j k) :
    ∀ j k, M₀.vertexRel ⟨w, hw⟩ i j → edgeJoin M₀ (w := w) A j k → R j k := by
  intro j k hj hjk
  set step : Fin d → Fin d → Prop := fun x y ↦ ∃ r : Setoid (Fin d),
    r ∈ Set.range (fun e : {e : E(T₀) // T₀.Inc e.val w ∧ e.val ∈ A} ↦ M₀.edgeRel e.val) ∧
      r x y with hstep
  have hJ : edgeJoin M₀ (w := w) A = Relation.EqvGen.setoid step := by
    unfold edgeJoin
    rw [iSup, Setoid.sSup_eq_eqvGen]
  rw [hJ] at hjk
  -- every chain of steps stays in one class of `∼w`
  have hw' : ∀ x y, Relation.EqvGen step x y → M₀.vertexRel ⟨w, hw⟩ x y := by
    intro x y hxy
    induction hxy with
    | rel a b hab =>
      obtain ⟨_, ⟨e, rfl⟩, hab⟩ := hab
      exact M₀.refinement ⟨w, hw⟩ e.val e.prop.1 hab
    | refl a => exact (M₀.vertexRel _).iseqv.refl a
    | symm a b _ ih => exact (M₀.vertexRel _).iseqv.symm ih
    | trans a b c _ _ ih₁ ih₂ => exact (M₀.vertexRel _).iseqv.trans ih₁ ih₂
  -- and each lies in `R` on the class of `i`
  have key : ∀ x y, Relation.EqvGen step x y → M₀.vertexRel ⟨w, hw⟩ i x → R x y := by
    intro x y hxy
    induction hxy with
    | rel a b hab =>
      intro ha
      obtain ⟨_, ⟨e, rfl⟩, hab⟩ := hab
      exact h e.val e.prop.1 e.prop.2 a b ha hab
    | refl a => exact fun _ ↦ R.iseqv.refl a
    | symm a b hab ih =>
      intro hb
      exact R.iseqv.symm (ih ((M₀.vertexRel _).iseqv.trans hb
        ((M₀.vertexRel _).iseqv.symm (hw' a b hab))))
    | trans a b c hab _ ih₁ ih₂ =>
      intro ha
      exact R.iseqv.trans (ih₁ ha) (ih₂ ((M₀.vertexRel _).iseqv.trans ha (hw' a b hab)))
  exact key j k hjk hj

variable (M₀) in
/-- DV19, §6.7, Case {w4}: the relation above the new vertex on the side `X`: a class of `∼w₀`
whole when it has two directions above `X`, and the join of the relations of the edges of `X`
otherwise. -/
def sideRel (X : Set β) : Setoid (Fin d) :=
  wholeOr (M₀.vertexRel ⟨w, hw⟩) (TwoDir hw X) (fun _ _ h ↦ twoDir_congr X h)
    (edgeJoin M₀ (w := w) X)

theorem sideRel_le (X : Set β) : sideRel M₀ hw X ≤ M₀.vertexRel ⟨w, hw⟩ :=
  wholeOr_le _ _ _ _

theorem edgeJoin_le_sideRel (X : Set β) : edgeJoin M₀ (w := w) X ≤ sideRel M₀ hw X :=
  le_wholeOr _ _ _ _ (edgeJoin_le hw X)

variable (M₀) in
/-- `∼u` of the member for the split `S`. -/
def w4ru (S : Set β) : Setoid (Fin d) := sideRel M₀ hw S

variable (M₀) in
/-- `∼v`: the side of the edges not in `S`. -/
def w4rv (S : Set β) : Setoid (Fin d) := sideRel M₀ hw Sᶜ

variable (M₀) in
/-- `∼t₁ = ∼u ⊓ ∼v`. -/
def w4rt (S : Set β) : Setoid (Fin d) := w4ru M₀ hw S ⊓ w4rv M₀ hw S

variable {hw}

/-- A class of `∼w` with no direction is a single sheet (it is dangling, of index 1). -/
def W4Singleton (S : Set β) : Prop :=
  ∀ i j, M₀.vertexRel ⟨w, hw⟩ i j → ¬ HasDir (M₀ := M₀) hw S i → ¬ HasDir (M₀ := M₀) hw Sᶜ i →
    i = j

/-- An edge at `w` whose class at `[w, i]` is dangling has index 1 there. -/
def W4DanglingEdge : Prop :=
  ∀ e : E(T₀), T₀.Inc e.val w → ∀ i j, M₀.edgeRel e i j →
    i = j ∨
      ¬ M₀.graph.IsDanglingEdge (⟨e, Quotient.mk _ i⟩ : Σ t : E(T₀), Quotient (M₀.edgeRel t))

/-- An edge `[e, i]` at `w` that is not dangling is a direction of `[w, i]`. -/
theorem hasDir_of_not_isDanglingEdge (A : Set β) {e : E(T₀)} (he : T₀.Inc e.val w)
    (heA : e.val ∈ A) {i : Fin d}
    (hnd : ¬ M₀.graph.IsDanglingEdge
      (⟨e, Quotient.mk _ i⟩ : Σ t : E(T₀), Quotient (M₀.edgeRel t))) :
    HasDir (M₀ := M₀) hw A i := by
  refine ⟨⟨⟨e, Quotient.mk _ i⟩, M₀.mem_edgeSet_graph' _⟩, ⟨?_, hnd⟩, heA⟩
  exact M₀.graph_inc.mpr ⟨he, i, rfl, rfl⟩

/-- With dangling-no-glue, a dangling edge class at `w` is a single sheet. -/
theorem w4DanglingEdge_of_danglingNoGlue (hdng : M₀.toDTMorphism.DanglingNoGlue) :
    W4DanglingEdge (M₀ := M₀) (w := w) := by
  intro e _ i j h
  by_cases hd : M₀.graph.IsDanglingEdge
    (⟨e, Quotient.mk _ i⟩ : Σ t : E(T₀), Quotient (M₀.edgeRel t))
  · left
    have h1 : {k | Quotient.mk (M₀.edgeRel e) k = Quotient.mk _ i}.ncard = 1 :=
      hdng.2 ⟨⟨e, Quotient.mk _ i⟩, M₀.mem_edgeSet_graph' _⟩ hd
    obtain ⟨k, hk⟩ := Set.ncard_eq_one.mp h1
    have hi : i ∈ {k | Quotient.mk (M₀.edgeRel e) k = Quotient.mk _ i} := rfl
    have hj : j ∈ {k | Quotient.mk (M₀.edgeRel e) k = Quotient.mk _ i} :=
      Quotient.sound ((M₀.edgeRel e).iseqv.symm h)
    rw [hk] at hi hj
    exact hi.trans hj.symm
  · exact .inr hd

/-- With dangling-no-glue (and `G₀` connected), a class of `∼w` with no direction is a single
sheet: it has no non-dangling edge, so it is dangling, of index 1. -/
theorem w4Singleton_of_danglingNoGlue (hdng : M₀.toDTMorphism.DanglingNoGlue) (S : Set β) :
    W4Singleton (M₀ := M₀) (hw := hw) S := by
  intro i j h hu hv
  have : Finite V(T₀) := M₀.finite_vertexSet.to_subtype
  have : Finite E(T₀) := M₀.finite_edgeSet.to_subtype
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  set A : V(M₀.graph) := ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩
  have hempty : M₀.graph.ndEdges A.val = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun e he ↦ ?_
    by_cases heS : (M₀.toDTMorphism.edgeMap e).val ∈ S
    · exact hu ⟨e, he, heS⟩
    · exact hv ⟨e, he, heS⟩
  have hd : M₀.graph.IsDanglingVertex A.val := by
    by_contra hnd
    have h2 := two_le_ndDegree_of_not_isDanglingVertex M₀.connected_graph A.prop hnd
    rw [ndDegree_eq_ncard_ndEdges, hempty, Set.ncard_empty] at h2
    omega
  have h1 := hdng.1 A hd
  change M₀.vertexIndex ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, _⟩ = 1 at h1
  rw [vertexIndex_mk] at h1
  obtain ⟨k, hk⟩ := Set.ncard_eq_one.mp h1
  have hi : i ∈ {j | M₀.vertexRel ⟨w, hw⟩ i j} := (M₀.vertexRel _).iseqv.refl i
  have hj : j ∈ {j | M₀.vertexRel ⟨w, hw⟩ i j} := h
  rw [hk] at hi hj
  exact hi.trans hj.symm

omit [T₀.Loopless] in
/-- A direction of `[w, i]` over `t` of index `|[w, i]|` fills the class: `∼t` joins any two of
its sheets. -/
theorem edgeRel_of_edgeIndex_eq_vertexIndex {t : E(T₀)} (ht : T₀.Inc t.val w) {i : Fin d}
    {c : Quotient (M₀.edgeRel t)}
    (hinc : M₀.graph.Inc ⟨t, c⟩
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)))
    (hidx : M₀.edgeIndex ⟨⟨t, c⟩, M₀.mem_edgeSet_graph' _⟩ =
      M₀.vertexIndex ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩) :
    ∀ j k, M₀.vertexRel ⟨w, hw⟩ i j → M₀.vertexRel ⟨w, hw⟩ i k → M₀.edgeRel t j k := by
  obtain ⟨k₀, hkc, hki⟩ := (M₀.graph_inc.mp hinc).2
  have hk : M₀.vertexRel ⟨w, hw⟩ k₀ i := Quotient.exact hki
  have hsub : {k' | M₀.edgeRel t k₀ k'} ⊆ {k' | M₀.vertexRel ⟨w, hw⟩ i k'} := fun k' hk' ↦
    (M₀.vertexRel _).iseqv.trans ((M₀.vertexRel _).iseqv.symm hk)
      (M₀.refinement ⟨w, hw⟩ t ht hk')
  have hcard : {k' | M₀.edgeRel t k₀ k'}.ncard = {k' | M₀.vertexRel ⟨w, hw⟩ i k'}.ncard := by
    change {k' | Quotient.mk (M₀.edgeRel t) k' = c}.ncard =
      M₀.vertexIndex ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, _⟩ at hidx
    have hkc' : Quotient.mk (M₀.edgeRel t) k₀ = c := hkc
    rw [vertexIndex_mk, ← hkc'] at hidx
    rw [← hidx]
    congr 1
    ext k'
    exact ⟨fun h' ↦ Quotient.sound ((M₀.edgeRel t).iseqv.symm h'),
      fun h' ↦ (M₀.edgeRel t).iseqv.symm (Quotient.exact h')⟩
  have heq := Set.eq_of_subset_of_ncard_le hsub hcard.ge (Set.toFinite _)
  intro j k hj hk'
  have hj' : j ∈ {k' | M₀.edgeRel t k₀ k'} := heq ▸ hj
  have hk'' : k ∈ {k' | M₀.edgeRel t k₀ k'} := heq ▸ hk'
  exact (M₀.edgeRel t).iseqv.trans ((M₀.edgeRel t).iseqv.symm hj') hk''

/-- DV19, §6.7, Case {w4}: with `r₀ = 0` above `w` and dangling-no-glue, a class of `∼w` without
two directions on either side is joined by the edges of each side: it is a single sheet, or it has
one direction on each side, of index `|A₀|`, whose class is all of `A₀`. Stated for the side
`Sᶜ`. -/
theorem w4_edgeJoin_compl_of_not_twoDir (hdng : M₀.toDTMorphism.DanglingNoGlue)
    (hr0 : ∀ i : Fin d,
      M₀.toDTMorphism.r ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ = 0)
    (S : Set β) {i : Fin d} (h2S : ¬ TwoDir (M₀ := M₀) hw S i)
    (h2V : ¬ TwoDir (M₀ := M₀) hw Sᶜ i) (j : Fin d) (h : M₀.vertexRel ⟨w, hw⟩ i j) :
    edgeJoin M₀ (w := w) Sᶜ i j := by
  classical
  have : Finite V(T₀) := M₀.finite_vertexSet.to_subtype
  have : Finite E(T₀) := M₀.finite_edgeSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  set A : V(M₀.graph) := ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩
  have hunion : M₀.graph.ndEdges A.val = dirsOn (M₀ := M₀) hw S i ∪ dirsOn (M₀ := M₀) hw Sᶜ i := by
    ext e
    by_cases heS : (M₀.toDTMorphism.edgeMap e).val ∈ S
    · exact ⟨fun he ↦ .inl ⟨he, heS⟩, fun h' ↦ h'.elim (·.1) (·.1)⟩
    · exact ⟨fun he ↦ .inr ⟨he, heS⟩, fun h' ↦ h'.elim (·.1) (·.1)⟩
  have hle : (M₀.graph.ndEdges A.val).ncard ≤ 2 := by
    rw [hunion]
    unfold TwoDir at h2S h2V
    have := Set.ncard_union_le (dirsOn (M₀ := M₀) hw S i) (dirsOn (M₀ := M₀) hw Sᶜ i)
    omega
  by_cases hd : M₀.graph.IsDanglingVertex A.val
  · -- a dangling class is a single sheet
    have h1 := hdng.1 A hd
    change M₀.vertexIndex ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, _⟩ = 1 at h1
    rw [vertexIndex_mk] at h1
    obtain ⟨k, hk⟩ := Set.ncard_eq_one.mp h1
    have hi : i ∈ {j | M₀.vertexRel ⟨w, hw⟩ i j} := (M₀.vertexRel _).iseqv.refl i
    have hj : j ∈ {j | M₀.vertexRel ⟨w, hw⟩ i j} := h
    rw [hk] at hi hj
    rw [show j = i from hj.trans hi.symm]
  · have h2 := two_le_ndDegree_of_not_isDanglingVertex M₀.connected_graph A.prop hd
    rw [ndDegree_eq_ncard_ndEdges] at h2
    have hnd : M₀.graph.ndDegree A.val = 2 := by rw [ndDegree_eq_ncard_ndEdges]; omega
    have hidx := M₀.toDTMorphism.edgeIndex_eq_vertexIndex_of_r_eq_zero (hr0 i) hnd
      fun e _ hde ↦ hdng.2 e hde
    -- a direction above an edge not in `S`
    have hV : (dirsOn (M₀ := M₀) hw Sᶜ i).Nonempty := by
      by_contra hV
      rw [Set.not_nonempty_iff_eq_empty] at hV
      rw [hunion, hV, Set.union_empty] at h2
      unfold TwoDir at h2S
      omega
    obtain ⟨e, he, heV⟩ := hV
    obtain ⟨hinc, -⟩ := M₀.graph_inc.mp he.1
    obtain ⟨⟨t, c⟩, het⟩ := e
    obtain ⟨k, hkc, hki⟩ := (M₀.graph_inc.mp he.1).2
    have hk : M₀.vertexRel ⟨w, hw⟩ k i := Quotient.exact hki
    have hsub : {k' | M₀.edgeRel t k k'} ⊆ {k' | M₀.vertexRel ⟨w, hw⟩ i k'} := fun k' hk' ↦
      (M₀.vertexRel _).iseqv.trans ((M₀.vertexRel _).iseqv.symm hk)
        (M₀.refinement ⟨w, hw⟩ t hinc hk')
    have hcard : {k' | M₀.edgeRel t k k'}.ncard = {k' | M₀.vertexRel ⟨w, hw⟩ i k'}.ncard := by
      have := hidx ⟨⟨t, c⟩, het⟩ he
      change {k' | Quotient.mk (M₀.edgeRel t) k' = c}.ncard =
        M₀.vertexIndex ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, _⟩ at this
      have hkc' : Quotient.mk (M₀.edgeRel t) k = c := hkc
      rw [vertexIndex_mk, ← hkc'] at this
      rw [← this]
      congr 1
      ext k'
      exact ⟨fun h' ↦ Quotient.sound ((M₀.edgeRel t).iseqv.symm h'),
        fun h' ↦ (M₀.edgeRel t).iseqv.symm (Quotient.exact h')⟩
    have heq := Set.eq_of_subset_of_ncard_le hsub hcard.ge (Set.toFinite _)
    have hi' : i ∈ {k' | M₀.edgeRel t k k'} := heq ▸ (M₀.vertexRel _).iseqv.refl i
    have hj' : j ∈ {k' | M₀.edgeRel t k k'} := heq ▸ h
    exact le_edgeJoin hinc heV
      ((M₀.edgeRel t).iseqv.trans ((M₀.edgeRel t).iseqv.symm hi') hj')


/-- DV19, §6.7, Case {w4}: with `r₀ = 0` above `w` and dangling-no-glue, every class of `∼w` is
joined by the two sides. A class without two directions on a side has no direction (it is a
single sheet) or one on each side, of index `|A₀|`, whose class is then all of `A₀`. -/
theorem w4_hcover (hdng : M₀.toDTMorphism.DanglingNoGlue)
    (hr0 : ∀ i : Fin d,
      M₀.toDTMorphism.r ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ = 0)
    (S : Set β) (i j : Fin d) (h : M₀.vertexRel ⟨w, hw⟩ i j) :
    TwoDir (M₀ := M₀) hw S i ∨ TwoDir (M₀ := M₀) hw Sᶜ i ∨ edgeJoin M₀ (w := w) S i j ∨
      edgeJoin M₀ (w := w) Sᶜ i j := by
  classical
  have : Finite V(T₀) := M₀.finite_vertexSet.to_subtype
  have : Finite E(T₀) := M₀.finite_edgeSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  by_cases h2S : TwoDir (M₀ := M₀) hw S i
  · exact .inl h2S
  by_cases h2V : TwoDir (M₀ := M₀) hw Sᶜ i
  · exact .inr (.inl h2V)
  exact .inr (.inr (.inr (w4_edgeJoin_compl_of_not_twoDir hdng hr0 S h2S h2V j h)))

/-- (K3) Riemann–Hurwitz with equality at a class `A = [w, i]` with `r₀(A) = 0` and `val w = 4`:
the classes of the edges at `w` inside `A` number `2|A| + 2`. -/
theorem sum_ncard_classes_eq_of_r_eq_zero (hdeg : T₀.degree w = 4) (i : Fin d)
    (hr : M₀.toDTMorphism.r ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ = 0) :
    (∑ᶠ (t : E(T₀)) (_ : T₀.Inc t.val w),
      (Quotient.mk (M₀.edgeRel t) '' {j | M₀.vertexRel ⟨w, hw⟩ i j}).ncard) =
      2 * {j | M₀.vertexRel ⟨w, hw⟩ i j}.ncard + 2 := by
  have h := M₀.toDTMorphism_r_mk ⟨w, hw⟩ i (M₀.mem_vertexSet_graph _)
  rw [hr] at h
  change (0 : ℤ) = _ - 2 - _ * (((T₀.degree w : ℕ) : ℤ) - 2) at h
  rw [hdeg] at h
  push_cast at h
  omega

omit [T₀.Loopless] in
/-- (K1) An edge at `w` whose classes in the class `[w, i]` are all dangling is the identity
there (dangling-no-glue). -/
theorem eq_of_edgeRel_of_forall_isDanglingEdge (hdang : W4DanglingEdge (M₀ := M₀) (w := w))
    {e : E(T₀)} (he : T₀.Inc e.val w) {i : Fin d}
    (hno : ∀ j, M₀.vertexRel ⟨w, hw⟩ i j → M₀.graph.IsDanglingEdge
      (⟨e, Quotient.mk _ j⟩ : Σ t : E(T₀), Quotient (M₀.edgeRel t)))
    {j k : Fin d} (hj : M₀.vertexRel ⟨w, hw⟩ i j) (hjk : M₀.edgeRel e j k) : j = k := by
  rcases hdang e he j k hjk with h | h
  · exact h
  · exact absurd (hno j hj) h

/-- The tree edge `t` at `w` carries a direction of the class `[w, i]`. -/
def HasDirAt (t : E(T₀)) (i : Fin d) : Prop :=
  ∃ e ∈ M₀.graph.ndEdges (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)),
    M₀.toDTMorphism.edgeMap e = t

omit [T₀.Loopless] in
/-- A class `⟨t, [j]⟩` at a sheet `j` of `[w, i]` that is not dangling is a direction of
`[w, i]` over `t`. -/
theorem mem_ndEdges_of_not_isDanglingEdge {t : E(T₀)} (ht : T₀.Inc t.val w) {i j : Fin d}
    (hj : M₀.vertexRel ⟨w, hw⟩ i j)
    (hnd : ¬ M₀.graph.IsDanglingEdge
      (⟨t, Quotient.mk _ j⟩ : Σ t : E(T₀), Quotient (M₀.edgeRel t))) :
    (⟨⟨t, Quotient.mk _ j⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)) :=
  ⟨M₀.graph_inc.mpr ⟨ht, j, rfl, Quotient.sound ((M₀.vertexRel _).iseqv.symm hj)⟩, hnd⟩

/-- An edge `t` at `w` without a direction of `[w, i]` is the identity on the class. -/
theorem eq_of_edgeRel_of_not_hasDirAt (hdang : W4DanglingEdge (M₀ := M₀) (w := w)) {t : E(T₀)}
    (ht : T₀.Inc t.val w) {i : Fin d} (hno : ¬ HasDirAt (M₀ := M₀) (hw := hw) t i) {j k : Fin d}
    (hj : M₀.vertexRel ⟨w, hw⟩ i j) (hjk : M₀.edgeRel t j k) : j = k := by
  rcases hdang t ht j k hjk with h | h
  · exact h
  · exact absurd ⟨_, mem_ndEdges_of_not_isDanglingEdge ht hj h, rfl⟩ hno

/-- With distinct directions above distinct edges (`r₀ = 0`), an edge `t` at `w` with a direction
`e` of `[w, i]` joins two distinct sheets of the class only inside the class of `e`. -/
theorem mk_eq_of_edgeRel_of_ne (hdang : W4DanglingEdge (M₀ := M₀) (w := w)) {t : E(T₀)}
    (ht : T₀.Inc t.val w) {i : Fin d}
    (hinj : Set.InjOn M₀.toDTMorphism.edgeMap (M₀.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x))))
    {e : E(M₀.graph)}
    (he : e ∈ M₀.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)))
    (het : M₀.toDTMorphism.edgeMap e = t) {j k : Fin d} (hj : M₀.vertexRel ⟨w, hw⟩ i j)
    (hjk : M₀.edgeRel t j k) (hne : j ≠ k) :
    (⟨⟨t, Quotient.mk _ j⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) = e := by
  rcases hdang t ht j k hjk with h | h
  · exact absurd h hne
  · exact hinj (mem_ndEdges_of_not_isDanglingEdge ht hj h) he het.symm

/-- A side `X` whose edges at `w` are `a ≠ b` carries two directions of `[w, i]` iff both `a` and
`b` carry one (directions above distinct edges, `r₀ = 0`). -/
theorem twoDir_iff {X : Set β} {a b : E(T₀)} (hab : a ≠ b)
    (hX : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ X ↔ t = a ∨ t = b)) {i : Fin d}
    (hinj : Set.InjOn M₀.toDTMorphism.edgeMap (M₀.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)))) :
    TwoDir (M₀ := M₀) hw X i ↔ HasDirAt (M₀ := M₀) (hw := hw) a i ∧
      HasDirAt (M₀ := M₀) (hw := hw) b i := by
  have : Finite E(T₀) := M₀.finite_edgeSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have hab' : ∀ e ∈ dirsOn (M₀ := M₀) hw X i,
      M₀.toDTMorphism.edgeMap e = a ∨ M₀.toDTMorphism.edgeMap e = b := fun e he ↦ by
    have hinc : T₀.Inc (M₀.toDTMorphism.edgeMap e).val w :=
      M₀.toDTMorphism.map_inc (x := ⟨_, M₀.mem_vertexSet_graph _⟩) he.1.1
    exact (hX _ hinc).mp he.2
  constructor
  · intro h2
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp
      (show 1 < (dirsOn (M₀ := M₀) hw X i).ncard by unfold TwoDir at h2; omega)
    have himg : M₀.toDTMorphism.edgeMap e₁ ≠ M₀.toDTMorphism.edgeMap e₂ := fun h' ↦
      hne (hinj he₁.1 he₂.1 h')
    rcases hab' e₁ he₁ with h₁ | h₁ <;> rcases hab' e₂ he₂ with h₂ | h₂
    · exact absurd (h₁.trans h₂.symm) himg
    · exact ⟨⟨e₁, he₁.1, h₁⟩, ⟨e₂, he₂.1, h₂⟩⟩
    · exact ⟨⟨e₂, he₂.1, h₂⟩, ⟨e₁, he₁.1, h₁⟩⟩
    · exact absurd (h₁.trans h₂.symm) himg
  · rintro ⟨⟨ea, hea, ha⟩, ⟨eb, heb, hb⟩⟩
    have hne : ea ≠ eb := fun h' ↦ hab (ha.symm.trans ((congrArg _ h').trans hb))
    have hinca : T₀.Inc a.val w :=
      ha ▸ M₀.toDTMorphism.map_inc (x := ⟨_, M₀.mem_vertexSet_graph _⟩) hea.1
    have hincb : T₀.Inc b.val w :=
      hb ▸ M₀.toDTMorphism.map_inc (x := ⟨_, M₀.mem_vertexSet_graph _⟩) heb.1
    have hsub : ({ea, eb} : Set E(M₀.graph)) ⊆ dirsOn (M₀ := M₀) hw X i := by
      rintro _ (rfl | rfl)
      · exact ⟨hea, ha ▸ (hX a hinca).mpr (.inl rfl)⟩
      · exact ⟨heb, hb ▸ (hX b hincb).mpr (.inr rfl)⟩
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_pair hne] at this
    exact this

/-- On `[w, i]`, if `b` carries no direction, the join of the side `X = {a, b}` is `∼a`. -/
theorem edgeRel_of_edgeJoin_of_not_hasDirAt (hdang : W4DanglingEdge (M₀ := M₀) (w := w))
    {X : Set β} {a b : E(T₀)} (hX : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ X ↔ t = a ∨ t = b))
    {i : Fin d} (hnb : ¬ HasDirAt (M₀ := M₀) (hw := hw) b i) :
    ∀ j k, M₀.vertexRel ⟨w, hw⟩ i j → edgeJoin M₀ (w := w) X j k → M₀.edgeRel a j k :=
  edgeJoin_le_on hw X (M₀.edgeRel a) fun e he heX j k hj hjk ↦ by
    rcases (hX e he).mp heX with rfl | rfl
    · exact hjk
    · rw [eq_of_edgeRel_of_not_hasDirAt hdang he hnb hj hjk]

/-- On `[w, i]`, if neither edge of the side `X = {a, b}` carries a direction, its join is the
identity. -/
theorem eq_of_edgeJoin_of_not_hasDirAt (hdang : W4DanglingEdge (M₀ := M₀) (w := w))
    {X : Set β} {a b : E(T₀)} (hX : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ X ↔ t = a ∨ t = b))
    {i : Fin d} (hna : ¬ HasDirAt (M₀ := M₀) (hw := hw) a i)
    (hnb : ¬ HasDirAt (M₀ := M₀) (hw := hw) b i) :
    ∀ j k, M₀.vertexRel ⟨w, hw⟩ i j → edgeJoin M₀ (w := w) X j k → j = k := by
  intro j k hj hjk
  have := edgeJoin_le_on hw X (⊥ : Setoid (Fin d)) (fun e he heX j k hj hjk ↦ by
    rw [Setoid.bot_def]
    rcases (hX e he).mp heX with rfl | rfl
    · exact eq_of_edgeRel_of_not_hasDirAt hdang he hna hj hjk
    · exact eq_of_edgeRel_of_not_hasDirAt hdang he hnb hj hjk) j k hj hjk
  rwa [Setoid.bot_def] at this

/-- DV19, §6.7, Case {w4} (RH at `u`): at a class `[w, i]` with `r₀ = 0`, the new vertex `[i]` on
the side `X` (edges `a`, `b` at `w`; the other side `Y`, with `p`, `q`) has `r = 0`: the classes
of `∼t₁ = sideRel X ⊓ sideRel Y` and of `∼a`, `∼b` inside it number `|[i]| + 2`. -/
theorem w4_classCount (hdang : W4DanglingEdge (M₀ := M₀) (w := w)) {X Y : Set β}
    {a b p q : E(T₀)} (hab : a ≠ b) (hpq : p ≠ q) (hap : a ≠ p) (haq : a ≠ q) (hbp : b ≠ p)
    (hbq : b ≠ q) (hinc : ∀ t : E(T₀), T₀.Inc t.val w → t = a ∨ t = b ∨ t = p ∨ t = q)
    (hX : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ X ↔ t = a ∨ t = b))
    (hY : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ Y ↔ t = p ∨ t = q))
    (ha : T₀.Inc a.val w) (hb : T₀.Inc b.val w) (hp : T₀.Inc p.val w) (hq : T₀.Inc q.val w)
    (i : Fin d) (hinj : Set.InjOn M₀.toDTMorphism.edgeMap (M₀.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x))))
    (hnd3 : (M₀.graph.ndEdges
        (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x))).ncard ≤ 3)
    (hidx2 : (M₀.graph.ndEdges
        (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x))).ncard = 2 →
      ∀ e ∈ M₀.graph.ndEdges (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)),
        M₀.edgeIndex e = M₀.vertexIndex ⟨
            (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x))
            , M₀.mem_vertexSet_graph _⟩)
    (hK3 : (Quotient.mk (M₀.edgeRel a) '' {j | M₀.vertexRel ⟨w, hw⟩ i j}).ncard +
      (Quotient.mk (M₀.edgeRel b) '' {j | M₀.vertexRel ⟨w, hw⟩ i j}).ncard +
      (Quotient.mk (M₀.edgeRel p) '' {j | M₀.vertexRel ⟨w, hw⟩ i j}).ncard +
      (Quotient.mk (M₀.edgeRel q) '' {j | M₀.vertexRel ⟨w, hw⟩ i j}).ncard =
      2 * {j | M₀.vertexRel ⟨w, hw⟩ i j}.ncard + 2) :
    (Quotient.mk (sideRel M₀ hw X ⊓ sideRel M₀ hw Y) '' {j | sideRel M₀ hw X i j}).ncard +
      (Quotient.mk (M₀.edgeRel a) '' {j | sideRel M₀ hw X i j}).ncard +
      (Quotient.mk (M₀.edgeRel b) '' {j | sideRel M₀ hw X i j}).ncard =
      {j | sideRel M₀ hw X i j}.ncard + 2 := by
  classical
  have : Finite E(T₀) := M₀.finite_edgeSet.to_subtype
  have : Finite V(T₀) := M₀.finite_vertexSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  set A := {j | M₀.vertexRel ⟨w, hw⟩ i j} with hAdef
  set C := {j | sideRel M₀ hw X i j} with hCdef
  have hCA : ∀ j ∈ C, M₀.vertexRel ⟨w, hw⟩ i j := fun j hj ↦ hj.1
  have hiC : i ∈ C := (sideRel M₀ hw X).iseqv.refl i
  have hCrel : ∀ j ∈ C, ∀ k ∈ C, sideRel M₀ hw X j k := fun j hj k hk ↦
    (sideRel M₀ hw X).iseqv.trans ((sideRel M₀ hw X).iseqv.symm hj) hk
  -- the singleton case
  have hsing : C = {i} → (Quotient.mk (sideRel M₀ hw X ⊓ sideRel M₀ hw Y) '' C).ncard +
      (Quotient.mk (M₀.edgeRel a) '' C).ncard + (Quotient.mk (M₀.edgeRel b) '' C).ncard =
      C.ncard + 2 := fun h ↦ by
    rw [h, ncard_image_mk_singleton, ncard_image_mk_singleton, ncard_image_mk_singleton,
      Set.ncard_singleton]
  -- directions lie over `a`, `b`, `p`, `q`
  have himg : ∀ e ∈ M₀.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x))
      , M₀.toDTMorphism.edgeMap e = a ∨
      M₀.toDTMorphism.edgeMap e = b ∨ M₀.toDTMorphism.edgeMap e = p ∨
      M₀.toDTMorphism.edgeMap e = q := fun e he ↦
    hinc _ (M₀.toDTMorphism.map_inc (x := ⟨_, M₀.mem_vertexSet_graph _⟩) he.1)
  have hndg : ∀ e ∈ M₀.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)),
      ¬ M₀.graph.IsDanglingVertex
        (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)) := fun e he ↦
    not_isDanglingVertex_of_inc (by rw [edgeSet_deleteDangling]; exact ⟨e.prop, he.2⟩) he.1
  have hAi : i ∈ A := (M₀.vertexRel _).iseqv.refl i
  have hinjE : ∀ {e e' : E(M₀.graph)}, e ∈ M₀.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)) →
      e' ∈ M₀.graph.ndEdges (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)) →
      M₀.toDTMorphism.edgeMap e ≠ M₀.toDTMorphism.edgeMap e' → e ≠ e' :=
    fun _ _ h' hee ↦ h' (congrArg _ hee)
  -- (Y) the relation of the side `Y` is whole on `A` when the side `X` has exactly one
  -- direction `es` (over `s`, the other edge `s'` without one)
  have hYwhole : ∀ s s', (s = a ∧ s' = b ∨ s = b ∧
    s' = a) → ∀ es ∈ M₀.graph.ndEdges
        (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)),
      M₀.toDTMorphism.edgeMap es = s → ¬ HasDirAt (M₀ := M₀) (hw := hw) s' i →
      ∀ j k, M₀.vertexRel ⟨w, hw⟩ i j → M₀.vertexRel ⟨w, hw⟩ i k → sideRel M₀ hw Y j k := by
    intro s s' hss es hes hess hs' j k hj hk
    have hjk : M₀.vertexRel ⟨w, hw⟩ j k := (M₀.vertexRel _).iseqv.trans
      ((M₀.vertexRel _).iseqv.symm hj) hk
    by_cases h2Y : TwoDir (M₀ := M₀) hw Y i
    · exact ⟨hjk, .inl ((twoDir_congr Y hj).mp h2Y)⟩
    rw [twoDir_iff hpq hY hinj] at h2Y
    -- one of `p`, `q` carries a direction `er`; then `Neigh_nd = {es, er}`, so `|er| = |A|`
    have key : ∀ r r', (r = p ∧ r' = q ∨ r = q ∧ r' = p) →
        HasDirAt (M₀ := M₀) (hw := hw) r i → ¬ HasDirAt (M₀ := M₀) (hw := hw) r' i →
        sideRel M₀ hw Y j k := by
      intro r r' hrr ⟨er, her, herr⟩ hr'
      have hsr : s ≠ r := by
        rcases hss with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases hrr with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
      have hne : es ≠ er := fun h' ↦ hsr (hess.symm.trans ((congrArg _ h').trans herr))
      have hnd : M₀.graph.ndEdges
          (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)) = {es, er} := by
        ext e
        refine ⟨fun he ↦ ?_, by rintro (rfl | rfl); exacts [hes, her]⟩
        have hall := himg e he
        by_cases hes' : M₀.toDTMorphism.edgeMap e = s
        · exact .inl (hinj he hes (hes'.trans hess.symm))
        by_cases her' : M₀.toDTMorphism.edgeMap e = r
        · exact .inr (hinj he her (her'.trans herr.symm))
        exfalso
        have hs'r' : M₀.toDTMorphism.edgeMap e = s' ∨ M₀.toDTMorphism.edgeMap e = r' := by
          rcases hss with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hrr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            tauto
        rcases hs'r' with h' | h'
        · exact hs' ⟨e, he, h'⟩
        · exact hr' ⟨e, he, h'⟩
      have hidx := hidx2 (by rw [hnd, Set.ncard_pair hne]) er her
      rcases er with ⟨⟨t, c⟩, het⟩
      have htr : t = r := herr
      subst htr
      have hrw : T₀.Inc t.val w := by
        rcases hrr with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [hp, hq]
      have hfill := edgeRel_of_edgeIndex_eq_vertexIndex hrw her.1 hidx j k hj hk
      have hrY : t.val ∈ Y := (hY t hrw).mpr (by
        rcases hrr with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [.inl rfl, .inr rfl])
      exact edgeJoin_le_sideRel hw Y (le_edgeJoin hrw hrY hfill)
    by_cases hp' : HasDirAt (M₀ := M₀) (hw := hw) p i
    · exact key p q (.inl ⟨rfl, rfl⟩) hp' fun hq' ↦ h2Y ⟨hp', hq'⟩
    by_cases hq' : HasDirAt (M₀ := M₀) (hw := hw) q i
    · exact key q p (.inr ⟨rfl, rfl⟩) hq' hp'
    -- otherwise `Neigh_nd = {es}`, against `nd ≥ 2`
    exfalso
    have hsub : M₀.graph.ndEdges
        (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)) ⊆ {es} := by
      intro e he
      by_cases hes' : M₀.toDTMorphism.edgeMap e = s
      · exact hinj he hes (hes'.trans hess.symm)
      exfalso
      have hall := himg e he
      have hs'e : M₀.toDTMorphism.edgeMap e ≠ s' := fun h' ↦ hs' ⟨e, he, h'⟩
      have hpe : M₀.toDTMorphism.edgeMap e ≠ p := fun h' ↦ hp' ⟨e, he, h'⟩
      have hqe : M₀.toDTMorphism.edgeMap e ≠ q := fun h' ↦ hq' ⟨e, he, h'⟩
      rcases hss with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    have h2 := two_le_ndDegree_of_not_isDanglingVertex M₀.connected_graph
      (M₀.mem_vertexSet_graph (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)))
      (hndg es hes)
    rw [ndDegree_eq_ncard_ndEdges] at h2
    have := Set.ncard_le_ncard hsub (Set.finite_singleton es)
    rw [Set.ncard_singleton] at this
    omega
  -- (X1) the side `X` has exactly one direction `es`, over `s`
  have hone : ∀ s s', (s = a ∧ s' = b ∨ s = b ∧ s' = a) →
      HasDirAt (M₀ := M₀) (hw := hw) s i → ¬ HasDirAt (M₀ := M₀) (hw := hw) s' i →
      (Quotient.mk (sideRel M₀ hw X ⊓ sideRel M₀ hw Y) '' C).ncard +
        (Quotient.mk (M₀.edgeRel s) '' C).ncard + (Quotient.mk (M₀.edgeRel s') '' C).ncard =
        C.ncard + 2 := by
    intro s s' hss ⟨es, hes, hess⟩ hs'
    have hsw : T₀.Inc s.val w := by rcases hss with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [ha, hb]
    have hs'w : T₀.Inc s'.val w := by rcases hss with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [hb, ha]
    have hX' : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ X ↔ t = s ∨ t = s') := fun t ht ↦ by
      rw [hX t ht]
      rcases hss with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact or_comm
    have hn2 : ¬ TwoDir (M₀ := M₀) hw X i := fun h2 ↦
      hs' ((twoDir_iff (by rcases hss with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hab, hab.symm])
        hX' hinj).mp h2).2
    -- the class of `i` on the side `X` is its class under `∼s`
    have hCs : ∀ j, j ∈ C ↔ M₀.edgeRel s i j := fun j ↦ by
      constructor
      · rintro ⟨hj, h2 | hJ⟩
        · exact absurd h2 hn2
        · exact edgeRel_of_edgeJoin_of_not_hasDirAt hdang hX' hs' i j hAi hJ
      · intro h'
        exact edgeJoin_le_sideRel hw X (le_edgeJoin hsw ((hX' s hsw).mpr (.inl rfl)) h')
    have hs'id : ∀ j ∈ C, ∀ k ∈ C, M₀.edgeRel s' j k → j = k := fun j hj k _ h' ↦
      eq_of_edgeRel_of_not_hasDirAt hdang hs'w hs' (hCA j hj) h'
    by_cases hi : (⟨⟨s, Quotient.mk _ i⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) = es
    · -- `C` is the class of the direction: one class of `∼s`, `|C|` of `∼s'`, one of `∼t₁`
      rw [ncard_image_mk_eq_one ⟨i, hiC⟩ (fun j hj k hk ↦ (M₀.edgeRel s).iseqv.trans
          ((M₀.edgeRel s).iseqv.symm ((hCs j).mp hj)) ((hCs k).mp hk)),
        ncard_image_mk_eq_ncard hs'id,
        ncard_image_mk_eq_one (r := sideRel M₀ hw X ⊓ sideRel M₀ hw Y) ⟨i, hiC⟩
          (fun j hj k hk ↦ ⟨hCrel j hj k hk,
            hYwhole s s' hss es hes hess hs' j k (hCA j hj) (hCA k hk)⟩)]
      omega
    · -- `C` is the single sheet `i`
      have hCi : C = {i} := by
        ext j
        refine ⟨fun hj ↦ ?_, by rintro rfl; exact hiC⟩
        by_contra hji
        exact hi (mk_eq_of_edgeRel_of_ne hdang hsw hinj hes hess hAi ((hCs j).mp hj)
          (Ne.symm hji))
      rw [hCi, ncard_image_mk_singleton, ncard_image_mk_singleton, ncard_image_mk_singleton,
        Set.ncard_singleton]
  by_cases hda : HasDirAt (M₀ := M₀) (hw := hw) a i <;>
    by_cases hdb : HasDirAt (M₀ := M₀) (hw := hw) b i
  · -- (X2) two directions on `X`: `C = A`
    have h2X : TwoDir (M₀ := M₀) hw X i := (twoDir_iff hab hX hinj).mpr ⟨hda, hdb⟩
    have hCeq : C = A := Set.ext fun j ↦ ⟨fun hj ↦ hj.1, fun hj ↦ ⟨hj, .inl h2X⟩⟩
    -- not all four edges carry directions (`nd ≤ 3`)
    have hpq' : ¬ (HasDirAt (M₀ := M₀) (hw := hw) p i ∧ HasDirAt (M₀ := M₀) (hw := hw) q i) := by
      rintro ⟨⟨ep, hep, hepp⟩, ⟨eq, heq, heqq⟩⟩
      obtain ⟨ea, hea, heaa⟩ := hda
      obtain ⟨eb, heb, hebb⟩ := hdb
      have hsub : ({ea, eb, ep, eq} : Set E(M₀.graph)) ⊆ M₀.graph.ndEdges
          (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)) := by
        rintro _ (rfl | rfl | rfl | rfl) <;> assumption
      have h4 : ({ea, eb, ep, eq} : Set E(M₀.graph)).ncard = 4 := by
        rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair]
        · exact hinjE hep heq (by rw [hepp, heqq]; exact hpq)
        · rintro (h' | h')
          · exact hinjE heb hep (by rw [hebb, hepp]; exact hbp) h'
          · exact hinjE heb heq (by rw [hebb, heqq]; exact hbq) h'
        · rintro (h' | h' | h')
          · exact hinjE hea heb (by rw [heaa, hebb]; exact hab) h'
          · exact hinjE hea hep (by rw [heaa, hepp]; exact hap) h'
          · exact hinjE hea heq (by rw [heaa, heqq]; exact haq) h'
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      omega
    -- the side `Y` has at most one direction, over `r'`; `∼t₁ = ∼r'` on `A`
    have hY1 : ∀ r r', (r = p ∧ r' = q ∨ r = q ∧ r' = p) →
        ¬ HasDirAt (M₀ := M₀) (hw := hw) r i →
        (Quotient.mk (sideRel M₀ hw X ⊓ sideRel M₀ hw Y) '' C).ncard +
          (Quotient.mk (M₀.edgeRel a) '' C).ncard + (Quotient.mk (M₀.edgeRel b) '' C).ncard =
          C.ncard + 2 := by
      intro r r' hrr hr
      have hrw : T₀.Inc r.val w := by rcases hrr with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [hp, hq]
      have hr'w : T₀.Inc r'.val w := by rcases hrr with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [hq, hp]
      have hY' : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ Y ↔ t = r' ∨ t = r) := fun t ht ↦ by
        rw [hY t ht]
        rcases hrr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact or_comm
        · rfl
      have hn2Y : ¬ TwoDir (M₀ := M₀) hw Y i := fun h2 ↦
        hr (by
          have := (twoDir_iff (by rcases hrr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hpq.symm, hpq])
            hY' hinj).mp h2
          exact this.2)
      have htr : ∀ j ∈ A, ∀ k ∈ A, (sideRel M₀ hw X ⊓ sideRel M₀ hw Y) j k ↔
          M₀.edgeRel r' j k := fun j hj k hk ↦ by
        constructor
        · rintro ⟨-, hjk, h2 | hJ⟩
          · exact absurd ((twoDir_congr Y hj).mpr h2) hn2Y
          · exact edgeRel_of_edgeJoin_of_not_hasDirAt hdang hY' hr j k hj hJ
        · intro h'
          have hjk : M₀.vertexRel ⟨w, hw⟩ j k := M₀.refinement ⟨w, hw⟩ r' hr'w h'
          exact ⟨⟨hjk, .inl ((twoDir_congr X hj).mp h2X)⟩,
            edgeJoin_le_sideRel hw Y (le_edgeJoin hr'w ((hY' r' hr'w).mpr (.inl rfl)) h')⟩
      have hct : (Quotient.mk (sideRel M₀ hw X ⊓ sideRel M₀ hw Y) '' A).ncard =
          (Quotient.mk (M₀.edgeRel r') '' A).ncard :=
        ncard_image_eq_of_iff fun j hj k hk ↦ by rw [Quotient.eq, Quotient.eq]; exact htr j hj k hk
      have hcr : (Quotient.mk (M₀.edgeRel r) '' A).ncard = A.ncard :=
        ncard_image_mk_eq_ncard fun j hj k _ h' ↦
          eq_of_edgeRel_of_not_hasDirAt hdang hrw hr hj h'
      rw [hCeq, hct]
      rcases hrr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    by_cases hq' : HasDirAt (M₀ := M₀) (hw := hw) q i
    · exact hY1 p q (.inl ⟨rfl, rfl⟩) fun hp' ↦ hpq' ⟨hp', hq'⟩
    · exact hY1 q p (.inr ⟨rfl, rfl⟩) hq'
  · exact hone a b (.inl ⟨rfl, rfl⟩) hda hdb
  · have := hone b a (.inr ⟨rfl, rfl⟩) hdb hda
    omega
  · -- (X0) no direction on `X`: `C` is the single sheet `i`
    apply hsing
    ext j
    refine ⟨fun hj ↦ ?_, by rintro rfl; exact hiC⟩
    obtain ⟨-, h2 | hJ⟩ := hj
    · exact absurd ((twoDir_iff hab hX hinj).mp h2).1 hda
    · exact (eq_of_edgeJoin_of_not_hasDirAt hdang hX hda hdb i j hAi hJ).symm

omit [T₀.Loopless] in
/-- A sum over the edges at `w` on a side `X = {a, b}`. -/
theorem finsum_inc_side_eq_add {X : Set β} {a b : E(T₀)} (hab : a ≠ b) (ha : T₀.Inc a.val w)
    (hb : T₀.Inc b.val w) (hX : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ X ↔ t = a ∨ t = b))
    {N : Type*} [AddCommMonoid N] (G : E(T₀) → N) :
    ∑ᶠ (e : E(T₀)) (_ : T₀.Inc e.val w ∧ e.val ∈ X), G e = G a + G b := by
  have hset : {e : E(T₀) | T₀.Inc e.val w ∧ e.val ∈ X} = {a, b} := by
    ext t
    constructor
    · rintro ⟨ht, htX⟩
      exact (hX t ht).mp htX
    · rintro (rfl | rfl)
      · exact ⟨ha, (hX _ ha).mpr (.inl rfl)⟩
      · exact ⟨hb, (hX _ hb).mpr (.inr rfl)⟩
  change ∑ᶠ e ∈ {e : E(T₀) | T₀.Inc e.val w ∧ e.val ∈ X}, G e = _
  rw [hset, finsum_mem_pair hab]

/-- DV19, §6.7, Case {w4}: Riemann–Hurwitz, with equality, at the new vertices above `u = some w`
of the member for the split `S` (`w4_classCount` on the side `S`). -/
theorem w4_rh_u (hdang : W4DanglingEdge (M₀ := M₀) (w := w)) {S : Set β}
    {a b p q : E(T₀)} (hab : a ≠ b) (hpq : p ≠ q) (hap : a ≠ p) (haq : a ≠ q) (hbp : b ≠ p)
    (hbq : b ≠ q) (hinc : ∀ t : E(T₀), T₀.Inc t.val w → t = a ∨ t = b ∨ t = p ∨ t = q)
    (hS : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ S ↔ t = a ∨ t = b))
    (hSc : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ Sᶜ ↔ t = p ∨ t = q))
    (ha : T₀.Inc a.val w) (hb : T₀.Inc b.val w) (hp : T₀.Inc p.val w) (hq : T₀.Inc q.val w)
    (hinj : ∀ i : Fin d, Set.InjOn M₀.toDTMorphism.edgeMap (M₀.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x))))
    (hnd3 : ∀ i : Fin d, (M₀.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x))).ncard ≤ 3)
    (hidx2 : ∀ i : Fin d, (M₀.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x))).ncard = 2 →
      ∀ e ∈ M₀.graph.ndEdges
        (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)),
        M₀.edgeIndex e = M₀.vertexIndex
          ⟨(⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)),
            M₀.mem_vertexSet_graph _⟩)
    (hK3 : ∀ i : Fin d, (Quotient.mk (M₀.edgeRel a) '' {j | M₀.vertexRel ⟨w, hw⟩ i j}).ncard +
      (Quotient.mk (M₀.edgeRel b) '' {j | M₀.vertexRel ⟨w, hw⟩ i j}).ncard +
      (Quotient.mk (M₀.edgeRel p) '' {j | M₀.vertexRel ⟨w, hw⟩ i j}).ncard +
      (Quotient.mk (M₀.edgeRel q) '' {j | M₀.vertexRel ⟨w, hw⟩ i j}).ncard =
      2 * {j | M₀.vertexRel ⟨w, hw⟩ i j}.ncard + 2)
    (hdegu : (T₀.regrow w S).degree (some w) = 3) (i : Fin d) :
    ((∑ᶠ (t : E(T₀.regrow w S)) (_ : (T₀.regrow w S).Inc t.val (some w)),
      (Quotient.mk (regrowEdgeRel M₀ w S (w4rt M₀ hw S) t) '' {j | w4ru M₀ hw S i j}).ncard :
        ℕ) : ℤ) - 2 =
      ({j | w4ru M₀ hw S i j}.ncard : ℤ) * (((T₀.regrow w S).degree (some w) : ℤ) - 2) := by
  have : Finite E(T₀) := M₀.finite_edgeSet.to_subtype
  have hcc := w4_classCount hdang hab hpq hap haq hbp hbq hinc hS hSc ha hb hp hq i (hinj i)
    (hnd3 i) (hidx2 i) (hK3 i)
  unfold w4rt w4ru w4rv
  rw [finsum_inc_regrow_some_self hw, hdegu]
  have hsum : ∑ᶠ (e : E(T₀)) (_ : T₀.Inc e.val w ∧ e.val ∈ S),
      (Quotient.mk (regrowEdgeRel M₀ w S (sideRel M₀ hw S ⊓ sideRel M₀ hw Sᶜ)
        ⟨some e.val, (some_mem_edgeSet_regrow hw).mpr e.prop⟩) '' {j | sideRel M₀ hw S i j}).ncard =
      (Quotient.mk (M₀.edgeRel a) '' {j | sideRel M₀ hw S i j}).ncard +
        (Quotient.mk (M₀.edgeRel b) '' {j | sideRel M₀ hw S i j}).ncard := by
    rw [finsum_inc_side_eq_add hab ha hb hS, regrowEdgeRel_some _ a.prop,
      regrowEdgeRel_some _ b.prop]
  rw [hsum]
  change (((Quotient.mk (sideRel M₀ hw S ⊓ sideRel M₀ hw Sᶜ) '' {j | sideRel M₀ hw S i j}).ncard +
    _ : ℕ) : ℤ) - 2 = _
  push_cast
  omega

/-- DV19, §6.7, Case {w4}: Riemann–Hurwitz, with equality, at the new vertices above `v = none`
(`w4_classCount` on the side `Sᶜ`). -/
theorem w4_rh_v (hdang : W4DanglingEdge (M₀ := M₀) (w := w)) {S : Set β}
    {a b p q : E(T₀)} (hab : a ≠ b) (hpq : p ≠ q) (hap : a ≠ p) (haq : a ≠ q) (hbp : b ≠ p)
    (hbq : b ≠ q) (hinc : ∀ t : E(T₀), T₀.Inc t.val w → t = a ∨ t = b ∨ t = p ∨ t = q)
    (hS : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ S ↔ t = a ∨ t = b))
    (hSc : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ Sᶜ ↔ t = p ∨ t = q))
    (ha : T₀.Inc a.val w) (hb : T₀.Inc b.val w) (hp : T₀.Inc p.val w) (hq : T₀.Inc q.val w)
    (hinj : ∀ i : Fin d, Set.InjOn M₀.toDTMorphism.edgeMap (M₀.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x))))
    (hnd3 : ∀ i : Fin d, (M₀.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x))).ncard ≤ 3)
    (hidx2 : ∀ i : Fin d, (M₀.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x))).ncard = 2 →
      ∀ e ∈ M₀.graph.ndEdges
        (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)),
        M₀.edgeIndex e = M₀.vertexIndex
          ⟨(⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)),
            M₀.mem_vertexSet_graph _⟩)
    (hK3 : ∀ i : Fin d, (Quotient.mk (M₀.edgeRel a) '' {j | M₀.vertexRel ⟨w, hw⟩ i j}).ncard +
      (Quotient.mk (M₀.edgeRel b) '' {j | M₀.vertexRel ⟨w, hw⟩ i j}).ncard +
      (Quotient.mk (M₀.edgeRel p) '' {j | M₀.vertexRel ⟨w, hw⟩ i j}).ncard +
      (Quotient.mk (M₀.edgeRel q) '' {j | M₀.vertexRel ⟨w, hw⟩ i j}).ncard =
      2 * {j | M₀.vertexRel ⟨w, hw⟩ i j}.ncard + 2)
    (hdegv : (T₀.regrow w S).degree none = 3) (i : Fin d) :
    ((∑ᶠ (t : E(T₀.regrow w S)) (_ : (T₀.regrow w S).Inc t.val none),
      (Quotient.mk (regrowEdgeRel M₀ w S (w4rt M₀ hw S) t) '' {j | w4rv M₀ hw S i j}).ncard :
        ℕ) : ℤ) - 2 =
      ({j | w4rv M₀ hw S i j}.ncard : ℤ) * (((T₀.regrow w S).degree none : ℤ) - 2) := by
  have : Finite E(T₀) := M₀.finite_edgeSet.to_subtype
  have hinc' : ∀ t : E(T₀), T₀.Inc t.val w → t = p ∨ t = q ∨ t = a ∨ t = b := fun t ht ↦ by
    have := hinc t ht
    tauto
  have hS' : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ Sᶜᶜ ↔ t = a ∨ t = b) := fun t ht ↦ by
    rw [compl_compl]; exact hS t ht
  have hcc := w4_classCount (Y := Sᶜᶜ) hdang hpq hab hap.symm hbp.symm haq.symm hbq.symm hinc'
    hSc hS' hp hq ha hb i (hinj i) (hnd3 i) (hidx2 i) (by have := hK3 i; omega)
  rw [compl_compl] at hcc
  unfold w4rt w4ru w4rv
  rw [finsum_inc_regrow_none hw, hdegv]
  have hsum : ∑ᶠ (e : E(T₀)) (_ : T₀.Inc e.val w ∧ e.val ∉ S),
      (Quotient.mk (regrowEdgeRel M₀ w S (sideRel M₀ hw S ⊓ sideRel M₀ hw Sᶜ)
        ⟨some e.val, (some_mem_edgeSet_regrow hw).mpr e.prop⟩) ''
          {j | sideRel M₀ hw Sᶜ i j}).ncard =
      (Quotient.mk (M₀.edgeRel p) '' {j | sideRel M₀ hw Sᶜ i j}).ncard +
        (Quotient.mk (M₀.edgeRel q) '' {j | sideRel M₀ hw Sᶜ i j}).ncard := by
    have := finsum_inc_side_eq_add (X := Sᶜ) hpq hp hq hSc (fun e : E(T₀) ↦
      (Quotient.mk (regrowEdgeRel M₀ w S (sideRel M₀ hw S ⊓ sideRel M₀ hw Sᶜ)
        ⟨some e.val, (some_mem_edgeSet_regrow hw).mpr e.prop⟩) '' {j | sideRel M₀ hw Sᶜ i j}).ncard)
    rw [regrowEdgeRel_some _ p.prop, regrowEdgeRel_some _ q.prop] at this
    exact this
  rw [hsum, inf_comm]
  change (((Quotient.mk (sideRel M₀ hw Sᶜ ⊓ sideRel M₀ hw S) '' {j | sideRel M₀ hw Sᶜ i j}).ncard +
    _ : ℕ) : ℤ) - 2 = _
  push_cast
  omega

variable (hw) in
/-- DV19, §6.7, Case {w4}: the relations of the member for the split `S`, given that every class
of `∼w` is joined by the two sides (`hcover`) and the Riemann–Hurwitz conditions at `u` and `v`. -/
def w4RegrowSetoids (S : Set β)
    (hcover : ∀ i j, M₀.vertexRel ⟨w, hw⟩ i j → TwoDir (M₀ := M₀) hw S i ∨
      TwoDir (M₀ := M₀) hw Sᶜ i ∨ edgeJoin M₀ (w := w) S i j ∨ edgeJoin M₀ (w := w) Sᶜ i j)
    (hrhu : ∀ i, ((∑ᶠ (t : E(T₀.regrow w S)) (_ : (T₀.regrow w S).Inc t.val (some w)),
      (Quotient.mk (regrowEdgeRel M₀ w S (w4rt M₀ hw S) t) '' {j | w4ru M₀ hw S i j}).ncard :
        ℕ) : ℤ) - 2 ≥
      ({j | w4ru M₀ hw S i j}.ncard : ℤ) * (((T₀.regrow w S).degree (some w) : ℤ) - 2))
    (hrhv : ∀ i, ((∑ᶠ (t : E(T₀.regrow w S)) (_ : (T₀.regrow w S).Inc t.val none),
      (Quotient.mk (regrowEdgeRel M₀ w S (w4rt M₀ hw S) t) '' {j | w4rv M₀ hw S i j}).ncard :
        ℕ) : ℤ) - 2 ≥
      ({j | w4rv M₀ hw S i j}.ncard : ℤ) * (((T₀.regrow w S).degree none : ℤ) - 2)) :
    RegrowSetoids M₀ w S hw where
  ru := w4ru M₀ hw S
  rv := w4rv M₀ hw S
  rt := w4rt M₀ hw S
  rt_le_u := inf_le_left
  rt_le_v := inf_le_right
  sup_eq := by
    refine le_antisymm (sup_le (sideRel_le hw S) (sideRel_le hw Sᶜ)) fun i j h ↦ ?_
    rcases hcover i j h with hu | hv | hu | hv
    · exact (le_sup_left : w4ru M₀ hw S ≤ _) ⟨h, .inl hu⟩
    · exact (le_sup_right : w4rv M₀ hw S ≤ _) ⟨h, .inl hv⟩
    · exact (le_sup_left : w4ru M₀ hw S ≤ _) ⟨h, .inr hu⟩
    · exact (le_sup_right : w4rv M₀ hw S ≤ _) ⟨h, .inr hv⟩
  le_u e he heS := (le_edgeJoin he heS).trans (edgeJoin_le_sideRel hw S)
  le_v e he heS := (le_edgeJoin he heS).trans (edgeJoin_le_sideRel hw Sᶜ)
  rh_u := hrhu
  rh_v := hrhv

/-- DV19, §6.7, Case {w4}: the member is change-minimal at `u = some w`: every vertex above `u`
has `r = 0` (RH with equality, `w4_rh_u`) and `u` has valency 3. -/
theorem w4_isChangeMinimalAt_u (S : Set β)
    (hcover : ∀ i j, M₀.vertexRel ⟨w, hw⟩ i j → TwoDir (M₀ := M₀) hw S i ∨
      TwoDir (M₀ := M₀) hw Sᶜ i ∨ edgeJoin M₀ (w := w) S i j ∨ edgeJoin M₀ (w := w) Sᶜ i j)
    (hrhu hrhv) (hequ : ∀ i, ((∑ᶠ (t : E(T₀.regrow w S)) (_ : (T₀.regrow w S).Inc t.val (some w)),
      (Quotient.mk (regrowEdgeRel M₀ w S (w4rt M₀ hw S) t) '' {j | w4ru M₀ hw S i j}).ncard :
        ℕ) : ℤ) - 2 =
      ({j | w4ru M₀ hw S i j}.ncard : ℤ) * (((T₀.regrow w S).degree (some w) : ℤ) - 2))
    (hdegu : (T₀.regrow w S).degree (some w) = 3) :
    (regrowDatum (w4RegrowSetoids hw S hcover hrhu hrhv)).toDTMorphism.IsChangeMinimalAt
      ⟨some w, some_mem_vertexSet_regrow.mpr hw⟩ := by
  classical
  set D := regrowDatum (w4RegrowSetoids hw S hcover hrhu hrhv)
  have : (T₀.regrow w S).Loopless := D.isTree.loopless
  have hz : ∀ A : V(D.graph),
      D.toDTMorphism.vertexMap A = ⟨some w, some_mem_vertexSet_regrow.mpr hw⟩ →
      D.toDTMorphism.r A = 0 := by
    rintro ⟨⟨x, c⟩, hA⟩ hx
    change x = _ at hx
    subst hx
    obtain ⟨i, rfl⟩ := Quotient.exists_rep c
    rw [D.toDTMorphism_r_mk]
    have hrel : D.vertexRel ⟨some w, some_mem_vertexSet_regrow.mpr hw⟩ = w4ru M₀ hw S :=
      regrowVertexRel_self (M₀ := M₀) (S := S) (w4ru M₀ hw S) (w4rv M₀ hw S)
        (some_mem_vertexSet_regrow.mpr hw)
    rw [hrel]
    have := hequ i
    change ((∑ᶠ (t : E(T₀.regrow w S)) (_ : (T₀.regrow w S).Inc t.val (some w)),
      (Quotient.mk (regrowEdgeRel M₀ w S (w4rt M₀ hw S) t) '' {j | w4ru M₀ hw S i j}).ncard :
        ℕ) : ℤ) - 2 - _ = 0
    linarith
  unfold DTMorphism.IsChangeMinimalAt DTMorphism.change
  rw [finsum_eq_zero_of_forall_eq_zero fun A ↦ by
    rw [finsum_eq_if]; split_ifs with h
    · exact hz A h
    · rfl]
  change (0 : ℤ) + ((T₀.regrow w S).degree (some w) : ℤ) = 3
  rw [hdegu]
  norm_num

/-- DV19, §6.7, Case {w4}: the member is change-minimal at `v = none`: every vertex above `v` has
`r = 0` (RH with equality, `w4_rh_v`) and `v` has valency 3. -/
theorem w4_isChangeMinimalAt_v (S : Set β)
    (hcover : ∀ i j, M₀.vertexRel ⟨w, hw⟩ i j → TwoDir (M₀ := M₀) hw S i ∨
      TwoDir (M₀ := M₀) hw Sᶜ i ∨ edgeJoin M₀ (w := w) S i j ∨ edgeJoin M₀ (w := w) Sᶜ i j)
    (hrhu hrhv) (hequ : ∀ i, ((∑ᶠ (t : E(T₀.regrow w S)) (_ : (T₀.regrow w S).Inc t.val none),
      (Quotient.mk (regrowEdgeRel M₀ w S (w4rt M₀ hw S) t) '' {j | w4rv M₀ hw S i j}).ncard :
        ℕ) : ℤ) - 2 =
      ({j | w4rv M₀ hw S i j}.ncard : ℤ) * (((T₀.regrow w S).degree none : ℤ) - 2))
    (hdegv : (T₀.regrow w S).degree none = 3) :
    (regrowDatum (w4RegrowSetoids hw S hcover hrhu hrhv)).toDTMorphism.IsChangeMinimalAt
      ⟨none, by rw [vertexSet_regrow]; exact Set.mem_insert _ _⟩ := by
  classical
  set D := regrowDatum (w4RegrowSetoids hw S hcover hrhu hrhv)
  have : (T₀.regrow w S).Loopless := D.isTree.loopless
  have hz : ∀ A : V(D.graph), D.toDTMorphism.vertexMap A =
      ⟨none, by rw [vertexSet_regrow]; exact Set.mem_insert _ _⟩ →
      D.toDTMorphism.r A = 0 := by
    rintro ⟨⟨x, c⟩, hA⟩ hx
    change x = _ at hx
    subst hx
    obtain ⟨i, rfl⟩ := Quotient.exists_rep c
    rw [D.toDTMorphism_r_mk]
    have hrel : D.vertexRel ⟨none, by rw [vertexSet_regrow]; exact Set.mem_insert _ _⟩ =
        w4rv M₀ hw S := rfl
    rw [hrel]
    have := hequ i
    change ((∑ᶠ (t : E(T₀.regrow w S)) (_ : (T₀.regrow w S).Inc t.val none),
      (Quotient.mk (regrowEdgeRel M₀ w S (w4rt M₀ hw S) t) '' {j | w4rv M₀ hw S i j}).ncard :
        ℕ) : ℤ) - 2 - _ = 0
    linarith
  unfold DTMorphism.IsChangeMinimalAt DTMorphism.change
  rw [finsum_eq_zero_of_forall_eq_zero fun A ↦ by
    rw [finsum_eq_if]; split_ifs with h
    · exact hz A h
    · rfl]
  change (0 : ℤ) + ((T₀.regrow w S).degree none : ℤ) = 3
  rw [hdegv]
  norm_num

/-- DV19, §6.7, Case {w4}: the genus count on one class `A = [w, i]` of `∼w` (`r₀ = 0`,
dangling-no-glue): `#(∼t₁ on A) + 1 = #(∼u on A) + #(∼v on A)`. -/
theorem w4_genus_class (hdng : M₀.toDTMorphism.DanglingNoGlue) (S : Set β) (i : Fin d)
    (hr0 : M₀.toDTMorphism.r
      ⟨(⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)),
        M₀.mem_vertexSet_graph _⟩ = 0) :
    (Quotient.mk (w4rt M₀ hw S) '' {j | M₀.vertexRel ⟨w, hw⟩ i j}).ncard + 1 =
      (Quotient.mk (w4ru M₀ hw S) '' {j | M₀.vertexRel ⟨w, hw⟩ i j}).ncard +
        (Quotient.mk (w4rv M₀ hw S) '' {j | M₀.vertexRel ⟨w, hw⟩ i j}).ncard := by
  classical
  have : Finite E(T₀) := M₀.finite_edgeSet.to_subtype
  have : Finite V(T₀) := M₀.finite_vertexSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  set A := {j | M₀.vertexRel ⟨w, hw⟩ i j} with hAdef
  have hAi : i ∈ A := (M₀.vertexRel _).iseqv.refl i
  have hAA : ∀ j ∈ A, ∀ k ∈ A, M₀.vertexRel ⟨w, hw⟩ j k := fun j hj k hk ↦
    (M₀.vertexRel _).iseqv.trans ((M₀.vertexRel _).iseqv.symm hj) hk
  have hone : ∀ r : Setoid (Fin d), (∀ j ∈ A, ∀ k ∈ A, r j k) → (Quotient.mk r '' A).ncard = 1 :=
    fun r h ↦ ncard_image_mk_eq_one ⟨i, hAi⟩ h
  by_cases h2S : TwoDir (M₀ := M₀) hw S i
  · have hru : ∀ j ∈ A, ∀ k ∈ A, w4ru M₀ hw S j k := fun j hj k hk ↦
      ⟨hAA j hj k hk, .inl ((twoDir_congr S hj).mp h2S)⟩
    have hrt : (Quotient.mk (w4rt M₀ hw S) '' A).ncard = (Quotient.mk (w4rv M₀ hw S) '' A).ncard :=
      ncard_image_eq_of_iff fun j hj k hk ↦ by
        rw [Quotient.eq, Quotient.eq]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hru j hj k hk, h⟩⟩
    rw [hrt, hone _ hru]
    omega
  by_cases h2V : TwoDir (M₀ := M₀) hw Sᶜ i
  · have hrv : ∀ j ∈ A, ∀ k ∈ A, w4rv M₀ hw S j k := fun j hj k hk ↦
      ⟨hAA j hj k hk, .inl ((twoDir_congr Sᶜ hj).mp h2V)⟩
    have hrt : (Quotient.mk (w4rt M₀ hw S) '' A).ncard = (Quotient.mk (w4ru M₀ hw S) '' A).ncard :=
      ncard_image_eq_of_iff fun j hj k hk ↦ by
        rw [Quotient.eq, Quotient.eq]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hrv j hj k hk⟩⟩
    rw [hrt, hone _ hrv]
  -- neither side has two directions: `A` is a single sheet, or both sides are whole on it
  set Av : V(M₀.graph) :=
    ⟨(⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)),
      M₀.mem_vertexSet_graph _⟩
  have hunion : M₀.graph.ndEdges Av.val =
      dirsOn (M₀ := M₀) hw S i ∪ dirsOn (M₀ := M₀) hw Sᶜ i := by
    ext e
    by_cases heS : (M₀.toDTMorphism.edgeMap e).val ∈ S
    · exact ⟨fun he ↦ .inl ⟨he, heS⟩, fun h' ↦ h'.elim (·.1) (·.1)⟩
    · exact ⟨fun he ↦ .inr ⟨he, heS⟩, fun h' ↦ h'.elim (·.1) (·.1)⟩
  unfold TwoDir at h2S h2V
  by_cases hd : M₀.graph.IsDanglingVertex Av.val
  · have h1 := hdng.1 Av hd
    change M₀.vertexIndex ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, _⟩ = 1 at h1
    rw [vertexIndex_mk] at h1
    obtain ⟨k, hk⟩ := Set.ncard_eq_one.mp h1
    have hAk : A = {k} := hk
    have hAs : A = {i} := by
      have : i ∈ A := hAi
      rw [hAk] at this
      rw [hAk, Set.mem_singleton_iff.mp this]
    rw [hAs, ncard_image_mk_singleton, ncard_image_mk_singleton, ncard_image_mk_singleton]
  · have h2 := two_le_ndDegree_of_not_isDanglingVertex M₀.connected_graph Av.prop hd
    rw [ndDegree_eq_ncard_ndEdges, hunion] at h2
    have hle := Set.ncard_union_le (dirsOn (M₀ := M₀) hw S i) (dirsOn (M₀ := M₀) hw Sᶜ i)
    have hnd : M₀.graph.ndDegree Av.val = 2 := by
      rw [ndDegree_eq_ncard_ndEdges, hunion]; omega
    have hidx := M₀.toDTMorphism.edgeIndex_eq_vertexIndex_of_r_eq_zero hr0 hnd
      fun e _ hde ↦ hdng.2 e hde
    -- a direction on each side, of index `|A|`, whose class is all of `A`
    have hwhole : ∀ X : Set β, (dirsOn (M₀ := M₀) hw X i).Nonempty →
        ∀ j ∈ A, ∀ k ∈ A, edgeJoin M₀ (w := w) X j k := by
      rintro X ⟨⟨⟨t, c⟩, het⟩, he, heX⟩ j hj k hk
      have hinc : T₀.Inc t.val w := (M₀.graph_inc.mp he.1).1
      exact le_edgeJoin hinc heX (edgeRel_of_edgeIndex_eq_vertexIndex hinc he.1
        (hidx _ he) j k hj hk)
    have hneS : (dirsOn (M₀ := M₀) hw S i).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    have hneV : (dirsOn (M₀ := M₀) hw Sᶜ i).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    have hru : ∀ j ∈ A, ∀ k ∈ A, w4ru M₀ hw S j k := fun j hj k hk ↦
      edgeJoin_le_sideRel hw S (hwhole S hneS j hj k hk)
    have hrv : ∀ j ∈ A, ∀ k ∈ A, w4rv M₀ hw S j k := fun j hj k hk ↦
      edgeJoin_le_sideRel hw Sᶜ (hwhole Sᶜ hneV j hj k hk)
    rw [hone _ hru, hone _ hrv,
      hone (w4rt M₀ hw S) fun j hj k hk ↦ ⟨hru j hj k hk, hrv j hj k hk⟩]

/-- DV19, §6.7, Case {w4}: the class counts that keep the genus (`genus_regrowDatum`):
`#∼t₁ + #∼w₀ = #∼u + #∼v`, class by class over `∼w₀` (`w4_genus_class`). -/
theorem w4_card_quotient (hdng : M₀.toDTMorphism.DanglingNoGlue) (S : Set β)
    (hr0 : ∀ i : Fin d,
      M₀.toDTMorphism.r ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ = 0) :
    Nat.card (Quotient (w4rt M₀ hw S)) + Nat.card (Quotient (M₀.vertexRel ⟨w, hw⟩)) =
      Nat.card (Quotient (w4ru M₀ hw S)) + Nat.card (Quotient (w4rv M₀ hw S)) := by
  classical
  have hle_u : w4ru M₀ hw S ≤ M₀.vertexRel ⟨w, hw⟩ := sideRel_le hw S
  have hle_v : w4rv M₀ hw S ≤ M₀.vertexRel ⟨w, hw⟩ := sideRel_le hw Sᶜ
  have hle_t : w4rt M₀ hw S ≤ M₀.vertexRel ⟨w, hw⟩ := inf_le_left.trans hle_u
  rw [card_quotient_eq_sum_of_le hle_t, card_quotient_eq_sum_of_le (le_refl _),
    card_quotient_eq_sum_of_le hle_u, card_quotient_eq_sum_of_le hle_v,
    ← finsum_add_distrib (Set.toFinite _) (Set.toFinite _),
    ← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
  refine finsum_congr fun q ↦ ?_
  obtain ⟨i, rfl⟩ := Quotient.exists_rep q
  have hset : {j | Quotient.mk (M₀.vertexRel ⟨w, hw⟩) j = Quotient.mk _ i} =
      {j | M₀.vertexRel ⟨w, hw⟩ i j} := by
    ext j
    exact ⟨fun h ↦ (M₀.vertexRel _).iseqv.symm (Quotient.exact h),
      fun h ↦ Quotient.sound ((M₀.vertexRel _).iseqv.symm h)⟩
  rw [hset]
  have h1 : (Quotient.mk (M₀.vertexRel ⟨w, hw⟩) '' {j | M₀.vertexRel ⟨w, hw⟩ i j}).ncard = 1 :=
    ncard_image_mk_eq_one ⟨i, (M₀.vertexRel _).iseqv.refl i⟩ fun j hj k hk ↦
      (M₀.vertexRel _).iseqv.trans ((M₀.vertexRel _).iseqv.symm hj) hk
  have := w4_genus_class hdng S i (hr0 i)
  omega

/-- DV19, §6.7, Case {w4}: a class of the side `X = {a, b}` with at least two sheets contains a
sheet `j` at which some edge `t` of `X` is not dangling (a direction): the new vertex is met by
an edge non-dangling in `M₀`. -/
theorem w4_exists_dir_of_two_le (hdang : W4DanglingEdge (M₀ := M₀) (w := w)) {X : Set β}
    {a b : E(T₀)} (hab : a ≠ b)
    (hX : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ X ↔ t = a ∨ t = b))
    (ha : T₀.Inc a.val w) (hb : T₀.Inc b.val w) (i : Fin d)
    (hinj : Set.InjOn M₀.toDTMorphism.edgeMap (M₀.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x))))
    (h2 : 2 ≤ {j | sideRel M₀ hw X i j}.ncard) :
    ∃ t : E(T₀), T₀.Inc t.val w ∧ t.val ∈ X ∧ ∃ j, sideRel M₀ hw X i j ∧
      ¬ M₀.graph.IsDanglingEdge (⟨t, Quotient.mk _ j⟩ : Σ t : E(T₀), Quotient (M₀.edgeRel t)) := by
  classical
  have hAi : M₀.vertexRel ⟨w, hw⟩ i i := (M₀.vertexRel _).iseqv.refl i
  -- a direction `⟨t, c⟩` of `[w, i]` gives a sheet `k ∼w i` with `⟨t, [k]⟩` that direction
  have hdir : ∀ t : E(T₀), HasDirAt (M₀ := M₀) (hw := hw) t i → ∃ k,
      M₀.vertexRel ⟨w, hw⟩ i k ∧ ¬ M₀.graph.IsDanglingEdge
        (⟨t, Quotient.mk _ k⟩ : Σ t : E(T₀), Quotient (M₀.edgeRel t)) := by
    rintro t ⟨⟨⟨t', c⟩, het⟩, he, hett⟩
    have htt : t' = t := hett
    subst htt
    obtain ⟨k, hkc, hki⟩ := (M₀.graph_inc.mp he.1).2
    have hkc' : Quotient.mk (M₀.edgeRel t') k = c := hkc
    refine ⟨k, (M₀.vertexRel _).iseqv.symm (Quotient.exact hki), ?_⟩
    rw [hkc']
    exact he.2
  -- a class that is not a single sheet: some edge of `X` carries a direction
  have hne : ¬ (¬ HasDirAt (M₀ := M₀) (hw := hw) a i ∧ ¬ HasDirAt (M₀ := M₀) (hw := hw) b i) := by
    rintro ⟨hna, hnb⟩
    have hC : {j | sideRel M₀ hw X i j} ⊆ {i} := by
      rintro j ⟨_, h2X | hJ⟩
      · exact absurd ((twoDir_iff hab hX hinj).mp h2X).1 hna
      · exact (eq_of_edgeJoin_of_not_hasDirAt hdang hX hna hnb i j hAi hJ).symm
    have := Set.ncard_le_ncard hC (Set.finite_singleton i)
    rw [Set.ncard_singleton] at this
    omega
  by_cases h2X : TwoDir (M₀ := M₀) hw X i
  · -- the class is all of `[w, i]`
    obtain ⟨hda, -⟩ := (twoDir_iff hab hX hinj).mp h2X
    obtain ⟨k, hk, hnd⟩ := hdir a hda
    exact ⟨a, ha, (hX a ha).mpr (.inl rfl), k, ⟨hk, .inl h2X⟩, hnd⟩
  · -- one edge `s` of `X` carries a direction `es`, the class is that of `∼s`; with two sheets
    -- it is the class of `es`, at `i` itself
    have key : ∀ s s', (s = a ∧ s' = b ∨ s = b ∧ s' = a) →
        HasDirAt (M₀ := M₀) (hw := hw) s i → ¬ HasDirAt (M₀ := M₀) (hw := hw) s' i →
        ∃ t : E(T₀), T₀.Inc t.val w ∧ t.val ∈ X ∧ ∃ j, sideRel M₀ hw X i j ∧
          ¬ M₀.graph.IsDanglingEdge
            (⟨t, Quotient.mk _ j⟩ : Σ t : E(T₀), Quotient (M₀.edgeRel t)) := by
      intro s s' hss ⟨es, hes, hess⟩ hs'
      have hsw : T₀.Inc s.val w := by rcases hss with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [ha, hb]
      have hX' : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ X ↔ t = s ∨ t = s') := fun t ht ↦ by
        rw [hX t ht]
        rcases hss with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact or_comm
      obtain ⟨j₁, hj₁, j₂, hj₂, h12⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp
        (show 1 < {j | sideRel M₀ hw X i j}.ncard by omega)
      obtain ⟨j, hj, hji⟩ : ∃ j, sideRel M₀ hw X i j ∧ j ≠ i := by
        by_cases h : j₁ = i
        · exact ⟨j₂, hj₂, fun h' ↦ h12 (h.trans h'.symm)⟩
        · exact ⟨j₁, hj₁, h⟩
      have hsij : M₀.edgeRel s i j := by
        obtain ⟨_, h2 | hJ⟩ := hj
        · exact absurd h2 h2X
        · exact edgeRel_of_edgeJoin_of_not_hasDirAt hdang hX' hs' i j hAi hJ
      have hi : (⟨⟨s, Quotient.mk _ i⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) = es :=
        mk_eq_of_edgeRel_of_ne hdang hsw hinj hes hess hAi hsij (Ne.symm hji)
      refine ⟨s, hsw, (hX' s hsw).mpr (.inl rfl), i, (sideRel M₀ hw X).iseqv.refl i, ?_⟩
      have := hes.2
      rw [← hi] at this
      exact this
    by_cases hda : HasDirAt (M₀ := M₀) (hw := hw) a i
    · by_cases hdb : HasDirAt (M₀ := M₀) (hw := hw) b i
      · exact absurd ((twoDir_iff hab hX hinj).mpr ⟨hda, hdb⟩) h2X
      · exact key a b (.inl ⟨rfl, rfl⟩) hda hdb
    · by_cases hdb : HasDirAt (M₀ := M₀) (hw := hw) b i
      · exact key b a (.inr ⟨rfl, rfl⟩) hdb hda
      · exact absurd ⟨hda, hdb⟩ hne

/-- DV19, §6.7, Case {w4}, the ends of the new edge `t₁`: on a side `X = {a, b}` where the class
`[w, i]` has no direction above `b`, either the sheet `i` carries the direction above `a` and
every other edge of `X` at the side's class of `i` is dangling or in that class (`edgeRel a`), or
the side's class of `i` is `{i}` with all its edges of `X` dangling. These are the hypotheses of
`not_isDanglingEdge_regrowNewEdge_of_some_self` (resp. `_of_none`) and of
`isDanglingEdge_regrowNewEdge_of_some_self` (resp. `_of_none`). -/
theorem w4_side_cases (hdang : W4DanglingEdge (M₀ := M₀) (w := w)) {X : Set β}
    {a b : E(T₀)} (hab : a ≠ b)
    (hX : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ X ↔ t = a ∨ t = b))
    (ha : T₀.Inc a.val w) (hb : T₀.Inc b.val w) (i : Fin d)
    (hinj : Set.InjOn M₀.toDTMorphism.edgeMap (M₀.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x))))
    (hnb : ¬ HasDirAt (M₀ := M₀) (hw := hw) b i) :
    (¬ M₀.graph.IsDanglingEdge (⟨a, Quotient.mk _ i⟩ : Σ t : E(T₀), Quotient (M₀.edgeRel t)) ∧
      ∀ e : E(T₀), T₀.Inc e.val w → e.val ∈ X → ∀ k, sideRel M₀ hw X i k →
        (e = a ∧ M₀.edgeRel a i k) ∨
          M₀.graph.IsDanglingEdge (⟨e, Quotient.mk _ k⟩ : Σ t : E(T₀), Quotient (M₀.edgeRel t))) ∨
    ((∀ k, sideRel M₀ hw X i k → k = i) ∧
      ∀ e : E(T₀), T₀.Inc e.val w → e.val ∈ X →
        M₀.graph.IsDanglingEdge (⟨e, Quotient.mk _ i⟩ : Σ t : E(T₀), Quotient (M₀.edgeRel t))) := by
  have hii : M₀.vertexRel ⟨w, hw⟩ i i := (M₀.vertexRel _).iseqv.refl i
  have hnt : ¬ TwoDir (M₀ := M₀) hw X i := fun h ↦ hnb ((twoDir_iff hab hX hinj).mp h).2
  -- the side's class of `i` lies in its class of `edgeRel a`
  have hsa : ∀ k, sideRel M₀ hw X i k → M₀.edgeRel a i k := by
    rintro k ⟨-, hP | hJ⟩
    · exact absurd hP hnt
    · exact edgeRel_of_edgeJoin_of_not_hasDirAt hdang hX hnb i k hii hJ
  -- no direction above `b`
  have hdb : ∀ k, M₀.vertexRel ⟨w, hw⟩ i k → M₀.graph.IsDanglingEdge
      (⟨b, Quotient.mk _ k⟩ : Σ t : E(T₀), Quotient (M₀.edgeRel t)) := fun k hk ↦ by
    by_contra h
    exact hnb ⟨_, mem_ndEdges_of_not_isDanglingEdge hb hk h, rfl⟩
  by_cases hd : M₀.graph.IsDanglingEdge
      (⟨a, Quotient.mk _ i⟩ : Σ t : E(T₀), Quotient (M₀.edgeRel t))
  · right
    have hk : ∀ k, sideRel M₀ hw X i k → k = i := fun k hk ↦ by
      rcases hdang a ha i k (hsa k hk) with h | h
      · exact h.symm
      · exact absurd hd h
    refine ⟨hk, fun e he heX ↦ ?_⟩
    rcases (hX e he).mp heX with rfl | rfl
    · exact hd
    · exact hdb i hii
  · left
    refine ⟨hd, fun e he heX k hk ↦ ?_⟩
    rcases (hX e he).mp heX with rfl | rfl
    · exact .inl ⟨rfl, hsa k hk⟩
    · exact .inr (hdb k hk.1)

/-- DV19, §6.7, Case {w4}, the ends of `t₁`: if the sheet `i` carries a direction above `a` on
the side `X = {a, b}`, and `[w, i]` has none above `b`, then the side's class of `i` lies in the
class of `i` on the other side `Y = {p, q}`. Either `[w, i]` has two directions above `Y` (whole
there), or `nd [w, i] = 2` with its directions above `a` and one edge `c` of `Y`, both of index
`|[w, i]|`, so `∼c` fills the class. -/
theorem w4_sideRel_of_side {X Y : Set β} {a b p q : E(T₀)} (hpq : p ≠ q)
    (hX : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ X ↔ t = a ∨ t = b))
    (hY : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ Y ↔ t = p ∨ t = q))
    (hXY : ∀ t : E(T₀), T₀.Inc t.val w → t.val ∈ X ∨ t.val ∈ Y)
    (ha : T₀.Inc a.val w) (hp : T₀.Inc p.val w) (hq : T₀.Inc q.val w) (i : Fin d)
    (hinj : Set.InjOn M₀.toDTMorphism.edgeMap (M₀.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x))))
    (hnd1 : M₀.graph.ndDegree
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)) ≠ 1)
    (hidx2 : M₀.graph.ndDegree
        (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)) = 2 →
      ∀ e ∈ M₀.graph.ndEdges
        (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)),
        M₀.edgeIndex e = M₀.vertexIndex ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩)
    (hnb : ¬ HasDirAt (M₀ := M₀) (hw := hw) b i)
    (hai : ¬ M₀.graph.IsDanglingEdge
      (⟨a, Quotient.mk _ i⟩ : Σ t : E(T₀), Quotient (M₀.edgeRel t))) :
    ∀ k, sideRel M₀ hw X i k → sideRel M₀ hw Y i k := by
  classical
  have : Finite E(T₀) := M₀.finite_edgeSet.to_subtype
  intro k hk
  have hik := hk.1
  by_cases hT : TwoDir (M₀ := M₀) hw Y i
  · exact ⟨hik, .inl hT⟩
  have hii : M₀.vertexRel ⟨w, hw⟩ i i := (M₀.vertexRel _).iseqv.refl i
  have hea := mem_ndEdges_of_not_isDanglingEdge ha hii hai
  have hpos : 1 ≤ (M₀.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x))).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, hea⟩
  -- where the directions go
  have himg : ∀ e ∈ M₀.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)),
      M₀.toDTMorphism.edgeMap e = a ∨ M₀.toDTMorphism.edgeMap e = p ∨
        M₀.toDTMorphism.edgeMap e = q := by
    intro e he
    have hinc : T₀.Inc (M₀.toDTMorphism.edgeMap e).val w := by
      obtain ⟨⟨t', c⟩, h'⟩ := e
      exact (M₀.graph_inc.mp he.1).1
    rcases hXY _ hinc with hx | hy
    · rcases (hX _ hinc).mp hx with h | h
      · exact .inl h
      · exact absurd ⟨e, he, h⟩ hnb
    · exact .inr ((hY _ hinc).mp hy)
  -- a direction above at most one edge `c` of `Y`
  have key : ∀ c c' : E(T₀), (c = p ∧ c' = q ∨ c = q ∧ c' = p) →
      ¬ HasDirAt (M₀ := M₀) (hw := hw) c' i → sideRel M₀ hw Y i k := by
    intro c c' hcc hnc'
    have hc : T₀.Inc c.val w := by rcases hcc with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [hp, hq]
    have hcY : c.val ∈ Y :=
      (hY c hc).mpr (by rcases hcc with ⟨h, -⟩ | ⟨h, -⟩; exacts [.inl h, .inr h])
    have hsub : ∀ e ∈ M₀.graph.ndEdges
        (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)),
        M₀.toDTMorphism.edgeMap e ∈ ({a, c} : Set E(T₀)) := by
      intro e he
      rcases himg e he with h | h | h
      · exact .inl h
      · rcases hcc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inr h
        · exact absurd ⟨e, he, h⟩ hnc'
      · rcases hcc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd ⟨e, he, h⟩ hnc'
        · exact .inr h
    by_cases hdc : HasDirAt (M₀ := M₀) (hw := hw) c i
    · obtain ⟨e', he', he'c⟩ := hdc
      have hle := Set.ncard_le_ncard_of_injOn _ hsub hinj
      have hnd2 : M₀.graph.ndDegree
          (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)) = 2 := by
        have h2 := Set.ncard_insert_le a ({c} : Set E(T₀))
        rw [Set.ncard_singleton] at h2
        rw [ndDegree_eq_ncard_ndEdges] at hnd1 ⊢
        omega
      have hidx := hidx2 hnd2 e' he'
      obtain ⟨⟨t', c''⟩, hmem⟩ := e'
      have ht' : t' = c := he'c
      subst ht'
      exact ⟨hik, .inr (le_edgeJoin hc hcY
        (edgeRel_of_edgeIndex_eq_vertexIndex hc he'.1 hidx i k hii hik))⟩
    · exfalso
      have hsub1 : ∀ e ∈ M₀.graph.ndEdges
          (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)),
          M₀.toDTMorphism.edgeMap e ∈ ({a} : Set E(T₀)) := fun e he ↦ by
        rcases hsub e he with h | h
        · exact h
        · exact absurd ⟨e, he, h⟩ hdc
      have h1 := Set.ncard_le_ncard_of_injOn _ hsub1 hinj
      rw [Set.ncard_singleton] at h1
      apply hnd1
      rw [ndDegree_eq_ncard_ndEdges]
      omega
  rw [twoDir_iff hpq hY hinj] at hT
  by_cases hpd : HasDirAt (M₀ := M₀) (hw := hw) p i
  · exact key p q (.inl ⟨rfl, rfl⟩) fun hqd ↦ hT ⟨hpd, hqd⟩
  · exact key q p (.inr ⟨rfl, rfl⟩) hpd

/-- DV19, §6.7, Case {w4}: each edge `⟨t₁, [i]⟩` of the member above the new edge is either
non-dangling, with an edge not above `t₁` in its chain (an end where it meets exactly one other
non-dangling edge, a direction of `M₀`), or dangling with `[i]` a singleton of `∼t₁`. One side of
`t₁` has at most one direction of `[w, i]` (both two would give `nd ≥ 4`); `w4_side_cases` there,
and `w4_sideRel_of_side` for the other side, give A's criteria (Constructions/RegrowLocal). -/
theorem w4_newEdge (hdang : W4DanglingEdge (M₀ := M₀) (w := w)) {S : Set β}
    {a b p q : E(T₀)} (hab : a ≠ b) (hpq : p ≠ q) (hap : a ≠ p) (haq : a ≠ q) (hbp : b ≠ p)
    (hbq : b ≠ q) (hS : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ S ↔ t = a ∨ t = b))
    (hSc : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ Sᶜ ↔ t = p ∨ t = q))
    (ha : T₀.Inc a.val w) (hb : T₀.Inc b.val w) (hp : T₀.Inc p.val w) (hq : T₀.Inc q.val w)
    (hinj : ∀ i, Set.InjOn M₀.toDTMorphism.edgeMap (M₀.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x))))
    (hnd1 : ∀ i, M₀.graph.ndDegree
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)) ≠ 1)
    (hnd3 : ∀ i, M₀.graph.ndDegree
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)) ≤ 3)
    (hidx2 : ∀ i, M₀.graph.ndDegree
        (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)) = 2 →
      ∀ e ∈ M₀.graph.ndEdges
        (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)),
        M₀.edgeIndex e = M₀.vertexIndex ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩)
    (R : RegrowSetoids M₀ w S hw) (hru : ∀ i j, R.ru i j ↔ sideRel M₀ hw S i j)
    (hrv : ∀ i j, R.rv i j ↔ sideRel M₀ hw Sᶜ i j) (hrt : ∀ i j, R.rt i j ↔ R.ru i j ∧ R.rv i j)
    (hgen : (regrowDatum R).graph.genus = M₀.graph.genus) (i : Fin d) :
    (¬ (regrowDatum R).graph.IsDanglingEdge ⟨regrowNewEdge S hw, Quotient.mk _ i⟩ ∧
      ∃ x ∈ chain (regrowDatum R).graph ⟨regrowNewEdge S hw, Quotient.mk _ i⟩,
        x.1 ≠ regrowNewEdge S hw) ∨
    ((∀ k, R.rt i k → k = i) ∧
      (regrowDatum R).graph.IsDanglingEdge ⟨regrowNewEdge S hw, Quotient.mk _ i⟩) := by
  classical
  have : Finite E(T₀) := M₀.finite_edgeSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have hii : M₀.vertexRel ⟨w, hw⟩ i i := (M₀.vertexRel _).iseqv.refl i
  have hsome : ∀ (e₀ : E(T₀)) (c : Quotient ((regrowDatum R).edgeRel
      ⟨some e₀.val, (some_mem_edgeSet_regrow hw).mpr e₀.prop⟩)),
      (⟨⟨some e₀.val, (some_mem_edgeSet_regrow hw).mpr e₀.prop⟩, c⟩ :
        Σ s : E(T₀.regrow w S), Quotient ((regrowDatum R).edgeRel s)).1 ≠ regrowNewEdge S hw :=
    fun e₀ c h ↦ Option.some_ne_none _ (congrArg Subtype.val h)
  -- one side has at most one direction: both two would give `nd [w, i] ≥ 4`
  have hside : (∃ a' b' : E(T₀), (a' = a ∧ b' = b ∨ a' = b ∧ b' = a) ∧
      ¬ HasDirAt (M₀ := M₀) (hw := hw) b' i) ∨
      (∃ p' q' : E(T₀), (p' = p ∧ q' = q ∨ p' = q ∧ q' = p) ∧
        ¬ HasDirAt (M₀ := M₀) (hw := hw) q' i) := by
    by_cases hTS : TwoDir (M₀ := M₀) hw S i
    · right
      have hTc : ¬ TwoDir (M₀ := M₀) hw Sᶜ i := fun hTc ↦ by
        obtain ⟨hda, hdb⟩ := (twoDir_iff hab hS (hinj i)).mp hTS
        obtain ⟨hdp, hdq⟩ := (twoDir_iff hpq hSc (hinj i)).mp hTc
        have hsub : ({a, b, p, q} : Set E(T₀)) ⊆ M₀.toDTMorphism.edgeMap '' M₀.graph.ndEdges
            (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₀.vertexRel x)) := by
          rintro _ (rfl | rfl | rfl | rfl)
          exacts [hda, hdb, hdp, hdq]
        have h4 : ({a, b, p, q} : Set E(T₀)).ncard = 4 := by
          rw [Set.ncard_insert_of_notMem (by simp [hab, hap, haq]),
            Set.ncard_insert_of_notMem (by simp [hbp, hbq]), Set.ncard_pair hpq]
        have h5 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          (Set.ncard_image_le (Set.toFinite _))
        have h3 := hnd3 i
        rw [ndDegree_eq_ncard_ndEdges] at h3
        omega
      rw [twoDir_iff hpq hSc (hinj i)] at hTc
      by_cases hpd : HasDirAt (M₀ := M₀) (hw := hw) p i
      · exact ⟨p, q, .inl ⟨rfl, rfl⟩, fun hqd ↦ hTc ⟨hpd, hqd⟩⟩
      · exact ⟨q, p, .inr ⟨rfl, rfl⟩, hpd⟩
    · left
      rw [twoDir_iff hab hS (hinj i)] at hTS
      by_cases had : HasDirAt (M₀ := M₀) (hw := hw) a i
      · exact ⟨a, b, .inl ⟨rfl, rfl⟩, fun hbd ↦ hTS ⟨had, hbd⟩⟩
      · exact ⟨b, a, .inr ⟨rfl, rfl⟩, had⟩
  rcases hside with ⟨a', b', hab', hnb'⟩ | ⟨p', q', hpq', hnq'⟩
  · -- the end `u` (side `S`)
    have hX' : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ S ↔ t = a' ∨ t = b') := fun t ht ↦ by
      rw [hS t ht]; rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    have ha' : T₀.Inc a'.val w := by rcases hab' with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [ha, hb]
    have hb' : T₀.Inc b'.val w := by rcases hab' with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [hb, ha]
    have hne' : a' ≠ b' := by rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hab, hab.symm]
    have ha'S : a'.val ∈ S := (hX' a' ha').mpr (.inl rfl)
    rcases w4_side_cases hdang hne' hX' ha' hb' i (hinj i) hnb' with ⟨hai, hcrit⟩ | ⟨hsing, hdng⟩
    · have hcrit' : ∀ e : E(T₀), T₀.Inc e.val w → e.val ∈ S → ∀ k, R.ru i k →
          (e = a' ∧ M₀.edgeRel a' i k) ∨ M₀.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ :=
        fun e he heS k hk ↦ hcrit e he heS k ((hru i k).mp hk)
      have hrt' : ∀ k, R.ru i k → R.rt i k ∨
          (regrowDatum R).graph.IsDanglingEdge ⟨regrowNewEdge S hw, Quotient.mk _ k⟩ :=
        fun k hk ↦ .inl ((hrt i k).mpr ⟨hk, (hrv i k).mpr (w4_sideRel_of_side hpq hX' hSc
          (fun t _ ↦ em _) ha' hp hq i (hinj i) (hnd1 i) (hidx2 i) hnb' hai k
          ((hru i k).mp hk))⟩)
      have hiu : R.ru i i := R.ru.iseqv.refl i
      exact .inl ⟨not_isDanglingEdge_regrowNewEdge_of_some_self R hgen ha' ha'S hiu hai hcrit'
        hrt', _, mem_chain_regrowNewEdge_of_some_self R hgen ha' ha'S hiu hai hcrit' hrt',
        hsome _ _⟩
    · have hk : ∀ k, R.ru i k → k = i := fun k hk ↦ hsing k ((hru i k).mp hk)
      refine .inr ⟨fun k hki ↦ hk k ((hrt i k).mp hki).1, ?_⟩
      exact isDanglingEdge_regrowNewEdge_of_some_self R hgen
        (fun e he heS k hki ↦ hk k hki ▸ hdng e he heS)
        (fun k hki ↦ hk k hki ▸ R.rt.iseqv.refl i)
  · -- the end `v` (side `Sᶜ`)
    have hX' : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ Sᶜ ↔ t = p' ∨ t = q') := fun t ht ↦ by
      rw [hSc t ht]; rcases hpq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    have hp' : T₀.Inc p'.val w := by rcases hpq' with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [hp, hq]
    have hq' : T₀.Inc q'.val w := by rcases hpq' with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [hq, hp]
    have hne' : p' ≠ q' := by rcases hpq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hpq, hpq.symm]
    have hp'S : p'.val ∉ S := (hX' p' hp').mpr (.inl rfl)
    rcases w4_side_cases hdang hne' hX' hp' hq' i (hinj i) hnq' with ⟨hai, hcrit⟩ | ⟨hsing, hdng⟩
    · have hcrit' : ∀ e : E(T₀), T₀.Inc e.val w → e.val ∉ S → ∀ k, R.rv i k →
          (e = p' ∧ M₀.edgeRel p' i k) ∨ M₀.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ :=
        fun e he heS k hk ↦ hcrit e he heS k ((hrv i k).mp hk)
      have hrt' : ∀ k, R.rv i k → R.rt i k ∨
          (regrowDatum R).graph.IsDanglingEdge ⟨regrowNewEdge S hw, Quotient.mk _ k⟩ :=
        fun k hk ↦ .inl ((hrt i k).mpr ⟨(hru i k).mpr (w4_sideRel_of_side hab hX' hS
          (fun t _ ↦ (em _).symm) hp' ha hb i (hinj i) (hnd1 i) (hidx2 i) hnq' hai k
          ((hrv i k).mp hk)), hk⟩)
      have hiv : R.rv i i := R.rv.iseqv.refl i
      exact .inl ⟨not_isDanglingEdge_regrowNewEdge_of_none R hgen hp' hp'S hiv hai hcrit'
        hrt', _, mem_chain_regrowNewEdge_of_none R hgen hp' hp'S hiv hai hcrit' hrt',
        hsome _ _⟩
    · have hk : ∀ k, R.rv i k → k = i := fun k hk ↦ hsing k ((hrv i k).mp hk)
      refine .inr ⟨fun k hki ↦ hk k ((hrt i k).mp hki).2, ?_⟩
      exact isDanglingEdge_regrowNewEdge_of_none R hgen
        (fun e he heS k hki ↦ hk k hki ▸ hdng e he heS)
        (fun k hki ↦ hk k hki ▸ R.rt.iseqv.refl i)

end GluingDatum

end DV19
