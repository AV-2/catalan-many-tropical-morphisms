/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.V3Rows
public import DV19.PartII.SlotAdd

/-!
# Part II, Case {v3-nd4}: the members (Var26, §5.3, E row)

Var26, §5.3: for each listed datum a member of `P*(M₀)` regrown from (a copy of) `M₀`
(`DV19.GluingDatum.CompatibleMember.regrowAdd`), with the picture `DV19.GluingDatum.V3.picture`
at `A`. `u` is divalent, so the slots of DV19's Case {w3}
(`DV19.GluingDatum.W3.slotRegrowSetoids`, Constructions/W3Members) apply at `A`, with `r = 1` at
`A_u`, through PartII/SlotAdd.

The slot at `A` is given by two sets of sheets `A′ = Ap ⊆ A_u = Au ⊆ A`: `∼u` has the class `Au`
and singletons, `∼v` the classes `Ap` and `A \ Ap`, `∼t₁` the classes `Ap` (the edge `e′`),
`Au \ Ap` (the edge `e₁`) and singletons.
* `D = none` (base tree `T₂`, side `{t₂}`): `Au = E₂ ⊔ E₅`, `Ap = ∅`; no relabelling.
* `D = some (α, δ)` (base tree `T_α`, side `{t_α}`): `Au = E_α`, `Ap = E_δ`, in a copy of `M₀`
  relabelled beyond `t_α` and `t_β` (`relabelBranch`) so that `E_δ ⊆ E_α` and `E_β ∩ E_δ = ∅`.

The picture is read off any picture of the member
(`DV19.GluingDatum.CompatibleMember.exists_hasPictureVia`) with
`DV19.GluingDatum.V3.exists_listed_of_hasPictureVia` (PartII/V3Rows): its datum `D'` has the edge
of `T₀` at `u` of `D` (the side), and on `T_α` the edge `e_δ` attaches apart from `e_β` (the
attach partition of the member, `DV19.GluingDatum.regrowAdd_attach_eq_attach_iff`), so `D' = D`.

The export `DV19.GluingDatum.V3.exists_member_of_listed` proves the E row of PartII/V3Rows
(`V3.members_exist`) verbatim, for `α β : Type`.

## Main definitions

* `DV19.GluingDatum.V3.tLabel`: the label of a sheet for `∼t₁` on `A`.

## Main statements

* `DV19.GluingDatum.V3.slotConditions`: the slot conditions of the labels.
* `DV19.GluingDatum.V3.exists_slot_member`: the member of a slot `(aE, Au, Ap)`, with its side
  and the attach partition of its pictures at `v`.
* `DV19.GluingDatum.V3.exists_member_of_copy`: the member of a listed datum, built in a copy.
* `DV19.GluingDatum.V3.exists_member_of_listed`: the E row.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

namespace V3

section Labels

variable {d : ℕ}

open scoped Classical in
/-- Var26, §5.3 (L1491–1517): the label of a sheet for `∼t₁` on `A` in the member with
`A_u = Au` and `A′ = Ap ⊆ Au`: the classes `Ap` (the edge `e′`) and `Au \ Ap` (the edge `e₁`)
inside `Au`, singletons outside `Au`. -/
noncomputable def tLabel (Au Ap : Set (Fin d)) (j : Fin d) : Bool ⊕ Fin d :=
  if j ∈ Au then .inl (Ap.boolIndicator j) else .inr j

/-- Var26, §5.3 (L1491–1517): two sheets have the same `tLabel` iff both lie in `Au` on the same
side of `Ap`, or they are equal. -/
theorem tLabel_eq_iff {Au Ap : Set (Fin d)} {i j : Fin d} :
    tLabel Au Ap i = tLabel Au Ap j ↔ (i ∈ Au ∧ j ∈ Au ∧ (i ∈ Ap ↔ j ∈ Ap)) ∨ i = j := by
  classical
  unfold tLabel
  by_cases hi : i ∈ Au <;> by_cases hj : j ∈ Au
  · simp only [hi, hj, ↓reduceIte, Sum.inl.injEq, Set.boolIndicator_eq_boolIndicator_iff,
      true_and]
    exact ⟨.inl, fun h ↦ h.elim id (· ▸ Iff.rfl)⟩
  · simp only [hi, hj, ↓reduceIte, reduceCtorEq, false_iff, not_or]
    exact ⟨fun h ↦ h.2.1, fun h ↦ hj (h ▸ hi)⟩
  · simp only [hi, hj, ↓reduceIte, reduceCtorEq, false_iff, not_or]
    exact ⟨fun h ↦ h.1, fun h ↦ hi (h ▸ hj)⟩
  · simp only [hi, hj, ↓reduceIte, Sum.inr.injEq, false_and, false_or]

/-- Var26, §5.3 (L1491–1517), the classes of `∼t₁` on a set `X`: the points of `X` outside `Au`,
and the values of `boolIndicator Ap` on `X ∩ Au`. -/
theorem ncard_image_tLabel (Au Ap X : Set (Fin d)) :
    (tLabel Au Ap '' X).ncard = (X \ Au).ncard + (Ap.boolIndicator '' (X ∩ Au)).ncard := by
  classical
  have hX : tLabel Au Ap '' X = (Sum.inl '' (Ap.boolIndicator '' (X ∩ Au))) ∪
      (Sum.inr '' (X \ Au)) := by
    ext z
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases hiA : i ∈ Au
      · exact .inl ⟨_, ⟨i, ⟨hi, hiA⟩, rfl⟩, by simp [tLabel, hiA]⟩
      · exact .inr ⟨i, ⟨hi, hiA⟩, by simp [tLabel, hiA]⟩
    · rintro (⟨_, ⟨i, hi, rfl⟩, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨i, hi.1, by simp [tLabel, hi.2]⟩
      · exact ⟨i, hi.1, by simp [tLabel, hi.2]⟩
  have hdisj : Disjoint (Sum.inl '' (Ap.boolIndicator '' (X ∩ Au)) : Set (Bool ⊕ Fin d))
      (Sum.inr '' (X \ Au)) := by
    rw [Set.disjoint_left]
    rintro z ⟨x, -, rfl⟩ ⟨q, -, h⟩
    cases h
  rw [hX, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective, add_comm]

/-- `tLabel` joins the sheets of `Au \ Ap` (the edge `e₁`) and separates them from `Ap` (the edge
`e′`). -/
example : tLabel ({0, 1, 2} : Set (Fin 3)) {2} 0 = tLabel {0, 1, 2} {2} 1 ∧
    tLabel ({0, 1, 2} : Set (Fin 3)) {2} 0 ≠ tLabel {0, 1, 2} {2} 2 := by
  refine ⟨tLabel_eq_iff.mpr (.inl ⟨by simp, by simp, by simp⟩), fun h ↦ ?_⟩
  rcases tLabel_eq_iff.mp h with ⟨-, -, h'⟩ | h'
  · simp at h'
  · exact absurd h' (by decide)

/-- Degenerate: with `Au = ∅` all sheets are singletons. -/
example (i j : Fin 3) (h : tLabel (∅ : Set (Fin 3)) ∅ i = tLabel ∅ ∅ j) : i = j :=
  (tLabel_eq_iff.mp h).resolve_left fun h' ↦ h'.1

end Labels

section Slot

variable {α' β' : Type*} {T₀ : Graph α' β'} {d : ℕ} {M₁ : GluingDatum T₀ d} {w : α'}
  {hw : w ∈ V(T₀)} {aE : E(T₀)} {i₀ : Fin d}

/-- Var26, §5.3 (L1491–1517): the slot of `A = [w₀, i₀]` with `A_u = Au` (the class of `∼u`,
others singletons), `A′ = Ap ⊆ Au` and `A \ Ap` (the classes of `∼v`), and `∼t₁` given by
`tLabel Au Ap`, satisfies DV19's slot conditions when `∼α` (`α = aE`, the edge at `u`) glues only
inside `Au` (`hU`), the other edges at `w₀` respect `Ap` (`hV`), and Riemann–Hurwitz holds above
`v` (`hrhv`). The point `z ∈ Au \ Ap` connects the two classes of `∼v` through `Au`. -/
theorem slotConditions {Au Ap : Set (Fin d)} (hApAu : Ap ⊆ Au) (hAuC : Au ⊆ W3.wClass M₁ hw i₀)
    {z : Fin d} (hz : z ∈ Au) (hzp : z ∉ Ap)
    (hU : ∀ i ∈ W3.wClass M₁ hw i₀, ∀ j ∈ W3.wClass M₁ hw i₀, M₁.edgeRel aE i j →
      (i ∈ Au ∧ j ∈ Au) ∨ i = j)
    (hV : ∀ e : E(T₀), T₀.Inc e.val w → e ≠ aE → ∀ i ∈ W3.wClass M₁ hw i₀,
      ∀ j ∈ W3.wClass M₁ hw i₀, M₁.edgeRel e i j → (i ∈ Ap ↔ j ∈ Ap))
    (hrhv : ∀ i ∈ W3.wClass M₁ hw i₀,
      (((tLabel Au Ap ''
          {j | j ∈ W3.wClass M₁ hw i₀ ∧ Ap.boolIndicator i = Ap.boolIndicator j}).ncard +
        ∑ᶠ (e : E(T₀)) (_ : T₀.Inc e.val w ∧ e ≠ aE),
          (Quotient.mk (M₁.edgeRel e) ''
            {j | j ∈ W3.wClass M₁ hw i₀ ∧ Ap.boolIndicator i = Ap.boolIndicator j}).ncard : ℕ) :
        ℤ) - 2 ≥
        ({j | j ∈ W3.wClass M₁ hw i₀ ∧ Ap.boolIndicator i = Ap.boolIndicator j}.ncard : ℤ) *
          ((T₀.degree w : ℤ) - 2)) :
    W3.SlotConditions M₁ hw aE i₀ (V4.collapse Au) Ap.boolIndicator (tLabel Au Ap) where
  tu i _ j _ h := by
    rcases tLabel_eq_iff.mp h with ⟨hi, hj, -⟩ | rfl
    · exact V4.collapse_eq_iff.mpr (.inl ⟨hi, hj⟩)
    · rfl
  tv i _ j _ h := by
    rcases tLabel_eq_iff.mp h with ⟨-, -, h'⟩ | rfl
    · exact Set.boolIndicator_eq_boolIndicator_iff.mpr h'
    · rfl
  conn i hi j hj := by
    have key : ∀ k ∈ W3.wClass M₁ hw i₀, Relation.EqvGen (fun a b ↦ a ∈ W3.wClass M₁ hw i₀ ∧
        b ∈ W3.wClass M₁ hw i₀ ∧ (V4.collapse Au a = V4.collapse Au b ∨
          Ap.boolIndicator a = Ap.boolIndicator b)) k z := by
      intro k hk
      refine Relation.EqvGen.rel k z ⟨hk, hAuC hz, ?_⟩
      by_cases hkp : k ∈ Ap
      · exact .inl (V4.collapse_eq_iff.mpr (.inl ⟨hApAu hkp, hz⟩))
      · exact .inr (Set.boolIndicator_eq_boolIndicator_iff.mpr
          ⟨fun h ↦ absurd h hkp, fun h ↦ absurd h hzp⟩)
    exact Relation.EqvGen.trans _ _ _ (key i hi) (Relation.EqvGen.symm _ _ (key j hj))
  au i hi j hj h := by
    rcases hU i hi j hj h with ⟨hi', hj'⟩ | rfl
    · exact V4.collapse_eq_iff.mpr (.inl ⟨hi', hj'⟩)
    · rfl
  bv e he hne i hi j hj h := Set.boolIndicator_eq_boolIndicator_iff.mpr (hV e he hne i hi j hj h)
  rhv := hrhv

end Slot

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {A : V(M₀.graph)}

section Member

variable {u v : V(T)}

/-- Var26, §5.3 (L1491–1517), the member of a slot: in a copy `M₁ ≅ M₀` (through `φ` fixing the
tree and the vertices `[w₀, i]`), the slot of `A = [w₀, i₀]` with side `{aE}` given by
`Ap ⊆ Au` (`DV19.GluingDatum.V3.slotConditions`), with `r ≥ 1` at `A_u` (`hr1`), the
dangling-no-glue witnesses (`hAu`, `hAv`), the sheets of `A` outside `Au` dangling at `aE`
(`hdU`), the classes of `Ap` live (`hlive`), and `e₁ = [t₁, z₀]` a whole edge of `H` once the
genus is kept (`he₁`), gives a member of `P*(M₀)` (`regrowAdd`), compatible with `L`, whose side at
`some w₀` is `{aE}`, with `aE` the only edge of `T₀` alone at an end of `t₁`, and whose pictures
at `A` attach two edges `ε`, `ε'` above edges `≠ aE` to the same vertex iff their sheets lie on
the same side of `Ap`. -/
theorem exists_slot_member (L : M.Labelling m m) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (hA : M₀.graph.ndDegree A.val = 4) {M₁ : GluingDatum (T.contract {t.val}) d}
    (φ : M₀.Iso M₁) (hφe : ∀ s, φ.tree.edgeEquiv s = s) (hφv : ∀ y, φ.tree.vertexEquiv y = y)
    (hφw : ∀ i, φ.graphVertex ⟨contractVertex {t.val} u, Quotient.mk _ i⟩ =
      ⟨contractVertex {t.val} u, Quotient.mk _ i⟩)
    {i₀ : Fin d} (hA₀ : A.val = ⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩)
    {aE : E(T.contract {t.val})}
    (haE : (T.contract {t.val}).Inc aE.val (contractVertex {t.val} u).val) {Au Ap : Set (Fin d)}
    (hc : W3.SlotConditions M₁ (contractVertex {t.val} u).prop aE i₀ (V4.collapse Au)
      Ap.boolIndicator (tLabel Au Ap))
    (hApAu : Ap ⊆ Au) (hAuC : Au ⊆ W3.wClass M₁ (contractVertex {t.val} u).prop i₀) {z₀ : Fin d}
    (hz₀ : z₀ ∈ Au) (hz₀p : z₀ ∉ Ap)
    (hr1 : 3 ≤ (tLabel Au Ap '' Au).ncard + (Quotient.mk (M₁.edgeRel aE) '' Au).ncard)
    (hAu : ∃ j ∈ Au, ¬ M₁.graph.IsDanglingEdge ⟨aE, Quotient.mk _ j⟩)
    (hAv : ∀ i ∈ W3.wClass M₁ (contractVertex {t.val} u).prop i₀,
      ∃ j ∈ W3.wClass M₁ (contractVertex {t.val} u).prop i₀, (i ∈ Ap ↔ j ∈ Ap) ∧
        ∃ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val (contractVertex {t.val} u).val ∧
          e ≠ aE ∧ ¬ M₁.graph.IsDanglingEdge ⟨e, Quotient.mk _ j⟩)
    (hdU : ∀ k ∈ W3.wClass M₁ (contractVertex {t.val} u).prop i₀, k ∉ Au →
      M₁.graph.IsDanglingEdge ⟨aE, Quotient.mk _ k⟩)
    (hlive : ∀ k ∈ Ap, W3.SlotLiveT M₁ (contractVertex {t.val} u).prop aE i₀ (V4.collapse Au)
      Ap.boolIndicator (tLabel Au Ap) k)
    (he₁ : (regrowDatum (W3.slotRegrowSetoids _ _ _ haE hc)).graph.genus = M₁.graph.genus →
      ¬ (regrowDatum (W3.slotRegrowSetoids _ _ _ haE hc)).graph.IsDanglingEdge
        ⟨regrowNewEdge _ (contractVertex {t.val} u).prop, Quotient.mk _ z₀⟩ ∧
      chain (regrowDatum (W3.slotRegrowSetoids _ _ _ haE hc)).graph
          ⟨regrowNewEdge _ (contractVertex {t.val} u).prop, Quotient.mk _ z₀⟩ ⊆
        {⟨regrowNewEdge _ (contractVertex {t.val} u).prop, Quotient.mk _ z₀⟩}) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit), N.datum.InPStar g M₀ ∧
      CompatibleVia L N.labelling f ∧
      (∃ x : V(N.tree), N.tree.Inc N.edge.val x.val ∧ N.side f x ∩ W4.edgesAt t u = {aE}) ∧
      (∀ x : V(N.tree), N.tree.Inc N.edge.val x.val → ∀ s' : E(T.contract {t.val}),
        N.side f x ∩ W4.edgesAt t u = {s'} → s' = aE) ∧
      ∀ P : LocalPicture M₀ A m, N.HasPictureVia f A P →
        ∀ (ε ε' : M₀.graph.ndEdges A.val) (s s' : E(T.contract {t.val})) (j j' : Fin d),
          φ.graphEdge ε.val.val = ⟨s, Quotient.mk _ j⟩ →
          φ.graphEdge ε'.val.val = ⟨s', Quotient.mk _ j'⟩ → s ≠ aE → s' ≠ aE →
          (P.attach ε = P.attach ε' ↔ (j ∈ Ap ↔ j' ∈ Ap)) := by
  classical
  set w := (contractVertex {t.val} u).val with hwdef
  have hwV : w ∈ V(T.contract {t.val}) := (contractVertex {t.val} u).prop
  set C := W3.wClass M₁ hwV i₀ with hCdef
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite V(T.contract {t.val}) := M₀.finite_vertexSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have hcmM := hM.isChangeMinimal
  -- `ch w₀ = 1` (Eq. (C), `val w₀ = 3`), change-minimal elsewhere, in the copy
  have hch₀ : M₀.toDTMorphism.change (contractVertex {t.val} u) = 1 := by
    have hC := h.change_add_degree huv hg hcmM
    rw [hw] at hC
    push_cast at hC
    omega
  have hcm₁ : ∀ y : V(T.contract {t.val}), y.val ≠ w → M₁.toDTMorphism.IsChangeMinimalAt y := by
    intro y hy
    have h1 := φ.change_vertexEquiv y
    rw [hφv] at h1
    unfold DTMorphism.IsChangeMinimalAt
    rw [h1]
    exact h.isChangeMinimalAt_of_ne huv hcmM fun h' ↦ hy (congrArg Subtype.val h')
  have hchw₁ : M₁.toDTMorphism.change ⟨w, hwV⟩ = 1 := by
    have h1 := φ.change_vertexEquiv (contractVertex {t.val} u)
    rw [hφv] at h1
    exact h1.trans hch₀
  -- `r₀ = 0` at the vertices above `w₀` other than `A` (Lemma 5.1)
  obtain ⟨A', -, -, -, hA'B⟩ := h.nontrivalent_vertex huv hM hg hH
  obtain rfl : A = A' := by
    by_contra hne
    have := (hA'B A hne).1
    omega
  have hrout : ∀ i ∉ C,
      M₁.toDTMorphism.r ⟨⟨⟨w, hwV⟩, Quotient.mk _ i⟩, M₁.mem_vertexSet_graph _⟩ ≤ 1 := by
    intro i hi
    set B₀ : V(M₀.graph) :=
      ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ with hB₀
    have hB : φ.toGraphIso.vertexEquiv B₀ =
        ⟨⟨⟨w, hwV⟩, Quotient.mk _ i⟩, M₁.mem_vertexSet_graph _⟩ :=
      Subtype.ext ((Iso.toGraphIso_vertexEquiv_apply φ B₀).trans (hφw i))
    have hBA : B₀ ≠ A := by
      intro hBA
      apply hi
      have h2 : (φ.toGraphIso.vertexEquiv B₀).val =
          ⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ := by
        rw [hBA, Iso.toGraphIso_vertexEquiv_apply, hA₀, hφw]
      rw [hB] at h2
      exact (M₁.vertexRel _).symm (Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp h2).2))
    rw [← hB, φ.r_toGraphIso, (hA'B B₀ hBA).2 rfl]
    norm_num
  -- the classes of the labels on `A`
  have hcU : ∀ i ∈ Au, {j | j ∈ C ∧ V4.collapse Au i = V4.collapse Au j} = Au := fun i hi ↦
    Set.ext fun j ↦ ⟨fun ⟨_, hj⟩ ↦ (V4.collapse_eq_iff.mp hj).elim (·.2) (· ▸ hi),
      fun hj ↦ ⟨hAuC hj, V4.collapse_eq_iff.mpr (.inl ⟨hi, hj⟩)⟩⟩
  have hcU' : ∀ i ∈ C, i ∉ Au → {j | j ∈ C ∧ V4.collapse Au i = V4.collapse Au j} = {i} :=
    fun i hi hiA ↦ Set.ext fun j ↦ ⟨fun ⟨_, hj⟩ ↦
      ((V4.collapse_eq_iff.mp hj).resolve_left fun h' ↦ hiA h'.1).symm,
      fun hj ↦ by obtain rfl := Set.mem_singleton_iff.mp hj; exact ⟨hi, rfl⟩⟩
  have hcT' : ∀ i ∈ C, i ∉ Au → {j | j ∈ C ∧ tLabel Au Ap i = tLabel Au Ap j} = {i} :=
    fun i hi hiA ↦ Set.ext fun j ↦ ⟨fun ⟨_, hj⟩ ↦
      ((tLabel_eq_iff.mp hj).resolve_left fun h' ↦ hiA h'.1).symm,
      fun hj ↦ by obtain rfl := Set.mem_singleton_iff.mp hj; exact ⟨hi, rfl⟩⟩
  -- genus: `#∼t₁ + 1 = #∼u + #∼v` on `A`
  have hbool : Ap.boolIndicator '' C = Ap.boolIndicator '' Au := by
    refine Set.Subset.antisymm ?_ (Set.image_mono hAuC)
    rintro _ ⟨j, hj, rfl⟩
    by_cases hjA : j ∈ Au
    · exact ⟨j, hjA, rfl⟩
    · refine ⟨z₀, hz₀, ?_⟩
      rw [Set.boolIndicator_eq_boolIndicator_iff]
      exact ⟨fun h' ↦ absurd h' hz₀p, fun h' ↦ absurd (hApAu h') hjA⟩
  have hcount : (tLabel Au Ap '' C).ncard + 1 =
      (V4.collapse Au '' C).ncard + (Ap.boolIndicator '' C).ncard := by
    rw [ncard_image_tLabel, Set.inter_eq_right.mpr hAuC, V4.ncard_image_collapse hAuC ⟨z₀, hz₀⟩,
      hbool]
    omega
  set R := W3.slotRegrowSetoids (V4.collapse Au) Ap.boolIndicator (tLabel Au Ap) haE hc
    with hRdef
  have : Fintype E((T.contract {t.val}).regrow w {aE.val}) :=
    @Fintype.ofFinite _ (finite_edgeSet_regrow (S := {aE.val}) M₁ hwV).to_subtype
  have hcm : (regrowDatum R).toDTMorphism.IsChangeMinimal :=
    W3.isChangeMinimal_slot haE hc hw hcm₁ hchw₁ (W3.genus_slot haE hc hcount)
      ⟨z₀, hAuC hz₀, by rw [hcU z₀ hz₀]; exact hr1⟩
  obtain ⟨hnd₁, hch₁⟩ := he₁ (W3.genus_slot haE hc hcount)
  have hP := W3.isPossiblyFullDim_slotAdd_of_isChangeMinimal hM h hg hH φ haE hc hrout hcount hcm
    (fun i hi h2 ↦ by
      by_cases hiA : i ∈ Au
      · obtain ⟨j, hj, hnd⟩ := hAu
        exact ⟨j, hAuC hj, V4.collapse_eq_iff.mpr (.inl ⟨hiA, hj⟩), hnd⟩
      · rw [hcU' i hi hiA, Set.ncard_singleton] at h2
        omega)
    (fun i hi _ ↦ by
      obtain ⟨j, hj, hij, e', he', hne, hnd⟩ := hAv i hi
      exact ⟨j, hj, Set.boolIndicator_eq_boolIndicator_iff.mpr hij, e', he', hne, hnd⟩)
    (hAuC hz₀) hnd₁ hch₁
    (fun i hi ↦ by
      by_cases hiA : i ∈ Au
      · by_cases hip : i ∈ Ap
        · exact .inr (.inl (hlive i hip))
        · exact .inl (tLabel_eq_iff.mpr
            (.inl ⟨hiA, hz₀, fun h' ↦ absurd h' hip, fun h' ↦ absurd h' hz₀p⟩))
      · refine .inr (.inr ⟨.inl fun k _ hik ↦ ?_, by rw [hcT' i hi hiA, Set.ncard_singleton]⟩)
        obtain rfl : i = k := (V4.collapse_eq_iff.mp hik).resolve_left fun h' ↦ hiA h'.1
        exact ⟨rfl, hdU i hi hiA⟩)
  obtain ⟨hN, hf⟩ := CompatibleMember.regrowAdd_spec L hM h hg hH φ R hP
  have hsV : some w ∈ V((T.contract {t.val}).regrow w {aE.val}) :=
    some_mem_vertexSet_regrow.mpr hwV
  have hnV : none ∈ V((T.contract {t.val}).regrow w {aE.val}) := by
    rw [vertexSet_regrow]; exact Set.mem_insert _ _
  have hsideA : (CompatibleMember.regrowAdd L hM h hg hH φ R hP).side
      (φ.trans (isoRegrowLimit (M₀ := M₁) (S := {aE.val}) hwV)) ⟨some w, hsV⟩ ∩
        W4.edgesAt t u = {aE} := by
    ext s
    rw [Set.mem_inter_iff, side_regrowAdd_some L hM h hg hH φ hφe R hP s, Set.mem_singleton_iff]
    refine ⟨fun h' ↦ Subtype.ext h'.1.2, fun h' ↦ ?_⟩
    subst h'
    exact ⟨⟨haE, rfl⟩, haE⟩
  -- the side at `none` has the two edges other than `aE`
  have hxy : ((T.contract {t.val}).regrow w {aE.val}).IsLink (regrowNewEdge {aE.val} hwV).val
      (⟨some w, hsV⟩ : V((T.contract {t.val}).regrow w {aE.val})).val
      (⟨none, hnV⟩ : V((T.contract {t.val}).regrow w {aE.val})).val :=
    regrow_isLink_none_some_none hwV
  have hsideB : (CompatibleMember.regrowAdd L hM h hg hH φ R hP).side
      (φ.trans (isoRegrowLimit (M₀ := M₁) (S := {aE.val}) hwV)) ⟨none, hnV⟩ ∩
        W4.edgesAt t u = W4.edgesAt t u \ {aE} := by
    ext s
    rw [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hs1, hs2⟩
      refine ⟨hs2, fun hsa ↦ ?_⟩
      refine (CompatibleMember.mem_side_iff_not_mem_side h huv hg hcmM
        (CompatibleMember.regrowAdd L hM h hg hH φ R hP) hcm _ hxy hs2).mp hs1 ?_
      have : s ∈ ({aE} : Set E(T.contract {t.val})) := hsa
      rw [← hsideA] at this
      exact this.1
    · rintro ⟨hs2, hsa⟩
      refine ⟨(CompatibleMember.mem_side_iff_not_mem_side h huv hg hcmM
        (CompatibleMember.regrowAdd L hM h hg hH φ R hP) hcm _ hxy hs2).mpr fun hs1 ↦ hsa ?_, hs2⟩
      have : s ∈ (CompatibleMember.regrowAdd L hM h hg hH φ R hP).side
          (φ.trans (isoRegrowLimit (M₀ := M₁) (S := {aE.val}) hwV)) ⟨some w, hsV⟩ ∩
            W4.edgesAt t u := ⟨hs1, hs2⟩
      rwa [hsideA] at this
  have h2 : (W4.edgesAt t u \ {aE}).ncard = 2 := by
    rw [Set.ncard_sdiff_singleton_of_mem haE, W3.ncard_edgesAt, hw]
  refine ⟨CompatibleMember.regrowAdd L hM h hg hH φ R hP,
    φ.trans (isoRegrowLimit (M₀ := M₁) (S := {aE.val}) hwV), hN, hf,
    ⟨⟨some w, hsV⟩, regrow_inc_none.mpr ⟨hwV, .inl rfl⟩, hsideA⟩, ?_, ?_⟩
  · intro x hx s' hs'
    rcases (regrow_inc_none.mp hx).2 with hxw | hxn
    · obtain rfl : x = ⟨some w, hsV⟩ := Subtype.ext hxw
      rw [hsideA] at hs'
      exact (Set.singleton_eq_singleton_iff.mp hs').symm
    · obtain rfl : x = ⟨none, hnV⟩ := Subtype.ext hxn
      rw [hsideB] at hs'
      rw [hs', Set.ncard_singleton] at h2
      omega
  · -- the attach partition above `v`: the classes `Ap` and `A \ Ap` of `∼v`
    intro P hPic ε ε' s s' j j' hε hε' hs hs'
    have hφA : φ.graphVertex A.val = ⟨⟨w, hwV⟩, Quotient.mk _ i₀⟩ := by rw [hA₀, hφw]
    have hinc : ∀ (x : M₀.graph.ndEdges A.val) (s₁ : E(T.contract {t.val})) (j₁ : Fin d),
        φ.graphEdge x.val.val = ⟨s₁, Quotient.mk _ j₁⟩ →
        (T.contract {t.val}).Inc s₁.val w ∧ j₁ ∈ C := by
      intro x s₁ j₁ hx
      have hmem : φ.toGraphIso.edgeEquiv x.val ∈
          M₁.graph.ndEdges (φ.toGraphIso.vertexEquiv A).val :=
        (φ.ndEdges_vertexEquiv A) ▸ ⟨x.val, x.prop, rfl⟩
      have h1 := hmem.1
      rw [Iso.toGraphIso_edgeEquiv_apply, hx, Iso.toGraphIso_vertexEquiv_apply, hφA] at h1
      have h2 := W3.mem_wClass_of_graph_inc h1
      exact ⟨h2.1, h2.2 j₁ ((M₁.edgeRel s₁).refl j₁)⟩
    obtain ⟨hsw, hjC⟩ := hinc ε s j hε
    obtain ⟨hsw', hjC'⟩ := hinc ε' s' j' hε'
    rw [(regrowAdd_attach_eq_attach_iff L hM h hg hH φ R hP hφA hPic ε ε' hε hε' hsw hsw' hjC
      hjC').1 (fun h' ↦ hs (Subtype.ext h')) (fun h' ↦ hs' (Subtype.ext h')),
      W3.slot_rv_iff haE hc hjC, Set.boolIndicator_eq_boolIndicator_iff]
    exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨hjC', h'⟩⟩

end Member

section Copy

variable {u v : V(T)}

/-- Var26, §5.3 (L1491–1526), E row, built in a copy `M₁ ≅ M₀` (through `φ` fixing the tree and
the vertices `[w₀, i]`) in which, for `D = some (α, δ)`, the class `E_δ` of `e δ` lies in the
class `E_α` of `e α` (`hsub`) and misses the class `E_β` of the other edge `e β` above `t₃` or
`t₄` (`hdisj`). The member is `DV19.GluingDatum.V3.exists_slot_member` with `Au = E₂ ⊔ E₅`,
`Ap = ∅` on `T₂` and `Au = E_α`, `Ap = E_δ` on `T_α`; its picture at `A` is
`DV19.GluingDatum.V3.picture e D λ(h₁) ℓ`. -/
theorem exists_member_of_copy (L : M.Labelling m m) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val)
    (he₂₅ : (e 0).val.val.1 = (e 3).val.val.1)
    (he : Set.InjOn (fun i ↦ (e i).val.val.1) {0, 1, 2}) (h₁ : E(combinatorialType M.graph))
    (hh₁ : h₁.val ⊆ M.edgesAbove t) (ℓ : Fin 4 → Fin m)
    (hℓ : ∀ i, ∃ hh : E(combinatorialType M.graph), h.edgeOver (e i).val.val ∈ hh.val ∧
      L.source hh = ℓ i) {D : Option (Fin 4 × Fin 4)}
    (hD : D ∈ listed (fun i ↦ M₀.edgeIndex (e i).val) (M₀.vertexIndex A))
    {M₁ : GluingDatum (T.contract {t.val}) d} (φ : M₀.Iso M₁)
    (hφe : ∀ s, φ.tree.edgeEquiv s = s) (hφv : ∀ y, φ.tree.vertexEquiv y = y)
    (hφw : ∀ i, φ.graphVertex ⟨contractVertex {t.val} u, Quotient.mk _ i⟩ =
      ⟨contractVertex {t.val} u, Quotient.mk _ i⟩)
    {i₀ : Fin d} (hA₀ : A.val = ⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩)
    (hsub : ∀ p ∈ D, ∀ k,
      φ.graphEdge (e p.2).val.val = ⟨(e p.2).val.val.1, Quotient.mk _ k⟩ →
      φ.graphEdge (e p.1).val.val = ⟨(e p.1).val.val.1, Quotient.mk _ k⟩)
    (hdisj : ∀ p ∈ D, ∀ i, (i = 1 ∨ i = 2) → i ≠ p.1 → ∀ k,
      φ.graphEdge (e p.2).val.val = ⟨(e p.2).val.val.1, Quotient.mk _ k⟩ →
      φ.graphEdge (e i).val.val ≠ ⟨(e i).val.val.1, Quotient.mk _ k⟩) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit), N.datum.InPStar g M₀ ∧
      CompatibleVia L N.labelling f ∧ ∃ x : V(N.tree), N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ W4.edgesAt t u = {(e (indexAtU D)).val.val.1} ∧
        N.HasPictureVia f A (picture e D (L.source h₁) ℓ) := by
  classical
  set w := (contractVertex {t.val} u).val with hwdef
  have hwV : w ∈ V(T.contract {t.val}) := (contractVertex {t.val} u).prop
  set C := W3.wClass M₁ hwV i₀ with hCdef
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite V(T.contract {t.val}) := M₀.finite_vertexSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have hPM := (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1
  have hdng₀ : M₀.toDTMorphism.DanglingNoGlue := h.danglingNoGlue hg hPM.2.2.2.1
  have hdng₁ : M₁.toDTMorphism.DanglingNoGlue := φ.danglingNoGlue hdng₀
  have hdang := w4DanglingEdge_of_danglingNoGlue (w := w) hdng₁
  have hsum := sum_edgeIndex huv hM h hg hH hw hA e
  rw [Fin.sum_univ_four] at hsum
  have hrng := range_edge huv hM h hg hH hw hA e
  have hAnd : ¬ M₀.graph.IsDanglingVertex A.val := by
    refine not_isDanglingVertex_of_inc ?_ (e 0).prop.1
    rw [edgeSet_deleteDangling]
    exact ⟨(e 0).val.prop, (e 0).prop.2⟩
  -- the edges `s i` of `T₀` below the `e i`: `s 0 = s 3`, and `s 0`, `s 1`, `s 2` are distinct
  set s : Fin 4 → E(T.contract {t.val}) := fun i ↦ (e i).val.val.1 with hsdef
  have hs03 : s 0 = s 3 := he₂₅
  have hsne : ∀ a b : Fin 4, a ≠ 3 → b ≠ 3 → a ≠ b → s a ≠ s b := fun a b ha hb hab h' ↦
    hab (he (mem_of_ne_three ha) (mem_of_ne_three hb) h')
  have hsw : ∀ i, (T.contract {t.val}).Inc (s i).val w := fun i ↦ by
    have : s i ∈ W4.edgesAt t u := by rw [← hrng]; exact ⟨i, rfl⟩
    exact this
  have hsrange : ∀ x : E(T.contract {t.val}), (T.contract {t.val}).Inc x.val w → ∃ i, s i = x :=
    fun x hx ↦ by
      have : x ∈ Set.range s := by rw [hrng]; exact hx
      exact this
  have hl0 : ∀ l, s l = s 0 → l = 0 ∨ l = 3 := fun l hl ↦ by
    fin_cases l
    · exact .inl rfl
    · exact absurd hl (hsne 1 0 (by decide) (by decide) (by decide))
    · exact absurd hl (hsne 2 0 (by decide) (by decide) (by decide))
    · exact .inr rfl
  have hl12 : ∀ l l' : Fin 4, (l = 1 ∨ l = 2) → s l' = s l → l' = l := by
    intro l l' hl hs'
    rcases hl with rfl | rfl <;> fin_cases l'
    · exact absurd hs' (hsne 0 1 (by decide) (by decide) (by decide))
    · rfl
    · exact absurd hs' (hsne 2 1 (by decide) (by decide) (by decide))
    · exact absurd (hs03.trans hs') (hsne 0 1 (by decide) (by decide) (by decide))
    · exact absurd hs' (hsne 0 2 (by decide) (by decide) (by decide))
    · exact absurd hs' (hsne 1 2 (by decide) (by decide) (by decide))
    · rfl
    · exact absurd (hs03.trans hs') (hsne 0 2 (by decide) (by decide) (by decide))
  -- the vertex `A` and its four edges in the copy
  set A₁ : V(M₁.graph) := φ.toGraphIso.vertexEquiv A with hA₁
  have hA₁v : A₁.val = ⟨⟨w, hwV⟩, Quotient.mk _ i₀⟩ := by
    rw [hA₁, Iso.toGraphIso_vertexEquiv_apply, hA₀, hφw]
  have hnd₁ : M₁.graph.ndEdges A₁.val = φ.toGraphIso.edgeEquiv '' M₀.graph.ndEdges A.val :=
    φ.ndEdges_vertexEquiv A
  have hjex : ∀ i, ∃ j, φ.graphEdge (e i).val.val = ⟨s i, Quotient.mk _ j⟩ := by
    intro i
    obtain ⟨j, hj⟩ := Quotient.exists_rep (e i).val.val.2
    have he' : (e i).val.val = ⟨(e i).val.val.1, Quotient.mk _ j⟩ := by rw [hj]
    exact ⟨φ.edgePerm _ j, (congrArg φ.graphEdge he').trans (φ.graphEdge_mk_of_eq (hφe _) j)⟩
  choose jj hjj using hjex
  have hφei : ∀ i, (φ.toGraphIso.edgeEquiv (e i).val).val = ⟨s i, Quotient.mk _ (jj i)⟩ :=
    fun i ↦ (Iso.toGraphIso_edgeEquiv_apply φ _).trans (hjj i)
  have hmemA₁ : ∀ i, φ.toGraphIso.edgeEquiv (e i).val ∈ M₁.graph.ndEdges A₁.val := fun i ↦
    hnd₁ ▸ ⟨(e i).val, (e i).prop, rfl⟩
  have hndj : ∀ i, ¬ M₁.graph.IsDanglingEdge ⟨s i, Quotient.mk _ (jj i)⟩ := fun i ↦ by
    have := (hmemA₁ i).2
    rwa [hφei] at this
  have hjC : ∀ i k, M₁.edgeRel (s i) (jj i) k → k ∈ C := fun i ↦ by
    have := (hmemA₁ i).1
    rw [hφei, hA₁v] at this
    exact (W3.mem_wClass_of_graph_inc this).2
  have hjjC : ∀ i, jj i ∈ C := fun i ↦ hjC i _ ((M₁.edgeRel _).refl _)
  have hgE : ∀ i k, φ.graphEdge (e i).val.val = ⟨s i, Quotient.mk _ k⟩ ↔
      M₁.edgeRel (s i) (jj i) k := fun i k ↦ by
    rw [hjj i]
    exact ⟨fun h' ↦ Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp h').2),
      fun h' ↦ congrArg (Sigma.mk _) (Quotient.sound h')⟩
  -- every other edge of `G₁` at `A` is dangling
  have hdj : ∀ x : E(T.contract {t.val}), (T.contract {t.val}).Inc x.val w → ∀ k ∈ C,
      (∀ l, s l = x → ¬ M₁.edgeRel (s l) (jj l) k) →
      M₁.graph.IsDanglingEdge ⟨x, Quotient.mk _ k⟩ := by
    intro x hx k hk hnr
    by_contra hnd
    have hmem : (⟨⟨x, Quotient.mk _ k⟩, M₁.mem_edgeSet_graph' _⟩ : E(M₁.graph)) ∈
        M₁.graph.ndEdges A₁.val := by
      refine ⟨?_, hnd⟩
      rw [hA₁v]
      exact W3.graph_inc_of_mem_wClass hx hk
    rw [hnd₁] at hmem
    obtain ⟨y, hy, hye⟩ := hmem
    obtain ⟨l, hl⟩ := e.surjective ⟨y, hy⟩
    obtain rfl : y = (e l).val := by rw [hl]
    have h2 := congrArg Subtype.val hye
    rw [hφei] at h2
    obtain ⟨h3, h4⟩ := Sigma.mk.inj_iff.mp h2
    subst h3
    exact hnr l rfl (Quotient.exact (eq_of_heq h4))
  have hkk : ∀ i, {k | M₁.edgeRel (s i) (jj i) k}.ncard = M₀.edgeIndex (e i).val := fun i ↦ by
    rw [← φ.edgeIndex_toGraphIso, show φ.toGraphIso.edgeEquiv (e i).val =
      ⟨⟨s i, Quotient.mk _ (jj i)⟩, M₁.mem_edgeSet_graph' _⟩ from Subtype.ext (hφei i),
      edgeIndex_mk]
  have hCa : C.ncard = M₀.vertexIndex A := by
    rw [← φ.vertexIndex_toGraphIso, show φ.toGraphIso.vertexEquiv A =
      ⟨⟨⟨w, hwV⟩, Quotient.mk _ i₀⟩, M₁.mem_vertexSet_graph _⟩ from Subtype.ext hA₁v,
      vertexIndex_mk]
    rfl
  have hEC : ∀ i, {k | M₁.edgeRel (s i) (jj i) k} ⊆ C := fun i k hk ↦ hjC i k hk
  -- the classes `E₂`, `E₅` of the two edges above `t₂` are disjoint
  have hE03 : ∀ k, M₁.edgeRel (s 0) (jj 0) k → ¬ M₁.edgeRel (s 3) (jj 3) k := by
    intro k h0 h3
    have hsig : ∀ x y : E(T.contract {t.val}), x = y →
        (⟨x, Quotient.mk _ k⟩ : Σ x : E(T.contract {t.val}), Quotient (M₁.edgeRel x)) =
          ⟨y, Quotient.mk _ k⟩ := by
      rintro x _ rfl
      rfl
    have h03 : φ.toGraphIso.edgeEquiv (e 0).val = φ.toGraphIso.edgeEquiv (e 3).val :=
      Subtype.ext ((Iso.toGraphIso_edgeEquiv_apply φ _).trans (((hgE 0 k).mpr h0).trans
        ((hsig _ _ hs03).trans (((hgE 3 k).mpr h3).symm.trans
          (Iso.toGraphIso_edgeEquiv_apply φ _).symm))))
    exact absurd (e.injective (Subtype.ext (φ.toGraphIso.edgeEquiv.injective h03))) (by decide)
  -- gluing inside `A`: only on the classes `E_l`
  have hglue : ∀ x : E(T.contract {t.val}), (T.contract {t.val}).Inc x.val w → ∀ i j, i ∈ C →
      M₁.edgeRel x i j →
      (∃ l, s l = x ∧ M₁.edgeRel (s l) (jj l) i ∧ M₁.edgeRel (s l) (jj l) j) ∨ i = j := by
    intro x hx i j hi hij
    rcases hdang x hx i j hij with h' | h'
    · exact .inr h'
    · have : ∃ l, s l = x ∧ M₁.edgeRel (s l) (jj l) i := by
        by_contra hno
        exact h' (hdj x hx i hi fun l hl hr ↦ hno ⟨l, hl, hr⟩)
      obtain ⟨l, rfl, hl⟩ := this
      exact .inl ⟨l, rfl, hl, (M₁.edgeRel _).trans hl hij⟩
  -- the listed data
  have hlist : ∀ {D' : Option (Fin 4 × Fin 4)},
      D' ∈ listed (fun i ↦ M₀.edgeIndex (e i).val) (M₀.vertexIndex A) →
      D' = none ∨ ∃ α δ, D' = some (α, δ) ∧ (α = 1 ∨ α = 2) ∧ (δ = 0 ∨ δ = 3) ∧
        M₀.vertexIndex A + 1 ≤ M₀.edgeIndex (e α).val + M₀.edgeIndex (e δ.rev).val := by
    intro D' hD'
    simp only [listed, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Finset.mem_singleton] at hD'
    rcases hD' with rfl | ⟨⟨α, δ⟩, ⟨⟨hα, hδ⟩, hc⟩, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨α, δ, rfl, hα, hδ, hc⟩
  rcases D with _ | ⟨iα, iδ⟩
  · -- `T₂`: `aE = t₂`, `Au = E₂ ⊔ E₅`, `Ap = ∅`
    set Au : Set (Fin d) := {k | M₁.edgeRel (s 0) (jj 0) k} ∪ {k | M₁.edgeRel (s 3) (jj 3) k}
      with hAudef
    have hAuC : Au ⊆ C := Set.union_subset (hEC 0) (hEC 3)
    have hz₀ : jj 0 ∈ Au := .inl ((M₁.edgeRel _).refl _)
    have hj3 : jj 3 ∈ Au := .inr ((M₁.edgeRel _).refl _)
    have hbool : ∀ i, (∅ : Set (Fin d)).boolIndicator i = false := fun i ↦
      (Set.notMem_iff_boolIndicator _ i).mp (Set.notMem_empty i)
    have hU : ∀ i ∈ C, ∀ j ∈ C, M₁.edgeRel (s 0) i j → (i ∈ Au ∧ j ∈ Au) ∨ i = j := by
      intro i hi j _ hij
      rcases hglue (s 0) (hsw 0) i j hi hij with ⟨l, hl, h1, h2⟩ | h'
      · rcases hl0 l hl with rfl | rfl
        · exact .inl ⟨.inl h1, .inl h2⟩
        · exact .inl ⟨.inr h1, .inr h2⟩
      · exact .inr h'
    have hcls : ∀ l, (l = 1 ∨ l = 2) → (Quotient.mk (M₁.edgeRel (s l)) '' C).ncard =
        (C \ {k | M₁.edgeRel (s l) (jj l) k}).ncard + 1 := fun l hl ↦
      ncard_image_mk_of_class hdng₁ (hjC l) fun k hk hnr ↦ hdj (s l) (hsw l) k hk
        fun l' hl' hr ↦ by
          obtain rfl := hl12 l l' hl hl'
          exact hnr hr
    have hI : ∀ x : E(T.contract {t.val}), (T.contract {t.val}).Inc x.val w ↔
        x = s 0 ∨ x = s 1 ∨ x = s 2 := fun x ↦ by
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · obtain ⟨i, rfl⟩ := hsrange x hx
        fin_cases i
        exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl), .inl hs03.symm]
      · rcases hx with rfl | rfl | rfl
        exacts [hsw 0, hsw 1, hsw 2]
    have hAun : Au.ncard = M₀.edgeIndex (e 0).val + M₀.edgeIndex (e 3).val := by
      rw [hAudef, Set.ncard_union_eq (Set.disjoint_left.mpr fun k h0 h3 ↦ hE03 k h0 h3), hkk,
        hkk]
    have hc := slotConditions (Ap := ∅) (Set.empty_subset _) hAuC hz₀ (Set.notMem_empty _) hU
      (fun _ _ _ _ _ _ _ _ ↦ iff_of_false (Set.notMem_empty _) (Set.notMem_empty _))
      (fun i _ ↦ by
        have hX : {j | j ∈ C ∧ (∅ : Set (Fin d)).boolIndicator i =
            (∅ : Set (Fin d)).boolIndicator j} = C :=
          Set.ext fun j ↦ ⟨fun h' ↦ h'.1, fun h' ↦ ⟨h', by rw [hbool, hbool]⟩⟩
        rw [hX, W3.finsum_inc_ne_eq (hsne 1 2 (by decide) (by decide) (by decide))
          (hsne 0 1 (by decide) (by decide) (by decide))
          (hsne 0 2 (by decide) (by decide) (by decide)) hI, hcls 1 (.inl rfl),
          hcls 2 (.inr rfl), ncard_image_tLabel, Set.inter_eq_right.mpr hAuC,
          Set.ncard_image_boolIndicator_of_disjoint ⟨_, hz₀⟩ fun j _ ↦ Set.notMem_empty j, hw]
        have h1 := Set.ncard_sdiff_add_ncard_of_subset hAuC
        have h2 := Set.ncard_sdiff_add_ncard_of_subset (hEC 1)
        have h3 := Set.ncard_sdiff_add_ncard_of_subset (hEC 2)
        rw [hkk] at h2 h3
        push_cast
        omega)
    obtain ⟨N, f, hN, hf, ⟨x, hx, hside⟩, huniq, -⟩ := exists_slot_member L huv hM h hg hH hw hA
      φ hφe hφv hφw hA₀ (hsw 0) hc (Set.empty_subset _) hAuC hz₀ (Set.notMem_empty _)
      (by
        rw [ncard_image_tLabel, Set.sdiff_self, Set.ncard_empty, Set.inter_self,
          Set.ncard_image_boolIndicator_of_disjoint ⟨_, hz₀⟩ fun j _ ↦ Set.notMem_empty j]
        have hne : Quotient.mk (M₁.edgeRel (s 0)) (jj 0) ≠ Quotient.mk _ (jj 3) := fun h' ↦
          hE03 (jj 3) (Quotient.exact h') ((M₁.edgeRel _).refl _)
        have hsub : ({Quotient.mk _ (jj 0), Quotient.mk _ (jj 3)} :
            Set (Quotient (M₁.edgeRel (s 0)))) ⊆ Quotient.mk (M₁.edgeRel (s 0)) '' Au := by
          rintro _ (rfl | rfl)
          exacts [⟨_, hz₀, rfl⟩, ⟨_, hj3, rfl⟩]
        have := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_pair hne] at this
        omega)
      ⟨jj 0, hz₀, hndj 0⟩
      (fun i _ ↦ ⟨jj 1, hjjC 1, iff_of_false (Set.notMem_empty _) (Set.notMem_empty _), s 1,
        hsw 1, (hsne 0 1 (by decide) (by decide) (by decide)).symm, hndj 1⟩)
      (fun k hk hkA ↦ hdj (s 0) (hsw 0) k hk fun l hl hr ↦ by
        rcases hl0 l hl with rfl | rfl
        · exact hkA (.inl hr)
        · exact hkA (.inr hr))
      (fun k hk ↦ absurd hk (Set.notMem_empty k))
      (fun hgen' ↦ by
        set R := W3.slotRegrowSetoids (V4.collapse Au) (∅ : Set (Fin d)).boolIndicator
          (tLabel Au ∅) (hsw 0) hc with hRdef
        have : ((T.contract {t.val}).regrow w {(s 0).val}).Loopless :=
          (regrowDatum R).isTree.loopless
        have : Finite V((regrowDatum R).graph) := by
          have := (regrowDatum R).finite_vertexSet.to_subtype
          rw [vertexSet_graph]; infer_instance
        have : Finite E((regrowDatum R).graph) := by
          have := (regrowDatum R).finite_edgeSet.to_subtype
          rw [edgeSet_graph]; infer_instance
        have hru : ∀ k ∈ Au, R.ru (jj 0) k := fun k hk ↦
          (W3.slot_ru_iff (hsw 0) hc (hjjC 0)).mpr
            ⟨hAuC hk, V4.collapse_eq_iff.mpr (.inl ⟨hz₀, hk⟩)⟩
        have hrv : ∀ k ∈ C, R.rv (jj 0) k := fun k hk ↦
          (W3.slot_rv_iff (hsw 0) hc (hjjC 0)).mpr ⟨hk, by rw [hbool, hbool]⟩
        have hnS : ∀ l, (l = 1 ∨ l = 2) → (s l).val ∉ ({(s 0).val} : Set β) := fun l hl h' ↦
          hsne 0 l (by decide) (by rcases hl with rfl | rfl <;> decide)
            (by rcases hl with rfl | rfl <;> decide) (Subtype.ext h').symm
        have hnd : ∀ l (j : Fin d), ¬ M₁.graph.IsDanglingEdge ⟨s l, Quotient.mk _ j⟩ →
            ¬ (regrowDatum R).graph.IsDanglingEdge
              ⟨⟨some (s l).val, (some_mem_edgeSet_regrow hwV).mpr (s l).prop⟩,
                Quotient.mk _ j⟩ := fun l j hn h' ↦
          hn ((isDanglingEdge_regrowDatum_some_iff R hgen' (s l).prop _ j).mp h')
        have hnd3 : ¬ M₁.graph.IsDanglingEdge ⟨s 0, Quotient.mk _ (jj 3)⟩ := by
          have := hndj 3
          rwa [← hs03] at this
        refine chain_subset_singleton_of_isLink (regrowDatum R).connected_graph
          ((regrowDatum R).isLink_mk (regrow_isLink_none_some_none hwV) (jj 0))
          (inc_regrow_some_some_self R (hsw 0) rfl (hru _ hz₀))
          (inc_regrow_some_some_self R (hsw 0) rfl (hru _ hj3)) ?_
          (regrowNewEdge_mk_ne_some R _ _ _).symm (regrowNewEdge_mk_ne_some R _ _ _).symm
          (hnd 0 _ (hndj 0)) (hnd 0 _ hnd3)
          (inc_regrow_some_none R (hsw 1) (hnS 1 (.inl rfl)) (hrv _ (hjjC 1)))
          (inc_regrow_some_none R (hsw 2) (hnS 2 (.inr rfl)) (hrv _ (hjjC 2))) ?_
          (regrowNewEdge_mk_ne_some R _ _ _).symm (regrowNewEdge_mk_ne_some R _ _ _).symm
          (hnd 1 _ (hndj 1)) (hnd 2 _ (hndj 2))
        · intro h'
          have h2 := Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp h').2)
          change regrowEdgeRel M₁ w {(s 0).val} R.rt
            ⟨some (s 0).val, (some_mem_edgeSet_regrow hwV).mpr (s 0).prop⟩ (jj 0) (jj 3) at h2
          rw [regrowEdgeRel_some _ (s 0).prop] at h2
          exact hE03 (jj 3) h2 ((M₁.edgeRel _).refl _)
        · intro h'
          exact hsne 1 2 (by decide) (by decide) (by decide)
            (Subtype.ext (Option.some_injective _ (congrArg (fun z ↦ z.1.val) h'))))
    refine ⟨N, f, hN, hf, x, hx, hside, ?_⟩
    obtain ⟨P, hP⟩ := CompatibleMember.exists_hasPictureVia hM hg A hAnd N hN f
    obtain ⟨D', hD', x', hx', hside', hPD⟩ := exists_listed_of_hasPictureVia L huv hM h hg hH hw
      hA e he₂₅ he h₁ hh₁ ℓ hℓ N hN f hf hP
    have hs' := huniq x' hx' _ hside'
    obtain rfl : D' = none := by
      rcases hlist hD' with rfl | ⟨α', δ', rfl, hα', -, -⟩
      · rfl
      · exact absurd hs' (hsne α' 0 (by rcases hα' with rfl | rfl <;> decide) (by decide)
          (by rcases hα' with rfl | rfl <;> decide))
    rcases hPD with h' | h'
    · rw [← h']
      exact hP
    · rw [← h']
      exact hP.reverse
  · -- `T_α`: `aE = t_α`, `Au = E_α`, `Ap = E_δ`
    obtain ⟨hα, hδ, hcond⟩ : (iα = 1 ∨ iα = 2) ∧ (iδ = 0 ∨ iδ = 3) ∧
        M₀.vertexIndex A + 1 ≤ M₀.edgeIndex (e iα).val + M₀.edgeIndex (e iδ.rev).val := by
      rcases hlist hD with h' | ⟨iα', iδ', h', hα, hδ, hc⟩
      · cases h'
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h')
        exact ⟨hα, hδ, hc⟩
    obtain ⟨iβ, hβ12, hβα, hγ, hγδ, hαδ, hβγ, hall⟩ : ∃ iβ : Fin 4, (iβ = 1 ∨ iβ = 2) ∧ iβ ≠ iα ∧
        (iδ.rev = 0 ∨ iδ.rev = 3) ∧ iδ.rev ≠ iδ ∧ iα ≠ iδ ∧ iβ ≠ iδ.rev ∧
        ∀ i, i = iα ∨ i = iβ ∨ i = iδ.rev ∨ i = iδ := by
      refine ⟨3 - iα, ?_⟩
      rcases hα with rfl | rfl <;> rcases hδ with rfl | rfl <;> decide
    have hsum4 : M₀.edgeIndex (e iα).val + M₀.edgeIndex (e iβ).val +
        M₀.edgeIndex (e iδ.rev).val + M₀.edgeIndex (e iδ).val = 2 * M₀.vertexIndex A + 1 := by
      have r0 : (0 : Fin 4).rev = 3 := rfl
      have r3 : (3 : Fin 4).rev = 0 := rfl
      rcases hα with rfl | rfl <;> rcases hβ12 with rfl | rfl <;> rcases hδ with rfl | rfl <;>
        first
        | exact absurd rfl hβα
        | (rw [r0]; omega)
        | (rw [r3]; omega)
    -- the edges of `T₀` at `w₀`: `s iα`, `s iβ` and `s iδ = s iδ.rev = t₂`
    have h03 : ∀ i : Fin 4, (i = 0 ∨ i = 3) → s i = s 0 := fun i hi ↦ by
      rcases hi with rfl | rfl
      exacts [rfl, hs03.symm]
    have hsδ := h03 iδ hδ
    have hsγ := h03 iδ.rev hγ
    have hn3 : ∀ i : Fin 4, (i = 1 ∨ i = 2) → i ≠ 3 := fun i hi ↦ by
      rcases hi with rfl | rfl <;> decide
    have hn0 : ∀ i : Fin 4, (i = 1 ∨ i = 2) → 0 ≠ i := fun i hi ↦ by
      rcases hi with rfl | rfl <;> decide
    have hsα0 : s iα ≠ s 0 := hsne iα 0 (hn3 iα hα) (by decide) (hn0 iα hα).symm
    have hsβ0 : s iβ ≠ s 0 := hsne iβ 0 (hn3 iβ hβ12) (by decide) (hn0 iβ hβ12).symm
    have hsαβ : s iα ≠ s iβ := hsne iα iβ (hn3 iα hα) (hn3 iβ hβ12) hβα.symm
    have hlα : ∀ l, s l = s iα → l = iα := fun l hl ↦ hl12 iα l hα hl
    have hlβ : ∀ l, s l = s iβ → l = iβ := fun l hl ↦ hl12 iβ l hβ12 hl
    have hlδ : ∀ l, s l = s iδ → l = iδ ∨ l = iδ.rev := fun l hl ↦ by
      rcases hl0 l (hl.trans hsδ) with rfl | rfl <;> rcases hδ with h' | h' <;> rw [h'] <;>
        first | exact .inl rfl | exact .inr rfl
    -- the copy's classes: `E_δ ⊆ E_α`, `E_β ∩ E_δ = ∅`, `E_δ.rev ∩ E_δ = ∅`
    have hδα : ∀ k, M₁.edgeRel (s iδ) (jj iδ) k → M₁.edgeRel (s iα) (jj iα) k := fun k hk ↦
      (hgE iα k).mp (hsub (iα, iδ) rfl k ((hgE iδ k).mpr hk))
    have hδβ : ∀ k, M₁.edgeRel (s iδ) (jj iδ) k → ¬ M₁.edgeRel (s iβ) (jj iβ) k := fun k hk hb ↦
      hdisj (iα, iδ) rfl iβ hβ12 hβα k ((hgE iδ k).mpr hk) ((hgE iβ k).mpr hb)
    have hγδ' : ∀ k, M₁.edgeRel (s iδ.rev) (jj iδ.rev) k → ¬ M₁.edgeRel (s iδ) (jj iδ) k := by
      rcases hδ with rfl | rfl
      · exact fun k h3 h0 ↦ hE03 k h0 h3
      · exact fun k h0 h3 ↦ hE03 k h0 h3
    set Au : Set (Fin d) := {k | M₁.edgeRel (s iα) (jj iα) k} with hAudef
    set Ap : Set (Fin d) := {k | M₁.edgeRel (s iδ) (jj iδ) k} with hApdef
    have hApAu : Ap ⊆ Au := hδα
    have hAuC : Au ⊆ C := hEC iα
    have hjδ : jj iδ ∈ Ap := (M₁.edgeRel _).refl _
    have hjβ : jj iβ ∉ Ap := fun h' ↦ hδβ _ h' ((M₁.edgeRel _).refl _)
    have hjγ : jj iδ.rev ∉ Ap := hγδ' _ ((M₁.edgeRel _).refl _)
    -- `k_α > k_δ`: a sheet `z₀ ∈ E_α \ E_δ`
    have hγδC : (Ap ∪ {k | M₁.edgeRel (s iδ.rev) (jj iδ.rev) k}).ncard ≤ C.ncard :=
      Set.ncard_le_ncard (Set.union_subset (hEC iδ) (hEC iδ.rev)) (Set.toFinite _)
    rw [Set.ncard_union_eq (Set.disjoint_left.mpr fun k h1 h2 ↦ hγδ' k h2 h1), hkk, hkk,
      hCa] at hγδC
    obtain ⟨z₀, hz₀, hz₀p⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (s := Ap) (t := Au)
      (by rw [hkk, hkk]; omega)
    have hz₀C : z₀ ∈ C := hAuC hz₀
    have hI : ∀ (b : Fin 4), (b = iδ ∨ b = iδ.rev) → ∀ x : E(T.contract {t.val}),
        (T.contract {t.val}).Inc x.val w ↔ x = s iα ∨ x = s b ∨ x = s iβ := by
      intro b hb x
      have hsb : s b = s iδ := by rcases hb with rfl | rfl; exacts [rfl, hsγ.trans hsδ.symm]
      rw [hsb]
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · obtain ⟨i, rfl⟩ := hsrange x hx
        rcases hall i with rfl | rfl | rfl | rfl
        exacts [.inl rfl, .inr (.inr rfl), .inr (.inl (hsγ.trans hsδ.symm)), .inr (.inl rfl)]
      · rcases hx with rfl | rfl | rfl
        exacts [hsw iα, hsw iδ, hsw iβ]
    have hsδα : s iδ ≠ s iα := fun h' ↦ hsα0 (h'.symm.trans hsδ)
    have hsδβ : s iδ ≠ s iβ := fun h' ↦ hsβ0 (h'.symm.trans hsδ)
    have hsγα : s iδ.rev ≠ s iα := fun h' ↦ hsα0 (h'.symm.trans hsγ)
    have hsγβ : s iδ.rev ≠ s iβ := fun h' ↦ hsβ0 (h'.symm.trans hsγ)
    have hU : ∀ i ∈ C, ∀ j ∈ C, M₁.edgeRel (s iα) i j → (i ∈ Au ∧ j ∈ Au) ∨ i = j := by
      intro i hi j _ hij
      rcases hglue (s iα) (hsw iα) i j hi hij with ⟨l, hl, h1, h2⟩ | h'
      · obtain rfl := hlα l hl
        exact .inl ⟨h1, h2⟩
      · exact .inr h'
    have hout : ∀ l, l ≠ iα → l ≠ iδ → ∀ k, M₁.edgeRel (s l) (jj l) k → k ∉ Ap := by
      intro l hlα' hlδ' k hk hkp
      rcases hall l with rfl | rfl | rfl | rfl
      · exact hlα' rfl
      · exact hδβ k hkp hk
      · exact hγδ' k hk hkp
      · exact hlδ' rfl
    have hV : ∀ x : E(T.contract {t.val}), (T.contract {t.val}).Inc x.val w → x ≠ s iα →
        ∀ i ∈ C, ∀ j ∈ C, M₁.edgeRel x i j → (i ∈ Ap ↔ j ∈ Ap) := by
      intro x hx hxα i hi j _ hij
      rcases hglue x hx i j hi hij with ⟨l, rfl, h1, h2⟩ | rfl
      · by_cases hlδ' : l = iδ
        · subst hlδ'
          exact iff_of_true h1 h2
        · have hlα' : l ≠ iα := fun h' ↦ hxα (h' ▸ rfl)
          exact iff_of_false (hout l hlα' hlδ' i h1) (hout l hlα' hlδ' j h2)
      · exact Iff.rfl
    have hcls : ∀ (l : Fin 4) (X E : Set (Fin d)), E = {k | M₁.edgeRel (s l) (jj l) k} →
        X ⊆ C → E ⊆ X →
        (∀ k ∈ X, ∀ l', s l' = s l → M₁.edgeRel (s l') (jj l') k → l' = l) →
        (Quotient.mk (M₁.edgeRel (s l)) '' X).ncard = (X \ E).ncard + 1 := by
      rintro l X E rfl hXC hlX hX
      exact ncard_image_mk_of_class hdng₁ (fun k hk ↦ hlX hk) fun k hk hnr ↦ hdj (s l) (hsw l) k
        (hXC hk) fun l' hl' hr ↦ by
          obtain rfl := hX k hk l' hl' hr
          exact hnr hr
    have hAun : Au.ncard = M₀.edgeIndex (e iα).val := hkk iα
    have hApn : Ap.ncard = M₀.edgeIndex (e iδ).val := hkk iδ
    have hc := slotConditions hApAu hAuC hz₀ hz₀p hU hV (fun i hi ↦ by
      by_cases hip : i ∈ Ap
      · have hX : {j | j ∈ C ∧ Ap.boolIndicator i = Ap.boolIndicator j} = Ap := by
          ext j
          rw [Set.mem_ofPred_eq, Set.boolIndicator_eq_boolIndicator_iff]
          exact ⟨fun h' ↦ h'.2.mp hip, fun h' ↦ ⟨hEC iδ h', iff_of_true hip h'⟩⟩
        have e1 : (Quotient.mk (M₁.edgeRel (s iδ)) '' Ap).ncard = 1 := by
          rw [hcls iδ Ap Ap rfl (hEC iδ) subset_rfl (fun k hk l' hl' hr ↦ by
            rcases hlδ l' hl' with rfl | rfl
            · rfl
            · exact absurd hk (hγδ' k hr)), Set.sdiff_self, Set.ncard_empty]
        have e2 : (Quotient.mk (M₁.edgeRel (s iβ)) '' Ap).ncard = Ap.ncard :=
          ncard_image_mk_of_isDanglingEdge hdng₁ fun k hk ↦ hdj (s iβ) (hsw iβ) k (hEC iδ hk)
            fun l hl hr ↦ by
              obtain rfl := hlβ l hl
              exact hδβ k hk hr
        have e3 : (tLabel Au Ap '' Ap).ncard = 1 := by
          rw [ncard_image_tLabel, Set.sdiff_eq_empty.mpr hApAu, Set.ncard_empty,
            Set.inter_eq_left.mpr hApAu,
            Set.ncard_image_boolIndicator_of_subset ⟨_, hjδ⟩ subset_rfl]
        rw [hX, W3.finsum_inc_ne_eq hsδβ hsδα.symm hsαβ (hI iδ (.inl rfl)), e1, e2, e3, hw]
        push_cast
        omega
      · have hX : {j | j ∈ C ∧ Ap.boolIndicator i = Ap.boolIndicator j} = C \ Ap := by
          ext j
          rw [Set.mem_ofPred_eq, Set.boolIndicator_eq_boolIndicator_iff, Set.mem_sdiff]
          exact ⟨fun h' ↦ ⟨h'.1, fun hj ↦ hip (h'.2.mpr hj)⟩,
            fun h' ↦ ⟨h'.1, iff_of_false hip h'.2⟩⟩
        set Eγ : Set (Fin d) := {k | M₁.edgeRel (s iδ.rev) (jj iδ.rev) k} with hEγ
        set Eβ : Set (Fin d) := {k | M₁.edgeRel (s iβ) (jj iβ) k} with hEβ
        have hEγX : Eγ ⊆ C \ Ap := fun k hk ↦ ⟨hEC _ hk, hγδ' k hk⟩
        have hEβX : Eβ ⊆ C \ Ap := fun k hk ↦ ⟨hEC _ hk, fun h' ↦ hδβ k h' hk⟩
        have e1 : (Quotient.mk (M₁.edgeRel (s iδ.rev)) '' (C \ Ap)).ncard =
            ((C \ Ap) \ Eγ).ncard + 1 :=
          hcls iδ.rev (C \ Ap) Eγ rfl Set.sdiff_subset hEγX (fun k hk l' hl' hr ↦ by
            rcases hlδ l' (hl'.trans (hsγ.trans hsδ.symm)) with rfl | rfl
            · exact absurd hr hk.2
            · rfl)
        have e2 : (Quotient.mk (M₁.edgeRel (s iβ)) '' (C \ Ap)).ncard =
            ((C \ Ap) \ Eβ).ncard + 1 :=
          hcls iβ (C \ Ap) Eβ rfl Set.sdiff_subset hEβX (fun k _ l' hl' _ ↦ hlβ l' hl')
        have e3 : (tLabel Au Ap '' (C \ Ap)).ncard = (C \ Au).ncard + 1 := by
          rw [ncard_image_tLabel, Set.sdiff_sdiff, Set.union_eq_right.mpr hApAu,
            Set.ncard_image_boolIndicator_of_disjoint (Y := (C \ Ap) ∩ Au) ⟨z₀, ⟨hz₀C, hz₀p⟩, hz₀⟩
              fun j hj ↦ hj.1.2]
        rw [hX, W3.finsum_inc_ne_eq hsγβ hsγα.symm hsαβ (hI iδ.rev (.inr rfl)), e1, e2, e3, hw]
        have h1 := Set.ncard_sdiff_add_ncard_of_subset hAuC
        have h2 := Set.ncard_sdiff_add_ncard_of_subset (hEC iδ)
        have h3 := Set.ncard_sdiff_add_ncard_of_subset hEγX
        have h4 := Set.ncard_sdiff_add_ncard_of_subset hEβX
        have hγn : Eγ.ncard = M₀.edgeIndex (e iδ.rev).val := hkk iδ.rev
        have hβn : Eβ.ncard = M₀.edgeIndex (e iβ).val := hkk iβ
        change (C \ Ap).ncard + Ap.ncard = C.ncard at h2
        push_cast
        omega)
    have hlive : ∀ k ∈ Ap, W3.SlotLiveT M₁ hwV (s iα) i₀ (V4.collapse Au) Ap.boolIndicator
        (tLabel Au Ap) k := by
      intro k hk
      refine .inr ⟨jj iδ, hjjC iδ, Set.boolIndicator_eq_boolIndicator_iff.mpr (iff_of_true hk hjδ),
        s iδ, hsw iδ, hsδα, hndj iδ, fun k' hk' hkk' x hx hxα ↦ ?_, fun k' _ hkk' ↦ .inl ?_⟩
      · have hk'p : k' ∈ Ap := (Set.boolIndicator_eq_boolIndicator_iff.mp hkk').mp hk
        rcases (hI iδ (.inl rfl) x).mp hx with rfl | rfl | rfl
        · exact absurd rfl hxα
        · exact .inl ⟨rfl, hk'p⟩
        · exact .inr (hdj (s iβ) (hsw iβ) k' hk' fun l hl hr ↦ by
            obtain rfl := hlβ l hl
            exact hδβ k' hk'p hr)
      · have hk'p : k' ∈ Ap := (Set.boolIndicator_eq_boolIndicator_iff.mp hkk').mp hk
        exact tLabel_eq_iff.mpr (.inl ⟨hApAu hk, hApAu hk'p, iff_of_true hk hk'p⟩)
    obtain ⟨N, f, hN, hf, ⟨x, hx, hside⟩, huniq, hatt⟩ := exists_slot_member L huv hM h hg hH hw
      hA φ hφe hφv hφw hA₀ (hsw iα) hc hApAu hAuC hz₀ hz₀p
      (by
        rw [ncard_image_tLabel, Set.sdiff_self, Set.ncard_empty, Set.inter_self,
          Set.ncard_image_boolIndicator_eq_two (hApAu hjδ) hjδ hz₀ hz₀p]
        have : 1 ≤ (Quotient.mk (M₁.edgeRel (s iα)) '' Au).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, z₀, hz₀, rfl⟩
        omega)
      ⟨jj iα, (M₁.edgeRel _).refl _, hndj iα⟩
      (fun i _ ↦ by
        by_cases hip : i ∈ Ap
        · exact ⟨jj iδ, hjjC iδ, iff_of_true hip hjδ, s iδ, hsw iδ, hsδα, hndj iδ⟩
        · exact ⟨jj iβ, hjjC iβ, iff_of_false hip hjβ, s iβ, hsw iβ, hsαβ.symm, hndj iβ⟩)
      (fun k hk hkA ↦ hdj (s iα) (hsw iα) k hk fun l hl hr ↦ by
        obtain rfl := hlα l hl
        exact hkA hr)
      hlive
      (fun hgen' ↦ by
        set R := W3.slotRegrowSetoids (V4.collapse Au) Ap.boolIndicator (tLabel Au Ap) (hsw iα) hc
          with hRdef
        have : ((T.contract {t.val}).regrow w {(s iα).val}).Loopless :=
          (regrowDatum R).isTree.loopless
        have : Finite V((regrowDatum R).graph) := by
          have := (regrowDatum R).finite_vertexSet.to_subtype
          rw [vertexSet_graph]; infer_instance
        have : Finite E((regrowDatum R).graph) := by
          have := (regrowDatum R).finite_edgeSet.to_subtype
          rw [edgeSet_graph]; infer_instance
        have hru : ∀ k ∈ Au, R.ru z₀ k := fun k hk ↦
          (W3.slot_ru_iff (hsw iα) hc hz₀C).mpr ⟨hAuC hk, V4.collapse_eq_iff.mpr (.inl ⟨hz₀, hk⟩)⟩
        have hrv : ∀ k ∈ C, k ∉ Ap → R.rv z₀ k := fun k hk hkp ↦
          (W3.slot_rv_iff (hsw iα) hc hz₀C).mpr
            ⟨hk, Set.boolIndicator_eq_boolIndicator_iff.mpr (iff_of_false hz₀p hkp)⟩
        have hnS : ∀ l, s l ≠ s iα → (s l).val ∉ ({(s iα).val} : Set β) := fun l hl h' ↦
          hl (Subtype.ext h')
        have hnd : ∀ l (j : Fin d), ¬ M₁.graph.IsDanglingEdge ⟨s l, Quotient.mk _ j⟩ →
            ¬ (regrowDatum R).graph.IsDanglingEdge
              ⟨⟨some (s l).val, (some_mem_edgeSet_regrow hwV).mpr (s l).prop⟩,
                Quotient.mk _ j⟩ := fun l j hn h' ↦
          hn ((isDanglingEdge_regrowDatum_some_iff R hgen' (s l).prop _ j).mp h')
        refine chain_subset_singleton_of_isLink (regrowDatum R).connected_graph
          ((regrowDatum R).isLink_mk (regrow_isLink_none_some_none hwV) z₀)
          (inc_regrow_some_some_self R (hsw iα) rfl (hru _ ((M₁.edgeRel _).refl _)))
          (inc_regrowNewEdge_some_self R (hru _ (hApAu hjδ)))
          (fun h' ↦ regrowNewEdge_mk_ne_some R _ _ _ h'.symm)
          (regrowNewEdge_mk_ne_some R _ _ _).symm ?_
          (hnd iα _ (hndj iα)) (W3.SlotLiveT.spec (hsw iα) hc hgen' (hjjC iδ) (hlive _ hjδ)).1
          (inc_regrow_some_none R (hsw iβ) (hnS iβ hsαβ.symm) (hrv _ (hjjC iβ) hjβ))
          (inc_regrow_some_none R (hsw iδ.rev) (hnS iδ.rev hsγα) (hrv _ (hjjC iδ.rev) hjγ)) ?_
          (regrowNewEdge_mk_ne_some R _ _ _).symm (regrowNewEdge_mk_ne_some R _ _ _).symm
          (hnd iβ _ (hndj iβ)) (hnd iδ.rev _ (hndj iδ.rev))
        · intro h'
          have h2 := Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp h').2)
          change R.rt (jj iδ) z₀ at h2
          obtain ⟨-, h3⟩ := (W3.slot_rt_iff (hsw iα) hc (hjjC iδ)).mp h2
          rcases tLabel_eq_iff.mp h3 with ⟨-, -, h4⟩ | h4
          · exact hz₀p (h4.mp hjδ)
          · exact hz₀p (h4 ▸ hjδ)
        · intro h'
          exact hsγβ.symm (Subtype.ext (Option.some_injective _ (congrArg (fun z ↦ z.1.val) h'))))
    refine ⟨N, f, hN, hf, x, hx, hside, ?_⟩
    obtain ⟨P, hP⟩ := CompatibleMember.exists_hasPictureVia hM hg A hAnd N hN f
    obtain ⟨D', hD', x', hx', hside', hPD⟩ := exists_listed_of_hasPictureVia L huv hM h hg hH hw
      hA e he₂₅ he h₁ hh₁ ℓ hℓ N hN f hf hP
    have hs' := huniq x' hx' _ hside'
    obtain rfl : D' = some (iα, iδ) := by
      rcases hlist hD' with rfl | ⟨iα', iδ', rfl, hα', hδ', -⟩
      · exact absurd hs' hsα0.symm
      · obtain rfl : iα = iα' := (hlα iα' hs').symm
        by_cases hδδ : iδ' = iδ
        · rw [hδδ]
        · exfalso
          obtain rfl : iδ' = iδ.rev := by
            rcases hδ with rfl | rfl <;> rcases hδ' with rfl | rfl <;>
              first | exact absurd rfl hδδ | decide
          have h2 : ∀ i, i ≠ iδ.rev → i ≠ iα →
              (picture e (some (iα, iδ.rev)) (L.source h₁) ℓ).attach (e i) = 2 :=
            fun i h1 h2 ↦ by
            simp only [picture, Equiv.symm_apply_apply, h1, h2, ↓reduceIte]
            rfl
          have heq : P.attach (e iδ) = P.attach (e iβ) := by
            rcases hPD with h' | h'
            · rw [h', h2 iδ hγδ.symm hαδ.symm, h2 iβ hβγ hβα]
            · have h3 := h2 iδ hγδ.symm hαδ.symm
              have h4 := h2 iβ hβγ hβα
              rw [← h'] at h3 h4
              exact Fin.rev_injective (h3.trans h4.symm)
          exact hjβ (((hatt P hP (e iδ) (e iβ) (s iδ) (s iβ) (jj iδ) (jj iβ) (hjj iδ) (hjj iβ) hsδα
            hsαβ.symm).mp heq).mp hjδ)
    rcases hPD with h' | h'
    · rw [← h']
      exact hP
    · rw [← h']
      exact hP.reverse

end Copy

variable {u v : V(T)}

/-- Var26, §5.3 (L1491–1526), E row: every listed datum `D` is realised by a member of `P*(M₀)`,
with a compatible identification `f`, whose side at an end `x` of its contracted edge (the
divalent end `u`) is the edge of `T₀` below `e (indexAtU D)`, and whose picture at `A` is
`DV19.GluingDatum.V3.picture e D λ(h₁) ℓ`, with `ℓ i` the label of the edge of `H(M)` through
the edge of `G` over `e i`. The orderings `k₂ ≤ k₅`, `k₃ ≤ k₄` of the paper's labelling only
decide which data are listed (`DV19.GluingDatum.V3.listed_eq_of_add_le`), so they are not
assumed. (`|A| ≥ k₂ + k₅`, L1485, is `DV19.DTMorphism.edgeIndex_add_le_vertexIndex`.) -/
theorem exists_member_of_listed (L : M.Labelling m m) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g)
    (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val)
    (he₂₅ : (e 0).val.val.1 = (e 3).val.val.1)
    (he : Set.InjOn (fun i ↦ (e i).val.val.1) {0, 1, 2}) (h₁ : E(combinatorialType M.graph))
    (hh₁ : h₁.val ⊆ M.edgesAbove t) (ℓ : Fin 4 → Fin m)
    (hℓ : ∀ i, ∃ hh : E(combinatorialType M.graph), h.edgeOver (e i).val.val ∈ hh.val ∧
      L.source hh = ℓ i) (D : Option (Fin 4 × Fin 4))
    (hD : D ∈ listed (fun i ↦ M₀.edgeIndex (e i).val) (M₀.vertexIndex A)) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit), N.datum.InPStar g M₀ ∧
      CompatibleVia L N.labelling f ∧ ∃ x : V(N.tree), N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ W4.edgesAt t u = {(e (indexAtU D)).val.val.1} ∧
        N.HasPictureVia f A (picture e D (L.source h₁) ℓ) := by
  classical
  -- `A = [w₀, i₀]`, the vertex of Lemma 5.1
  obtain ⟨A', hAW, -, -, hA'B⟩ := h.nontrivalent_vertex huv hM hg hH
  obtain rfl : A = A' := by
    by_contra hne
    have := (hA'B A hne).1
    omega
  rcases A with ⟨⟨x, c⟩, hAmem⟩
  change x = contractVertex {t.val} u at hAW
  subst hAW
  obtain ⟨i₀, rfl⟩ := Quotient.exists_rep c
  rcases D with _ | ⟨iα, iδ⟩
  · -- `T₂`: no relabelling
    exact exists_member_of_copy L huv hM h hg hH hw hA e he₂₅ he h₁ hh₁ ℓ hℓ hD (Iso.refl M₀)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl (fun p hp ↦ by simp at hp)
      (fun p hp ↦ by simp at hp)
  · -- `T_α`: relabel beyond `t_α` (so that `E_δ ⊆ E_α`) and `t_β` (so that `E_β ∩ E_δ = ∅`)
    have hsum := sum_edgeIndex huv hM h hg hH hw hA e
    rw [Fin.sum_univ_four] at hsum
    obtain ⟨hα, hδ, hcond⟩ : (iα = 1 ∨ iα = 2) ∧ (iδ = 0 ∨ iδ = 3) ∧
        M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, hAmem⟩ + 1 ≤
          M₀.edgeIndex (e iα).val + M₀.edgeIndex (e iδ.rev).val := by
      simp only [listed, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_singleton] at hD
      rcases hD with h' | ⟨⟨a', d'⟩, ⟨⟨ha', hd'⟩, hc'⟩, h'⟩
      · cases h'
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h')
        exact ⟨ha', hd', hc'⟩
    obtain ⟨iβ, hβ12, hβα, -, hγδ, hαδ, -, -⟩ : ∃ iβ : Fin 4, (iβ = 1 ∨ iβ = 2) ∧ iβ ≠ iα ∧
        (iδ.rev = 0 ∨ iδ.rev = 3) ∧ iδ.rev ≠ iδ ∧ iα ≠ iδ ∧ iβ ≠ iδ.rev ∧
        ∀ i, i = iα ∨ i = iβ ∨ i = iδ.rev ∨ i = iδ := by
      refine ⟨3 - iα, ?_⟩
      rcases hα with rfl | rfl <;> rcases hδ with rfl | rfl <;> decide
    have hsum4 : M₀.edgeIndex (e iα).val + M₀.edgeIndex (e iβ).val +
        M₀.edgeIndex (e iδ.rev).val + M₀.edgeIndex (e iδ).val =
          2 * M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, hAmem⟩ + 1 := by
      have r0 : (0 : Fin 4).rev = 3 := rfl
      have r3 : (3 : Fin 4).rev = 0 := rfl
      rcases hα with rfl | rfl <;> rcases hβ12 with rfl | rfl <;> rcases hδ with rfl | rfl <;>
        first
        | exact absurd rfl hβα
        | (rw [r0]; omega)
        | (rw [r3]; omega)
    -- the edges of `T₀` below the `e i`
    set s : Fin 4 → E(T.contract {t.val}) := fun i ↦ (e i).val.val.1 with hsdef
    have hn3 : ∀ i : Fin 4, (i = 1 ∨ i = 2) → i ≠ 3 := fun i hi ↦ by
      rcases hi with rfl | rfl <;> decide
    have hsne : ∀ a b : Fin 4, a ≠ 3 → b ≠ 3 → a ≠ b → s a ≠ s b := fun a b ha hb hab h' ↦
      hab (he (mem_of_ne_three ha) (mem_of_ne_three hb) h')
    have hδ3 : ∀ i : Fin 4, (i = 0 ∨ i = 3) → s i = s 0 := fun i hi ↦ by
      rcases hi with rfl | rfl
      exacts [rfl, he₂₅.symm]
    have hsαβ : s iα ≠ s iβ := hsne iα iβ (hn3 iα hα) (hn3 iβ hβ12) hβα.symm
    have hsαδ : s iα ≠ s iδ := fun h' ↦ hsne iα 0 (hn3 iα hα) (by decide)
      (by rcases hα with rfl | rfl <;> decide) (h'.trans (hδ3 iδ hδ))
    have hsβδ : s iβ ≠ s iδ := fun h' ↦ hsne iβ 0 (hn3 iβ hβ12) (by decide)
      (by rcases hβ12 with rfl | rfl <;> decide) (h'.trans (hδ3 iδ hδ))
    have hsw : ∀ i, (T.contract {t.val}).Inc (s i).val (contractVertex {t.val} u).val :=
      fun i ↦ M₀.toDTMorphism.map_inc (x := ⟨_, hAmem⟩) (e i).prop.1
    -- the classes `E_i ⊆ A` in `M₀`
    have hjex : ∀ i, ∃ j, (e i).val.val = ⟨(e i).val.val.1, Quotient.mk _ j⟩ := fun i ↦ by
      obtain ⟨j, hj⟩ := Quotient.exists_rep (e i).val.val.2
      exact ⟨j, by rw [hj]⟩
    choose j₀ hj₀ using hjex
    set C := W3.wClass M₀ (contractVertex {t.val} u).prop i₀ with hCdef
    have hEC : ∀ i, {k | M₀.edgeRel (s i) (j₀ i) k} ⊆ C := fun i k hk ↦ by
      have := (e i).prop.1
      rw [hj₀ i] at this
      exact (W3.mem_wClass_of_graph_inc (hw := (contractVertex {t.val} u).prop) this).2 k hk
    have hkk : ∀ i, {k | M₀.edgeRel (s i) (j₀ i) k}.ncard = M₀.edgeIndex (e i).val := fun i ↦ by
      rw [show (e i).val = ⟨⟨(e i).val.val.1, Quotient.mk _ (j₀ i)⟩, M₀.mem_edgeSet_graph' _⟩ from
        Subtype.ext (hj₀ i), edgeIndex_mk]
    have hCa : C.ncard =
        M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, hAmem⟩ :=
      (M₀.vertexIndex_mk _ _ hAmem).symm
    -- `E₂ ∩ E₅ = ∅`, so `k_δ + k_γ ≤ |A|`
    have hE03 : ∀ k, M₀.edgeRel (s iδ) (j₀ iδ) k → ¬ M₀.edgeRel (s iδ.rev) (j₀ iδ.rev) k := by
      intro k h1 h2
      have hsig : ∀ x y : E(T.contract {t.val}), x = y →
          (⟨x, Quotient.mk _ k⟩ : Σ x : E(T.contract {t.val}), Quotient (M₀.edgeRel x)) =
            ⟨y, Quotient.mk _ k⟩ := by
        rintro x _ rfl
        rfl
      have hk : ∀ i, M₀.edgeRel (s i) (j₀ i) k → (e i).val.val = ⟨s i, Quotient.mk _ k⟩ :=
        fun i hi ↦ (hj₀ i).trans (congrArg (Sigma.mk _) (Quotient.sound hi))
      have h12 : (e iδ).val.val = (e iδ.rev).val.val := (hk iδ h1).trans ((hsig _ _
        ((hδ3 iδ hδ).trans (hδ3 iδ.rev (by rcases hδ with rfl | rfl <;> decide)).symm)).trans
          (hk iδ.rev h2).symm)
      exact hγδ (e.injective (Subtype.ext (Subtype.ext h12))).symm
    have hδγC : ({k | M₀.edgeRel (s iδ) (j₀ iδ) k} ∪
        {k | M₀.edgeRel (s iδ.rev) (j₀ iδ.rev) k}).ncard ≤ C.ncard :=
      Set.ncard_le_ncard (Set.union_subset (hEC iδ) (hEC iδ.rev)) (Set.toFinite _)
    rw [Set.ncard_union_eq (Set.disjoint_left.mpr hE03), hkk, hkk, hCa] at hδγC
    -- the targets of the branches of `e α` and `e β`
    have hsdC := Set.ncard_sdiff_add_ncard_of_subset (hEC iδ)
    rw [hkk, hCa] at hsdC
    have hkαC : M₀.edgeIndex (e iα).val ≤ C.ncard := by
      rw [← hkk]
      exact Set.ncard_le_ncard (hEC iα) (Set.toFinite _)
    obtain ⟨Xα, hδX, hXαC, hXαn⟩ := Set.exists_subsuperset_card_eq (hEC iδ)
      (n := M₀.edgeIndex (e iα).val) (by rw [hkk]; omega) hkαC
    obtain ⟨Xβ, hXβ, hXβn⟩ := Set.exists_subset_card_eq
      (s := C \ {k | M₀.edgeRel (s iδ) (j₀ iδ) k}) (n := M₀.edgeIndex (e iβ).val) (by omega)
    obtain ⟨σα, hσα, hσαE⟩ := V4.exists_perm_symm_mem_iff (hEC iα) hXαC (by rw [hkk, hXαn])
    obtain ⟨σβ, hσβ, hσβE⟩ := V4.exists_perm_symm_mem_iff (hEC iβ)
      (hXβ.trans Set.sdiff_subset) (by rw [hkk, hXβn])
    -- the copy: `M₀` relabelled beyond `e α` and `e β`
    obtain ⟨yα, hyα⟩ := hsw iα
    obtain ⟨yβ, hyβ⟩ := hsw iβ
    have hwyα : (T.contract {t.val}).IsLink (s iα).val (contractVertex {t.val} u).val
        (⟨yα, hyα.right_mem⟩ : V(T.contract {t.val})).val := hyα
    have hwyβ : (T.contract {t.val}).IsLink (s iβ).val (contractVertex {t.val} u).val
        (⟨yβ, hyβ.right_mem⟩ : V(T.contract {t.val})).val := hyβ
    set M₁ := M₀.relabelBranch hwyα hσα with hM₁
    have hσβ' : ∀ i, M₁.vertexRel (contractVertex {t.val} u) i (σβ i) := fun i ↦ by
      rw [hM₁, relabelBranch_vertexRel_left]
      exact hσβ i
    set φ : M₀.Iso (M₁.relabelBranch hwyβ hσβ') :=
      (relabelBranchIso hwyα hσα).trans (relabelBranchIso hwyβ hσβ') with hφdef
    have hφe : ∀ s', φ.tree.edgeEquiv s' = s' := fun s' ↦ by
      change ((relabelBranchIso hwyα hσα).tree.trans (relabelBranchIso hwyβ hσβ').tree).edgeEquiv
        s' = s'
      rw [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply, relabelBranchIso_tree_edgeEquiv,
        relabelBranchIso_tree_edgeEquiv]
    have hφv : ∀ y, φ.tree.vertexEquiv y = y := fun y ↦ by
      change ((relabelBranchIso hwyα hσα).tree.trans
        (relabelBranchIso hwyβ hσβ').tree).vertexEquiv y = y
      rw [Graph.Iso.trans_vertexEquiv, Equiv.trans_apply, relabelBranchIso_tree_vertexEquiv,
        relabelBranchIso_tree_vertexEquiv]
    have hφw : ∀ i, φ.graphVertex ⟨contractVertex {t.val} u, Quotient.mk _ i⟩ =
        ⟨contractVertex {t.val} u, Quotient.mk _ i⟩ := fun i ↦ by
      rw [Iso.graphVertex_trans, relabelBranchIso_graphVertex_left,
        relabelBranchIso_graphVertex_left]
    have hπ : ∀ l y, φ.edgePerm (s l) y = (relabelBranchIso hwyβ hσβ').edgePerm (s l)
        ((relabelBranchIso hwyα hσα).edgePerm (s l) y) := fun l y ↦ by
      change (relabelBranchIso hwyβ hσβ').edgePerm
        ((relabelBranchIso hwyα hσα).tree.edgeEquiv (s l))
          ((relabelBranchIso hwyα hσα).edgePerm (s l) y) = _
      rw [relabelBranchIso_tree_edgeEquiv]
    have hπα : φ.edgePerm (s iα) = σα := Equiv.ext fun y ↦ by
      rw [hπ, relabelBranchIso_edgePerm_self,
        relabelBranchIso_edgePerm_of_inc hwyβ hσβ' (hsw iα) hsαβ]
      rfl
    have hπβ : φ.edgePerm (s iβ) = σβ := Equiv.ext fun y ↦ by
      rw [hπ, relabelBranchIso_edgePerm_of_inc hwyα hσα (hsw iβ) hsαβ.symm,
        relabelBranchIso_edgePerm_self]
      rfl
    have hπδ : φ.edgePerm (s iδ) = 1 := Equiv.ext fun y ↦ by
      rw [hπ, relabelBranchIso_edgePerm_of_inc hwyα hσα (hsw iδ) hsαδ.symm,
        relabelBranchIso_edgePerm_of_inc hwyβ hσβ' (hsw iδ) hsβδ.symm]
      rfl
    -- the classes of the copy: `E_i` moved by `φ`
    have hG : ∀ l k, φ.graphEdge (e l).val.val = ⟨(e l).val.val.1, Quotient.mk _ k⟩ ↔
        M₀.edgeRel (s l) (j₀ l) ((φ.edgePerm (s l)).symm k) := by
      intro l k
      have h1 : φ.graphEdge (e l).val.val =
          ⟨(e l).val.val.1, Quotient.mk _ (φ.edgePerm (e l).val.val.1 (j₀ l))⟩ :=
        (congrArg φ.graphEdge (hj₀ l)).trans (φ.graphEdge_mk_of_eq (hφe _) _)
      have h3 := φ.edgeRel_iff (e l).val.val.1 (j₀ l) ((φ.edgePerm (e l).val.val.1).symm k)
      rw [hφe, Equiv.apply_symm_apply] at h3
      rw [h1, h3]
      exact ⟨fun h' ↦ Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp h').2),
        fun h' ↦ congrArg (Sigma.mk _) (Quotient.sound h')⟩
    refine exists_member_of_copy L huv hM h hg hH hw hA e he₂₅ he h₁ hh₁ ℓ hℓ hD φ hφe hφv hφw
      rfl (fun p hp k hk ↦ ?_) (fun p hp i hi hiα k hk ↦ ?_)
    · obtain rfl := Option.some.inj hp
      rw [hG] at hk ⊢
      rw [hπδ] at hk
      rw [hπα]
      exact (hσαE k).mpr (hδX hk)
    · obtain rfl := Option.some.inj hp
      obtain rfl : i = iβ := by
        rcases hα with rfl | rfl <;> rcases hβ12 with rfl | rfl <;> rcases hi with rfl | rfl <;>
          first | rfl | exact absurd rfl hiα | exact absurd rfl hβα
      intro hkβ
      rw [hG] at hk hkβ
      rw [hπδ] at hk
      rw [hπβ] at hkβ
      exact (hXβ ((hσβE k).mp hkβ)).2 hk


end V3

end GluingDatum

end DV19
