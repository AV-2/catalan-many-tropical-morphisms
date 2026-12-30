/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Background.DanglingSide
public import DV19.PartII.V4
public import DV19.PartII.V4Rows
public import DV19.PartII.RegrowAdd
public import DV19.Constructions.W2Members

/-!
# Part II, Case {v4-nd4}: the members (Var26, §5.2, E row)

Var26, §5.2: for each listed datum `(p, K)` a member of `P*(M₀)` regrown from `M₀`
(`DV19.GluingDatum.CompatibleMember.regrowAdd`, PartII/RegrowAdd), with the picture
`DV19.GluingDatum.V4.picture e p K λ(h₁)` at `A`. Away from `A` the split of the classes of `∼w₀`
is DV19's Case {w4} (`DV19.GluingDatum.w4ru`, `w4rv`, `w4rt`, Constructions/W4Members); at `A` it
is given by `A₋ ⊇ E_α ∪ E_β` above `u` and `A₊ ⊇ E_γ ∪ E_δ` above `v`, with `∼t₁` the class `e₁ =
A₋ ∩ A₊` and singletons.

The export `DV19.GluingDatum.V4.exists_member_of_listed` proves the E row of PartII/V4Rows
(`V4.members_exist`) verbatim, for `α β : Type` (the member's tree lives on `Option` of the
vertex and edge types, as in DV19's E rows).

The member is built in a copy `M₁ ≅ M₀` relabelled beyond three of the four edges at `w₀`
(`relabelBranch`; the branch of `e α` is kept), so that `E_α ∪ E_β ⊆ A₋` and `E_γ ∪ E_δ ⊆ A₊`
(the overlaps of the `E_i` in `M₀` are arbitrary). The picture is read off any picture of the
member (`DV19.GluingDatum.CompatibleMember.exists_hasPictureVia`) with
`DV19.GluingDatum.V4.facts_of_hasPictureVia` and `mem_listed_of_sizes`: its pair at the end `u =
some w₀` is `p`, and its edge `e₁` has index `|A₋ ∩ A₊| = k_α + k_β - 1 - 2K`.

## Main definitions

* `DV19.GluingDatum.V4.collapse`: the label of a sheet that collapses a set to one class.
* `DV19.GluingDatum.V4.slotRu`, `slotRv`, `slotRt`: the relations of the member at `u`, `v`,
  `t₁`; `DV19.GluingDatum.V4.slotRegrowSetoids` makes them the relations of a regrown member.

## Main statements

* `DV19.GluingDatum.V4.slot_rh_u_of_mem` (and `_v_`, `_of_not_mem`): Riemann–Hurwitz at `u`, `v`.
* `DV19.GluingDatum.V4.slot_card_quotient`: the genus is kept.
* `DV19.GluingDatum.V4.slot_isDanglingEdge_of_mem`, `slot_not_isDanglingEdge_of_mem`,
  `slot_chain_subset`: the new edges on `A`; `e₁` is a whole edge of `H`.
* `DV19.GluingDatum.V4.exists_member_of_copy`: the member, built in a suitable copy of `M₀`.
* `DV19.GluingDatum.V4.exists_member_of_listed`: the E row.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

namespace V4

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {A : V(M₀.graph)} {u v : V(T)}

/-- Var26, §5.2 (L1352–1460), the arithmetic of the slot: for a listed `K` the sizes
`|A₋| = k_α + k_β - 1 - K`, `|A₊| = |A| - K` and `|A₋ ∩ A₊| = |A₋| + |A₊| - |A|` give
`|e₁| ≥ 1` and `r = 0` at `A₋` and `A₊` (`2 |B| + 1 = |e₁| + ∑ k`). -/
theorem sizes_of_listed {ka kb kc kd k0 k3 a K mm mp z : ℕ}
    (hsum : ka + kb + (kc + kd) = 2 * a + 2) (hka : k0 ≤ ka) (hkb : k0 ≤ kb) (hk0 : 1 ≤ k0)
    (hK0 : K ≤ k0 - 1) (hK3 : K ≤ a - k3) (hm : mm = ka + kb - 1 - K) (hp : mp = a - K)
    (hIE : a + z = mm + mp) :
    1 ≤ z ∧ 2 * mm + 1 = z + ka + kb ∧ 2 * mp + 1 = z + kc + kd ∧ z = ka + kb - 1 - 2 * K := by
  omega

/-- Two readings `c = P - 1 - 2K' = P - 1 - 2K` of a positive number give `K' = K`. -/
theorem eq_of_sub_sub_two_mul {P c K K' : ℕ} (h : P - 1 - 2 * K' = P - 1 - 2 * K) (hc : 1 ≤ c)
    (hc' : c = P - 1 - 2 * K) : K' = K := by
  omega

section Slot

open scoped Classical in
/-- Var26, §5.2 (L1340): the label of a sheet that collapses the set `X` to one class and keeps
the other sheets apart. -/
noncomputable def collapse (X : Set (Fin d)) (j : Fin d) : Option (Fin d) :=
  if j ∈ X then none else some j

/-- Two sheets have the same `collapse` label iff both lie in `X` or they are equal. -/
theorem collapse_eq_iff {X : Set (Fin d)} {i j : Fin d} :
    collapse X i = collapse X j ↔ (i ∈ X ∧ j ∈ X) ∨ i = j := by
  classical
  unfold collapse
  by_cases hi : i ∈ X <;> by_cases hj : j ∈ X
  · simp [hi, hj]
  · simp only [hi, hj, ↓reduceIte]
    constructor
    · intro h
      cases h
    · rintro (⟨-, h⟩ | rfl)
      · exact h.elim
      · exact absurd hi hj
  · simp only [hi, hj, ↓reduceIte]
    constructor
    · intro h
      cases h
    · rintro (⟨h, -⟩ | rfl)
      · exact h.elim
      · exact absurd hj hi
  · simp [hi, hj]

/-- On `C ⊇ X` (nonempty) the `collapse` labels take `|C \ X| + 1` values. -/
theorem ncard_image_collapse {C X : Set (Fin d)} (hXC : X ⊆ C) (hX : X.Nonempty) :
    (collapse X '' C).ncard = (C \ X).ncard + 1 := by
  classical
  exact ncard_image_optionLabel hXC hX

/-- `collapse` joins the sheets of `X`. -/
example : collapse ({0, 1} : Set (Fin 3)) 0 = collapse {0, 1} 1 :=
  collapse_eq_iff.mpr (.inl ⟨by simp, by simp⟩)

/-- Degenerate: `collapse ∅` keeps all sheets apart. -/
example (i j : Fin 3) (h : collapse (∅ : Set (Fin 3)) i = collapse ∅ j) : i = j :=
  (collapse_eq_iff.mp h).resolve_left fun h' ↦ h'.1

variable {α' β' : Type*} {T₀ : Graph α' β'} [T₀.Loopless] {M₁ : GluingDatum T₀ d} {w : α'}
  (hw : w ∈ V(T₀))

variable (M₁) in
/-- Var26, §5.2 (L1340–1352): `∼u` of the member with data `(p, K)`. On the class
`A = [w₀, i₀]` it has one class `A₋` and singletons; elsewhere it is DV19's {w4} relation of the
side `S` (`DV19.GluingDatum.w4ru`). -/
noncomputable def slotRu (S : Set β') (i₀ : Fin d) (Am : Set (Fin d)) : Setoid (Fin d) :=
  splitSetoid (w4ru M₁ hw S) (W3.wClass M₁ hw i₀) (collapse Am)

variable (M₁) in
/-- Var26, §5.2 (L1340–1352): `∼v` of the member with data `(p, K)`: one class `A₊` and
singletons on `A`, DV19's {w4} relation of the side `Sᶜ` elsewhere. -/
noncomputable def slotRv (S : Set β') (i₀ : Fin d) (Ap : Set (Fin d)) : Setoid (Fin d) :=
  splitSetoid (w4rv M₁ hw S) (W3.wClass M₁ hw i₀) (collapse Ap)

variable (M₁) in
/-- Var26, §5.2 (L1340–1352): `∼t₁` of the member with data `(p, K)`: one class
`e₁ = A₋ ∩ A₊` and singletons on `A`, DV19's {w4} relation `∼u ⊓ ∼v` elsewhere. -/
noncomputable def slotRt (S : Set β') (i₀ : Fin d) (Am Ap : Set (Fin d)) : Setoid (Fin d) :=
  splitSetoid (w4rt M₁ hw S) (W3.wClass M₁ hw i₀) (collapse (Am ∩ Ap))

variable {hw}

omit [T₀.Loopless] in
/-- On the class `A`, a slot relation is the `collapse` label. -/
theorem slot_iff_of_mem {r : Setoid (Fin d)} {i₀ : Fin d} {X : Set (Fin d)} {i j : Fin d}
    (hi : i ∈ W3.wClass M₁ hw i₀) :
    splitSetoid r (W3.wClass M₁ hw i₀) (collapse X) i j ↔
      j ∈ W3.wClass M₁ hw i₀ ∧ ((i ∈ X ∧ j ∈ X) ∨ i = j) := by
  rw [splitSetoid_iff, collapse_eq_iff]
  constructor
  · rintro (⟨-, hj, h⟩ | ⟨hi', -⟩)
    · exact ⟨hj, h⟩
    · exact absurd hi hi'
  · rintro ⟨hj, h⟩
    exact .inl ⟨hi, hj, h⟩

omit [T₀.Loopless] in
/-- Away from the class `A`, a slot relation is the relation `r ≤ ∼w₀` it extends. -/
theorem slot_iff_of_not_mem {r : Setoid (Fin d)} (hr : r ≤ M₁.vertexRel ⟨w, hw⟩) {i₀ : Fin d}
    {X : Set (Fin d)} {i j : Fin d} (hi : i ∉ W3.wClass M₁ hw i₀) :
    splitSetoid r (W3.wClass M₁ hw i₀) (collapse X) i j ↔ r i j := by
  rw [splitSetoid_iff]
  constructor
  · rintro (⟨hi', -⟩ | ⟨-, -, h⟩)
    · exact absurd hi' hi
    · exact h
  · intro h
    exact .inr ⟨hi, fun hj ↦ hi ((W3.mem_wClass_iff_of_rel (hr h)).mpr hj), h⟩

/-- DV19's {w4} relation `∼t₁` lies in `∼w₀`. -/
theorem w4rt_le (S : Set β') : w4rt M₁ hw S ≤ M₁.vertexRel ⟨w, hw⟩ :=
  inf_le_left.trans (sideRel_le hw S)

/-- On `A`, `slotRu` joins two sheets of `A₋`. -/
example (S : Set β') {i₀ i j : Fin d} {Am : Set (Fin d)} (hi : i ∈ W3.wClass M₁ hw i₀)
    (hj : j ∈ W3.wClass M₁ hw i₀) (hiA : i ∈ Am) (hjA : j ∈ Am) : slotRu M₁ hw S i₀ Am i j :=
  (slot_iff_of_mem hi).mpr ⟨hj, .inl ⟨hiA, hjA⟩⟩

/-- Degenerate: with `A₋ = ∅`, `slotRu` keeps the sheets of `A` apart. -/
example (S : Set β') {i₀ i j : Fin d} (hi : i ∈ W3.wClass M₁ hw i₀)
    (h : slotRu M₁ hw S i₀ ∅ i j) : i = j :=
  ((slot_iff_of_mem hi).mp h).2.resolve_left fun h' ↦ h'.1

/-- Away from `A`, `slotRv` is DV19's {w4} relation of the side `Sᶜ`. -/
example (S : Set β') {i₀ i j : Fin d} {Ap : Set (Fin d)} (hi : i ∉ W3.wClass M₁ hw i₀) :
    slotRv M₁ hw S i₀ Ap i j ↔ w4rv M₁ hw S i j :=
  slot_iff_of_not_mem (sideRel_le hw Sᶜ) hi

/-- Degenerate: with `A₊ = ∅`, `slotRt` keeps the sheets of `A` apart. -/
example (S : Set β') {i₀ i j : Fin d} {Am : Set (Fin d)} (hi : i ∈ W3.wClass M₁ hw i₀)
    (h : slotRt M₁ hw S i₀ Am ∅ i j) : i = j :=
  ((slot_iff_of_mem hi).mp h).2.resolve_left fun h' ↦ h'.1.2

variable (hw) in
/-- Var26, §5.2 (L1340–1352): the relations `slotRu`, `slotRv`, `slotRt` of the member with
data `(p, K)` as those of a regrown member. It needs the covering of each class of `∼w₀` by the
two sides away from `A` (`hcover`, as in DV19's {w4}, `DV19.GluingDatum.w4RegrowSetoids`),
`A₋ ∪ A₊ = A` with `A₋ ∩ A₊ ≠ ∅`, the edges of `S` gluing only inside `A₋` and the others only
inside `A₊` (`hU`, `hV`), and Riemann–Hurwitz at `u` and `v`. -/
noncomputable def slotRegrowSetoids (S : Set β') (i₀ : Fin d) (Am Ap : Set (Fin d))
    (hcover : ∀ i j, M₁.vertexRel ⟨w, hw⟩ i j → TwoDir (M₀ := M₁) hw S i ∨
      TwoDir (M₀ := M₁) hw Sᶜ i ∨ edgeJoin M₁ (w := w) S i j ∨ edgeJoin M₁ (w := w) Sᶜ i j)
    (hAmC : Am ⊆ W3.wClass M₁ hw i₀) (hApC : Ap ⊆ W3.wClass M₁ hw i₀)
    (hcov : ∀ j ∈ W3.wClass M₁ hw i₀, j ∈ Am ∨ j ∈ Ap) (hZ : (Am ∩ Ap).Nonempty)
    (hU : ∀ e : E(T₀), T₀.Inc e.val w → e.val ∈ S → ∀ i j, i ∈ W3.wClass M₁ hw i₀ →
      M₁.edgeRel e i j → (i ∈ Am ∧ j ∈ Am) ∨ i = j)
    (hV : ∀ e : E(T₀), T₀.Inc e.val w → e.val ∉ S → ∀ i j, i ∈ W3.wClass M₁ hw i₀ →
      M₁.edgeRel e i j → (i ∈ Ap ∧ j ∈ Ap) ∨ i = j)
    (hrhu : ∀ i, ((∑ᶠ (t : E(T₀.regrow w S)) (_ : (T₀.regrow w S).Inc t.val (some w)),
      (Quotient.mk (regrowEdgeRel M₁ w S (slotRt M₁ hw S i₀ Am Ap) t) ''
        {j | slotRu M₁ hw S i₀ Am i j}).ncard : ℕ) : ℤ) - 2 ≥
      ({j | slotRu M₁ hw S i₀ Am i j}.ncard : ℤ) * (((T₀.regrow w S).degree (some w) : ℤ) - 2))
    (hrhv : ∀ i, ((∑ᶠ (t : E(T₀.regrow w S)) (_ : (T₀.regrow w S).Inc t.val none),
      (Quotient.mk (regrowEdgeRel M₁ w S (slotRt M₁ hw S i₀ Am Ap) t) ''
        {j | slotRv M₁ hw S i₀ Ap i j}).ncard : ℕ) : ℤ) - 2 ≥
      ({j | slotRv M₁ hw S i₀ Ap i j}.ncard : ℤ) * (((T₀.regrow w S).degree none : ℤ) - 2)) :
    RegrowSetoids M₁ w S hw where
  ru := slotRu M₁ hw S i₀ Am
  rv := slotRv M₁ hw S i₀ Ap
  rt := slotRt M₁ hw S i₀ Am Ap
  rt_le_u i j h := by
    unfold slotRt at h
    unfold slotRu
    rw [splitSetoid_iff] at h ⊢
    rcases h with ⟨hi, hj, h⟩ | ⟨hi, hj, h⟩
    · refine .inl ⟨hi, hj, collapse_eq_iff.mpr ?_⟩
      rcases collapse_eq_iff.mp h with ⟨h1, h2⟩ | h
      · exact .inl ⟨h1.1, h2.1⟩
      · exact .inr h
    · exact .inr ⟨hi, hj, (inf_le_left : w4ru M₁ hw S ⊓ w4rv M₁ hw S ≤ _) h⟩
  rt_le_v i j h := by
    unfold slotRt at h
    unfold slotRv
    rw [splitSetoid_iff] at h ⊢
    rcases h with ⟨hi, hj, h⟩ | ⟨hi, hj, h⟩
    · refine .inl ⟨hi, hj, collapse_eq_iff.mpr ?_⟩
      rcases collapse_eq_iff.mp h with ⟨h1, h2⟩ | h
      · exact .inl ⟨h1.2, h2.2⟩
      · exact .inr h
    · exact .inr ⟨hi, hj, (inf_le_right : w4ru M₁ hw S ⊓ w4rv M₁ hw S ≤ _) h⟩
  sup_eq := by
    refine le_antisymm (sup_le (fun i j h ↦ ?_) (fun i j h ↦ ?_)) fun i j h ↦ ?_
    · unfold slotRu at h
      rw [splitSetoid_iff] at h
      rcases h with ⟨hi, hj, -⟩ | ⟨-, -, h⟩
      · exact W3.rel_of_mem_wClass hi hj
      · exact sideRel_le hw S h
    · unfold slotRv at h
      rw [splitSetoid_iff] at h
      rcases h with ⟨hi, hj, -⟩ | ⟨-, -, h⟩
      · exact W3.rel_of_mem_wClass hi hj
      · exact sideRel_le hw Sᶜ h
    · by_cases hi : i ∈ W3.wClass M₁ hw i₀
      · have hj := (W3.mem_wClass_iff_of_rel h).mp hi
        obtain ⟨z, hzm, hzp⟩ := hZ
        have key : ∀ x ∈ W3.wClass M₁ hw i₀,
            (slotRu M₁ hw S i₀ Am ⊔ slotRv M₁ hw S i₀ Ap) x z := by
          intro x hx
          rcases hcov x hx with hxm | hxp
          · exact (le_sup_left : slotRu M₁ hw S i₀ Am ≤ _)
              ((slot_iff_of_mem hx).mpr ⟨hAmC hzm, .inl ⟨hxm, hzm⟩⟩)
          · exact (le_sup_right : slotRv M₁ hw S i₀ Ap ≤ _)
              ((slot_iff_of_mem hx).mpr ⟨hApC hzp, .inl ⟨hxp, hzp⟩⟩)
        exact Setoid.trans' _ (key i hi) (Setoid.symm' _ (key j hj))
      · rcases hcover i j h with hu | hv | hu | hv
        · exact (le_sup_left : slotRu M₁ hw S i₀ Am ≤ _)
            ((slot_iff_of_not_mem (sideRel_le hw S) hi).mpr ⟨h, .inl hu⟩)
        · exact (le_sup_right : slotRv M₁ hw S i₀ Ap ≤ _)
            ((slot_iff_of_not_mem (sideRel_le hw Sᶜ) hi).mpr ⟨h, .inl hv⟩)
        · exact (le_sup_left : slotRu M₁ hw S i₀ Am ≤ _)
            ((slot_iff_of_not_mem (sideRel_le hw S) hi).mpr ⟨h, .inr hu⟩)
        · exact (le_sup_right : slotRv M₁ hw S i₀ Ap ≤ _)
            ((slot_iff_of_not_mem (sideRel_le hw Sᶜ) hi).mpr ⟨h, .inr hv⟩)
  le_u e he heS i j h := by
    by_cases hi : i ∈ W3.wClass M₁ hw i₀
    · have hj := (W3.mem_wClass_iff_of_rel (M₁.refinement ⟨w, hw⟩ e he h)).mp hi
      exact (slot_iff_of_mem hi).mpr ⟨hj, hU e he heS i j hi h⟩
    · exact (slot_iff_of_not_mem (sideRel_le hw S) hi).mpr
        ((le_edgeJoin he heS).trans (edgeJoin_le_sideRel hw S) h)
  le_v e he heS i j h := by
    by_cases hi : i ∈ W3.wClass M₁ hw i₀
    · have hj := (W3.mem_wClass_iff_of_rel (M₁.refinement ⟨w, hw⟩ e he h)).mp hi
      exact (slot_iff_of_mem hi).mpr ⟨hj, hV e he heS i j hi h⟩
    · exact (slot_iff_of_not_mem (sideRel_le hw Sᶜ) hi).mpr
        ((le_edgeJoin he heS).trans (edgeJoin_le_sideRel hw Sᶜ) h)
  rh_u := hrhu
  rh_v := hrhv

variable [Finite E(T₀)]

/-- Var26, §5.2: Riemann–Hurwitz at the new vertices above `u = some w₀` away from `A`, where the
member is DV19's {w4} member (`DV19.GluingDatum.w4_classCount` on the side `S`). -/
theorem slot_rh_u_of_not_mem (hdang : W4DanglingEdge (M₀ := M₁) (w := w)) {S : Set β'}
    {i₀ : Fin d} {Am Ap : Set (Fin d)} {a b p q : E(T₀)} (hab : a ≠ b) (hpq : p ≠ q)
    (hap : a ≠ p) (haq : a ≠ q) (hbp : b ≠ p) (hbq : b ≠ q)
    (hinc : ∀ t : E(T₀), T₀.Inc t.val w → t = a ∨ t = b ∨ t = p ∨ t = q)
    (hS : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ S ↔ t = a ∨ t = b))
    (hSc : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ Sᶜ ↔ t = p ∨ t = q))
    (ha : T₀.Inc a.val w) (hb : T₀.Inc b.val w) (hp : T₀.Inc p.val w) (hq : T₀.Inc q.val w)
    (hdegu : (T₀.regrow w S).degree (some w) = 3) {i : Fin d} (hi : i ∉ W3.wClass M₁ hw i₀)
    (hinj : Set.InjOn M₁.toDTMorphism.edgeMap (M₁.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₁.vertexRel x))))
    (hnd3 : (M₁.graph.ndEdges
        (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₁.vertexRel x))).ncard ≤ 3)
    (hidx2 : (M₁.graph.ndEdges
        (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₁.vertexRel x))).ncard = 2 →
      ∀ e ∈ M₁.graph.ndEdges (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₁.vertexRel x)),
        M₁.edgeIndex e = M₁.vertexIndex ⟨
            (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₁.vertexRel x)),
            M₁.mem_vertexSet_graph _⟩)
    (hK3 : (Quotient.mk (M₁.edgeRel a) '' {j | M₁.vertexRel ⟨w, hw⟩ i j}).ncard +
      (Quotient.mk (M₁.edgeRel b) '' {j | M₁.vertexRel ⟨w, hw⟩ i j}).ncard +
      (Quotient.mk (M₁.edgeRel p) '' {j | M₁.vertexRel ⟨w, hw⟩ i j}).ncard +
      (Quotient.mk (M₁.edgeRel q) '' {j | M₁.vertexRel ⟨w, hw⟩ i j}).ncard =
      2 * {j | M₁.vertexRel ⟨w, hw⟩ i j}.ncard + 2) :
    ((∑ᶠ (t : E(T₀.regrow w S)) (_ : (T₀.regrow w S).Inc t.val (some w)),
      (Quotient.mk (regrowEdgeRel M₁ w S (slotRt M₁ hw S i₀ Am Ap) t) ''
        {j | slotRu M₁ hw S i₀ Am i j}).ncard : ℕ) : ℤ) - 2 ≥
      ({j | slotRu M₁ hw S i₀ Am i j}.ncard : ℤ) *
        (((T₀.regrow w S).degree (some w) : ℤ) - 2) := by
  have hcc := w4_classCount hdang hab hpq hap haq hbp hbq hinc hS hSc ha hb hp hq i hinj hnd3
    hidx2 hK3
  have hD : {j | slotRu M₁ hw S i₀ Am i j} = {j | sideRel M₁ hw S i j} :=
    Set.ext fun j ↦ slot_iff_of_not_mem (sideRel_le hw S) hi
  have hT : (Quotient.mk (slotRt M₁ hw S i₀ Am Ap) '' {j | sideRel M₁ hw S i j}).ncard =
      (Quotient.mk (sideRel M₁ hw S ⊓ sideRel M₁ hw Sᶜ) '' {j | sideRel M₁ hw S i j}).ncard :=
    ncard_image_eq_of_iff fun x hx y _ ↦ by
      have hx' : x ∉ W3.wClass M₁ hw i₀ := fun h' ↦
        hi ((W3.mem_wClass_iff_of_rel (sideRel_le hw S hx)).mpr h')
      rw [Quotient.eq, Quotient.eq]
      exact slot_iff_of_not_mem (w4rt_le S) hx'
  rw [finsum_inc_regrow_some_self hw, hdegu, hD]
  have hsum : ∑ᶠ (e : E(T₀)) (_ : T₀.Inc e.val w ∧ e.val ∈ S),
      (Quotient.mk (regrowEdgeRel M₁ w S (slotRt M₁ hw S i₀ Am Ap)
        ⟨some e.val, (some_mem_edgeSet_regrow hw).mpr e.prop⟩) '' {j | sideRel M₁ hw S i j}).ncard =
      (Quotient.mk (M₁.edgeRel a) '' {j | sideRel M₁ hw S i j}).ncard +
        (Quotient.mk (M₁.edgeRel b) '' {j | sideRel M₁ hw S i j}).ncard := by
    rw [finsum_inc_side_eq_add hab ha hb hS, regrowEdgeRel_some _ a.prop,
      regrowEdgeRel_some _ b.prop]
  rw [hsum]
  change (((Quotient.mk (slotRt M₁ hw S i₀ Am Ap) '' {j | sideRel M₁ hw S i j}).ncard +
    _ : ℕ) : ℤ) - 2 ≥ _
  rw [hT]
  push_cast
  omega

/-- Var26, §5.2: Riemann–Hurwitz at the new vertices above `v = none` away from `A`
(`DV19.GluingDatum.w4_classCount` on the side `Sᶜ`). -/
theorem slot_rh_v_of_not_mem (hdang : W4DanglingEdge (M₀ := M₁) (w := w)) {S : Set β'}
    {i₀ : Fin d} {Am Ap : Set (Fin d)} {a b p q : E(T₀)} (hab : a ≠ b) (hpq : p ≠ q)
    (hap : a ≠ p) (haq : a ≠ q) (hbp : b ≠ p) (hbq : b ≠ q)
    (hinc : ∀ t : E(T₀), T₀.Inc t.val w → t = a ∨ t = b ∨ t = p ∨ t = q)
    (hS : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ S ↔ t = a ∨ t = b))
    (hSc : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ Sᶜ ↔ t = p ∨ t = q))
    (ha : T₀.Inc a.val w) (hb : T₀.Inc b.val w) (hp : T₀.Inc p.val w) (hq : T₀.Inc q.val w)
    (hdegv : (T₀.regrow w S).degree none = 3) {i : Fin d} (hi : i ∉ W3.wClass M₁ hw i₀)
    (hinj : Set.InjOn M₁.toDTMorphism.edgeMap (M₁.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₁.vertexRel x))))
    (hnd3 : (M₁.graph.ndEdges
        (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₁.vertexRel x))).ncard ≤ 3)
    (hidx2 : (M₁.graph.ndEdges
        (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₁.vertexRel x))).ncard = 2 →
      ∀ e ∈ M₁.graph.ndEdges (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₁.vertexRel x)),
        M₁.edgeIndex e = M₁.vertexIndex ⟨
            (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₁.vertexRel x)),
            M₁.mem_vertexSet_graph _⟩)
    (hK3 : (Quotient.mk (M₁.edgeRel a) '' {j | M₁.vertexRel ⟨w, hw⟩ i j}).ncard +
      (Quotient.mk (M₁.edgeRel b) '' {j | M₁.vertexRel ⟨w, hw⟩ i j}).ncard +
      (Quotient.mk (M₁.edgeRel p) '' {j | M₁.vertexRel ⟨w, hw⟩ i j}).ncard +
      (Quotient.mk (M₁.edgeRel q) '' {j | M₁.vertexRel ⟨w, hw⟩ i j}).ncard =
      2 * {j | M₁.vertexRel ⟨w, hw⟩ i j}.ncard + 2) :
    ((∑ᶠ (t : E(T₀.regrow w S)) (_ : (T₀.regrow w S).Inc t.val none),
      (Quotient.mk (regrowEdgeRel M₁ w S (slotRt M₁ hw S i₀ Am Ap) t) ''
        {j | slotRv M₁ hw S i₀ Ap i j}).ncard : ℕ) : ℤ) - 2 ≥
      ({j | slotRv M₁ hw S i₀ Ap i j}.ncard : ℤ) * (((T₀.regrow w S).degree none : ℤ) - 2) := by
  have hinc' : ∀ t : E(T₀), T₀.Inc t.val w → t = p ∨ t = q ∨ t = a ∨ t = b := fun t ht ↦ by
    have := hinc t ht
    tauto
  have hS' : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ Sᶜᶜ ↔ t = a ∨ t = b) := fun t ht ↦ by
    rw [compl_compl]; exact hS t ht
  have hcc := w4_classCount (Y := Sᶜᶜ) hdang hpq hab hap.symm hbp.symm haq.symm hbq.symm hinc'
    hSc hS' hp hq ha hb i hinj hnd3 hidx2 (by omega)
  rw [compl_compl] at hcc
  have hD : {j | slotRv M₁ hw S i₀ Ap i j} = {j | sideRel M₁ hw Sᶜ i j} :=
    Set.ext fun j ↦ slot_iff_of_not_mem (sideRel_le hw Sᶜ) hi
  have hT : (Quotient.mk (slotRt M₁ hw S i₀ Am Ap) '' {j | sideRel M₁ hw Sᶜ i j}).ncard =
      (Quotient.mk (sideRel M₁ hw Sᶜ ⊓ sideRel M₁ hw S) '' {j | sideRel M₁ hw Sᶜ i j}).ncard :=
    ncard_image_eq_of_iff fun x hx y _ ↦ by
      have hx' : x ∉ W3.wClass M₁ hw i₀ := fun h' ↦
        hi ((W3.mem_wClass_iff_of_rel (sideRel_le hw Sᶜ hx)).mpr h')
      rw [Quotient.eq, Quotient.eq]
      exact (slot_iff_of_not_mem (w4rt_le S) hx').trans
        ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩
  rw [finsum_inc_regrow_none hw, hdegv, hD]
  have hsum : ∑ᶠ (e : E(T₀)) (_ : T₀.Inc e.val w ∧ e.val ∉ S),
      (Quotient.mk (regrowEdgeRel M₁ w S (slotRt M₁ hw S i₀ Am Ap)
        ⟨some e.val, (some_mem_edgeSet_regrow hw).mpr e.prop⟩) ''
          {j | sideRel M₁ hw Sᶜ i j}).ncard =
      (Quotient.mk (M₁.edgeRel p) '' {j | sideRel M₁ hw Sᶜ i j}).ncard +
        (Quotient.mk (M₁.edgeRel q) '' {j | sideRel M₁ hw Sᶜ i j}).ncard := by
    have := finsum_inc_side_eq_add (X := Sᶜ) hpq hp hq hSc (fun e : E(T₀) ↦
      (Quotient.mk (regrowEdgeRel M₁ w S (slotRt M₁ hw S i₀ Am Ap)
        ⟨some e.val, (some_mem_edgeSet_regrow hw).mpr e.prop⟩) ''
          {j | sideRel M₁ hw Sᶜ i j}).ncard)
    rw [regrowEdgeRel_some _ p.prop, regrowEdgeRel_some _ q.prop] at this
    exact this
  rw [hsum]
  change (((Quotient.mk (slotRt M₁ hw S i₀ Am Ap) '' {j | sideRel M₁ hw Sᶜ i j}).ncard +
    _ : ℕ) : ℤ) - 2 ≥ _
  rw [hT]
  push_cast
  omega

omit [Finite E(T₀)] in
/-- Var26, §5.2 (L1340–1352): the class `X` (`A₋` or `A₊`) of the slot at `A` and its classes:
the class of `∼t₁` and of the two edges `a`, `b` of its side, whose classes `E_a`, `E_b` lie in
`X`, the other sheets of `X` dangling there. With `2 |X| + 1 = |e₁| + k_a + k_b` (`r = 0`) the
three counts give Riemann–Hurwitz with equality: `#∼t₁ + #∼a + #∼b - 2 = |X|`. -/
theorem slot_count_of_mem (hdng : M₁.toDTMorphism.DanglingNoGlue) {X Z : Set (Fin d)}
    {a b : E(T₀)} {ja jb : Fin d} (hZX : Z ⊆ X) (hZ : Z.Nonempty)
    (hEa : ∀ k, M₁.edgeRel a ja k → k ∈ X) (hEb : ∀ k, M₁.edgeRel b jb k → k ∈ X)
    (hda : ∀ k ∈ X, ¬ M₁.edgeRel a ja k → M₁.graph.IsDanglingEdge ⟨a, Quotient.mk _ k⟩)
    (hdb : ∀ k ∈ X, ¬ M₁.edgeRel b jb k → M₁.graph.IsDanglingEdge ⟨b, Quotient.mk _ k⟩)
    (hsz : 2 * X.ncard + 1 = Z.ncard + {k | M₁.edgeRel a ja k}.ncard +
      {k | M₁.edgeRel b jb k}.ncard) :
    (collapse Z '' X).ncard + ((Quotient.mk (M₁.edgeRel a) '' X).ncard +
      (Quotient.mk (M₁.edgeRel b) '' X).ncard) = X.ncard + 2 := by
  rw [ncard_image_collapse hZX hZ, ncard_image_mk_of_class hdng hEa hda,
    ncard_image_mk_of_class hdng hEb hdb]
  have h1 := Set.ncard_sdiff_add_ncard_of_subset hZX
  have h2 := Set.ncard_sdiff_add_ncard_of_subset (s := {k | M₁.edgeRel a ja k}) (t := X)
    fun k hk ↦ hEa k hk
  have h3 := Set.ncard_sdiff_add_ncard_of_subset (s := {k | M₁.edgeRel b jb k}) (t := X)
    fun k hk ↦ hEb k hk
  omega

/-- Var26, §5.2 (L1340–1352): Riemann–Hurwitz at the new vertices above `u = some w₀` on `A`: the
class `A₋` (`r = 0` by `2 |A₋| + 1 = |e₁| + k_α + k_β`) and the singletons of `A \ A₋`. -/
theorem slot_rh_u_of_mem (hdng : M₁.toDTMorphism.DanglingNoGlue) {S : Set β'} {i₀ : Fin d}
    {Am Ap : Set (Fin d)} {a b : E(T₀)} (hab : a ≠ b) (ha : T₀.Inc a.val w) (hb : T₀.Inc b.val w)
    (hS : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ S ↔ t = a ∨ t = b))
    (hdegu : (T₀.regrow w S).degree (some w) = 3) {ja jb : Fin d}
    (hAmC : Am ⊆ W3.wClass M₁ hw i₀) (hZ : (Am ∩ Ap).Nonempty)
    (hEa : ∀ k, M₁.edgeRel a ja k → k ∈ Am) (hEb : ∀ k, M₁.edgeRel b jb k → k ∈ Am)
    (hda : ∀ k ∈ Am, ¬ M₁.edgeRel a ja k → M₁.graph.IsDanglingEdge ⟨a, Quotient.mk _ k⟩)
    (hdb : ∀ k ∈ Am, ¬ M₁.edgeRel b jb k → M₁.graph.IsDanglingEdge ⟨b, Quotient.mk _ k⟩)
    (hsz : 2 * Am.ncard + 1 = (Am ∩ Ap).ncard + {k | M₁.edgeRel a ja k}.ncard +
      {k | M₁.edgeRel b jb k}.ncard) {i : Fin d} (hi : i ∈ W3.wClass M₁ hw i₀) :
    ((∑ᶠ (t : E(T₀.regrow w S)) (_ : (T₀.regrow w S).Inc t.val (some w)),
      (Quotient.mk (regrowEdgeRel M₁ w S (slotRt M₁ hw S i₀ Am Ap) t) ''
        {j | slotRu M₁ hw S i₀ Am i j}).ncard : ℕ) : ℤ) - 2 ≥
      ({j | slotRu M₁ hw S i₀ Am i j}.ncard : ℤ) *
        (((T₀.regrow w S).degree (some w) : ℤ) - 2) := by
  have hsum : ∑ᶠ (e : E(T₀)) (_ : T₀.Inc e.val w ∧ e.val ∈ S),
      (Quotient.mk (regrowEdgeRel M₁ w S (slotRt M₁ hw S i₀ Am Ap)
        ⟨some e.val, (some_mem_edgeSet_regrow hw).mpr e.prop⟩) ''
          {j | slotRu M₁ hw S i₀ Am i j}).ncard =
      (Quotient.mk (M₁.edgeRel a) '' {j | slotRu M₁ hw S i₀ Am i j}).ncard +
        (Quotient.mk (M₁.edgeRel b) '' {j | slotRu M₁ hw S i₀ Am i j}).ncard := by
    rw [finsum_inc_side_eq_add hab ha hb hS, regrowEdgeRel_some _ a.prop,
      regrowEdgeRel_some _ b.prop]
  rw [finsum_inc_regrow_some_self hw, hdegu, hsum]
  change (((Quotient.mk (slotRt M₁ hw S i₀ Am Ap) '' {j | slotRu M₁ hw S i₀ Am i j}).ncard +
    _ : ℕ) : ℤ) - 2 ≥ _
  by_cases him : i ∈ Am
  · have hD : {j | slotRu M₁ hw S i₀ Am i j} = Am := Set.ext fun j ↦
      (slot_iff_of_mem (r := w4ru M₁ hw S) (X := Am) hi).trans
        ⟨fun ⟨_, h⟩ ↦ h.elim (·.2) (· ▸ him), fun hj ↦ ⟨hAmC hj, .inl ⟨him, hj⟩⟩⟩
    have hT : (Quotient.mk (slotRt M₁ hw S i₀ Am Ap) '' Am).ncard =
        (collapse (Am ∩ Ap) '' Am).ncard :=
      ncard_image_eq_of_iff fun x hx y hy ↦ Quotient.eq.trans
        ((slot_iff_of_mem (r := w4rt M₁ hw S) (X := Am ∩ Ap) (hAmC hx)).trans
          ⟨fun h ↦ collapse_eq_iff.mpr h.2, fun h ↦ ⟨hAmC hy, collapse_eq_iff.mp h⟩⟩)
    rw [hD, hT]
    have := slot_count_of_mem hdng Set.inter_subset_left hZ hEa hEb hda hdb hsz
    push_cast
    omega
  · have hD : {j | slotRu M₁ hw S i₀ Am i j} = {i} := Set.ext fun j ↦
      (slot_iff_of_mem (r := w4ru M₁ hw S) (X := Am) hi).trans
        ⟨fun ⟨_, h⟩ ↦ h.elim (fun h' ↦ absurd h'.1 him) (fun h' ↦ h'.symm),
          fun hj ↦ ⟨(Set.mem_singleton_iff.mp hj) ▸ hi, .inr (Set.mem_singleton_iff.mp hj).symm⟩⟩
    rw [hD, ncard_image_mk_singleton, ncard_image_mk_singleton, ncard_image_mk_singleton,
      Set.ncard_singleton]
    norm_num

/-- Var26, §5.2 (L1340–1352): Riemann–Hurwitz at the new vertices above `v = none` on `A`: the
class `A₊` (`2 |A₊| + 1 = |e₁| + k_γ + k_δ`) and the singletons of `A \ A₊`. -/
theorem slot_rh_v_of_mem (hdng : M₁.toDTMorphism.DanglingNoGlue) {S : Set β'} {i₀ : Fin d}
    {Am Ap : Set (Fin d)} {p q : E(T₀)} (hpq : p ≠ q) (hp : T₀.Inc p.val w) (hq : T₀.Inc q.val w)
    (hSc : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ Sᶜ ↔ t = p ∨ t = q))
    (hdegv : (T₀.regrow w S).degree none = 3) {jp jq : Fin d}
    (hApC : Ap ⊆ W3.wClass M₁ hw i₀) (hZ : (Am ∩ Ap).Nonempty)
    (hEp : ∀ k, M₁.edgeRel p jp k → k ∈ Ap) (hEq : ∀ k, M₁.edgeRel q jq k → k ∈ Ap)
    (hdp : ∀ k ∈ Ap, ¬ M₁.edgeRel p jp k → M₁.graph.IsDanglingEdge ⟨p, Quotient.mk _ k⟩)
    (hdq : ∀ k ∈ Ap, ¬ M₁.edgeRel q jq k → M₁.graph.IsDanglingEdge ⟨q, Quotient.mk _ k⟩)
    (hsz : 2 * Ap.ncard + 1 = (Am ∩ Ap).ncard + {k | M₁.edgeRel p jp k}.ncard +
      {k | M₁.edgeRel q jq k}.ncard) {i : Fin d} (hi : i ∈ W3.wClass M₁ hw i₀) :
    ((∑ᶠ (t : E(T₀.regrow w S)) (_ : (T₀.regrow w S).Inc t.val none),
      (Quotient.mk (regrowEdgeRel M₁ w S (slotRt M₁ hw S i₀ Am Ap) t) ''
        {j | slotRv M₁ hw S i₀ Ap i j}).ncard : ℕ) : ℤ) - 2 ≥
      ({j | slotRv M₁ hw S i₀ Ap i j}.ncard : ℤ) * (((T₀.regrow w S).degree none : ℤ) - 2) := by
  have hsum : ∑ᶠ (e : E(T₀)) (_ : T₀.Inc e.val w ∧ e.val ∉ S),
      (Quotient.mk (regrowEdgeRel M₁ w S (slotRt M₁ hw S i₀ Am Ap)
        ⟨some e.val, (some_mem_edgeSet_regrow hw).mpr e.prop⟩) ''
          {j | slotRv M₁ hw S i₀ Ap i j}).ncard =
      (Quotient.mk (M₁.edgeRel p) '' {j | slotRv M₁ hw S i₀ Ap i j}).ncard +
        (Quotient.mk (M₁.edgeRel q) '' {j | slotRv M₁ hw S i₀ Ap i j}).ncard := by
    have := finsum_inc_side_eq_add (X := Sᶜ) hpq hp hq hSc (fun e : E(T₀) ↦
      (Quotient.mk (regrowEdgeRel M₁ w S (slotRt M₁ hw S i₀ Am Ap)
        ⟨some e.val, (some_mem_edgeSet_regrow hw).mpr e.prop⟩) ''
          {j | slotRv M₁ hw S i₀ Ap i j}).ncard)
    rw [regrowEdgeRel_some _ p.prop, regrowEdgeRel_some _ q.prop] at this
    exact this
  rw [finsum_inc_regrow_none hw, hdegv, hsum]
  change (((Quotient.mk (slotRt M₁ hw S i₀ Am Ap) '' {j | slotRv M₁ hw S i₀ Ap i j}).ncard +
    _ : ℕ) : ℤ) - 2 ≥ _
  by_cases hip : i ∈ Ap
  · have hD : {j | slotRv M₁ hw S i₀ Ap i j} = Ap := Set.ext fun j ↦
      (slot_iff_of_mem (r := w4rv M₁ hw S) (X := Ap) hi).trans
        ⟨fun ⟨_, h⟩ ↦ h.elim (·.2) (· ▸ hip), fun hj ↦ ⟨hApC hj, .inl ⟨hip, hj⟩⟩⟩
    have hT : (Quotient.mk (slotRt M₁ hw S i₀ Am Ap) '' Ap).ncard =
        (collapse (Am ∩ Ap) '' Ap).ncard :=
      ncard_image_eq_of_iff fun x hx y hy ↦ Quotient.eq.trans
        ((slot_iff_of_mem (r := w4rt M₁ hw S) (X := Am ∩ Ap) (hApC hx)).trans
          ⟨fun h ↦ collapse_eq_iff.mpr h.2, fun h ↦ ⟨hApC hy, collapse_eq_iff.mp h⟩⟩)
    rw [hD, hT]
    have := slot_count_of_mem hdng Set.inter_subset_right hZ hEp hEq hdp hdq hsz
    push_cast
    omega
  · have hD : {j | slotRv M₁ hw S i₀ Ap i j} = {i} := Set.ext fun j ↦
      (slot_iff_of_mem (r := w4rv M₁ hw S) (X := Ap) hi).trans
        ⟨fun ⟨_, h⟩ ↦ h.elim (fun h' ↦ absurd h'.1 hip) (fun h' ↦ h'.symm),
          fun hj ↦ ⟨(Set.mem_singleton_iff.mp hj) ▸ hi, .inr (Set.mem_singleton_iff.mp hj).symm⟩⟩
    rw [hD, ncard_image_mk_singleton, ncard_image_mk_singleton, ncard_image_mk_singleton,
      Set.ncard_singleton]
    norm_num

omit [Finite E(T₀)] in
/-- Var26, §5.2, away from `A`: DV19's {w4} analysis of a new edge `⟨t₁, [i]⟩`
(`DV19.GluingDatum.w4_newEdge`), for a member whose relations at the sheet `i` are those of
DV19's {w4} member (`hru`, `hrv`, `hrt`) and whose class `[w₀, i]` has DV19's facts (`hinj`,
`hnd1`, `hnd3`, `hidx2`): `⟨t₁, [i]⟩` is non-dangling with an old edge in its chain, or dangling
with `[i]` a singleton of `∼t₁`. -/
theorem slot_newEdge_of_rel (hdang : W4DanglingEdge (M₀ := M₁) (w := w)) {S : Set β'}
    {a b p q : E(T₀)} (hab : a ≠ b) (hpq : p ≠ q) (hap : a ≠ p) (haq : a ≠ q) (hbp : b ≠ p)
    (hbq : b ≠ q) (hS : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ S ↔ t = a ∨ t = b))
    (hSc : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ Sᶜ ↔ t = p ∨ t = q))
    (ha : T₀.Inc a.val w) (hb : T₀.Inc b.val w) (hp : T₀.Inc p.val w) (hq : T₀.Inc q.val w)
    (R : RegrowSetoids M₁ w S hw) (hgen : (regrowDatum R).graph.genus = M₁.graph.genus)
    (i : Fin d)
    (hinj : Set.InjOn M₁.toDTMorphism.edgeMap (M₁.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₁.vertexRel x))))
    (hnd1 : M₁.graph.ndDegree
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₁.vertexRel x)) ≠ 1)
    (hnd3 : M₁.graph.ndDegree
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₁.vertexRel x)) ≤ 3)
    (hidx2 : M₁.graph.ndDegree
        (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₁.vertexRel x)) = 2 →
      ∀ e ∈ M₁.graph.ndEdges
        (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₁.vertexRel x)),
        M₁.edgeIndex e = M₁.vertexIndex ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₁.mem_vertexSet_graph _⟩)
    (hru : ∀ k, R.ru i k ↔ sideRel M₁ hw S i k) (hrv : ∀ k, R.rv i k ↔ sideRel M₁ hw Sᶜ i k)
    (hrt : ∀ k, R.rt i k ↔ R.ru i k ∧ R.rv i k) :
    (¬ (regrowDatum R).graph.IsDanglingEdge ⟨regrowNewEdge S hw, Quotient.mk _ i⟩ ∧
      ∃ x ∈ chain (regrowDatum R).graph ⟨regrowNewEdge S hw, Quotient.mk _ i⟩,
        x.1 ≠ regrowNewEdge S hw) ∨
    ((∀ k, R.rt i k → k = i) ∧
      (regrowDatum R).graph.IsDanglingEdge ⟨regrowNewEdge S hw, Quotient.mk _ i⟩) := by
  classical
  have : Finite E(T₀) := M₁.finite_edgeSet.to_subtype
  have : Finite E(M₁.graph) := by rw [edgeSet_graph]; infer_instance
  have hii : M₁.vertexRel ⟨w, hw⟩ i i := (M₁.vertexRel _).iseqv.refl i
  have hsome : ∀ (e₀ : E(T₀)) (c : Quotient ((regrowDatum R).edgeRel
      ⟨some e₀.val, (some_mem_edgeSet_regrow hw).mpr e₀.prop⟩)),
      (⟨⟨some e₀.val, (some_mem_edgeSet_regrow hw).mpr e₀.prop⟩, c⟩ :
        Σ s : E(T₀.regrow w S), Quotient ((regrowDatum R).edgeRel s)).1 ≠ regrowNewEdge S hw :=
    fun e₀ c h ↦ Option.some_ne_none _ (congrArg Subtype.val h)
  -- one side has at most one direction: both two would give `nd [w, i] ≥ 4`
  have hside : (∃ a' b' : E(T₀), (a' = a ∧ b' = b ∨ a' = b ∧ b' = a) ∧
      ¬ HasDirAt (M₀ := M₁) (hw := hw) b' i) ∨
      (∃ p' q' : E(T₀), (p' = p ∧ q' = q ∨ p' = q ∧ q' = p) ∧
        ¬ HasDirAt (M₀ := M₁) (hw := hw) q' i) := by
    by_cases hTS : TwoDir (M₀ := M₁) hw S i
    · right
      have hTc : ¬ TwoDir (M₀ := M₁) hw Sᶜ i := fun hTc ↦ by
        obtain ⟨hda, hdb⟩ := (twoDir_iff hab hS hinj).mp hTS
        obtain ⟨hdp, hdq⟩ := (twoDir_iff hpq hSc hinj).mp hTc
        have hsub : ({a, b, p, q} : Set E(T₀)) ⊆ M₁.toDTMorphism.edgeMap '' M₁.graph.ndEdges
            (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₁.vertexRel x)) := by
          rintro _ (rfl | rfl | rfl | rfl)
          exacts [hda, hdb, hdp, hdq]
        have h4 : ({a, b, p, q} : Set E(T₀)).ncard = 4 := by
          rw [Set.ncard_insert_of_notMem (by simp [hab, hap, haq]),
            Set.ncard_insert_of_notMem (by simp [hbp, hbq]), Set.ncard_pair hpq]
        have h5 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          (Set.ncard_image_le (Set.toFinite _))
        have h3 := hnd3
        rw [ndDegree_eq_ncard_ndEdges] at h3
        omega
      rw [twoDir_iff hpq hSc hinj] at hTc
      by_cases hpd : HasDirAt (M₀ := M₁) (hw := hw) p i
      · exact ⟨p, q, .inl ⟨rfl, rfl⟩, fun hqd ↦ hTc ⟨hpd, hqd⟩⟩
      · exact ⟨q, p, .inr ⟨rfl, rfl⟩, hpd⟩
    · left
      rw [twoDir_iff hab hS hinj] at hTS
      by_cases had : HasDirAt (M₀ := M₁) (hw := hw) a i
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
    rcases w4_side_cases hdang hne' hX' ha' hb' i hinj hnb' with ⟨hai, hcrit⟩ | ⟨hsing, hdng⟩
    · have hcrit' : ∀ e : E(T₀), T₀.Inc e.val w → e.val ∈ S → ∀ k, R.ru i k →
          (e = a' ∧ M₁.edgeRel a' i k) ∨ M₁.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ :=
        fun e he heS k hk ↦ hcrit e he heS k ((hru k).mp hk)
      have hrt' : ∀ k, R.ru i k → R.rt i k ∨
          (regrowDatum R).graph.IsDanglingEdge ⟨regrowNewEdge S hw, Quotient.mk _ k⟩ :=
        fun k hk ↦ .inl ((hrt k).mpr ⟨hk, (hrv k).mpr (w4_sideRel_of_side hpq hX' hSc
          (fun t _ ↦ em _) ha' hp hq i hinj hnd1 hidx2 hnb' hai k
          ((hru k).mp hk))⟩)
      have hiu : R.ru i i := R.ru.iseqv.refl i
      exact .inl ⟨not_isDanglingEdge_regrowNewEdge_of_some_self R hgen ha' ha'S hiu hai hcrit'
        hrt', _, mem_chain_regrowNewEdge_of_some_self R hgen ha' ha'S hiu hai hcrit' hrt',
        hsome _ _⟩
    · have hk : ∀ k, R.ru i k → k = i := fun k hk ↦ hsing k ((hru k).mp hk)
      refine .inr ⟨fun k hki ↦ hk k ((hrt k).mp hki).1, ?_⟩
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
    rcases w4_side_cases hdang hne' hX' hp' hq' i hinj hnq' with ⟨hai, hcrit⟩ | ⟨hsing, hdng⟩
    · have hcrit' : ∀ e : E(T₀), T₀.Inc e.val w → e.val ∉ S → ∀ k, R.rv i k →
          (e = p' ∧ M₁.edgeRel p' i k) ∨ M₁.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ :=
        fun e he heS k hk ↦ hcrit e he heS k ((hrv k).mp hk)
      have hrt' : ∀ k, R.rv i k → R.rt i k ∨
          (regrowDatum R).graph.IsDanglingEdge ⟨regrowNewEdge S hw, Quotient.mk _ k⟩ :=
        fun k hk ↦ .inl ((hrt k).mpr ⟨(hru k).mpr (w4_sideRel_of_side hab hX' hS
          (fun t _ ↦ (em _).symm) hp' ha hb i hinj hnd1 hidx2 hnq' hai k
          ((hrv k).mp hk)), hk⟩)
      have hiv : R.rv i i := R.rv.iseqv.refl i
      exact .inl ⟨not_isDanglingEdge_regrowNewEdge_of_none R hgen hp' hp'S hiv hai hcrit'
        hrt', _, mem_chain_regrowNewEdge_of_none R hgen hp' hp'S hiv hai hcrit' hrt',
        hsome _ _⟩
    · have hk : ∀ k, R.rv i k → k = i := fun k hk ↦ hsing k ((hrv k).mp hk)
      refine .inr ⟨fun k hki ↦ hk k ((hrt k).mp hki).2, ?_⟩
      exact isDanglingEdge_regrowNewEdge_of_none R hgen
        (fun e he heS k hki ↦ hk k hki ▸ hdng e he heS)
        (fun k hki ↦ hk k hki ▸ R.rt.iseqv.refl i)

omit [Finite E(T₀)] in
/-- Var26, §5.2 (L1356–1462): the slot member keeps the genus (`genus_regrowDatum`). Away from
`A` the counts are DV19's {w4} (`DV19.GluingDatum.w4_card_quotient`, whose term at `A` is
balanced by `DV19.GluingDatum.w4_genus_class`); on `A`,
`#∼t₁ + 1 = (|A| - |e₁| + 1) + 1 = (|A| - |A₋| + 1) + (|A| - |A₊| + 1) = #∼u + #∼v`, since
`|A₋| + |A₊| = |A| + |e₁|`. -/
theorem slot_card_quotient (hdng : M₁.toDTMorphism.DanglingNoGlue) (S : Set β') (i₀ : Fin d)
    {Am Ap : Set (Fin d)} (hAmC : Am ⊆ W3.wClass M₁ hw i₀) (hApC : Ap ⊆ W3.wClass M₁ hw i₀)
    (hcov : ∀ j ∈ W3.wClass M₁ hw i₀, j ∈ Am ∨ j ∈ Ap) (hZ : (Am ∩ Ap).Nonempty)
    (hr0 : ∀ i : Fin d,
      M₁.toDTMorphism.r ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₁.mem_vertexSet_graph _⟩ = 0) :
    Nat.card (Quotient (slotRt M₁ hw S i₀ Am Ap)) + Nat.card (Quotient (M₁.vertexRel ⟨w, hw⟩)) =
      Nat.card (Quotient (slotRu M₁ hw S i₀ Am)) + Nat.card (Quotient (slotRv M₁ hw S i₀ Ap)) := by
  classical
  set C := W3.wClass M₁ hw i₀ with hCdef
  have hsat : ∀ r : Setoid (Fin d), r ≤ M₁.vertexRel ⟨w, hw⟩ → ∀ i j, r i j → (i ∈ C ↔ j ∈ C) :=
    fun r hr i j h ↦ W3.mem_wClass_iff_of_rel (hr h)
  have hw4 := w4_card_quotient hdng S hr0
  rw [card_quotient_eq_add (w4rt M₁ hw S) C (hsat _ (w4rt_le S)),
    card_quotient_eq_add _ C (hsat _ le_rfl),
    card_quotient_eq_add (w4ru M₁ hw S) C (hsat _ (sideRel_le hw S)),
    card_quotient_eq_add (w4rv M₁ hw S) C (hsat _ (sideRel_le hw Sᶜ))] at hw4
  have hgc : (Quotient.mk (w4rt M₁ hw S) '' C).ncard + 1 =
      (Quotient.mk (w4ru M₁ hw S) '' C).ncard + (Quotient.mk (w4rv M₁ hw S) '' C).ncard :=
    w4_genus_class hdng S i₀ (hr0 i₀)
  have h1 : (Quotient.mk (M₁.vertexRel ⟨w, hw⟩) '' C).ncard = 1 :=
    ncard_image_mk_eq_one ⟨i₀, (M₁.vertexRel _).refl i₀⟩ fun j hj k hk ↦
      W3.rel_of_mem_wClass hj hk
  unfold slotRt slotRu slotRv
  rw [card_quotient_splitSetoid, card_quotient_splitSetoid, card_quotient_splitSetoid,
    card_quotient_eq_add _ C (hsat _ le_rfl), h1,
    ncard_image_collapse (Set.inter_subset_left.trans hAmC) hZ,
    ncard_image_collapse hAmC (hZ.mono Set.inter_subset_left),
    ncard_image_collapse hApC (hZ.mono Set.inter_subset_right), ← hCdef]
  have hU : Am ∪ Ap = C := Set.Subset.antisymm (Set.union_subset hAmC hApC) fun j hj ↦ hcov j hj
  have h2 := Set.ncard_union_add_ncard_inter Am Ap
  rw [hU] at h2
  have h3 := Set.ncard_sdiff_add_ncard_of_subset
    (show Am ∩ Ap ⊆ C from Set.inter_subset_left.trans hAmC)
  have h4 := Set.ncard_sdiff_add_ncard_of_subset hAmC
  have h5 := Set.ncard_sdiff_add_ncard_of_subset hApC
  omega

omit [Finite E(T₀)] in
/-- Var26, §5.2 (L1340–1352): a new edge `⟨t₁, [i]⟩` with `i` in `A` but not in `e₁ = A₋ ∩ A₊`
is dangling: at the end where the class of `i` is `{i}` (`u` if `i ∉ A₋`, `v` if `i ∉ A₊`), its
old edges are dangling (`hdU`, `hdV`). -/
theorem slot_isDanglingEdge_of_mem {S : Set β'} {i₀ : Fin d} {Am Ap : Set (Fin d)}
    (R : RegrowSetoids M₁ w S hw) (hru : R.ru = slotRu M₁ hw S i₀ Am)
    (hrv : R.rv = slotRv M₁ hw S i₀ Ap) (hgen : (regrowDatum R).graph.genus = M₁.graph.genus)
    (hdU : ∀ e : E(T₀), T₀.Inc e.val w → e.val ∈ S → ∀ k ∈ W3.wClass M₁ hw i₀, k ∉ Am →
      M₁.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩)
    (hdV : ∀ e : E(T₀), T₀.Inc e.val w → e.val ∉ S → ∀ k ∈ W3.wClass M₁ hw i₀, k ∉ Ap →
      M₁.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩)
    {i : Fin d} (hi : i ∈ W3.wClass M₁ hw i₀) (hiZ : i ∉ Am ∩ Ap) :
    (regrowDatum R).graph.IsDanglingEdge ⟨regrowNewEdge S hw, Quotient.mk _ i⟩ := by
  by_cases him : i ∈ Am
  · have hip : i ∉ Ap := fun h ↦ hiZ ⟨him, h⟩
    have hk : ∀ k, R.rv i k → k = i := fun k hk ↦ by
      rw [hrv] at hk
      obtain ⟨-, ⟨h, -⟩ | h⟩ := (slot_iff_of_mem (r := w4rv M₁ hw S) (X := Ap) hi).mp hk
      · exact absurd h hip
      · exact h.symm
    exact isDanglingEdge_regrowNewEdge_of_none R hgen
      (fun e he heS k hk' ↦ hk k hk' ▸ hdV e he heS i hi hip)
      (fun k hk' ↦ hk k hk' ▸ R.rt.iseqv.refl i)
  · have hk : ∀ k, R.ru i k → k = i := fun k hk ↦ by
      rw [hru] at hk
      obtain ⟨-, ⟨h, -⟩ | h⟩ := (slot_iff_of_mem (r := w4ru M₁ hw S) (X := Am) hi).mp hk
      · exact absurd h him
      · exact h.symm
    exact isDanglingEdge_regrowNewEdge_of_some_self R hgen
      (fun e he heS k hk' ↦ hk k hk' ▸ hdU e he heS i hi him)
      (fun k hk' ↦ hk k hk' ▸ R.rt.iseqv.refl i)

omit [Finite E(T₀)] in
/-- Var26, §5.2 (L1340–1352): the new edge `e₁ = ⟨t₁, [i]⟩`, `i ∈ A₋ ∩ A₊`, is not dangling: at
both ends it meets an old non-dangling edge, `⟨a, [j_a]⟩` at `[u, A₋]` and `⟨p, [j_p]⟩` at
`[v, A₊]`. -/
theorem slot_not_isDanglingEdge_of_mem {S : Set β'} {i₀ : Fin d} {Am Ap : Set (Fin d)}
    (R : RegrowSetoids M₁ w S hw) (hru : R.ru = slotRu M₁ hw S i₀ Am)
    (hrv : R.rv = slotRv M₁ hw S i₀ Ap) (hgen : (regrowDatum R).graph.genus = M₁.graph.genus)
    (hAmC : Am ⊆ W3.wClass M₁ hw i₀) (hApC : Ap ⊆ W3.wClass M₁ hw i₀) {a p : E(T₀)}
    (ha : T₀.Inc a.val w) (haS : a.val ∈ S) (hp : T₀.Inc p.val w) (hpS : p.val ∉ S)
    {ja jp : Fin d} (hja : ja ∈ Am) (hjp : jp ∈ Ap)
    (hnda : ¬ M₁.graph.IsDanglingEdge ⟨a, Quotient.mk _ ja⟩)
    (hndp : ¬ M₁.graph.IsDanglingEdge ⟨p, Quotient.mk _ jp⟩) {i : Fin d} (hiZ : i ∈ Am ∩ Ap) :
    ¬ (regrowDatum R).graph.IsDanglingEdge ⟨regrowNewEdge S hw, Quotient.mk _ i⟩ := by
  have : Finite V((regrowDatum R).graph) := by
    have := (regrowDatum R).finite_vertexSet.to_subtype
    rw [vertexSet_graph]; infer_instance
  have hl : (regrowDatum R).graph.IsLink ⟨regrowNewEdge S hw, Quotient.mk _ i⟩
      ⟨⟨some w, some_mem_vertexSet_regrow.mpr hw⟩, Quotient.mk _ i⟩
      ⟨⟨none, by rw [vertexSet_regrow]; exact Set.mem_insert _ _⟩, Quotient.mk _ i⟩ :=
    (regrowDatum R).isLink_mk (regrow_isLink_none_some_none hw) i
  have hia : R.ru i ja := by
    rw [hru]
    exact (slot_iff_of_mem (r := w4ru M₁ hw S) (X := Am) (hAmC hiZ.1)).mpr
      ⟨hAmC hja, .inl ⟨hiZ.1, hja⟩⟩
  have hip : R.rv i jp := by
    rw [hrv]
    exact (slot_iff_of_mem (r := w4rv M₁ hw S) (X := Ap) (hApC hiZ.2)).mpr
      ⟨hApC hjp, .inl ⟨hiZ.2, hjp⟩⟩
  exact Graph.not_isDanglingEdge_of_isLink_of_inc (regrowDatum R).connected_graph hl
    (inc_regrow_some_some_self R ha haS hia) (regrowNewEdge_mk_ne_some R i _ _).symm
    (fun h ↦ hnda ((isDanglingEdge_regrowDatum_some_iff R hgen a.prop _ ja).mp h))
    (inc_regrow_some_none R hp hpS hip) (regrowNewEdge_mk_ne_some R i _ _).symm
    (fun h ↦ hndp ((isDanglingEdge_regrowDatum_some_iff R hgen p.prop _ jp).mp h))

omit [Finite E(T₀)] in
/-- Var26, §5.2 (L1340–1352): the chain of `e₁ = ⟨t₁, [i]⟩`, `i ∈ A₋ ∩ A₊`, is `{e₁}`: both of
its ends `[u, A₋]` and `[v, A₊]` are trivalent in `G̃` (`e₁` and two old non-dangling edges). -/
theorem slot_chain_subset {S : Set β'} {i₀ : Fin d} {Am Ap : Set (Fin d)}
    (R : RegrowSetoids M₁ w S hw) (hru : R.ru = slotRu M₁ hw S i₀ Am)
    (hrv : R.rv = slotRv M₁ hw S i₀ Ap) (hgen : (regrowDatum R).graph.genus = M₁.graph.genus)
    (hAmC : Am ⊆ W3.wClass M₁ hw i₀) (hApC : Ap ⊆ W3.wClass M₁ hw i₀) {a b p q : E(T₀)}
    (hab : a ≠ b) (hpq : p ≠ q) (ha : T₀.Inc a.val w) (hb : T₀.Inc b.val w)
    (hp : T₀.Inc p.val w) (hq : T₀.Inc q.val w) (haS : a.val ∈ S) (hbS : b.val ∈ S)
    (hpS : p.val ∉ S) (hqS : q.val ∉ S) {ja jb jp jq : Fin d} (hja : ja ∈ Am) (hjb : jb ∈ Am)
    (hjp : jp ∈ Ap) (hjq : jq ∈ Ap)
    (hnda : ¬ M₁.graph.IsDanglingEdge ⟨a, Quotient.mk _ ja⟩)
    (hndb : ¬ M₁.graph.IsDanglingEdge ⟨b, Quotient.mk _ jb⟩)
    (hndp : ¬ M₁.graph.IsDanglingEdge ⟨p, Quotient.mk _ jp⟩)
    (hndq : ¬ M₁.graph.IsDanglingEdge ⟨q, Quotient.mk _ jq⟩) {i : Fin d} (hiZ : i ∈ Am ∩ Ap) :
    chain (regrowDatum R).graph ⟨regrowNewEdge S hw, Quotient.mk _ i⟩ ⊆
      {⟨regrowNewEdge S hw, Quotient.mk _ i⟩} := by
  have : Finite V((regrowDatum R).graph) := by
    have := (regrowDatum R).finite_vertexSet.to_subtype
    rw [vertexSet_graph]; infer_instance
  have : Finite E((regrowDatum R).graph) := by
    have := (regrowDatum R).finite_edgeSet.to_subtype
    rw [edgeSet_graph]; infer_instance
  have : (T₀.regrow w S).Loopless := (regrowDatum R).isTree.loopless
  have hnd₁ := slot_not_isDanglingEdge_of_mem R hru hrv hgen hAmC hApC ha haS hp hpS hja hjp
    hnda hndp hiZ
  have hl : (regrowDatum R).graph.IsLink ⟨regrowNewEdge S hw, Quotient.mk _ i⟩
      ⟨⟨some w, some_mem_vertexSet_regrow.mpr hw⟩, Quotient.mk _ i⟩
      ⟨⟨none, by rw [vertexSet_regrow]; exact Set.mem_insert _ _⟩, Quotient.mk _ i⟩ :=
    (regrowDatum R).isLink_mk (regrow_isLink_none_some_none hw) i
  have hnew : ∀ (x : β') (hx : x ∈ E(T₀)) (j : Fin d),
      ¬ (regrowDatum R).graph.IsDanglingEdge
        ⟨⟨some x, (some_mem_edgeSet_regrow hw).mpr hx⟩, Quotient.mk _ j⟩ ↔
        ¬ M₁.graph.IsDanglingEdge ⟨⟨x, hx⟩, Quotient.mk _ j⟩ := fun x hx j ↦
    not_congr (isDanglingEdge_regrowDatum_some_iff R hgen hx _ j)
  have hne : ∀ (x y : E(T₀)) (j k : Fin d), x ≠ y →
      (⟨⟨some x.val, (some_mem_edgeSet_regrow hw).mpr x.prop⟩, Quotient.mk _ j⟩ :
        Σ s : E(T₀.regrow w S), Quotient ((regrowDatum R).edgeRel s)) ≠
        ⟨⟨some y.val, (some_mem_edgeSet_regrow hw).mpr y.prop⟩, Quotient.mk _ k⟩ :=
    fun x y j k hxy h ↦ hxy (Subtype.ext (Option.some_injective _
      (congrArg (fun z : Σ s : E(T₀.regrow w S), _ ↦ z.1.val) h)))
  refine chain_subset_of_forall_chainStep (fun e f hef he ↦ ?_) rfl
  rw [Set.mem_singleton_iff] at he
  subst he
  obtain ⟨x, hx2, hex, -⟩ := hef
  exfalso
  rcases (hex.mono deleteDangling_le).eq_or_eq_of_isLink hl with rfl | rfl
  · have hia : R.ru i ja := by
      rw [hru]
      exact (slot_iff_of_mem (r := w4ru M₁ hw S) (X := Am) (hAmC hiZ.1)).mpr
        ⟨hAmC hja, .inl ⟨hiZ.1, hja⟩⟩
    have hib : R.ru i jb := by
      rw [hru]
      exact (slot_iff_of_mem (r := w4ru M₁ hw S) (X := Am) (hAmC hiZ.1)).mpr
        ⟨hAmC hjb, .inl ⟨hiZ.1, hjb⟩⟩
    exact Graph.deleteDangling_degree_ne_two_of_three (regrowNewEdge_mk_ne_some R i _ _)
      (regrowNewEdge_mk_ne_some R i _ _) (hne a b ja jb hab) hl.inc_left
      (inc_regrow_some_some_self R ha haS hia) (inc_regrow_some_some_self R hb hbS hib) hnd₁
      ((hnew _ a.prop ja).mpr hnda) ((hnew _ b.prop jb).mpr hndb) hx2
  · have hip : R.rv i jp := by
      rw [hrv]
      exact (slot_iff_of_mem (r := w4rv M₁ hw S) (X := Ap) (hApC hiZ.2)).mpr
        ⟨hApC hjp, .inl ⟨hiZ.2, hjp⟩⟩
    have hiq : R.rv i jq := by
      rw [hrv]
      exact (slot_iff_of_mem (r := w4rv M₁ hw S) (X := Ap) (hApC hiZ.2)).mpr
        ⟨hApC hjq, .inl ⟨hiZ.2, hjq⟩⟩
    exact Graph.deleteDangling_degree_ne_two_of_three (regrowNewEdge_mk_ne_some R i _ _)
      (regrowNewEdge_mk_ne_some R i _ _) (hne p q jp jq hpq) hl.inc_right
      (inc_regrow_some_none R hp hpS hip) (inc_regrow_some_none R hq hqS hiq) hnd₁
      ((hnew _ p.prop jp).mpr hndp) ((hnew _ q.prop jq).mpr hndq) hx2

omit [Finite E(T₀)] in
/-- Var26, §5.2 (L1340–1352): the index of `e₁ = ⟨t₁, [i]⟩`, `i ∈ A₋ ∩ A₊`, is `|A₋ ∩ A₊|`. -/
theorem slot_edgeIndex_of_mem {S : Set β'} {i₀ : Fin d} {Am Ap : Set (Fin d)}
    (R : RegrowSetoids M₁ w S hw) (hrt : R.rt = slotRt M₁ hw S i₀ Am Ap)
    (hAmC : Am ⊆ W3.wClass M₁ hw i₀) {i : Fin d} (hiZ : i ∈ Am ∩ Ap)
    (hm : (⟨regrowNewEdge S hw, Quotient.mk _ i⟩ :
      Σ s : E(T₀.regrow w S), Quotient ((regrowDatum R).edgeRel s)) ∈
        E((regrowDatum R).graph)) :
    (regrowDatum R).edgeIndex ⟨⟨regrowNewEdge S hw, Quotient.mk _ i⟩, hm⟩ = (Am ∩ Ap).ncard := by
  rw [edgeIndex_mk]
  congr 1
  ext j
  change R.rt i j ↔ _
  rw [hrt]
  refine (slot_iff_of_mem (r := w4rt M₁ hw S) (X := Am ∩ Ap) (hAmC hiZ.1)).trans
    ⟨fun ⟨_, h⟩ ↦ h.elim (·.2) (· ▸ hiZ), fun hj ↦ ⟨hAmC hj.1, .inl ⟨hiZ, hj⟩⟩⟩

end Slot

section RegrowAddPicture

variable {M₀' : GluingDatum (T.contract {t.val}) d} {w : Quot (T.ContractLink {t.val})}
  {S : Set β} {hw : w ∈ V(T.contract {t.val})}

/-- Var26, §5: the new edges above the vertex `[w₀, i₀]` of `G₀'`, carried to the limit of a
member regrown from `M₀'` by `regrowAdd`, are classes `[t₁, k]` with `k ∼w₀ i₀` (the forward half
of `DV19.GluingDatum.mem_edgesAboveInto_regrowVia_iff`, for `regrowAdd`). -/
theorem mem_edgesAboveInto_regrowAdd [Fintype E((T.contract {t.val}).regrow w S)]
    (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (φ : M₀.Iso M₀') (R : RegrowSetoids M₀' w S hw)
    (hP : (regrowDatum R).IsPossiblyFullDim g) {i₀ : Fin d}
    (A' : V((M₀'.regrowLimit S hw).graph))
    (hA' : A'.val = ⟨(isoRegrowLimit (M₀ := M₀') (S := S) hw).tree.vertexEquiv ⟨w, hw⟩,
      Quotient.mk _ i₀⟩)
    (x : E((regrowDatum R).graph))
    (hx : x ∈ (CompatibleMember.regrowAdd L hM h hg hH φ R hP).edgesAboveInto A') :
    x.val.1 = regrowNewEdge S hw ∧ ∃ k, x.val.2 = Quotient.mk _ k ∧
      M₀'.vertexRel ⟨w, hw⟩ i₀ k := by
  obtain ⟨⟨X₀, c₀⟩, hm⟩ := A'
  obtain ⟨rfl, hc₀⟩ := Sigma.mk.inj_iff.mp hA'
  obtain rfl := eq_of_heq hc₀
  have hlim : ∀ i, Quotient.mk ((M₀'.regrowLimit S hw).vertexRel
      ((isoRegrowLimit (M₀ := M₀') (S := S) hw).tree.vertexEquiv ⟨w, hw⟩)) i =
      Quotient.mk _ i₀ → M₀'.vertexRel ⟨w, hw⟩ i₀ i := by
    intro i hi
    have := Quotient.exact hi
    change M₀'.vertexRel ((contractRegrowIso (S := S) hw).vertexEquiv
      ((contractRegrowIso (S := S) hw).symm.vertexEquiv ⟨w, hw⟩)) i i₀ at this
    rw [Graph.Iso.symm_vertexEquiv, Equiv.apply_symm_apply] at this
    exact (M₀'.vertexRel _).symm this
  obtain ⟨⟨s, b⟩, hxm⟩ := x
  obtain ⟨k, rfl⟩ := Quotient.exists_rep b
  obtain ⟨hs, ⟨⟨X, c⟩, hX⟩, hinc, hct⟩ := hx
  change s = regrowNewEdge S hw at hs
  subst hs
  refine ⟨rfl, k, rfl, ?_⟩
  obtain ⟨-, k', hk', hk'c⟩ := (regrowDatum R).graph_inc.mp hinc
  have h1 := hlim k' (hct.2 k' hk'c)
  have h2 : R.rt k' k := Quotient.exact hk'
  have h3 : M₀'.vertexRel ⟨w, hw⟩ k' k := by
    rw [← R.sup_eq]
    exact (le_sup_left : R.ru ≤ R.ru ⊔ R.rv) (R.rt_le_u h2)
  exact (M₀'.vertexRel _).trans h1 h3

end RegrowAddPicture

section Relabel

variable {α' β' : Type*} {T₀ : Graph α' β'}

/-- Var26, §5.2 (relabelling the branches at `w₀`): a permutation of the sheets that keeps the
classes of `∼w₀`, fixes the sheets outside `C = [w₀, i₀]`, and moves `E ⊆ C` onto a given
`X ⊆ C` of the same size (`DV19.exists_perm_mapsTo_sdiff`). -/
theorem exists_perm_symm_mem_iff {M₁ : GluingDatum T₀ d} {w : α'} {hw : w ∈ V(T₀)}
    {i₀ : Fin d} {E X : Set (Fin d)} (hE : E ⊆ W3.wClass M₁ hw i₀)
    (hX : X ⊆ W3.wClass M₁ hw i₀) (hcard : E.ncard = X.ncard) :
    ∃ σ : Equiv.Perm (Fin d), (∀ i, M₁.vertexRel ⟨w, hw⟩ i (σ i)) ∧
      ∀ k, σ.symm k ∈ E ↔ k ∈ X := by
  have h1 := Set.ncard_sdiff_add_ncard_of_subset hX
  obtain ⟨σ, hσC, hσo, hσE⟩ := exists_perm_mapsTo_sdiff (A := W3.wClass M₁ hw i₀)
    (B := W3.wClass M₁ hw i₀ \ X) (C := E) Set.sdiff_subset hE (by omega)
  refine ⟨σ, fun i ↦ ?_, fun k ↦ (hσE k).trans ?_⟩
  · by_cases hi : i ∈ W3.wClass M₁ hw i₀
    · exact W3.rel_of_mem_wClass hi (hσC i hi)
    · rw [hσo i hi]
  · rw [Set.sdiff_sdiff_cancel_left hX]

/-- The edge permutations of a composite of three isomorphisms fixing the edges of the tree. -/
theorem _root_.DV19.GluingDatum.Iso.trans_trans_edgePerm
    {M₀ M₁ M₂ M₃ : GluingDatum T₀ d} (ψ₁ : M₀.Iso M₁) (ψ₂ : M₁.Iso M₂)
    (ψ₃ : M₂.Iso M₃) (h₁ : ∀ s, ψ₁.tree.edgeEquiv s = s)
    (h₂ : ∀ s, ψ₂.tree.edgeEquiv s = s) (s : E(T₀)) (x : Fin d) :
    (ψ₁.trans (ψ₂.trans ψ₃)).edgePerm s x = ψ₃.edgePerm s (ψ₂.edgePerm s (ψ₁.edgePerm s x)) := by
  change ψ₃.edgePerm (ψ₂.tree.edgeEquiv (ψ₁.tree.edgeEquiv s))
    (ψ₂.edgePerm (ψ₁.tree.edgeEquiv s) (ψ₁.edgePerm s x)) = _
  rw [h₁, h₂]

/-- A composite of three isomorphisms fixing the edges of the tree fixes them. -/
theorem _root_.DV19.GluingDatum.Iso.trans_trans_tree_edgeEquiv
    {M₀ M₁ M₂ M₃ : GluingDatum T₀ d} (ψ₁ : M₀.Iso M₁) (ψ₂ : M₁.Iso M₂)
    (ψ₃ : M₂.Iso M₃) (h₁ : ∀ s, ψ₁.tree.edgeEquiv s = s)
    (h₂ : ∀ s, ψ₂.tree.edgeEquiv s = s) (h₃ : ∀ s, ψ₃.tree.edgeEquiv s = s) (s : E(T₀)) :
    (ψ₁.trans (ψ₂.trans ψ₃)).tree.edgeEquiv s = s := by
  change (ψ₁.tree.trans (ψ₂.tree.trans ψ₃.tree)).edgeEquiv s = s
  rw [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply, Graph.Iso.trans_edgeEquiv, Equiv.trans_apply,
    h₁, h₂, h₃]

/-- A composite of three isomorphisms fixing the vertices of the tree fixes them. -/
theorem _root_.DV19.GluingDatum.Iso.trans_trans_tree_vertexEquiv
    {M₀ M₁ M₂ M₃ : GluingDatum T₀ d} (ψ₁ : M₀.Iso M₁) (ψ₂ : M₁.Iso M₂)
    (ψ₃ : M₂.Iso M₃) (h₁ : ∀ y, ψ₁.tree.vertexEquiv y = y)
    (h₂ : ∀ y, ψ₂.tree.vertexEquiv y = y) (h₃ : ∀ y, ψ₃.tree.vertexEquiv y = y) (y : V(T₀)) :
    (ψ₁.trans (ψ₂.trans ψ₃)).tree.vertexEquiv y = y := by
  change (ψ₁.tree.trans (ψ₂.tree.trans ψ₃.tree)).vertexEquiv y = y
  rw [Graph.Iso.trans_vertexEquiv, Equiv.trans_apply, Graph.Iso.trans_vertexEquiv,
    Equiv.trans_apply, h₁, h₂, h₃]

end Relabel

/-- Var26, §5.2 (L1352–1460), the sizes for the relabelling: for a listed `K`,
`k_α, k_β ≤ |A₋| = k_α + k_β - 1 - K ≤ |A|`, `K ≤ |A₋|` and `k_γ, k_δ ≤ |A₊| = |A| - K`. -/
theorem relabel_sizes {k1 k2 k3' k4' k0 k3 a K : ℕ} (hsum : k1 + k2 + (k3' + k4') = 2 * a + 2)
    (hnorm : k1 + k2 ≤ k3' + k4') (h01 : k0 ≤ k1) (h02 : k0 ≤ k2) (h33 : k3' ≤ k3)
    (h43 : k4' ≤ k3) (hk3a : k3 ≤ a) (hK0 : K ≤ k0 - 1) (hK3 : K ≤ a - k3) (hk0 : 1 ≤ k0) :
    k1 ≤ k1 + k2 - 1 - K ∧ k2 ≤ k1 + k2 - 1 - K ∧ k1 + k2 - 1 - K ≤ a ∧
      K ≤ k1 + k2 - 1 - K ∧ k3' ≤ a - K ∧ k4' ≤ a - K := by
  omega

section Copy

variable {M₁ : GluingDatum (T.contract {t.val}) d}

/-- Var26, Lemma 5.1 (L1208–1214) in a copy `M₁ ≅ M₀` (through `φ` fixing the edges of the tree
and the vertices `[w₀, i]`): every class `[w₀, i]` of `M₁` has `r = 0`, and those other than the
class of `A` have DV19's facts (`DV19.GluingDatum.W4.class_facts_of_r_eq_zero`: directions above
distinct edges, `nd ∈ {0, 2, 3}`, both directions of index `|[w₀, i]|` when `nd = 2`). -/
theorem class_facts_copy (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 4)
    (hA : M₀.graph.ndDegree A.val = 4) (φ : M₀.Iso M₁) (hφe : ∀ s, φ.tree.edgeEquiv s = s)
    (hφw : ∀ i, φ.graphVertex ⟨contractVertex {t.val} u, Quotient.mk _ i⟩ =
      ⟨contractVertex {t.val} u, Quotient.mk _ i⟩)
    {i₀ : Fin d} (hA₀ : A.val = ⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩) (i : Fin d) :
    M₁.toDTMorphism.r ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩, M₁.mem_vertexSet_graph _⟩ =
      0 ∧
    (¬ M₁.vertexRel (contractVertex {t.val} u) i₀ i →
      Set.InjOn M₁.toDTMorphism.edgeMap (M₁.graph.ndEdges
        (⟨contractVertex {t.val} u, Quotient.mk _ i⟩ :
          Σ x : V(T.contract {t.val}), Quotient (M₁.vertexRel x))) ∧
      M₁.graph.ndDegree (⟨contractVertex {t.val} u, Quotient.mk _ i⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₁.vertexRel x)) ≠ 1 ∧
      M₁.graph.ndDegree (⟨contractVertex {t.val} u, Quotient.mk _ i⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₁.vertexRel x)) ≤ 3 ∧
      (M₁.graph.ndDegree (⟨contractVertex {t.val} u, Quotient.mk _ i⟩ :
          Σ x : V(T.contract {t.val}), Quotient (M₁.vertexRel x)) = 2 →
        ∀ e ∈ M₁.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i⟩ :
          Σ x : V(T.contract {t.val}), Quotient (M₁.vertexRel x)),
          M₁.edgeIndex e = M₁.vertexIndex
            ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩, M₁.mem_vertexSet_graph _⟩)) := by
  classical
  have : Finite V(T.contract {t.val}) := M₀.finite_vertexSet.to_subtype
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  obtain ⟨A', -, -, hA'r, hA'B⟩ := h.nontrivalent_vertex huv hM hg hH
  obtain rfl : A = A' := by
    by_contra hne
    have := (hA'B A hne).1
    omega
  rw [hw] at hA'r
  set B₀ : V(M₀.graph) :=
    ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ with hB₀
  set B₁ : V(M₁.graph) :=
    ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩, M₁.mem_vertexSet_graph _⟩ with hB₁
  have hB : φ.toGraphIso.vertexEquiv B₀ = B₁ :=
    Subtype.ext ((Iso.toGraphIso_vertexEquiv_apply φ B₀).trans (hφw i))
  have hrB : M₀.toDTMorphism.r B₀ = 0 := by
    by_cases hBA : B₀ = A
    · rw [hBA]
      push_cast at hA'r
      omega
    · exact (hA'B B₀ hBA).2 rfl
  refine ⟨by rw [← hB, φ.r_toGraphIso]; exact hrB, fun hi ↦ ?_⟩
  have hBA : B₀ ≠ A := by
    intro hBA
    apply hi
    have h2 : B₁.val = ⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ := by
      rw [← hB, hBA, Iso.toGraphIso_vertexEquiv_apply, hA₀, hφw]
    exact (M₁.vertexRel _).symm (Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp h2).2))
  have hnd₃ : M₀.graph.ndDegree B₀.val ∈ ({0, 2, 3} : Set ℕ) := by
    have h3 := (hA'B B₀ hBA).1
    by_cases hd : M₀.graph.IsDanglingVertex B₀.val
    · rw [ndDegree_eq_zero_of_isDanglingVertex hd]
      simp
    · have := two_le_ndDegree_of_not_isDanglingVertex M₀.connected_graph B₀.prop hd
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
  obtain ⟨hinj, hn1, hn3, hidx⟩ := W4.class_facts_of_r_eq_zero h hM hg B₀ hnd₃ hrB
  have hnde : M₁.graph.ndEdges B₁.val = φ.toGraphIso.edgeEquiv '' M₀.graph.ndEdges B₀.val := by
    rw [← hB]
    exact φ.ndEdges_vertexEquiv B₀
  have hmap : ∀ x : E(M₀.graph), M₁.toDTMorphism.edgeMap (φ.toGraphIso.edgeEquiv x) =
      M₀.toDTMorphism.edgeMap x := by
    rintro ⟨⟨s, c⟩, hx⟩
    obtain ⟨j, rfl⟩ := Quotient.exists_rep c
    have := (Iso.toGraphIso_edgeEquiv_apply φ ⟨⟨s, Quotient.mk _ j⟩, hx⟩).trans
      (φ.graphEdge_mk_of_eq (hφe s) j)
    exact congrArg (fun y : Σ s : E(T.contract {t.val}), Quotient (M₁.edgeRel s) ↦ y.1) this
  have hcard : M₁.graph.ndDegree B₁.val = M₀.graph.ndDegree B₀.val := by
    rw [ndDegree_eq_ncard_ndEdges, ndDegree_eq_ncard_ndEdges, hnde,
      Set.ncard_image_of_injective _ φ.toGraphIso.edgeEquiv.injective]
  refine ⟨?_, hcard ▸ hn1, hcard ▸ hn3, fun h2 x hx ↦ ?_⟩
  · intro x hx y hy hxy
    change x ∈ M₁.graph.ndEdges B₁.val at hx
    change y ∈ M₁.graph.ndEdges B₁.val at hy
    rw [hnde] at hx hy
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    rw [hmap, hmap] at hxy
    rw [hinj hx hy hxy]
  · change x ∈ M₁.graph.ndEdges B₁.val at hx
    rw [hnde] at hx
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    rw [φ.edgeIndex_toGraphIso, ← hB, φ.vertexIndex_toGraphIso]
    exact hidx (hcard ▸ h2) x₀ hx₀

/-- Var26, §5.2 (L1338–1462), E row, built in a copy `M₁ ≅ M₀` (through `φ` fixing the tree and
the vertices `[w₀, i]`) in which the classes `E_i` of the `e i` lie in `A₋` for `i ∈ p` and in
`A₊` otherwise, with `|A₋| = k_α + k_β - 1 - K`, `|A₊| = |A| - K` and `A₋ ∪ A₊ = A`. The member
is regrown from `M₁` with the slot `slotRegrowSetoids` at `A`; its picture at `A` is
`DV19.GluingDatum.V4.picture e p K λ(h₁)`. -/
theorem exists_member_of_copy (L : M.Labelling m m) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 4)
    (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val)
    (he : Monotone fun i ↦ M₀.edgeIndex (e i).val) (h₁ : E(combinatorialType M.graph))
    (hh₁ : h₁.val ⊆ M.edgesAbove t) {p : Finset (Fin 4)} {K : ℕ}
    (hpK : (p, K) ∈ listed (fun i ↦ M₀.edgeIndex (e i).val) (M₀.vertexIndex A))
    {M₁ : GluingDatum (T.contract {t.val}) d} (φ : M₀.Iso M₁)
    (hφe : ∀ s, φ.tree.edgeEquiv s = s) (hφv : ∀ y, φ.tree.vertexEquiv y = y)
    (hφw : ∀ i, φ.graphVertex ⟨contractVertex {t.val} u, Quotient.mk _ i⟩ =
      ⟨contractVertex {t.val} u, Quotient.mk _ i⟩)
    {i₀ : Fin d} (hA₀ : A.val = ⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩)
    {Am Ap : Set (Fin d)} (hAmC : Am ⊆ W3.wClass M₁ (contractVertex {t.val} u).prop i₀)
    (hApC : Ap ⊆ W3.wClass M₁ (contractVertex {t.val} u).prop i₀)
    (hcov : ∀ j ∈ W3.wClass M₁ (contractVertex {t.val} u).prop i₀, j ∈ Am ∨ j ∈ Ap)
    (hEm : ∀ i ∈ p, ∀ k, φ.graphEdge (e i).val.val = ⟨(e i).val.val.1, Quotient.mk _ k⟩ →
      k ∈ Am)
    (hEp : ∀ i ∉ p, ∀ k, φ.graphEdge (e i).val.val = ⟨(e i).val.val.1, Quotient.mk _ k⟩ →
      k ∈ Ap)
    (hAm : Am.ncard = (∑ i ∈ p, M₀.edgeIndex (e i).val) - 1 - K)
    (hAp : Ap.ncard = M₀.vertexIndex A - K) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit), N.datum.InPStar g M₀ ∧
      CompatibleVia L N.labelling f ∧ ∃ x : V(N.tree), N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ W4.edgesAt t u = (fun i ↦ (e i).val.val.1) '' ↑p ∧
        N.HasPictureVia f A (picture e p K (L.source h₁)) := by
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
  have hcmM := hM.isChangeMinimal
  have hch₀ : M₀.toDTMorphism.change (contractVertex {t.val} u) = 0 := by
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
  have hch₁ : M₁.toDTMorphism.change ⟨w, hwV⟩ = 0 := by
    have h1 := φ.change_vertexEquiv (contractVertex {t.val} u)
    rw [hφv] at h1
    exact h1.trans hch₀
  have hF := class_facts_copy huv hM h hg hH hw hA φ hφe hφw hA₀
  have hr0 : ∀ i : Fin d,
      M₁.toDTMorphism.r ⟨⟨⟨w, hwV⟩, Quotient.mk _ i⟩, M₁.mem_vertexSet_graph _⟩ = 0 :=
    fun i ↦ (hF i).1
  obtain ⟨hAW, -⟩ := vertexMap_eq_and_r_eq huv hM h hg hH hw hA
  -- the vertex `A` and its four edges in the copy
  set A₁ : V(M₁.graph) := φ.toGraphIso.vertexEquiv A with hA₁
  have hA₁v : A₁.val = ⟨⟨w, hwV⟩, Quotient.mk _ i₀⟩ := by
    rw [hA₁, Iso.toGraphIso_vertexEquiv_apply, hA₀, hφw]
  have hnd₁ : M₁.graph.ndEdges A₁.val = φ.toGraphIso.edgeEquiv '' M₀.graph.ndEdges A.val :=
    φ.ndEdges_vertexEquiv A
  have hjex : ∀ i, ∃ j, φ.graphEdge (e i).val.val = ⟨(e i).val.val.1, Quotient.mk _ j⟩ := by
    intro i
    obtain ⟨j, hj⟩ := Quotient.exists_rep (e i).val.val.2
    have he' : (e i).val.val = ⟨(e i).val.val.1, Quotient.mk _ j⟩ := by rw [hj]
    exact ⟨φ.edgePerm _ j, (congrArg φ.graphEdge he').trans (φ.graphEdge_mk_of_eq (hφe _) j)⟩
  choose jj hjj using hjex
  set s : Fin 4 → E(T.contract {t.val}) := fun i ↦ (e i).val.val.1 with hsdef
  have hsinj : Function.Injective s := injective_edge huv hM h hg hH hw hA e
  have hsw : ∀ i, (T.contract {t.val}).Inc (s i).val w := fun i ↦ by
    have := M₀.toDTMorphism.map_inc (x := A) (e i).prop.1
    rw [hAW] at this
    exact this
  have hsall : ∀ x : E(T.contract {t.val}), (T.contract {t.val}).Inc x.val w → ∃ i, s i = x :=
    fun x hx ↦ exists_eq_of_mem_edgesAt huv hM h hg hH hw hA e hx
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
  have hdj : ∀ i, ∀ k ∈ C, ¬ M₁.edgeRel (s i) (jj i) k →
      M₁.graph.IsDanglingEdge ⟨s i, Quotient.mk _ k⟩ := by
    intro i k hk hnr
    by_contra hnd
    have hmem : (⟨⟨s i, Quotient.mk _ k⟩, M₁.mem_edgeSet_graph' _⟩ : E(M₁.graph)) ∈
        M₁.graph.ndEdges A₁.val := by
      refine ⟨?_, hnd⟩
      rw [hA₁v]
      exact W3.graph_inc_of_mem_wClass (hsw i) hk
    rw [hnd₁] at hmem
    obtain ⟨x, hx, hxe⟩ := hmem
    obtain ⟨l, hl⟩ := e.surjective ⟨x, hx⟩
    obtain rfl : x = (e l).val := by rw [hl]
    have h2 := congrArg Subtype.val hxe
    rw [hφei] at h2
    obtain ⟨h3, h4⟩ := Sigma.mk.inj_iff.mp h2
    obtain rfl := hsinj h3
    exact hnr (Quotient.exact (eq_of_heq h4))
  have hkk : ∀ i, {k | M₁.edgeRel (s i) (jj i) k}.ncard = M₀.edgeIndex (e i).val := fun i ↦ by
    rw [← φ.edgeIndex_toGraphIso, show φ.toGraphIso.edgeEquiv (e i).val =
      ⟨⟨s i, Quotient.mk _ (jj i)⟩, M₁.mem_edgeSet_graph' _⟩ from Subtype.ext (hφei i),
      edgeIndex_mk]
  have hCa : C.ncard = M₀.vertexIndex A := by
    rw [← φ.vertexIndex_toGraphIso, show φ.toGraphIso.vertexEquiv A =
      ⟨⟨⟨w, hwV⟩, Quotient.mk _ i₀⟩, M₁.mem_vertexSet_graph _⟩ from Subtype.ext hA₁v,
      vertexIndex_mk]
    rfl
  have hpos : ∀ i, ∀ k, M₁.edgeRel (s i) (jj i) k → (i ∈ p → k ∈ Am) ∧ (i ∉ p → k ∈ Ap) :=
    fun i k hk ↦ by
      have h' : φ.graphEdge (e i).val.val = ⟨(e i).val.val.1, Quotient.mk _ k⟩ :=
        (hjj i).trans (congrArg (Sigma.mk _) (Quotient.sound hk))
      exact ⟨fun hi ↦ hEm i hi k h', fun hi ↦ hEp i hi k h'⟩
  -- gluing inside a class: only on the class `E_i`
  have hglue : ∀ l, ∀ i j, i ∈ C → M₁.edgeRel (s l) i j →
      (M₁.edgeRel (s l) (jj l) i ∧ M₁.edgeRel (s l) (jj l) j) ∨ i = j := by
    intro l i j hi hij
    rcases hdang (s l) (hsw l) i j hij with h' | h'
    · exact .inr h'
    · have hli : M₁.edgeRel (s l) (jj l) i := by
        by_contra hn
        exact h' (hdj l i hi hn)
      exact .inl ⟨hli, (M₁.edgeRel _).trans hli hij⟩
  -- the data `(p, K)`, `p = {i₁, i₂}`, `pᶜ = {i₃, i₄}`
  have hsum := sum_edgeIndex_eq huv hM h hg hH hw hA e
  have hkpos : ∀ i, 1 ≤ M₀.edgeIndex (e i).val := fun i ↦ M₀.edgeIndex_pos _
  have hm0 : ∀ i, M₀.edgeIndex (e 0).val ≤ M₀.edgeIndex (e i).val := fun i ↦ he (Fin.zero_le i)
  simp only [listed, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_range] at hpK
  obtain ⟨hK, hp2, hnorm⟩ := hpK
  have hK' := le_min_iff.mp (Nat.lt_succ_iff.mp hK)
  obtain ⟨i₁, i₂, h12, rfl⟩ := Finset.card_eq_two.mp hp2
  have hc2 : ({i₁, i₂}ᶜ : Finset (Fin 4)).card = 2 := by rw [Finset.card_compl, hp2]; rfl
  obtain ⟨i₃, i₄, h34, hcpl⟩ := Finset.card_eq_two.mp hc2
  have hmem : ∀ i, i ∉ ({i₁, i₂} : Finset (Fin 4)) ↔ i = i₃ ∨ i = i₄ := fun i ↦ by
    rw [← Finset.mem_compl, hcpl, Finset.mem_insert, Finset.mem_singleton]
  have hi₁ : i₁ ∈ ({i₁, i₂} : Finset (Fin 4)) := Finset.mem_insert_self _ _
  have hi₂ : i₂ ∈ ({i₁, i₂} : Finset (Fin 4)) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hi₃ : i₃ ∉ ({i₁, i₂} : Finset (Fin 4)) := (hmem i₃).mpr (.inl rfl)
  have hi₄ : i₄ ∉ ({i₁, i₂} : Finset (Fin 4)) := (hmem i₄).mpr (.inr rfl)
  have h13 : i₁ ≠ i₃ := fun h' ↦ hi₃ (h' ▸ hi₁)
  have h14 : i₁ ≠ i₄ := fun h' ↦ hi₄ (h' ▸ hi₁)
  have h23 : i₂ ≠ i₃ := fun h' ↦ hi₃ (h' ▸ hi₂)
  have h24 : i₂ ≠ i₄ := fun h' ↦ hi₄ (h' ▸ hi₂)
  have hall : ∀ i, i = i₁ ∨ i = i₂ ∨ i = i₃ ∨ i = i₄ := fun i ↦ by
    by_cases hi : i ∈ ({i₁, i₂} : Finset (Fin 4))
    · rcases Finset.mem_insert.mp hi with h' | h'
      · exact .inl h'
      · exact .inr (.inl (Finset.mem_singleton.mp h'))
    · rcases (hmem i).mp hi with h' | h'
      · exact .inr (.inr (.inl h'))
      · exact .inr (.inr (.inr h'))
  have ne12 : s i₁ ≠ s i₂ := hsinj.ne h12
  have ne13 : s i₁ ≠ s i₃ := hsinj.ne h13
  have ne14 : s i₁ ≠ s i₄ := hsinj.ne h14
  have ne23 : s i₂ ≠ s i₃ := hsinj.ne h23
  have ne24 : s i₂ ≠ s i₄ := hsinj.ne h24
  have ne34 : s i₃ ≠ s i₄ := hsinj.ne h34
  have hinc4 : ∀ x : E(T.contract {t.val}), (T.contract {t.val}).Inc x.val w →
      x = s i₁ ∨ x = s i₂ ∨ x = s i₃ ∨ x = s i₄ := fun x hx ↦ by
    obtain ⟨i, rfl⟩ := hsall x hx
    rcases hall i with rfl | rfl | rfl | rfl
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (.inl rfl)), .inr (.inr (.inr rfl))]
  -- the side `S = {s i₁, s i₂}`
  set S : Set β := {(s i₁).val, (s i₂).val} with hSdef
  have hS : ∀ x : E(T.contract {t.val}), (T.contract {t.val}).Inc x.val w →
      (x.val ∈ S ↔ x = s i₁ ∨ x = s i₂) := fun x _ ↦ by
    simp only [hSdef, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
  have hSc : ∀ x : E(T.contract {t.val}), (T.contract {t.val}).Inc x.val w →
      (x.val ∈ Sᶜ ↔ x = s i₃ ∨ x = s i₄) := fun x hx ↦ by
    rw [Set.mem_compl_iff, hS x hx]
    rcases hinc4 x hx with rfl | rfl | rfl | rfl
    · exact iff_of_false (fun h' ↦ h' (.inl rfl)) (by rintro (h' | h'); exacts [ne13 h', ne14 h'])
    · exact iff_of_false (fun h' ↦ h' (.inr rfl)) (by rintro (h' | h'); exacts [ne23 h', ne24 h'])
    · exact iff_of_true (by rintro (h' | h'); exacts [ne13 h'.symm, ne23 h'.symm]) (.inl rfl)
    · exact iff_of_true (by rintro (h' | h'); exacts [ne14 h'.symm, ne24 h'.symm]) (.inr rfl)
  have hincS : S ⊆ (T.contract {t.val}).incidenceSet w := by
    rintro x (rfl | rfl)
    exacts [hsw i₁, hsw i₂]
  have hS2 : S.ncard = 2 := Set.ncard_pair fun h' ↦ ne12 (Subtype.ext h')
  have hI4 : ((T.contract {t.val}).incidenceSet w).ncard = 4 := by
    rw [← hw, degree_eq_incidenceCount, incidenceCount_def]
  have hdegu : ((T.contract {t.val}).regrow w S).degree (some w) = 3 := by
    rw [degree_regrow_some_self hwV, Set.inter_eq_left.mpr hincS, hS2]
  have hdegv : ((T.contract {t.val}).regrow w S).degree none = 3 := by
    rw [degree_regrow_none hwV, Set.ncard_sdiff hincS, hI4, hS2]
  -- (K3) at the classes `[w₀, i]`
  have hset : {x : E(T.contract {t.val}) | (T.contract {t.val}).Inc x.val w} =
      {s i₁, s i₂, s i₃, s i₄} := Set.ext fun x ↦ ⟨fun hx ↦ by
        rcases hinc4 x hx with rfl | rfl | rfl | rfl
        exacts [Set.mem_insert _ _, Set.mem_insert_of_mem _ (Set.mem_insert _ _),
          Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)),
          Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))],
      fun hx ↦ by
        rcases hx with rfl | rfl | rfl | rfl
        exacts [hsw i₁, hsw i₂, hsw i₃, hsw i₄]⟩
  have hK3 : ∀ i : Fin d,
      (Quotient.mk (M₁.edgeRel (s i₁)) '' {j | M₁.vertexRel ⟨w, hwV⟩ i j}).ncard +
      (Quotient.mk (M₁.edgeRel (s i₂)) '' {j | M₁.vertexRel ⟨w, hwV⟩ i j}).ncard +
      (Quotient.mk (M₁.edgeRel (s i₃)) '' {j | M₁.vertexRel ⟨w, hwV⟩ i j}).ncard +
      (Quotient.mk (M₁.edgeRel (s i₄)) '' {j | M₁.vertexRel ⟨w, hwV⟩ i j}).ncard =
      2 * {j | M₁.vertexRel ⟨w, hwV⟩ i j}.ncard + 2 := fun i ↦ by
    have h4 := sum_ncard_classes_eq_of_r_eq_zero (hw := hwV) hw i (hr0 i)
    have hs4 : (∑ᶠ (x : E(T.contract {t.val})) (_ : (T.contract {t.val}).Inc x.val w),
        (Quotient.mk (M₁.edgeRel x) '' {j | M₁.vertexRel ⟨w, hwV⟩ i j}).ncard) =
        ∑ᶠ x ∈ ({s i₁, s i₂, s i₃, s i₄} : Set E(T.contract {t.val})),
          (Quotient.mk (M₁.edgeRel x) '' {j | M₁.vertexRel ⟨w, hwV⟩ i j}).ncard := by
      rw [← hset]; rfl
    rw [hs4, finsum_mem_insert _ (by rintro (h' | h' | h'); exacts [ne12 h', ne13 h', ne14 h'])
      (Set.toFinite _), finsum_mem_insert _ (by rintro (h' | h'); exacts [ne23 h', ne24 h'])
      (Set.toFinite _), finsum_mem_pair ne34] at h4
    omega
  -- the slot at `A`
  have hU : ∀ x : E(T.contract {t.val}), (T.contract {t.val}).Inc x.val w → x.val ∈ S →
      ∀ i j, i ∈ C → M₁.edgeRel x i j → (i ∈ Am ∧ j ∈ Am) ∨ i = j := by
    intro x hx hxS i j hi hij
    obtain ⟨l, hl, rfl⟩ : ∃ l ∈ ({i₁, i₂} : Finset (Fin 4)), s l = x := by
      rcases (hS x hx).mp hxS with rfl | rfl
      exacts [⟨i₁, hi₁, rfl⟩, ⟨i₂, hi₂, rfl⟩]
    rcases hglue l i j hi hij with ⟨h1, h2⟩ | h'
    · exact .inl ⟨(hpos l i h1).1 hl, (hpos l j h2).1 hl⟩
    · exact .inr h'
  have hV : ∀ x : E(T.contract {t.val}), (T.contract {t.val}).Inc x.val w → x.val ∉ S →
      ∀ i j, i ∈ C → M₁.edgeRel x i j → (i ∈ Ap ∧ j ∈ Ap) ∨ i = j := by
    intro x hx hxS i j hi hij
    obtain ⟨l, hl, rfl⟩ : ∃ l ∉ ({i₁, i₂} : Finset (Fin 4)), s l = x := by
      rcases (hSc x hx).mp hxS with rfl | rfl
      exacts [⟨i₃, hi₃, rfl⟩, ⟨i₄, hi₄, rfl⟩]
    rcases hglue l i j hi hij with ⟨h1, h2⟩ | h'
    · exact .inl ⟨(hpos l i h1).2 hl, (hpos l j h2).2 hl⟩
    · exact .inr h'
  have hdU : ∀ x : E(T.contract {t.val}), (T.contract {t.val}).Inc x.val w → x.val ∈ S →
      ∀ k ∈ C, k ∉ Am → M₁.graph.IsDanglingEdge ⟨x, Quotient.mk _ k⟩ := by
    intro x hx hxS k hk hkA
    obtain ⟨l, hl, rfl⟩ : ∃ l ∈ ({i₁, i₂} : Finset (Fin 4)), s l = x := by
      rcases (hS x hx).mp hxS with rfl | rfl
      exacts [⟨i₁, hi₁, rfl⟩, ⟨i₂, hi₂, rfl⟩]
    exact hdj l k hk fun h' ↦ hkA ((hpos l k h').1 hl)
  have hdV : ∀ x : E(T.contract {t.val}), (T.contract {t.val}).Inc x.val w → x.val ∉ S →
      ∀ k ∈ C, k ∉ Ap → M₁.graph.IsDanglingEdge ⟨x, Quotient.mk _ k⟩ := by
    intro x hx hxS k hk hkA
    obtain ⟨l, hl, rfl⟩ : ∃ l ∉ ({i₁, i₂} : Finset (Fin 4)), s l = x := by
      rcases (hSc x hx).mp hxS with rfl | rfl
      exacts [⟨i₃, hi₃, rfl⟩, ⟨i₄, hi₄, rfl⟩]
    exact hdj l k hk fun h' ↦ hkA ((hpos l k h').2 hl)
  -- sizes
  have hP2 : ∑ i ∈ ({i₁, i₂} : Finset (Fin 4)), M₀.edgeIndex (e i).val =
      M₀.edgeIndex (e i₁).val + M₀.edgeIndex (e i₂).val := Finset.sum_pair h12
  have hPc : ∑ i ∈ ({i₁, i₂} : Finset (Fin 4))ᶜ, M₀.edgeIndex (e i).val =
      M₀.edgeIndex (e i₃).val + M₀.edgeIndex (e i₄).val := by rw [hcpl, Finset.sum_pair h34]
  have hsum4 := Finset.sum_add_sum_compl ({i₁, i₂} : Finset (Fin 4))
    (fun i ↦ M₀.edgeIndex (e i).val)
  rw [hP2, hPc, hsum] at hsum4
  rw [hP2] at hAm
  have hunion : Am ∪ Ap = C :=
    Set.Subset.antisymm (Set.union_subset hAmC hApC) fun j hj ↦ hcov j hj
  have hIE := Set.ncard_union_add_ncard_inter Am Ap
  rw [hunion, hCa] at hIE
  obtain ⟨hZ1, hszm, hszp, hZsz⟩ := sizes_of_listed hsum4 (hm0 i₁) (hm0 i₂) (hkpos 0) hK'.1 hK'.2
    hAm hAp hIE
  have hZ : (Am ∩ Ap).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  rw [← hkk i₁, ← hkk i₂] at hszm
  rw [← hkk i₃, ← hkk i₄] at hszp
  have hja : jj i₁ ∈ Am := (hpos i₁ (jj i₁) ((M₁.edgeRel _).refl _)).1 hi₁
  have hjb : jj i₂ ∈ Am := (hpos i₂ (jj i₂) ((M₁.edgeRel _).refl _)).1 hi₂
  have hjc : jj i₃ ∈ Ap := (hpos i₃ (jj i₃) ((M₁.edgeRel _).refl _)).2 hi₃
  have hjd : jj i₄ ∈ Ap := (hpos i₄ (jj i₄) ((M₁.edgeRel _).refl _)).2 hi₄
  have haS : (s i₁).val ∈ S := Set.mem_insert _ _
  have hbS : (s i₂).val ∈ S := Set.mem_insert_of_mem _ rfl
  have hcS : (s i₃).val ∉ S := (hSc (s i₃) (hsw i₃)).mpr (.inl rfl)
  have hdS : (s i₄).val ∉ S := (hSc (s i₄) (hsw i₄)).mpr (.inr rfl)
  -- the member
  set R := slotRegrowSetoids hwV S i₀ Am Ap (w4_hcover hdng₁ hr0 S) hAmC hApC hcov hZ hU hV
    (fun i ↦ by
      by_cases hi : i ∈ C
      · exact slot_rh_u_of_mem hdng₁ ne12 (hsw i₁) (hsw i₂) hS hdegu hAmC hZ
          (fun k hk ↦ (hpos i₁ k hk).1 hi₁) (fun k hk ↦ (hpos i₂ k hk).1 hi₂)
          (fun k hk hn ↦ hdj i₁ k (hAmC hk) hn) (fun k hk hn ↦ hdj i₂ k (hAmC hk) hn) hszm hi
      · obtain ⟨hinj, -, hn3, hidx⟩ := (hF i).2 hi
        exact slot_rh_u_of_not_mem hdang ne12 ne34 ne13 ne14 ne23 ne24 hinc4 hS hSc (hsw i₁)
          (hsw i₂) (hsw i₃) (hsw i₄) hdegu hi hinj (by rw [← ndDegree_eq_ncard_ndEdges]; exact hn3)
          (fun h2 ↦ hidx (by rw [ndDegree_eq_ncard_ndEdges]; exact h2)) (hK3 i))
    (fun i ↦ by
      by_cases hi : i ∈ C
      · exact slot_rh_v_of_mem hdng₁ ne34 (hsw i₃) (hsw i₄) hSc hdegv hApC hZ
          (fun k hk ↦ (hpos i₃ k hk).2 hi₃) (fun k hk ↦ (hpos i₄ k hk).2 hi₄)
          (fun k hk hn ↦ hdj i₃ k (hApC hk) hn) (fun k hk hn ↦ hdj i₄ k (hApC hk) hn) hszp hi
      · obtain ⟨hinj, -, hn3, hidx⟩ := (hF i).2 hi
        exact slot_rh_v_of_not_mem hdang ne12 ne34 ne13 ne14 ne23 ne24 hinc4 hS hSc (hsw i₁)
          (hsw i₂) (hsw i₃) (hsw i₄) hdegv hi hinj (by rw [← ndDegree_eq_ncard_ndEdges]; exact hn3)
          (fun h2 ↦ hidx (by rw [ndDegree_eq_ncard_ndEdges]; exact h2)) (hK3 i)) with hRdef
  have : Fintype E((T.contract {t.val}).regrow w S) :=
    @Fintype.ofFinite _ (finite_edgeSet_regrow (S := S) M₁ hwV).to_subtype
  have hgen' : (regrowDatum R).graph.genus = M₁.graph.genus :=
    genus_regrowDatum R (slot_card_quotient hdng₁ S i₀ hAmC hApC hcov hZ hr0)
  have hgen : (regrowDatum R).graph.genus = g :=
    hgen'.trans (φ.toGraphIso.genus_eq.trans (hg.trans hPM.2.1))
  have hcm : (regrowDatum R).toDTMorphism.IsChangeMinimal :=
    isChangeMinimal_regrowDatum_of_le R hcm₁ hgen' (cu := 0) (cv := 0)
      (by rw [hch₁]; norm_num) (by rw [hdegu]; norm_num) (by rw [hdegv]; norm_num)
      (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ (regrowDatum R).toDTMorphism.r_nonneg _)
      (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ (regrowDatum R).toDTMorphism.r_nonneg _)
  -- the new edges away from `A`
  have newE : ∀ i ∉ C,
      (¬ (regrowDatum R).graph.IsDanglingEdge ⟨regrowNewEdge S hwV, Quotient.mk _ i⟩ ∧
        ∃ x ∈ chain (regrowDatum R).graph ⟨regrowNewEdge S hwV, Quotient.mk _ i⟩,
          x.1 ≠ regrowNewEdge S hwV) ∨
      ((∀ k, R.rt i k → k = i) ∧
        (regrowDatum R).graph.IsDanglingEdge ⟨regrowNewEdge S hwV, Quotient.mk _ i⟩) := by
    intro i hi
    obtain ⟨hinj, hn1, hn3, hidx⟩ := (hF i).2 hi
    have hru : ∀ k, R.ru i k ↔ sideRel M₁ hwV S i k := fun k ↦
      slot_iff_of_not_mem (sideRel_le hwV S) hi
    have hrv : ∀ k, R.rv i k ↔ sideRel M₁ hwV Sᶜ i k := fun k ↦
      slot_iff_of_not_mem (sideRel_le hwV Sᶜ) hi
    have hrt : ∀ k, R.rt i k ↔ R.ru i k ∧ R.rv i k := fun k ↦
      (slot_iff_of_not_mem (w4rt_le S) hi).trans
        (Setoid.inf_iff_and.trans (and_congr (hru k).symm (hrv k).symm))
    exact slot_newEdge_of_rel hdang ne12 ne34 ne13 ne14 ne23 ne24 hS hSc (hsw i₁) (hsw i₂)
      (hsw i₃) (hsw i₄) R hgen' i hinj hn1 hn3 hidx hru hrv hrt
  -- dangling-no-glue
  have hsing : ∀ (r : Setoid (Fin d)) (X : Set (Fin d)) (i : Fin d), i ∈ C → i ∉ X →
      2 ≤ {j | splitSetoid r C (collapse X) i j}.ncard → False := by
    intro r X i hi hiX h2
    have hsub : {j | splitSetoid r C (collapse X) i j} ⊆ {i} := fun j hj ↦ by
      obtain ⟨-, ⟨h', -⟩ | h'⟩ := (slot_iff_of_mem hi).mp hj
      · exact absurd h' hiX
      · exact h'.symm
    have := Set.ncard_le_ncard hsub (Set.finite_singleton i)
    rw [Set.ncard_singleton] at this
    omega
  have hdng : (regrowDatum R).toDTMorphism.DanglingNoGlue := by
    refine danglingNoGlue_regrowDatum_of_two_le R hdng₁ hgen' (fun i h2 ↦ ?_) (fun i h2 ↦ ?_)
      (fun i h2 ↦ ?_)
    · by_cases hi : i ∈ C
      · have him : i ∈ Am := by
          by_contra him
          exact hsing _ _ i hi him h2
        exact not_isDanglingVertex_regrow_some_self R hgen'
          ((slot_iff_of_mem (r := w4ru M₁ hwV S) (X := Am) hi).mpr ⟨hAmC hja, .inl ⟨him, hja⟩⟩)
          (hsw i₁) haS (hndj i₁)
      · obtain ⟨hinj, -⟩ := (hF i).2 hi
        have hD : {j | R.ru i j} = {j | sideRel M₁ hwV S i j} :=
          Set.ext fun j ↦ slot_iff_of_not_mem (sideRel_le hwV S) hi
        rw [hD] at h2
        obtain ⟨x, hx, hxS, j, hij, hnd⟩ := w4_exists_dir_of_two_le hdang ne12 hS (hsw i₁)
          (hsw i₂) i hinj h2
        exact not_isDanglingVertex_regrow_some_self R hgen'
          ((slot_iff_of_not_mem (sideRel_le hwV S) hi).mpr hij) hx hxS hnd
    · by_cases hi : i ∈ C
      · have hip : i ∈ Ap := by
          by_contra hip
          exact hsing _ _ i hi hip h2
        exact not_isDanglingVertex_regrow_none R hgen'
          ((slot_iff_of_mem (r := w4rv M₁ hwV S) (X := Ap) hi).mpr ⟨hApC hjc, .inl ⟨hip, hjc⟩⟩)
          (hsw i₃) hcS (hndj i₃)
      · obtain ⟨hinj, -⟩ := (hF i).2 hi
        have hD : {j | R.rv i j} = {j | sideRel M₁ hwV Sᶜ i j} :=
          Set.ext fun j ↦ slot_iff_of_not_mem (sideRel_le hwV Sᶜ) hi
        rw [hD] at h2
        obtain ⟨x, hx, hxS, j, hij, hnd⟩ := w4_exists_dir_of_two_le hdang ne34 hSc (hsw i₃)
          (hsw i₄) i hinj h2
        exact not_isDanglingVertex_regrow_none R hgen'
          ((slot_iff_of_not_mem (sideRel_le hwV Sᶜ) hi).mpr hij) hx hxS hnd
    · by_cases hi : i ∈ C
      · have hiZ : i ∈ Am ∩ Ap := by
          by_contra hiZ
          exact hsing _ _ i hi hiZ h2
        exact slot_not_isDanglingEdge_of_mem R rfl rfl hgen' hAmC hApC (hsw i₁) haS (hsw i₃) hcS
          hja hjc (hndj i₁) (hndj i₃) hiZ
      · rcases newE i hi with ⟨hnd, -⟩ | ⟨hs, -⟩
        · exact hnd
        · exfalso
          have := Set.ncard_le_ncard (show {j | R.rt i j} ⊆ {i} from fun k hk ↦ hs k hk)
            (Set.toFinite _)
          rw [Set.ncard_singleton] at this
          omega
  have hnr := DTMorphism.IsChangeMinimal.noReturn _ (regrowDatum R).connected_graph hcm hdng
  -- exactly one edge of `H` above `t₁`: the chain `{e₁}`
  obtain ⟨z₀, hz₀⟩ := hZ
  have hnd₁ := slot_not_isDanglingEdge_of_mem R rfl rfl hgen' hAmC hApC (hsw i₁) haS (hsw i₃)
    hcS hja hjc (hndj i₁) (hndj i₃) hz₀
  have hcore : (⟨regrowNewEdge S hwV, Quotient.mk _ z₀⟩ : Σ s : E((T.contract {t.val}).regrow w S),
      Quotient ((regrowDatum R).edgeRel s)) ∈ E((regrowDatum R).graph.deleteDangling) := by
    rw [edgeSet_deleteDangling]
    exact ⟨(regrowDatum R).mem_edgeSet_graph' _, hnd₁⟩
  have hchain := slot_chain_subset R rfl rfl hgen' hAmC hApC ne12 ne34 (hsw i₁) (hsw i₂)
    (hsw i₃) (hsw i₄) haS hbS hcS hdS hja hjb hjc hjd (hndj i₁) (hndj i₂) (hndj i₃) (hndj i₄) hz₀
  have hg2 : 2 ≤ (regrowDatum R).graph.genus := by
    rw [hgen, ← hM.2.2]
    exact hM.two_le_genus
  have h1 : ∃! H : E(combinatorialType (regrowDatum R).graph),
      H.val ⊆ (regrowDatum R).edgesAbove (regrowNewEdge S hwV) := by
    refine ⟨⟨_, chain_mem_edgeSet_combinatorialType (regrowDatum R).connected_graph hg2 hcore⟩,
      fun x hx ↦ ?_, fun H hH ↦ ?_⟩
    · rw [Set.mem_singleton_iff.mp (hchain hx)]
      rfl
    · obtain ⟨e₀, he₀, hHe⟩ := exists_eq_chain_of_mem_edgeSet H.prop
      apply Subtype.ext
      change H.val = chain _ _
      have he₀H : e₀ ∈ H.val := hHe ▸ mem_chain_self he₀
      obtain ⟨s₀, b₀⟩ := e₀
      have hs₀ : s₀ = regrowNewEdge S hwV := hH he₀H
      subst hs₀
      obtain ⟨i, rfl⟩ := Quotient.exists_rep b₀
      have hnd : ¬ (regrowDatum R).graph.IsDanglingEdge ⟨regrowNewEdge S hwV, Quotient.mk _ i⟩ :=
        not_isDanglingEdge_of_mem he₀
      by_cases hi : i ∈ C
      · have hiZ : i ∈ Am ∩ Ap := by
          by_contra hiZ
          exact hnd (slot_isDanglingEdge_of_mem R rfl rfl hgen' hdU hdV hi hiZ)
        have hrt : R.rt z₀ i :=
          (slot_iff_of_mem (r := w4rt M₁ hwV S) (X := Am ∩ Ap) (hAmC hz₀.1)).mpr
            ⟨hi, .inl ⟨hz₀, hiZ⟩⟩
        rw [hHe, regrowNewEdge_mk_eq R hrt]
      · rcases newE i hi with ⟨-, x, hx, hx1⟩ | ⟨-, hd⟩
        · exact absurd (hH (hHe ▸ hx)) hx1
        · exact absurd hd hnd
  have hcard := card_edgeSet_combinatorialType_regrowDatum_add_one R hgen' h1
  have hc₁₀ : Nat.card E(combinatorialType M₁.graph) = Nat.card E(combinatorialType M₀.graph) :=
    (Nat.card_congr φ.typeEdgeEquiv).symm
  have hHD : (Nat.card E(combinatorialType (regrowDatum R).graph) : ℤ) = 3 * g - 3 := by
    rw [hcard, hc₁₀, hH]
    exact hPM.2.2.2.2.2.2
  have hP := isPossiblyFullDim_regrowDatum hM h R hgen hcm hdng hnr hHD
  obtain ⟨hN, hf⟩ := CompatibleMember.regrowAdd_spec L hM h hg hH φ R hP
  have hsideA : (CompatibleMember.regrowAdd L hM h hg hH φ R hP).side
      (φ.trans (isoRegrowLimit (M₀ := M₁) (S := S) hwV))
        ⟨some w, some_mem_vertexSet_regrow.mpr hwV⟩ ∩ W4.edgesAt t u =
      s '' ↑({i₁, i₂} : Finset (Fin 4)) := by
    ext x
    rw [Set.mem_inter_iff, side_regrowAdd_some L hM h hg hH φ hφe R hP x]
    constructor
    · rintro ⟨⟨hx, hxS⟩, -⟩
      rcases (hS x hx).mp hxS with rfl | rfl
      exacts [⟨i₁, hi₁, rfl⟩, ⟨i₂, hi₂, rfl⟩]
    · rintro ⟨l, hl, rfl⟩
      refine ⟨⟨hsw l, (hS _ (hsw l)).mpr ?_⟩, hsw l⟩
      rcases Finset.mem_insert.mp hl with rfl | hl'
      · exact .inl rfl
      · exact .inr (by rw [Finset.mem_singleton.mp hl'])
  set N := CompatibleMember.regrowAdd L hM h hg hH φ R hP with hNdef
  set f := φ.trans (isoRegrowLimit (M₀ := M₁) (S := S) hwV) with hfdef
  refine ⟨N, f, hN, hf, ⟨some w, some_mem_vertexSet_regrow.mpr hwV⟩,
    regrow_inc_none.mpr ⟨hwV, .inl rfl⟩, hsideA, ?_⟩
  -- the picture at `A`: one edge `e₁` of index `|A₋ ∩ A₊|`, the pair `p` at the end `u`
  have hφA : φ.graphVertex A.val = ⟨⟨w, hwV⟩, Quotient.mk _ i₀⟩ := by rw [hA₀, hφw]
  have hA' : (f.toGraphIso.vertexEquiv A).val =
      ⟨(isoRegrowLimit (M₀ := M₁) (S := S) hwV).tree.vertexEquiv ⟨w, hwV⟩,
        Quotient.mk _ i₀⟩ := by
    rw [Iso.toGraphIso_vertexEquiv_apply, Iso.graphVertex_trans, hφA]
    rfl
  have hcZ : ∀ x : E((regrowDatum R).graph), x ∈ N.edgesAboveInto (f.toGraphIso.vertexEquiv A) →
      ¬ (regrowDatum R).graph.IsDanglingEdge x.val →
      (regrowDatum R).edgeIndex x = (Am ∩ Ap).ncard := by
    rintro ⟨⟨s', b'⟩, hm'⟩ hx hxd
    obtain ⟨h1', k, h2', hk⟩ := mem_edgesAboveInto_regrowAdd L hM h hg hH φ R hP _ hA' _ hx
    change s' = _ at h1'
    subst h1'
    obtain ⟨k', rfl⟩ := Quotient.exists_rep b'
    have hkk' : R.rt k' k := Quotient.exact h2'
    have hrel : M₁.vertexRel ⟨w, hwV⟩ k' k := by
      rw [← R.sup_eq]
      exact (le_sup_left : R.ru ≤ R.ru ⊔ R.rv) (R.rt_le_u hkk')
    have hk' : k' ∈ C := (W3.mem_wClass_iff_of_rel hrel).mpr hk
    have hkZ : k' ∈ Am ∩ Ap := by
      by_contra hkZ
      exact hxd (slot_isDanglingEdge_of_mem R rfl rfl hgen' hdU hdV hk' hkZ)
    exact slot_edgeIndex_of_mem R rfl hAmC hkZ hm'
  have hAnd : ¬ M₀.graph.IsDanglingVertex A.val := by
    refine not_isDanglingVertex_of_inc ?_ (e 0).prop.1
    rw [edgeSet_deleteDangling]
    exact ⟨(e 0).val.prop, (e 0).prop.2⟩
  obtain ⟨P, hP'⟩ := CompatibleMember.exists_hasPictureVia hM hg A hAnd N hN f
  obtain ⟨vs, c, att, z, rfl, hc1, hcv, hrh, hkv, hcard2, hz⟩ :=
    facts_of_hasPictureVia L huv hM h hg hH hw hA e h₁ hh₁ N hN f hf hP'
  have hcZ' : c = (Am ∩ Ap).ncard := by
    obtain ⟨B, e', -, -, -, her, -, -, hes, -, -⟩ := id hP'
    have h0 := (her (e' ⟨0, Nat.one_pos⟩)).mp ⟨_, rfl⟩
    rw [← hcZ _ h0.1 h0.2]
    exact (hes ⟨0, Nat.one_pos⟩).symm
  -- the pair at the end `u = some w₀` is `p`
  have himg : ∀ a : Fin 2, N.side f (z a) ∩ W4.edgesAt t u = s '' ↑({i₁, i₂} : Finset (Fin 4)) →
      (Finset.univ.filter fun i ↦ att (e i) = a) = {i₁, i₂} := fun a ha ↦
    Finset.coe_injective (hsinj.image_injective ((hz a).2.symm.trans ha))
  have hz' : ∀ a, (z a).val = some w ∨ (z a).val = none := fun a ↦
    (regrow_inc_none.mp (hz a).1).2
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, (z a₀).val = some w := by
    by_contra hne
    push Not at hne
    have hzz : z 0 = z 1 :=
      Subtype.ext (((hz' 0).resolve_left (hne 0)).trans ((hz' 1).resolve_left (hne 1)).symm)
    have hf01 : (Finset.univ.filter fun i ↦ att (e i) = 0) =
        Finset.univ.filter fun i ↦ att (e i) = 1 := by
      have h2 := (hz 0).2
      rw [hzz, (hz 1).2] at h2
      exact Finset.coe_injective (hsinj.image_injective h2.symm)
    obtain ⟨i, hi⟩ : (Finset.univ.filter fun i ↦ att (e i) = 0).Nonempty :=
      Finset.card_pos.mp (by rw [hcard2 0]; norm_num)
    have hi' := hi
    rw [hf01] at hi'
    rw [Finset.mem_filter] at hi hi'
    exact absurd (hi.2.symm.trans hi'.2) (by decide)
  have hpa : (Finset.univ.filter fun i ↦ att (e i) = a₀) = {i₁, i₂} := by
    refine himg a₀ ?_
    rw [show z a₀ = ⟨some w, some_mem_vertexSet_regrow.mpr hwV⟩ from Subtype.ext ha₀]
    exact hsideA
  have hother : ∀ a : Fin 2, a ≠ a₀ →
      (Finset.univ.filter fun i ↦ att (e i) = a) = ({i₁, i₂} : Finset (Fin 4))ᶜ := by
    intro a ha
    ext i
    rw [Finset.mem_compl, ← hpa, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro h' h''
      exact ha (h'.symm.trans h'')
    · intro h'
      revert ha h'
      generalize att (e i) = y
      fin_cases a <;> fin_cases a₀ <;> fin_cases y <;> simp
  have finish : ∀ (vs' : Fin 2 → ℕ) (att' : M₀.graph.ndEdges A.val → Fin 2),
      N.HasPictureVia f A ⟨1, vs', ![c], ![L.source h₁], att'⟩ →
      (∀ i, att' (e i) = 0 ↔ i ∈ ({i₁, i₂} : Finset (Fin 4))) →
      2 * vs' 0 + 1 = c + ∑ i ∈ ({i₁, i₂} : Finset (Fin 4)), M₀.edgeIndex (e i).val →
      2 * vs' 1 + 1 = c + ∑ i ∈ ({i₁, i₂} : Finset (Fin 4))ᶜ, M₀.edgeIndex (e i).val →
      c ≤ vs' 0 → (∀ i ∈ ({i₁, i₂} : Finset (Fin 4)), M₀.edgeIndex (e i).val ≤ vs' 0) →
      (∀ i ∉ ({i₁, i₂} : Finset (Fin 4)), M₀.edgeIndex (e i).val ≤ vs' 1) →
      N.HasPictureVia f A (picture e {i₁, i₂} K (L.source h₁)) := by
    intro vs' att' hQ hatt h0 h1' hc0 hk0 hk1
    obtain ⟨-, hb₀, hb₁, hcc⟩ := mem_listed_of_sizes he hp2 hnorm hsum h0 h1' hc0 hc1 hk0 hk1
    have hKK : M₀.vertexIndex A - vs' 1 = K := by
      rw [hP2] at hcc
      exact eq_of_sub_sub_two_mul (hcc.symm.trans (hcZ'.trans hZsz)) hc1 (hcZ'.trans hZsz)
    rw [hKK] at hb₀ hb₁ hcc
    rwa [eq_picture hb₀ hb₁ hcc fun x ↦ by rw [← hatt, Equiv.apply_symm_apply]] at hQ
  have hrh' : ∀ a : Fin 2, ∀ F : Finset (Fin 4),
      (Finset.univ.filter fun i ↦ att (e i) = a) = F →
      2 * vs a + 1 = c + ∑ i ∈ F, M₀.edgeIndex (e i).val := fun a F hF ↦ hF ▸ hrh a
  fin_cases a₀
  · -- `p` at `B₀`
    have hp0 := hother 1 (by decide)
    have hatt : ∀ i, att (e i) = 0 ↔ i ∈ ({i₁, i₂} : Finset (Fin 4)) := fun i ↦ by
      rw [← hpa, Finset.mem_filter]
      simp
    exact finish vs att hP' hatt (hrh' 0 _ hpa) (hrh' 1 _ hp0) (hcv 0)
      (fun i hi ↦ hkv 0 i ((hatt i).mpr hi))
      (fun i hi ↦ hkv 1 i (by
        have : i ∈ Finset.univ.filter fun i ↦ att (e i) = 1 := hp0 ▸ Finset.mem_compl.mpr hi
        exact (Finset.mem_filter.mp this).2))
  · -- `p` at `B₁`: read the picture backwards
    have hp0 := hother 0 (by decide)
    have hrev : (⟨1, vs, ![c], ![L.source h₁], att⟩ : LocalPicture M₀ A m).reverse =
        ⟨1, fun i ↦ vs i.rev, ![c], ![L.source h₁], fun x ↦ (att x).rev⟩ := by
      simp only [LocalPicture.reverse, LocalPicture.mk.injEq, heq_eq_eq, true_and, and_true]
      refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩ <;> fin_cases i <;> rfl
    have hQ := hP'.reverse
    rw [hrev] at hQ
    have hatt : ∀ i, (att (e i)).rev = 0 ↔ i ∈ ({i₁, i₂} : Finset (Fin 4)) := fun i ↦ by
      rw [← hpa, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      generalize att (e i) = y
      fin_cases y <;> decide
    exact finish _ _ hQ hatt (hrh' 1 _ hpa) (hrh' 0 _ hp0) (hcv 1)
      (fun i hi ↦ hkv 1 i (by
        have : i ∈ Finset.univ.filter fun i ↦ att (e i) = 1 := hpa ▸ hi
        exact (Finset.mem_filter.mp this).2))
      (fun i hi ↦ hkv 0 i (by
        have : i ∈ Finset.univ.filter fun i ↦ att (e i) = 0 := hp0 ▸ Finset.mem_compl.mpr hi
        exact (Finset.mem_filter.mp this).2))

end Copy


/-- Var26, §5.2 (L1338–1462), E row: every listed datum `(p, K)` is realised by a member of
`P*(M₀)`, with a compatible identification `f`, whose side at an end `x` of its contracted edge is
the set of the edges of `T₀` below the `e i`, `i ∈ p`, and whose picture at `A` is
`DV19.GluingDatum.V4.picture e p K λ(h₁)`. With `p = {α, β}`, `pᶜ = {γ, δ}`: choose
`A₋ ⊇ E_α` of size `k_α + k_β - 1 - K`, `e₁ ⊆ A₋` of size `|A₋| - K` and
`A₊ = (A \ A₋) ∪ e₁`; relabel the branches of `e β`, `e γ`, `e δ` (`relabelBranch`) so that
`E_β ⊆ A₋` and `E_γ, E_δ ⊆ A₊`; then `DV19.GluingDatum.V4.exists_member_of_copy`. -/
theorem exists_member_of_listed (L : M.Labelling m m) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g)
    (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 4)
    (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val)
    (he : Monotone fun i ↦ M₀.edgeIndex (e i).val) (h₁ : E(combinatorialType M.graph))
    (hh₁ : h₁.val ⊆ M.edgesAbove t) (pK : Finset (Fin 4) × ℕ)
    (hpK : pK ∈ listed (fun i ↦ M₀.edgeIndex (e i).val) (M₀.vertexIndex A)) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit), N.datum.InPStar g M₀ ∧
      CompatibleVia L N.labelling f ∧ ∃ x : V(N.tree), N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ W4.edgesAt t u = (fun i ↦ (e i).val.val.1) '' ↑pK.1 ∧
        N.HasPictureVia f A (picture e pK.1 pK.2 (L.source h₁)) := by
  classical
  obtain ⟨hAW, -⟩ := vertexMap_eq_and_r_eq huv hM h hg hH hw hA
  have hsinj := injective_edge huv hM h hg hH hw hA e
  have hsum := sum_edgeIndex_eq huv hM h hg hH hw hA e
  obtain ⟨p, K⟩ := pK
  have hpK' := hpK
  simp only [listed, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_range] at hpK'
  obtain ⟨hK, hp2, hnorm⟩ := hpK'
  have hK' := le_min_iff.mp (Nat.lt_succ_iff.mp hK)
  obtain ⟨i₁, i₂, h12, rfl⟩ := Finset.card_eq_two.mp hp2
  have hc2 : ({i₁, i₂}ᶜ : Finset (Fin 4)).card = 2 := by rw [Finset.card_compl, hp2]; rfl
  obtain ⟨i₃, i₄, h34, hcpl⟩ := Finset.card_eq_two.mp hc2
  have hmem : ∀ i, i ∉ ({i₁, i₂} : Finset (Fin 4)) ↔ i = i₃ ∨ i = i₄ := fun i ↦ by
    rw [← Finset.mem_compl, hcpl, Finset.mem_insert, Finset.mem_singleton]
  have hi₁ : i₁ ∈ ({i₁, i₂} : Finset (Fin 4)) := Finset.mem_insert_self _ _
  have hi₂ : i₂ ∈ ({i₁, i₂} : Finset (Fin 4)) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hi₃ : i₃ ∉ ({i₁, i₂} : Finset (Fin 4)) := (hmem i₃).mpr (.inl rfl)
  have hi₄ : i₄ ∉ ({i₁, i₂} : Finset (Fin 4)) := (hmem i₄).mpr (.inr rfl)
  have ne12 : (e i₁).val.val.1 ≠ (e i₂).val.val.1 := hsinj.ne h12
  have ne13 : (e i₁).val.val.1 ≠ (e i₃).val.val.1 := hsinj.ne fun h' ↦ hi₃ (h' ▸ hi₁)
  have ne14 : (e i₁).val.val.1 ≠ (e i₄).val.val.1 := hsinj.ne fun h' ↦ hi₄ (h' ▸ hi₁)
  have ne23 : (e i₂).val.val.1 ≠ (e i₃).val.val.1 := hsinj.ne fun h' ↦ hi₃ (h' ▸ hi₂)
  have ne24 : (e i₂).val.val.1 ≠ (e i₄).val.val.1 := hsinj.ne fun h' ↦ hi₄ (h' ▸ hi₂)
  have ne34 : (e i₃).val.val.1 ≠ (e i₄).val.val.1 := hsinj.ne h34
  -- `A = [w₀, i₀]`, and the classes `E_i ⊆ A` of the `e i`
  rcases A with ⟨⟨x, c⟩, hAmem⟩
  change x = contractVertex {t.val} u at hAW
  subst hAW
  obtain ⟨i₀, rfl⟩ := Quotient.exists_rep c
  have hjex : ∀ i, ∃ j, (e i).val.val = ⟨(e i).val.val.1, Quotient.mk _ j⟩ := fun i ↦ by
    obtain ⟨j, hj⟩ := Quotient.exists_rep (e i).val.val.2
    exact ⟨j, by rw [hj]⟩
  choose j₀ hj₀ using hjex
  have hsw : ∀ i, (T.contract {t.val}).Inc (e i).val.val.1.val (contractVertex {t.val} u).val :=
    fun i ↦ M₀.toDTMorphism.map_inc (x := ⟨_, hAmem⟩) (e i).prop.1
  have hEC : ∀ i k, M₀.edgeRel (e i).val.val.1 (j₀ i) k →
      k ∈ W3.wClass M₀ (contractVertex {t.val} u).prop i₀ := fun i ↦ by
    have := (e i).prop.1
    rw [hj₀ i] at this
    exact (W3.mem_wClass_of_graph_inc (hw := (contractVertex {t.val} u).prop) this).2
  have hkk : ∀ i, {k | M₀.edgeRel (e i).val.val.1 (j₀ i) k}.ncard = M₀.edgeIndex (e i).val :=
    fun i ↦ by
      rw [show (e i).val = ⟨⟨(e i).val.val.1, Quotient.mk _ (j₀ i)⟩, M₀.mem_edgeSet_graph' _⟩ from
        Subtype.ext (hj₀ i), edgeIndex_mk]
  have hCa : (W3.wClass M₀ (contractVertex {t.val} u).prop i₀).ncard =
      M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, hAmem⟩ :=
    (M₀.vertexIndex_mk _ _ hAmem).symm
  set C := W3.wClass M₀ (contractVertex {t.val} u).prop i₀ with hCdef
  -- the sizes
  have hkpos : ∀ i, 1 ≤ M₀.edgeIndex (e i).val := fun i ↦ M₀.edgeIndex_pos _
  have hm0 : ∀ i, M₀.edgeIndex (e 0).val ≤ M₀.edgeIndex (e i).val := fun i ↦ he (Fin.zero_le i)
  have hm3 : ∀ i, M₀.edgeIndex (e i).val ≤ M₀.edgeIndex (e 3).val := fun i ↦ he (Fin.le_last i)
  have hkC : ∀ i, M₀.edgeIndex (e i).val ≤ C.ncard := fun i ↦ by
    rw [← hkk i]
    exact Set.ncard_le_ncard (fun k hk ↦ hEC i k hk) (Set.toFinite _)
  have hP2 : ∑ i ∈ ({i₁, i₂} : Finset (Fin 4)), M₀.edgeIndex (e i).val =
      M₀.edgeIndex (e i₁).val + M₀.edgeIndex (e i₂).val := Finset.sum_pair h12
  have hPc : ∑ i ∈ ({i₁, i₂} : Finset (Fin 4))ᶜ, M₀.edgeIndex (e i).val =
      M₀.edgeIndex (e i₃).val + M₀.edgeIndex (e i₄).val := by rw [hcpl, Finset.sum_pair h34]
  have hsum4 := Finset.sum_add_sum_compl ({i₁, i₂} : Finset (Fin 4))
    (fun i ↦ M₀.edgeIndex (e i).val)
  rw [hP2, hPc, hsum] at hsum4
  have hnorm' : M₀.edgeIndex (e i₁).val + M₀.edgeIndex (e i₂).val ≤
      M₀.edgeIndex (e i₃).val + M₀.edgeIndex (e i₄).val := by
    rw [hP2, hPc] at hnorm
    rcases hnorm with h' | ⟨h', -⟩
    · exact h'.le
    · exact h'.le
  obtain ⟨hs1, hs2, hsa, hsK, hs3, hs4⟩ := relabel_sizes hsum4 hnorm' (hm0 i₁) (hm0 i₂)
    (hm3 i₃) (hm3 i₄) ((hkC 3).trans_eq hCa) hK'.1 hK'.2 (hkpos 0)
  -- `A₋ ⊇ E_α`, `e₁ = Z ⊆ A₋`, `A₊ = (A \ A₋) ∪ Z`
  obtain ⟨Am, hE1, hAmC, hAmn⟩ := Set.exists_subsuperset_card_eq
    (s := {k | M₀.edgeRel (e i₁).val.val.1 (j₀ i₁) k}) (t := C)
    (n := M₀.edgeIndex (e i₁).val + M₀.edgeIndex (e i₂).val - 1 - K)
    (fun k hk ↦ hEC i₁ k hk) (by rw [hkk]; exact hs1) (by rw [hCa]; exact hsa)
  obtain ⟨Z, hZAm, hZn⟩ := Set.exists_subset_card_eq (s := Am)
    (n := M₀.edgeIndex (e i₁).val + M₀.edgeIndex (e i₂).val - 1 - K - K) (by omega)
  set Ap := (C \ Am) ∪ Z with hApdef
  have hApC : Ap ⊆ C := Set.union_subset Set.sdiff_subset (hZAm.trans hAmC)
  have hcov : ∀ j ∈ C, j ∈ Am ∨ j ∈ Ap := fun j hj ↦ by
    by_cases h' : j ∈ Am
    · exact .inl h'
    · exact .inr (.inl ⟨hj, h'⟩)
  have hApn : Ap.ncard = M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, hAmem⟩ - K
      := by
    rw [hApdef, Set.ncard_union_eq (s := C \ Am) (t := Z)
      (Set.disjoint_left.mpr fun y hy hyZ ↦ hy.2 (hZAm hyZ))]
    have := Set.ncard_sdiff_add_ncard_of_subset hAmC
    omega
  -- the targets of the branches of `e i₂`, `e i₃`, `e i₄`
  obtain ⟨X₂, hX₂, hX₂n⟩ := Set.exists_subset_card_eq (s := Am)
    (n := M₀.edgeIndex (e i₂).val) (by rw [hAmn]; exact hs2)
  obtain ⟨X₃, hX₃, hX₃n⟩ := Set.exists_subset_card_eq (s := Ap)
    (n := M₀.edgeIndex (e i₃).val) (by rw [hApn]; exact hs3)
  obtain ⟨X₄, hX₄, hX₄n⟩ := Set.exists_subset_card_eq (s := Ap)
    (n := M₀.edgeIndex (e i₄).val) (by rw [hApn]; exact hs4)
  obtain ⟨σ₂, hσ₂, hσ₂E⟩ := exists_perm_symm_mem_iff (fun k hk ↦ hEC i₂ k hk) (hX₂.trans hAmC)
    (by rw [hkk, hX₂n])
  obtain ⟨σ₃, hσ₃, hσ₃E⟩ := exists_perm_symm_mem_iff (fun k hk ↦ hEC i₃ k hk) (hX₃.trans hApC)
    (by rw [hkk, hX₃n])
  obtain ⟨σ₄, hσ₄, hσ₄E⟩ := exists_perm_symm_mem_iff (fun k hk ↦ hEC i₄ k hk) (hX₄.trans hApC)
    (by rw [hkk, hX₄n])
  -- the copy: `M₀` relabelled beyond `e i₂`, `e i₃`, `e i₄`
  obtain ⟨y₂, hy₂⟩ := hsw i₂
  obtain ⟨y₃, hy₃⟩ := hsw i₃
  obtain ⟨y₄, hy₄⟩ := hsw i₄
  have hwy₂ : (T.contract {t.val}).IsLink (e i₂).val.val.1.val (contractVertex {t.val} u).val
      (⟨y₂, hy₂.right_mem⟩ : V(T.contract {t.val})).val := hy₂
  have hwy₃ : (T.contract {t.val}).IsLink (e i₃).val.val.1.val (contractVertex {t.val} u).val
      (⟨y₃, hy₃.right_mem⟩ : V(T.contract {t.val})).val := hy₃
  have hwy₄ : (T.contract {t.val}).IsLink (e i₄).val.val.1.val (contractVertex {t.val} u).val
      (⟨y₄, hy₄.right_mem⟩ : V(T.contract {t.val})).val := hy₄
  set M₁ := M₀.relabelBranch hwy₂ hσ₂ with hM₁
  have hσ₃' : ∀ i, M₁.vertexRel (contractVertex {t.val} u) i (σ₃ i) := fun i ↦ by
    rw [hM₁, relabelBranch_vertexRel_left]
    exact hσ₃ i
  set M₂ := M₁.relabelBranch hwy₃ hσ₃' with hM₂
  have hσ₄' : ∀ i, M₂.vertexRel (contractVertex {t.val} u) i (σ₄ i) := fun i ↦ by
    rw [hM₂, relabelBranch_vertexRel_left, hM₁, relabelBranch_vertexRel_left]
    exact hσ₄ i
  set M₃ := M₂.relabelBranch hwy₄ hσ₄' with hM₃
  set φ : M₀.Iso M₃ := (relabelBranchIso hwy₂ hσ₂).trans
    ((relabelBranchIso hwy₃ hσ₃').trans (relabelBranchIso hwy₄ hσ₄')) with hφdef
  have hφe : ∀ s, φ.tree.edgeEquiv s = s := Iso.trans_trans_tree_edgeEquiv _ _ _
    (relabelBranchIso_tree_edgeEquiv hwy₂ hσ₂) (relabelBranchIso_tree_edgeEquiv hwy₃ hσ₃')
    (relabelBranchIso_tree_edgeEquiv hwy₄ hσ₄')
  have hφv : ∀ y, φ.tree.vertexEquiv y = y := Iso.trans_trans_tree_vertexEquiv _ _ _
    (relabelBranchIso_tree_vertexEquiv hwy₂ hσ₂) (relabelBranchIso_tree_vertexEquiv hwy₃ hσ₃')
    (relabelBranchIso_tree_vertexEquiv hwy₄ hσ₄')
  have hφw : ∀ i, φ.graphVertex ⟨contractVertex {t.val} u, Quotient.mk _ i⟩ =
      ⟨contractVertex {t.val} u, Quotient.mk _ i⟩ := fun i ↦ by
    rw [Iso.graphVertex_trans, Iso.graphVertex_trans, relabelBranchIso_graphVertex_left,
      relabelBranchIso_graphVertex_left, relabelBranchIso_graphVertex_left]
  have hπ : ∀ l y, φ.edgePerm (e l).val.val.1 y =
      (relabelBranchIso hwy₄ hσ₄').edgePerm (e l).val.val.1
        ((relabelBranchIso hwy₃ hσ₃').edgePerm (e l).val.val.1
          ((relabelBranchIso hwy₂ hσ₂).edgePerm (e l).val.val.1 y)) := fun l y ↦
    Iso.trans_trans_edgePerm _ _ _ (relabelBranchIso_tree_edgeEquiv hwy₂ hσ₂)
      (relabelBranchIso_tree_edgeEquiv hwy₃ hσ₃') _ y
  have hπ1 : φ.edgePerm (e i₁).val.val.1 = 1 := Equiv.ext fun y ↦ by
    rw [hπ, relabelBranchIso_edgePerm_of_inc hwy₂ hσ₂ (hsw i₁) ne12,
      relabelBranchIso_edgePerm_of_inc hwy₃ hσ₃' (hsw i₁) ne13,
      relabelBranchIso_edgePerm_of_inc hwy₄ hσ₄' (hsw i₁) ne14]
    rfl
  have hπ2 : φ.edgePerm (e i₂).val.val.1 = σ₂ := Equiv.ext fun y ↦ by
    rw [hπ, relabelBranchIso_edgePerm_self, relabelBranchIso_edgePerm_of_inc hwy₃ hσ₃' (hsw i₂)
      ne23, relabelBranchIso_edgePerm_of_inc hwy₄ hσ₄' (hsw i₂) ne24]
    rfl
  have hπ3 : φ.edgePerm (e i₃).val.val.1 = σ₃ := Equiv.ext fun y ↦ by
    rw [hπ, relabelBranchIso_edgePerm_of_inc hwy₂ hσ₂ (hsw i₃) ne23.symm,
      relabelBranchIso_edgePerm_self, relabelBranchIso_edgePerm_of_inc hwy₄ hσ₄' (hsw i₃) ne34]
    rfl
  have hπ4 : φ.edgePerm (e i₄).val.val.1 = σ₄ := Equiv.ext fun y ↦ by
    rw [hπ, relabelBranchIso_edgePerm_of_inc hwy₂ hσ₂ (hsw i₄) ne24.symm,
      relabelBranchIso_edgePerm_of_inc hwy₃ hσ₃' (hsw i₄) ne34.symm,
      relabelBranchIso_edgePerm_self]
    rfl
  -- the classes of the copy: `E_i` moved by `φ`
  have hgE : ∀ l k, φ.graphEdge (e l).val.val = ⟨(e l).val.val.1, Quotient.mk _ k⟩ →
      M₀.edgeRel (e l).val.val.1 (j₀ l) ((φ.edgePerm (e l).val.val.1).symm k) := by
    intro l k hk
    have h1 : φ.graphEdge (e l).val.val =
        ⟨(e l).val.val.1, Quotient.mk _ (φ.edgePerm (e l).val.val.1 (j₀ l))⟩ :=
      (congrArg φ.graphEdge (hj₀ l)).trans (φ.graphEdge_mk_of_eq (hφe _) _)
    rw [h1] at hk
    have h2 : M₃.edgeRel (e l).val.val.1 (φ.edgePerm (e l).val.val.1 (j₀ l)) k :=
      Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp hk).2)
    have h3 := (φ.edgeRel_iff (e l).val.val.1 (j₀ l)
      ((φ.edgePerm (e l).val.val.1).symm k)).mpr
    rw [hφe, Equiv.apply_symm_apply] at h3
    exact h3 h2
  have hEm : ∀ i ∈ ({i₁, i₂} : Finset (Fin 4)), ∀ k,
      φ.graphEdge (e i).val.val = ⟨(e i).val.val.1, Quotient.mk _ k⟩ → k ∈ Am := by
    intro i hi k hk
    have hg := hgE i k hk
    rcases Finset.mem_insert.mp hi with h' | h'
    · subst h'
      rw [hπ1] at hg
      exact hE1 hg
    · rw [Finset.mem_singleton] at h'
      subst h'
      rw [hπ2] at hg
      exact hX₂ ((hσ₂E k).mp hg)
  have hEp : ∀ i ∉ ({i₁, i₂} : Finset (Fin 4)), ∀ k,
      φ.graphEdge (e i).val.val = ⟨(e i).val.val.1, Quotient.mk _ k⟩ → k ∈ Ap := by
    intro i hi k hk
    have hg := hgE i k hk
    rcases (hmem i).mp hi with h' | h'
    · subst h'
      rw [hπ3] at hg
      exact hX₃ ((hσ₃E k).mp hg)
    · subst h'
      rw [hπ4] at hg
      exact hX₄ ((hσ₄E k).mp hg)
  have hvr : M₃.vertexRel (contractVertex {t.val} u) = M₀.vertexRel (contractVertex {t.val} u) := by
    rw [hM₃, relabelBranch_vertexRel_left, hM₂, relabelBranch_vertexRel_left, hM₁,
      relabelBranch_vertexRel_left]
  have hCC : W3.wClass M₃ (contractVertex {t.val} u).prop i₀ = C := by
    ext k
    change M₃.vertexRel (contractVertex {t.val} u) i₀ k ↔
      M₀.vertexRel (contractVertex {t.val} u) i₀ k
    rw [hvr]
  exact exists_member_of_copy L huv hM h hg hH hw hA e he h₁ hh₁ hpK φ hφe hφv hφw rfl
    (by rw [hCC]; exact hAmC) (by rw [hCC]; exact hApC) (by rw [hCC]; exact hcov) hEm hEp
    (by rw [hAmn, hP2]) hApn

end V4

end GluingDatum

end DV19
