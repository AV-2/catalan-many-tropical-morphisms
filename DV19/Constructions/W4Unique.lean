/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.RegrowIso
public import DV19.Constructions.W4Members

/-!
# Case {w4}: regrown members with the same split are isomorphic

DV19, §6.7, Case {w4} (L2955: "the elements of `P*(M₀)` are `M^(1)`, `M^(2)`, `M^(3)`, determined
by `T_{2,3}`, `T_{2,4}`, `T_{2,5}`"). Let `M₁ ≅ M₂` be gluing datums on `T₀` over the identity,
with `r₀ = 0` above `w` (`val w = 4`), dangling-no-glue and distinct directions above distinct
edges. Two datums on `T₀.regrow w S` that agree with `M₁`, `M₂` off `w` and carry the {w4}
relations `w4ru`, `w4rv`, `w4rt` over the new cells are isomorphic
(`DV19.GluingDatum.W4.nonempty_iso`). Over a class of `∼w` the isomorphism is `ψ_w` where the side
is whole, and `ψ_e` where the side is the class of the edge `e` that carries its direction; the
dangling sheets beyond the other edge are re-matched (Gluing/SingletonBranch).

## Main statements

* `DV19.GluingDatum.W4.sideRel_of_twoDir`, `.sideRel_iff_edgeRel_a`, `.sideRel_iff_edgeRel_b`,
  `.sideRel_of_not_twoDir`: the side relation on a class of `∼w`.
* `DV19.GluingDatum.W4.hasDirAt_iff_of_iso`, `.twoDir_iff_of_iso`: directions along `ψ`.
* `DV19.GluingDatum.W4.sidePerm` (`ρ_X`), `.tauA`, `.tauB` (the re-matchings) and their properties.
* `DV19.GluingDatum.W4.exists_iso`: the comparison, following `ψ` on the non-dangling edges of
  `T₀`; `DV19.GluingDatum.W4.nonempty_iso`.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

namespace W4

variable {α β : Type*} {T₀ : Graph α β} [T₀.Loopless] {d : ℕ} {w : α} (hw : w ∈ V(T₀))

section Side

variable {M : GluingDatum T₀ d} {X : Set β} {a b : E(T₀)}

theorem sideRel_iff {j k : Fin d} :
    sideRel M hw X j k ↔
      M.vertexRel ⟨w, hw⟩ j k ∧ (TwoDir (M₀ := M) hw X j ∨ edgeJoin M (w := w) X j k) :=
  Iff.rfl

/-- A class with two directions on the side `X` goes whole to it. -/
theorem sideRel_of_twoDir {i : Fin d} (h : TwoDir (M₀ := M) hw X i) {j k : Fin d}
    (hj : M.vertexRel ⟨w, hw⟩ i j) (hk : M.vertexRel ⟨w, hw⟩ i k) : sideRel M hw X j k :=
  (sideRel_iff hw).mpr ⟨(M.vertexRel _).iseqv.trans ((M.vertexRel _).iseqv.symm hj) hk,
    .inl ((twoDir_congr X hj).mp h)⟩

/-- On a class with one direction on the side `X = {a, b}`, above `a`, the side relation is `∼a`. -/
theorem sideRel_iff_edgeRel_a (hab : a ≠ b) (ha : T₀.Inc a.val w)
    (hX : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ X ↔ t = a ∨ t = b))
    (hdang : W4DanglingEdge (M₀ := M) (w := w)) {i : Fin d}
    (hinj : Set.InjOn M.toDTMorphism.edgeMap (M.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M.vertexRel x))))
    (h2 : ¬ TwoDir (M₀ := M) hw X i) (hda : HasDirAt (M₀ := M) (hw := hw) a i) {j k : Fin d}
    (hj : M.vertexRel ⟨w, hw⟩ i j) (hk : M.vertexRel ⟨w, hw⟩ i k) :
    sideRel M hw X j k ↔ M.edgeRel a j k := by
  have hnb : ¬ HasDirAt (M₀ := M) (hw := hw) b i := fun hdb ↦
    h2 ((twoDir_iff hab hX hinj).mpr ⟨hda, hdb⟩)
  rw [sideRel_iff hw]
  constructor
  · rintro ⟨-, h | h⟩
    · exact absurd ((twoDir_congr X hj).mpr h) h2
    · exact edgeRel_of_edgeJoin_of_not_hasDirAt hdang hX hnb j k hj h
  · intro h
    exact ⟨(M.vertexRel _).iseqv.trans ((M.vertexRel _).iseqv.symm hj) hk,
      .inr (le_edgeJoin ha ((hX a ha).mpr (.inl rfl)) h)⟩

/-- On a class without two directions on `X = {a, b}` and none above `a`, the side relation
is `∼b`. -/
theorem sideRel_iff_edgeRel_b (hb : T₀.Inc b.val w)
    (hX : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ X ↔ t = a ∨ t = b))
    (hdang : W4DanglingEdge (M₀ := M) (w := w)) {i : Fin d}
    (h2 : ¬ TwoDir (M₀ := M) hw X i) (hna : ¬ HasDirAt (M₀ := M) (hw := hw) a i) {j k : Fin d}
    (hj : M.vertexRel ⟨w, hw⟩ i j) (hk : M.vertexRel ⟨w, hw⟩ i k) :
    sideRel M hw X j k ↔ M.edgeRel b j k := by
  have hX' : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ X ↔ t = b ∨ t = a) :=
    fun t ht ↦ (hX t ht).trans or_comm
  rw [sideRel_iff hw]
  constructor
  · rintro ⟨-, h | h⟩
    · exact absurd ((twoDir_congr X hj).mpr h) h2
    · exact edgeRel_of_edgeJoin_of_not_hasDirAt hdang hX' hna j k hj h
  · intro h
    exact ⟨(M.vertexRel _).iseqv.trans ((M.vertexRel _).iseqv.symm hj) hk,
      .inr (le_edgeJoin hb ((hX b hb).mpr (.inr rfl)) h)⟩

/-- A class without two directions on either side goes whole to each side (`r₀ = 0`,
dangling-no-glue). -/
theorem sideRel_of_not_twoDir (hdng : M.toDTMorphism.DanglingNoGlue)
    (hr0 : ∀ i : Fin d,
      M.toDTMorphism.r ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M.mem_vertexSet_graph _⟩ = 0)
    {i : Fin d} (h2 : ¬ TwoDir (M₀ := M) hw X i) (h2c : ¬ TwoDir (M₀ := M) hw Xᶜ i) {j k : Fin d}
    (hj : M.vertexRel ⟨w, hw⟩ i j) (hk : M.vertexRel ⟨w, hw⟩ i k) : sideRel M hw X j k := by
  have hJ : ∀ l, M.vertexRel ⟨w, hw⟩ i l → edgeJoin M (w := w) X i l := fun l hl ↦ by
    have := w4_edgeJoin_compl_of_not_twoDir hdng hr0 Xᶜ h2c (by rwa [compl_compl]) l hl
    rwa [compl_compl] at this
  exact (sideRel_iff hw).mpr ⟨(M.vertexRel _).iseqv.trans ((M.vertexRel _).iseqv.symm hj) hk,
    .inr ((edgeJoin M (w := w) X).iseqv.trans ((edgeJoin M (w := w) X).iseqv.symm (hJ j hj))
      (hJ k hk))⟩

/-- A tree edge `t` at `w` carries a direction of `[w, i]` iff some sheet of the class has a
non-dangling class over `t`. -/
theorem hasDirAt_iff_exists {t : E(T₀)} (ht : T₀.Inc t.val w) {i : Fin d} :
    HasDirAt (M₀ := M) (hw := hw) t i ↔ ∃ j, M.vertexRel ⟨w, hw⟩ i j ∧
      ¬ M.graph.IsDanglingEdge (⟨t, Quotient.mk _ j⟩ : Σ t : E(T₀), Quotient (M.edgeRel t)) := by
  constructor
  · rintro ⟨⟨⟨t', c⟩, hmem⟩, ⟨hinc, hnd⟩, het⟩
    have ht' : t' = t := het
    subst ht'
    obtain ⟨-, j, hjc, hji⟩ := M.graph_inc.mp hinc
    refine ⟨j, (M.vertexRel _).iseqv.symm (Quotient.exact hji), ?_⟩
    rw [hjc]
    exact hnd
  · rintro ⟨j, hj, hnd⟩
    exact ⟨_, mem_ndEdges_of_not_isDanglingEdge ht hj hnd, rfl⟩

end Side

section Transport

variable {M₁ M₂ : GluingDatum T₀ d} (ψ : M₁.Iso M₂)

omit [T₀.Loopless] in
theorem sigma_mk_congr {M : GluingDatum T₀ d} {t₁ t₂ : E(T₀)} (h : t₁ = t₂) (k : Fin d) :
    (⟨t₁, Quotient.mk _ k⟩ : Σ t : E(T₀), Quotient (M.edgeRel t)) = ⟨t₂, Quotient.mk _ k⟩ := by
  subst h
  rfl

omit [T₀.Loopless] in
/-- `ψ` keeps dangling edges, over the identity of `T₀`. -/
theorem isDanglingEdge_iff_of_iso (hψe : ∀ e, ψ.tree.edgeEquiv e = e) (t : E(T₀)) (j : Fin d) :
    M₁.graph.IsDanglingEdge (⟨t, Quotient.mk _ j⟩ : Σ t : E(T₀), Quotient (M₁.edgeRel t)) ↔
      M₂.graph.IsDanglingEdge
        (⟨t, Quotient.mk _ (ψ.edgePerm t j)⟩ : Σ t : E(T₀), Quotient (M₂.edgeRel t)) := by
  have : Finite V(T₀) := M₁.finite_vertexSet.to_subtype
  have : Finite V(M₁.graph) := by rw [vertexSet_graph]; infer_instance
  have h := ψ.toGraphIso.isDanglingEdge_edgeEquiv_iff M₁.connected_graph
    ⟨⟨t, Quotient.mk _ j⟩, M₁.mem_edgeSet_graph' _⟩
  rw [ψ.toGraphIso_edgeEquiv_apply, ψ.graphEdge_mk, sigma_mk_congr (hψe t)] at h
  exact h.symm

/-- Directions over an edge at `w` correspond along `ψ`. -/
theorem hasDirAt_iff_of_iso (hψv : ∀ v, ψ.tree.vertexEquiv v = v)
    (hψe : ∀ e, ψ.tree.edgeEquiv e = e) {t : E(T₀)} (ht : T₀.Inc t.val w) (i : Fin d) :
    HasDirAt (M₀ := M₁) (hw := hw) t i ↔
      HasDirAt (M₀ := M₂) (hw := hw) t (ψ.vertexPerm ⟨w, hw⟩ i) := by
  have hrel : ∀ j, M₁.vertexRel ⟨w, hw⟩ i j ↔
      M₂.vertexRel ⟨w, hw⟩ (ψ.vertexPerm ⟨w, hw⟩ i) (ψ.edgePerm t j) := fun j ↦ by
    rw [ψ.vertexRel_iff, hψv]
    have hj := ψ.vertexRel_vertexPerm_edgePerm hψv hψe ⟨w, hw⟩ t ht j
    exact ⟨fun h ↦ (M₂.vertexRel _).iseqv.trans h hj,
      fun h ↦ (M₂.vertexRel _).iseqv.trans h ((M₂.vertexRel _).iseqv.symm hj)⟩
  rw [hasDirAt_iff_exists hw ht, hasDirAt_iff_exists hw ht]
  constructor
  · rintro ⟨j, hj, hnd⟩
    exact ⟨ψ.edgePerm t j, (hrel j).mp hj, (isDanglingEdge_iff_of_iso ψ hψe t j).not.mp hnd⟩
  · rintro ⟨k, hk, hnd⟩
    obtain ⟨j, rfl⟩ := (ψ.edgePerm t).surjective k
    exact ⟨j, (hrel j).mpr hk, (isDanglingEdge_iff_of_iso ψ hψe t j).not.mpr hnd⟩

/-- Two directions on a side `X = {a, b}` correspond along `ψ`. -/
theorem twoDir_iff_of_iso (hψv : ∀ v, ψ.tree.vertexEquiv v = v)
    (hψe : ∀ e, ψ.tree.edgeEquiv e = e) {X : Set β} {a b : E(T₀)} (hab : a ≠ b)
    (ha : T₀.Inc a.val w) (hb : T₀.Inc b.val w)
    (hX : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ X ↔ t = a ∨ t = b)) {i : Fin d}
    (hinj₁ : Set.InjOn M₁.toDTMorphism.edgeMap (M₁.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₁.vertexRel x))))
    (hinj₂ : Set.InjOn M₂.toDTMorphism.edgeMap (M₂.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ (ψ.vertexPerm ⟨w, hw⟩ i)⟩ :
        Σ x : V(T₀), Quotient (M₂.vertexRel x)))) :
    TwoDir (M₀ := M₁) hw X i ↔ TwoDir (M₀ := M₂) hw X (ψ.vertexPerm ⟨w, hw⟩ i) := by
  rw [twoDir_iff hab hX hinj₁, twoDir_iff hab hX hinj₂,
    hasDirAt_iff_of_iso hw ψ hψv hψe ha, hasDirAt_iff_of_iso hw ψ hψv hψe hb]

end Transport

theorem hasDirAt_congr {M : GluingDatum T₀ d} (t : E(T₀)) {i j : Fin d}
    (h : M.vertexRel ⟨w, hw⟩ i j) :
    HasDirAt (M₀ := M) (hw := hw) t i ↔ HasDirAt (M₀ := M) (hw := hw) t j := by
  unfold HasDirAt
  rw [show (Quotient.mk (M.vertexRel ⟨w, hw⟩) i) = Quotient.mk _ j from Quotient.sound h]

section SidePerm

/-! ### The permutation over a new vertex

For a side `X = {a, b}`: over a class of `∼w` with two directions on `X`, `ψ_w`; with one above
`a`, `ψ_a`; otherwise `ψ_b`. The dangling sheets over the other edge are re-matched by `τ_a`,
`τ_b` (identities on the other classes). -/

variable {M₁ M₂ : GluingDatum T₀ d} (ψ : M₁.Iso M₂) (hψv : ∀ v, ψ.tree.vertexEquiv v = v)
  (hψe : ∀ e, ψ.tree.edgeEquiv e = e) (X : Set β) (a b : E(T₀)) (ha : T₀.Inc a.val w)
  (hb : T₀.Inc b.val w)

/-- `ψ_w`, `ψ_a` or `ψ_b`, according to the class of `j`. -/
noncomputable def sideChoice (j : Fin d) : Equiv.Perm (Fin d) := by
  classical
  exact if TwoDir (M₀ := M₁) hw X j then ψ.vertexPerm ⟨w, hw⟩ else
    if HasDirAt (M₀ := M₁) (hw := hw) a j then ψ.edgePerm a else ψ.edgePerm b

omit [T₀.Loopless] in
include hψv in
theorem vertexRel_iff_of_iso (i j : Fin d) :
    M₁.vertexRel ⟨w, hw⟩ i j ↔
      M₂.vertexRel ⟨w, hw⟩ (ψ.vertexPerm ⟨w, hw⟩ i) (ψ.vertexPerm ⟨w, hw⟩ j) := by
  rw [ψ.vertexRel_iff, hψv]

include hψv hψe ha hb in
theorem vertexRel_sideChoice (j : Fin d) :
    M₂.vertexRel ⟨w, hw⟩ (ψ.vertexPerm ⟨w, hw⟩ j) (sideChoice hw ψ X a b j j) := by
  unfold sideChoice
  split_ifs
  · exact (M₂.vertexRel _).iseqv.refl _
  · exact ψ.vertexRel_vertexPerm_edgePerm hψv hψe ⟨w, hw⟩ a ha j
  · exact ψ.vertexRel_vertexPerm_edgePerm hψv hψe ⟨w, hw⟩ b hb j

include hψv in
theorem sideChoice_congr {j k : Fin d}
    (h : M₂.vertexRel ⟨w, hw⟩ (ψ.vertexPerm ⟨w, hw⟩ j) (ψ.vertexPerm ⟨w, hw⟩ k)) :
    sideChoice hw ψ X a b j = sideChoice hw ψ X a b k := by
  have h' := (vertexRel_iff_of_iso hw ψ hψv j k).mpr h
  unfold sideChoice
  rw [propext (twoDir_congr X h'), propext (hasDirAt_congr hw a h')]

/-- The permutation over the new vertex of the side `X`. -/
noncomputable def sidePerm : Equiv.Perm (Fin d) :=
  gluePerm (M₂.vertexRel ⟨w, hw⟩) (ψ.vertexPerm ⟨w, hw⟩) (sideChoice hw ψ X a b)
    (fun _ _ h ↦ sideChoice_congr hw ψ hψv X a b h) (vertexRel_sideChoice hw ψ hψv hψe X a b ha hb)

theorem sidePerm_apply (j : Fin d) :
    sidePerm hw ψ hψv hψe X a b ha hb j = sideChoice hw ψ X a b j j := rfl

theorem vertexRel_sidePerm (j : Fin d) :
    M₂.vertexRel ⟨w, hw⟩ (ψ.vertexPerm ⟨w, hw⟩ j) (sidePerm hw ψ hψv hψe X a b ha hb j) :=
  vertexRel_sideChoice hw ψ hψv hψe X a b ha hb j

omit [T₀.Loopless] in
include hψv hψe in
/-- `ψ_e(j)` lies in the class of `ψ_w(j)`, and so in the class over `w` of `ψ_w(i)` for `i ∼ j`. -/
theorem vertexRel_edgePerm_of_vertexRel {t : E(T₀)} (ht : T₀.Inc t.val w) {i j : Fin d}
    (hij : M₁.vertexRel ⟨w, hw⟩ i j) :
    M₂.vertexRel ⟨w, hw⟩ (ψ.vertexPerm ⟨w, hw⟩ i) (ψ.edgePerm t j) :=
  (M₂.vertexRel _).iseqv.trans ((vertexRel_iff_of_iso hw ψ hψv i j).mp hij)
    (ψ.vertexRel_vertexPerm_edgePerm hψv hψe ⟨w, hw⟩ t ht j)

/-- The side relations correspond through `sidePerm`. -/
theorem sideRel_sidePerm_iff (hab : a ≠ b)
    (hX : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ X ↔ t = a ∨ t = b))
    (hdang₁ : W4DanglingEdge (M₀ := M₁) (w := w)) (hdang₂ : W4DanglingEdge (M₀ := M₂) (w := w))
    (hinj₁ : ∀ i : Fin d, Set.InjOn M₁.toDTMorphism.edgeMap (M₁.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₁.vertexRel x))))
    (hinj₂ : ∀ i : Fin d, Set.InjOn M₂.toDTMorphism.edgeMap (M₂.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₂.vertexRel x))))
    (i j : Fin d) :
    sideRel M₁ hw X i j ↔ sideRel M₂ hw X (sidePerm hw ψ hψv hψe X a b ha hb i)
      (sidePerm hw ψ hψv hψe X a b ha hb j) := by
  classical
  set ρ := sidePerm hw ψ hψv hψe X a b ha hb
  set πw := ψ.vertexPerm ⟨w, hw⟩
  by_cases hij : M₁.vertexRel ⟨w, hw⟩ i j
  · have hσ : sideChoice hw ψ X a b j = sideChoice hw ψ X a b i :=
      sideChoice_congr hw ψ hψv X a b ((vertexRel_iff_of_iso hw ψ hψv j i).mp
        ((M₁.vertexRel _).iseqv.symm hij))
    have hρi : ρ i = sideChoice hw ψ X a b i i := rfl
    have hρj : ρ j = sideChoice hw ψ X a b i j := by
      rw [show ρ j = sideChoice hw ψ X a b j j from rfl, hσ]
    have hii := (M₁.vertexRel ⟨w, hw⟩).iseqv.refl i
    have hw2 := (vertexRel_iff_of_iso hw ψ hψv i j).mp hij
    have h2iff := twoDir_iff_of_iso hw ψ hψv hψe hab ha hb hX (hinj₁ i) (hinj₂ (πw i))
    rw [hρi, hρj]
    unfold sideChoice
    by_cases h2 : TwoDir (M₀ := M₁) hw X i
    · simp only [h2, ↓reduceIte]
      exact ⟨fun _ ↦ sideRel_of_twoDir hw (h2iff.mp h2) ((M₂.vertexRel _).iseqv.refl _) hw2,
        fun _ ↦ sideRel_of_twoDir hw h2 hii hij⟩
    · have h2' : ¬ TwoDir (M₀ := M₂) hw X (πw i) := fun h ↦ h2 (h2iff.mpr h)
      by_cases hda : HasDirAt (M₀ := M₁) (hw := hw) a i
      · simp only [h2, hda, ↓reduceIte]
        have hda' := (hasDirAt_iff_of_iso hw ψ hψv hψe ha i).mp hda
        rw [sideRel_iff_edgeRel_a hw hab ha hX hdang₁ (hinj₁ i) h2 hda hii hij,
          sideRel_iff_edgeRel_a hw hab ha hX hdang₂ (hinj₂ (πw i)) h2' hda'
            (vertexRel_edgePerm_of_vertexRel hw ψ hψv hψe ha hii)
            (vertexRel_edgePerm_of_vertexRel hw ψ hψv hψe ha hij), ψ.edgeRel_iff, hψe]
      · simp only [h2, hda, ↓reduceIte]
        have hda' : ¬ HasDirAt (M₀ := M₂) (hw := hw) a (πw i) := fun h ↦
          hda ((hasDirAt_iff_of_iso hw ψ hψv hψe ha i).mpr h)
        rw [sideRel_iff_edgeRel_b hw hb hX hdang₁ h2 hda hii hij,
          sideRel_iff_edgeRel_b hw hb hX hdang₂ h2' hda'
            (vertexRel_edgePerm_of_vertexRel hw ψ hψv hψe hb hii)
            (vertexRel_edgePerm_of_vertexRel hw ψ hψv hψe hb hij), ψ.edgeRel_iff, hψe]
  · refine ⟨fun h ↦ absurd (sideRel_le (M₀ := M₁) hw X h) hij, fun h ↦ absurd ?_ hij⟩
    have h' := sideRel_le (M₀ := M₂) hw X h
    have hi := vertexRel_sidePerm hw ψ hψv hψe X a b ha hb i
    have hj := vertexRel_sidePerm hw ψ hψv hψe X a b ha hb j
    exact (vertexRel_iff_of_iso hw ψ hψv i j).mpr ((M₂.vertexRel _).iseqv.trans hi
      ((M₂.vertexRel _).iseqv.trans h' ((M₂.vertexRel _).iseqv.symm hj)))

/-- The re-matching over the edge `e` of the dangling sheets: `ψ_f ∘ ψ_e⁻¹` on the classes of `∼w`
(of `M₂`) where `P` holds, the identity elsewhere. -/
noncomputable def rematchChoice (e f : E(T₀)) (P : Fin d → Prop) (k : Fin d) :
    Equiv.Perm (Fin d) := by
  classical
  exact if P k then ψ.edgePerm f * (ψ.edgePerm e).symm else 1

omit [T₀.Loopless] in
include hψv hψe in
theorem vertexRel_rematchChoice {e f : E(T₀)} (he : T₀.Inc e.val w) (hf : T₀.Inc f.val w)
    (P : Fin d → Prop) (k : Fin d) :
    M₂.vertexRel ⟨w, hw⟩ ((1 : Equiv.Perm (Fin d)) k) (rematchChoice ψ e f P k k) := by
  classical
  unfold rematchChoice
  split_ifs
  · obtain ⟨j, rfl⟩ := (ψ.edgePerm e).surjective k
    rw [Equiv.Perm.mul_apply, Equiv.symm_apply_apply, Equiv.Perm.one_apply]
    exact (M₂.vertexRel _).iseqv.trans
      ((M₂.vertexRel _).iseqv.symm (ψ.vertexRel_vertexPerm_edgePerm hψv hψe ⟨w, hw⟩ e he j))
      (ψ.vertexRel_vertexPerm_edgePerm hψv hψe ⟨w, hw⟩ f hf j)
  · exact (M₂.vertexRel _).iseqv.refl _

/-- The re-matching permutation `τ_e`. -/
noncomputable def rematch {e f : E(T₀)} (he : T₀.Inc e.val w) (hf : T₀.Inc f.val w)
    (P : Fin d → Prop) (hP : ∀ j k, M₂.vertexRel ⟨w, hw⟩ j k → (P j ↔ P k)) :
    Equiv.Perm (Fin d) :=
  gluePerm (M₂.vertexRel ⟨w, hw⟩) 1 (rematchChoice ψ e f P)
    (fun j k h ↦ by
      unfold rematchChoice
      rw [propext (hP j k h)])
    (vertexRel_rematchChoice hw ψ hψv hψe he hf P)

omit [T₀.Loopless] in
theorem rematch_apply {e f : E(T₀)} (he : T₀.Inc e.val w) (hf : T₀.Inc f.val w)
    (P : Fin d → Prop) (hP) (k : Fin d) :
    rematch hw ψ hψv hψe he hf P hP k = rematchChoice ψ e f P k k := rfl

omit [T₀.Loopless] in
theorem rematch_eq_self {e f : E(T₀)} (he : T₀.Inc e.val w) (hf : T₀.Inc f.val w)
    (P : Fin d → Prop) (hP) {k : Fin d} (hk : ¬ P k) :
    rematch hw ψ hψv hψe he hf P hP k = k := by
  classical
  rw [rematch_apply]
  unfold rematchChoice
  simp only [hk, ↓reduceIte, Equiv.Perm.one_apply]

omit [T₀.Loopless] in
theorem rematch_edgePerm {e f : E(T₀)} (he : T₀.Inc e.val w) (hf : T₀.Inc f.val w)
    (P : Fin d → Prop) (hP) {j : Fin d} (hj : P (ψ.edgePerm e j)) :
    rematch hw ψ hψv hψe he hf P hP (ψ.edgePerm e j) = ψ.edgePerm f j := by
  classical
  rw [rematch_apply]
  unfold rematchChoice
  simp only [hj, ↓reduceIte, Equiv.Perm.mul_apply, Equiv.symm_apply_apply]

omit [T₀.Loopless] in
/-- `τ_e` moves only sheets in classes where `P` holds. -/
theorem of_rematch_ne {e f : E(T₀)} (he : T₀.Inc e.val w) (hf : T₀.Inc f.val w)
    (P : Fin d → Prop) (hP) {k : Fin d} (hk : rematch hw ψ hψv hψe he hf P hP k ≠ k) : P k := by
  by_contra h
  exact hk (rematch_eq_self hw ψ hψv hψe he hf P hP h)

/-- The classes (of `M₂`) where `τ_a` re-matches: no two directions on `X`, none above `a`. -/
def PA (k : Fin d) : Prop :=
  ¬ TwoDir (M₀ := M₂) hw X k ∧ ¬ HasDirAt (M₀ := M₂) (hw := hw) a k

/-- The classes where `τ_b` re-matches: no two directions on `X`, one above `a`. -/
def PB (k : Fin d) : Prop :=
  ¬ TwoDir (M₀ := M₂) hw X k ∧ HasDirAt (M₀ := M₂) (hw := hw) a k

theorem pA_congr {j k : Fin d} (h : M₂.vertexRel ⟨w, hw⟩ j k) :
    PA (M₂ := M₂) hw X a j ↔ PA (M₂ := M₂) hw X a k := by
  unfold PA
  rw [twoDir_congr X h, hasDirAt_congr hw a h]

theorem pB_congr {j k : Fin d} (h : M₂.vertexRel ⟨w, hw⟩ j k) :
    PB (M₂ := M₂) hw X a j ↔ PB (M₂ := M₂) hw X a k := by
  unfold PB
  rw [twoDir_congr X h, hasDirAt_congr hw a h]

/-- `τ_a`: the dangling sheets over `a` go where `ψ_b` sends them. -/
noncomputable def tauA : Equiv.Perm (Fin d) :=
  rematch hw ψ hψv hψe ha hb (PA (M₂ := M₂) hw X a) fun _ _ h ↦ pA_congr hw X a h

/-- `τ_b`: the dangling sheets over `b` go where `ψ_a` sends them. -/
noncomputable def tauB : Equiv.Perm (Fin d) :=
  rematch hw ψ hψv hψe hb ha (PB (M₂ := M₂) hw X a) fun _ _ h ↦ pB_congr hw X a h

variable {X a b} in
include hψv hψe ha hb in
/-- The predicates of a class carry over to the class of `ψ_w(j)`. -/
theorem twoDir_hasDirAt_of_vertexRel (hab : a ≠ b)
    (hX : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ X ↔ t = a ∨ t = b))
    (hinj₁ : ∀ i : Fin d, Set.InjOn M₁.toDTMorphism.edgeMap (M₁.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₁.vertexRel x))))
    (hinj₂ : ∀ i : Fin d, Set.InjOn M₂.toDTMorphism.edgeMap (M₂.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₂.vertexRel x))))
    {j k : Fin d} (hk : M₂.vertexRel ⟨w, hw⟩ (ψ.vertexPerm ⟨w, hw⟩ j) k) :
    (TwoDir (M₀ := M₂) hw X k ↔ TwoDir (M₀ := M₁) hw X j) ∧
      (HasDirAt (M₀ := M₂) (hw := hw) a k ↔ HasDirAt (M₀ := M₁) (hw := hw) a j) :=
  ⟨(twoDir_congr X hk).symm.trans
      (twoDir_iff_of_iso hw ψ hψv hψe hab ha hb hX (hinj₁ j) (hinj₂ _)).symm,
    (hasDirAt_congr hw a hk).symm.trans (hasDirAt_iff_of_iso hw ψ hψv hψe ha j).symm⟩

/-- At `a`: the sheet `τ_a(ψ_a(j))` is with `ρ_X(j)` over the new vertex. -/
theorem sideRel_tauA (hab : a ≠ b)
    (hX : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ X ↔ t = a ∨ t = b))
    (hinj₁ : ∀ i : Fin d, Set.InjOn M₁.toDTMorphism.edgeMap (M₁.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₁.vertexRel x))))
    (hinj₂ : ∀ i : Fin d, Set.InjOn M₂.toDTMorphism.edgeMap (M₂.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₂.vertexRel x)))) (j : Fin d) :
    sideRel M₂ hw X (sidePerm hw ψ hψv hψe X a b ha hb j)
      (tauA hw ψ hψv hψe X a b ha hb (ψ.edgePerm a j)) := by
  classical
  have hk := vertexRel_edgePerm_of_vertexRel hw ψ hψv hψe ha ((M₁.vertexRel _).iseqv.refl j)
  obtain ⟨h2, hda⟩ := twoDir_hasDirAt_of_vertexRel hw ψ hψv hψe ha hb hab hX hinj₁ hinj₂ hk
  rw [sidePerm_apply]
  unfold sideChoice tauA
  by_cases ht : TwoDir (M₀ := M₁) hw X j
  · simp only [ht, ↓reduceIte]
    rw [rematch_eq_self hw ψ hψv hψe ha hb _ _ (fun h ↦ h.1 (h2.mpr ht))]
    exact sideRel_of_twoDir hw (h2.mpr ht |> (twoDir_congr X hk).mpr)
      ((M₂.vertexRel _).iseqv.refl _) hk
  · by_cases hd : HasDirAt (M₀ := M₁) (hw := hw) a j
    · simp only [ht, hd, ↓reduceIte]
      rw [rematch_eq_self hw ψ hψv hψe ha hb _ _ (fun h ↦ h.2 (hda.mpr hd))]
    · simp only [ht, hd, ↓reduceIte]
      rw [rematch_edgePerm hw ψ hψv hψe ha hb _ _ ⟨fun h ↦ ht (h2.mp h), fun h ↦ hd (hda.mp h)⟩]

/-- At `b`: the sheet `τ_b(ψ_b(j))` is with `ρ_X(j)` over the new vertex. -/
theorem sideRel_tauB (hab : a ≠ b)
    (hX : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ X ↔ t = a ∨ t = b))
    (hinj₁ : ∀ i : Fin d, Set.InjOn M₁.toDTMorphism.edgeMap (M₁.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₁.vertexRel x))))
    (hinj₂ : ∀ i : Fin d, Set.InjOn M₂.toDTMorphism.edgeMap (M₂.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₂.vertexRel x)))) (j : Fin d) :
    sideRel M₂ hw X (sidePerm hw ψ hψv hψe X a b ha hb j)
      (tauB hw ψ hψv hψe X a b ha hb (ψ.edgePerm b j)) := by
  classical
  have hk := vertexRel_edgePerm_of_vertexRel hw ψ hψv hψe hb ((M₁.vertexRel _).iseqv.refl j)
  obtain ⟨h2, hda⟩ := twoDir_hasDirAt_of_vertexRel hw ψ hψv hψe ha hb hab hX hinj₁ hinj₂ hk
  rw [sidePerm_apply]
  unfold sideChoice tauB
  by_cases ht : TwoDir (M₀ := M₁) hw X j
  · simp only [ht, ↓reduceIte]
    rw [rematch_eq_self hw ψ hψv hψe hb ha _ _ (fun h ↦ h.1 (h2.mpr ht))]
    exact sideRel_of_twoDir hw (h2.mpr ht |> (twoDir_congr X hk).mpr)
      ((M₂.vertexRel _).iseqv.refl _) hk
  · by_cases hd : HasDirAt (M₀ := M₁) (hw := hw) a j
    · simp only [ht, hd, ↓reduceIte]
      rw [rematch_edgePerm hw ψ hψv hψe hb ha _ _ ⟨fun h ↦ ht (h2.mp h), hda.mpr hd⟩]
    · simp only [ht, hd, ↓reduceIte]
      rw [rematch_eq_self hw ψ hψv hψe hb ha _ _ (fun h ↦ hd (hda.mp h.2))]

/-- `τ_a` moves only dangling sheets over `a` in non-dangling classes. -/
theorem tauA_moved (hdng₂ : M₂.toDTMorphism.DanglingNoGlue) {k : Fin d}
    (hk : tauA hw ψ hψv hψe X a b ha hb k ≠ k) :
    M₂.graph.IsDanglingEdge (⟨a, Quotient.mk _ k⟩ : Σ t : E(T₀), Quotient (M₂.edgeRel t)) ∧
      ¬ M₂.graph.IsDanglingVertex
        (⟨⟨w, hw⟩, Quotient.mk _ k⟩ : Σ x : V(T₀), Quotient (M₂.vertexRel x)) := by
  have hP := of_rematch_ne hw ψ hψv hψe ha hb _ _ hk
  refine ⟨by_contra fun hnd ↦ hP.2 ((hasDirAt_iff_exists hw ha).mpr
    ⟨k, (M₂.vertexRel _).iseqv.refl k, hnd⟩), fun hd ↦ hk ?_⟩
  have hrel := vertexRel_rematchChoice hw ψ hψv hψe ha hb (PA (M₂ := M₂) hw X a) k
  rw [Equiv.Perm.one_apply] at hrel
  exact eq_of_vertexRel_of_isDanglingVertex M₂ hdng₂ hd hrel

/-- `τ_b` moves only dangling sheets over `b` in non-dangling classes. -/
theorem tauB_moved (hab : a ≠ b)
    (hX : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ X ↔ t = a ∨ t = b))
    (hinj₂ : ∀ i : Fin d, Set.InjOn M₂.toDTMorphism.edgeMap (M₂.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₂.vertexRel x))))
    (hdng₂ : M₂.toDTMorphism.DanglingNoGlue) {k : Fin d}
    (hk : tauB hw ψ hψv hψe X a b ha hb k ≠ k) :
    M₂.graph.IsDanglingEdge (⟨b, Quotient.mk _ k⟩ : Σ t : E(T₀), Quotient (M₂.edgeRel t)) ∧
      ¬ M₂.graph.IsDanglingVertex
        (⟨⟨w, hw⟩, Quotient.mk _ k⟩ : Σ x : V(T₀), Quotient (M₂.vertexRel x)) := by
  have hP := of_rematch_ne hw ψ hψv hψe hb ha _ _ hk
  refine ⟨by_contra fun hnd ↦ hP.1 ((twoDir_iff hab hX (hinj₂ k)).mpr ⟨hP.2,
    (hasDirAt_iff_exists hw hb).mpr ⟨k, (M₂.vertexRel _).iseqv.refl k, hnd⟩⟩), fun hd ↦ hk ?_⟩
  have hrel := vertexRel_rematchChoice hw ψ hψv hψe hb ha (PB (M₂ := M₂) hw X a) k
  rw [Equiv.Perm.one_apply] at hrel
  exact eq_of_vertexRel_of_isDanglingVertex M₂ hdng₂ hd hrel

end SidePerm

/-- DV19, §6.7, Case {w4} (L2955): two datums on `T₀.regrow w S` that agree off `w` with
`M₁ ≅ M₂` (over the identity of `T₀`) and carry the {w4} relations over the new cells are
isomorphic. Here `w` has the four edges `a`, `b` (in `S`) and `p`, `q`, and both `M₁`, `M₂` have
`r = 0` above `w`, dangling-no-glue and distinct directions above distinct edges. -/
theorem exists_iso {M₁ M₂ : GluingDatum T₀ d} (ψ : M₁.Iso M₂)
    (hψv : ∀ v, ψ.tree.vertexEquiv v = v) (hψe : ∀ e, ψ.tree.edgeEquiv e = e) {S : Set β}
    {a b p q : E(T₀)} (hab : a ≠ b) (hpq : p ≠ q) (hap : a ≠ p) (haq : a ≠ q) (hbp : b ≠ p)
    (hbq : b ≠ q) (ha : T₀.Inc a.val w) (hb : T₀.Inc b.val w) (hp : T₀.Inc p.val w)
    (hq : T₀.Inc q.val w)
    (hS : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ S ↔ t = a ∨ t = b))
    (hSc : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ Sᶜ ↔ t = p ∨ t = q))
    (hdng₁ : M₁.toDTMorphism.DanglingNoGlue) (hdng₂ : M₂.toDTMorphism.DanglingNoGlue)
    (hr0₁ : ∀ i : Fin d,
      M₁.toDTMorphism.r ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₁.mem_vertexSet_graph _⟩ = 0)
    (hr0₂ : ∀ i : Fin d,
      M₂.toDTMorphism.r ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₂.mem_vertexSet_graph _⟩ = 0)
    (hinj₁ : ∀ i : Fin d, Set.InjOn M₁.toDTMorphism.edgeMap (M₁.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₁.vertexRel x))))
    (hinj₂ : ∀ i : Fin d, Set.InjOn M₂.toDTMorphism.edgeMap (M₂.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₂.vertexRel x))))
    {D₁ D₂ : GluingDatum (T₀.regrow w S) d}
    (hD₁v : ∀ z : V(T₀), z.val ≠ w →
      D₁.vertexRel ⟨some z.val, some_mem_vertexSet_regrow.mpr z.prop⟩ = M₁.vertexRel z)
    (hD₂v : ∀ z : V(T₀), z.val ≠ w →
      D₂.vertexRel ⟨some z.val, some_mem_vertexSet_regrow.mpr z.prop⟩ = M₂.vertexRel z)
    (hD₁e : ∀ s : E(T₀),
      D₁.edgeRel ⟨some s.val, (some_mem_edgeSet_regrow hw).mpr s.prop⟩ = M₁.edgeRel s)
    (hD₂e : ∀ s : E(T₀),
      D₂.edgeRel ⟨some s.val, (some_mem_edgeSet_regrow hw).mpr s.prop⟩ = M₂.edgeRel s)
    (hD₁u : D₁.vertexRel (regrowU hw) = w4ru M₁ hw S)
    (hD₂u : D₂.vertexRel (regrowU hw) = w4ru M₂ hw S)
    (hD₁n : D₁.vertexRel regrowV = w4rv M₁ hw S) (hD₂n : D₂.vertexRel regrowV = w4rv M₂ hw S)
    (hD₁t : D₁.edgeRel (regrowT hw) = w4rt M₁ hw S)
    (hD₂t : D₂.edgeRel (regrowT hw) = w4rt M₂ hw S) :
    ∃ φ : D₁.Iso D₂, (∀ e, φ.tree.edgeEquiv e = e) ∧
      ∀ (s : E(T₀)) (hs : some s.val ∈ E(T₀.regrow w S)) (k : Fin d),
        ¬ M₂.graph.IsDanglingEdge ⟨s, Quotient.mk _ (ψ.edgePerm s k)⟩ →
          φ.edgePerm ⟨some s.val, hs⟩ k = ψ.edgePerm s k := by
  classical
  have hT : T₀.IsForest := M₁.isTree.isForest
  have hdang₁ := w4DanglingEdge_of_danglingNoGlue (M₀ := M₁) (w := w) hdng₁
  have hdang₂ := w4DanglingEdge_of_danglingNoGlue (M₀ := M₂) (w := w) hdng₂
  set πw := ψ.vertexPerm ⟨w, hw⟩
  set ρu := sidePerm hw ψ hψv hψe S a b ha hb
  set ρv := sidePerm hw ψ hψv hψe Sᶜ p q hp hq
  have hρu : ∀ i j, sideRel M₁ hw S i j ↔ sideRel M₂ hw S (ρu i) (ρu j) :=
    sideRel_sidePerm_iff hw ψ hψv hψe S a b ha hb hab hS hdang₁ hdang₂ hinj₁ hinj₂
  have hρv : ∀ i j, sideRel M₁ hw Sᶜ i j ↔ sideRel M₂ hw Sᶜ (ρv i) (ρv j) :=
    sideRel_sidePerm_iff hw ψ hψv hψe Sᶜ p q hp hq hpq hSc hdang₁ hdang₂ hinj₁ hinj₂
  have hu := vertexRel_sidePerm hw ψ hψv hψe S a b ha hb
  have hv := vertexRel_sidePerm hw ψ hψv hψe Sᶜ p q hp hq
  -- the new edge: `ρ_v` on classes with two directions on `S`, `ρ_u` elsewhere
  let σt : Fin d → Equiv.Perm (Fin d) := fun j ↦ if TwoDir (M₀ := M₁) hw S j then ρv else ρu
  have hσt : ∀ j k, M₂.vertexRel ⟨w, hw⟩ (πw j) (πw k) → σt j = σt k := fun j k h ↦ by
    have h' := (vertexRel_iff_of_iso hw ψ hψv j k).mpr h
    simp only [σt]
    rw [propext (twoDir_congr S h')]
  have hclt : ∀ j, M₂.vertexRel ⟨w, hw⟩ (πw j) (σt j j) := fun j ↦ by
    simp only [σt]
    split_ifs
    exacts [hv j, hu j]
  set ρt := gluePerm (M₂.vertexRel ⟨w, hw⟩) πw σt hσt hclt
  have hρt_apply : ∀ j, ρt j = σt j j := fun j ↦ rfl
  -- two directions on a side correspond along `ψ`
  have h2S : ∀ j, TwoDir (M₀ := M₁) hw S j ↔ TwoDir (M₀ := M₂) hw S (πw j) := fun j ↦
    twoDir_iff_of_iso hw ψ hψv hψe hab ha hb hS (hinj₁ j) (hinj₂ _)
  have h2V : ∀ j, TwoDir (M₀ := M₁) hw Sᶜ j ↔ TwoDir (M₀ := M₂) hw Sᶜ (πw j) := fun j ↦
    twoDir_iff_of_iso hw ψ hψv hψe hpq hp hq hSc (hinj₁ j) (hinj₂ _)
  -- without two directions on `S`, the side `Sᶜ` is whole on the class
  have hwhole₁ : ∀ i, ¬ TwoDir (M₀ := M₁) hw S i → ∀ j k, M₁.vertexRel ⟨w, hw⟩ i j →
      M₁.vertexRel ⟨w, hw⟩ i k → sideRel M₁ hw Sᶜ j k := fun i hi j k hj hk ↦ by
    by_cases h : TwoDir (M₀ := M₁) hw Sᶜ i
    · exact sideRel_of_twoDir hw h hj hk
    · exact sideRel_of_not_twoDir hw hdng₁ hr0₁ h (by rwa [compl_compl]) hj hk
  have hwhole₂ : ∀ i, ¬ TwoDir (M₀ := M₂) hw S i → ∀ j k, M₂.vertexRel ⟨w, hw⟩ i j →
      M₂.vertexRel ⟨w, hw⟩ i k → sideRel M₂ hw Sᶜ j k := fun i hi j k hj hk ↦ by
    by_cases h : TwoDir (M₀ := M₂) hw Sᶜ i
    · exact sideRel_of_twoDir hw h hj hk
    · exact sideRel_of_not_twoDir hw hdng₂ hr0₂ h (by rwa [compl_compl]) hj hk
  -- the re-matchings
  let τ : E(T₀) → Equiv.Perm (Fin d) := fun e ↦
    if e = a then tauA hw ψ hψv hψe S a b ha hb else
    if e = b then tauB hw ψ hψv hψe S a b ha hb else
    if e = p then tauA hw ψ hψv hψe Sᶜ p q hp hq else
    if e = q then tauB hw ψ hψv hψe Sᶜ p q hp hq else 1
  have hτa : τ a = tauA hw ψ hψv hψe S a b ha hb := by simp [τ]
  have hτb : τ b = tauB hw ψ hψv hψe S a b ha hb := by simp [τ, hab.symm]
  have hτp : τ p = tauA hw ψ hψv hψe Sᶜ p q hp hq := by simp [τ, hap.symm, hbp.symm]
  have hτq : τ q = tauB hw ψ hψv hψe Sᶜ p q hp hq := by
    simp [τ, haq.symm, hbq.symm, hpq.symm]
  -- `τ_e` moves only dangling sheets over `e` in non-dangling classes
  have hmoved : ∀ e : E(T₀), ∀ k, τ e k ≠ k →
      M₂.graph.IsDanglingEdge (⟨e, Quotient.mk _ k⟩ : Σ t : E(T₀), Quotient (M₂.edgeRel t)) ∧
        ¬ M₂.graph.IsDanglingVertex
          (⟨⟨w, hw⟩, Quotient.mk _ k⟩ : Σ x : V(T₀), Quotient (M₂.vertexRel x)) := by
    intro e k hk
    by_cases hea : e = a
    · subst hea
      rw [hτa] at hk
      exact tauA_moved hw ψ hψv hψe S e b ha hb hdng₂ hk
    by_cases heb : e = b
    · subst heb
      rw [hτb] at hk
      exact tauB_moved hw ψ hψv hψe S a e ha hb hab hS hinj₂ hdng₂ hk
    by_cases hep : e = p
    · subst hep
      rw [hτp] at hk
      exact tauA_moved hw ψ hψv hψe Sᶜ e q hp hq hdng₂ hk
    by_cases heq : e = q
    · subst heq
      rw [hτq] at hk
      exact tauB_moved hw ψ hψv hψe Sᶜ p e hp hq hpq hSc hinj₂ hdng₂ hk
    · exact absurd (by simp [τ, hea, heb, hep, heq]) hk
  suffices hfin : ∃ φ : D₁.Iso D₂, (∀ e, φ.tree.edgeEquiv e = e) ∧
      ∀ (b : β) (hb : some b ∈ E(T₀.regrow w S)) (k : Fin d),
        φ.edgePerm ⟨some b, hb⟩ k =
          branchPermEdge T₀ w τ b (ψ.edgePerm ⟨b, (some_mem_edgeSet_regrow hw).mp hb⟩ k) by
    obtain ⟨φ, hφt, hφe⟩ := hfin
    exact ⟨φ, hφt, fun s hs k hnd ↦ by
      rw [hφe]
      exact branchPermEdge_apply_of_not_isDanglingEdge hw hmoved s hnd⟩
  refine exists_iso_of_regrow hw hT ψ hψv hψe hD₁v hD₂v hD₁e hD₂e τ ?_ ?_ ρu ρv ρt ?_ ?_ ?_
    ?_ ?_ ?_ ?_
  · intro e y hl z hz
    exact M₂.comap_vertexRel_eq_of_beyond hdng₂ (w := ⟨w, hw⟩) (y := ⟨y, hl.right_mem⟩) hl
      (fun k hk ↦ hmoved e k hk) hz
  · intro e y hl s z hs hz
    exact M₂.comap_edgeRel_eq_of_beyond hdng₂ (w := ⟨w, hw⟩) (y := ⟨y, hl.right_mem⟩) hl
      (fun k hk ↦ hmoved e k hk) hs hz
  · rw [hD₁u, hD₂u]
    exact hρu
  · rw [hD₁n, hD₂n]
    exact hρv
  · rw [hD₁t, hD₂t]
    intro i j
    rw [w4rt, w4rt, Setoid.inf_iff_and, Setoid.inf_iff_and]
    change sideRel M₁ hw S i j ∧ sideRel M₁ hw Sᶜ i j ↔
      sideRel M₂ hw S (ρt i) (ρt j) ∧ sideRel M₂ hw Sᶜ (ρt i) (ρt j)
    by_cases hij : M₁.vertexRel ⟨w, hw⟩ i j
    · have hσ := hσt j i ((vertexRel_iff_of_iso hw ψ hψv j i).mp
        ((M₁.vertexRel _).iseqv.symm hij))
      have hw2 := (vertexRel_iff_of_iso hw ψ hψv i j).mp hij
      have hii := (M₁.vertexRel ⟨w, hw⟩).iseqv.refl i
      rw [hρt_apply, hρt_apply, hσ]
      by_cases ht : TwoDir (M₀ := M₁) hw S i
      · simp only [σt, ht, ↓reduceIte]
        have ht' := (h2S i).mp ht
        have hvi := hv i
        have hvj := (M₂.vertexRel _).iseqv.trans hw2 (hv j)
        rw [← hρv]
        exact ⟨fun h ↦ ⟨sideRel_of_twoDir hw ht' hvi hvj, h.2⟩,
          fun h ↦ ⟨sideRel_of_twoDir hw ht hii hij, h.2⟩⟩
      · simp only [σt, ht, ↓reduceIte]
        have ht' : ¬ TwoDir (M₀ := M₂) hw S (πw i) := fun h ↦ ht ((h2S i).mpr h)
        have hui := hu i
        have huj := (M₂.vertexRel _).iseqv.trans hw2 (hu j)
        rw [← hρu]
        exact ⟨fun h ↦ ⟨h.1, hwhole₂ _ ht' _ _ hui huj⟩,
          fun h ↦ ⟨h.1, hwhole₁ i ht i j hii hij⟩⟩
    · refine ⟨fun h ↦ absurd (sideRel_le (M₀ := M₁) hw S h.1) hij, fun h ↦ absurd ?_ hij⟩
      have h' := sideRel_le (M₀ := M₂) hw S h.1
      have hi := hclt i
      have hj := hclt j
      rw [← hρt_apply] at hi hj
      exact (vertexRel_iff_of_iso hw ψ hψv i j).mpr ((M₂.vertexRel _).iseqv.trans hi
        ((M₂.vertexRel _).iseqv.trans h' ((M₂.vertexRel _).iseqv.symm hj)))
  · intro e he heS j
    rw [hD₂u]
    rcases (hS e he).mp heS with rfl | rfl
    · rw [hτa]
      exact sideRel_tauA hw ψ hψv hψe S e b ha hb hab hS hinj₁ hinj₂ j
    · rw [hτb]
      exact sideRel_tauB hw ψ hψv hψe S a e ha hb hab hS hinj₁ hinj₂ j
  · intro e he heS j
    rw [hD₂n]
    rcases (hSc e he).mp heS with rfl | rfl
    · rw [hτp]
      exact sideRel_tauA hw ψ hψv hψe Sᶜ e q hp hq hpq hSc hinj₁ hinj₂ j
    · rw [hτq]
      exact sideRel_tauB hw ψ hψv hψe Sᶜ p e hp hq hpq hSc hinj₁ hinj₂ j
  · intro j
    rw [hD₂u, hρt_apply]
    simp only [σt]
    split_ifs with ht
    · exact sideRel_of_twoDir hw ((h2S j).mp ht) (hu j) (hv j)
    · exact (sideRel M₂ hw S).iseqv.refl _
  · intro j
    rw [hD₂n, hρt_apply]
    simp only [σt]
    split_ifs with ht
    · exact (sideRel M₂ hw Sᶜ).iseqv.refl _
    · exact hwhole₂ _ (fun h ↦ ht ((h2S j).mpr h)) _ _ (hv j) (hu j)

/-- DV19, §6.7, Case {w4} (L2955): `exists_iso`, forgetting the permutations. -/
theorem nonempty_iso {M₁ M₂ : GluingDatum T₀ d} (ψ : M₁.Iso M₂)
    (hψv : ∀ v, ψ.tree.vertexEquiv v = v) (hψe : ∀ e, ψ.tree.edgeEquiv e = e) {S : Set β}
    {a b p q : E(T₀)} (hab : a ≠ b) (hpq : p ≠ q) (hap : a ≠ p) (haq : a ≠ q) (hbp : b ≠ p)
    (hbq : b ≠ q) (ha : T₀.Inc a.val w) (hb : T₀.Inc b.val w) (hp : T₀.Inc p.val w)
    (hq : T₀.Inc q.val w)
    (hS : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ S ↔ t = a ∨ t = b))
    (hSc : ∀ t : E(T₀), T₀.Inc t.val w → (t.val ∈ Sᶜ ↔ t = p ∨ t = q))
    (hdng₁ : M₁.toDTMorphism.DanglingNoGlue) (hdng₂ : M₂.toDTMorphism.DanglingNoGlue)
    (hr0₁ : ∀ i : Fin d,
      M₁.toDTMorphism.r ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₁.mem_vertexSet_graph _⟩ = 0)
    (hr0₂ : ∀ i : Fin d,
      M₂.toDTMorphism.r ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₂.mem_vertexSet_graph _⟩ = 0)
    (hinj₁ : ∀ i : Fin d, Set.InjOn M₁.toDTMorphism.edgeMap (M₁.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₁.vertexRel x))))
    (hinj₂ : ∀ i : Fin d, Set.InjOn M₂.toDTMorphism.edgeMap (M₂.graph.ndEdges
      (⟨⟨w, hw⟩, Quotient.mk _ i⟩ : Σ x : V(T₀), Quotient (M₂.vertexRel x))))
    {D₁ D₂ : GluingDatum (T₀.regrow w S) d}
    (hD₁v : ∀ z : V(T₀), z.val ≠ w →
      D₁.vertexRel ⟨some z.val, some_mem_vertexSet_regrow.mpr z.prop⟩ = M₁.vertexRel z)
    (hD₂v : ∀ z : V(T₀), z.val ≠ w →
      D₂.vertexRel ⟨some z.val, some_mem_vertexSet_regrow.mpr z.prop⟩ = M₂.vertexRel z)
    (hD₁e : ∀ s : E(T₀),
      D₁.edgeRel ⟨some s.val, (some_mem_edgeSet_regrow hw).mpr s.prop⟩ = M₁.edgeRel s)
    (hD₂e : ∀ s : E(T₀),
      D₂.edgeRel ⟨some s.val, (some_mem_edgeSet_regrow hw).mpr s.prop⟩ = M₂.edgeRel s)
    (hD₁u : D₁.vertexRel (regrowU hw) = w4ru M₁ hw S)
    (hD₂u : D₂.vertexRel (regrowU hw) = w4ru M₂ hw S)
    (hD₁n : D₁.vertexRel regrowV = w4rv M₁ hw S) (hD₂n : D₂.vertexRel regrowV = w4rv M₂ hw S)
    (hD₁t : D₁.edgeRel (regrowT hw) = w4rt M₁ hw S)
    (hD₂t : D₂.edgeRel (regrowT hw) = w4rt M₂ hw S) :
    Nonempty (D₁.Iso D₂) :=
  let ⟨φ, _⟩ := exists_iso hw ψ hψv hψe hab hpq hap haq hbp hbq ha hb hp hq hS hSc hdng₁ hdng₂
    hr0₁ hr0₂ hinj₁ hinj₂ hD₁v hD₂v hD₁e hD₂e hD₁u hD₂u hD₁n hD₂n hD₁t hD₂t
  ⟨φ⟩

end W4

end GluingDatum

end DV19
