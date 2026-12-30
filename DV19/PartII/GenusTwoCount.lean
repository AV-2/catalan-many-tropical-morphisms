/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.GenusTwoForms
public import DV19.PartII.VeryGeneral
public import DV19.PartIII.TWallBranch

/-!
# Theorem 1 at genus two (Var26, Theorem 1, `g = 2`)

At genus `g = 2` (`n = 1`, degree 2, three edges) Var26's Theorem 1 is the count `C₁ = 1`. Our
route for `g ≥ 4` (walls and moves, PartII/Theorem1) needs at least four vertices; at genus 2 we
count directly, from the classification of `𝔽𝔻₂` (Var26, Ex. 3.4,
`DV19.GluingDatum.IsFD.nonempty_iso_theta_or_dumbbell`):
* every marked branch over `H` has the open orthant as its cone and `|Mult| = 1`
  (`DV19.MarkedRep.cone_eq_of_one`, `DV19.MarkedRep.abs_signedMult_of_one`): its datum is
  isomorphic to a normal form, whose matrix is diagonal with positive entries;
* any two marked branches over `H` are equivalent (`DV19.MarkedRep.equiv_of_one`): both datums
  are isomorphic to the same normal form (the theta graph has no loop, the dumbbell has one), and
  the remaining edge permutation of `H(N)` keeps the loops, so it comes from an automorphism of the
  normal form; and there is one (`DV19.MarkedRep.nonempty_of_one`);
* so `markedCount H 1 λ y = 1 = C₁` for every positive `y`, general or not
  (`DV19.markedCount_eq_catalan_one`).

With the theorem for `n ≥ 2` this gives Theorem 1 for every even genus `g = 2n ≥ 2`
(`DV19.markedCount_eq_catalan_of_one_le`), and with it the unmarked counts
(`DV19.sum_fibre_absMult_eq_catalan_of_one_le`,
`DV19.sum_fullFibre_absMult_eq_catalan_of_one_le`).

## Main statements

* `DV19.markedCount_eq_catalan_one`, `DV19.markedCount_eq_catalan_of_one_le`.
* `DV19.sum_fibre_absMult_eq_catalan_of_one_le`, `DV19.sum_fullFibre_absMult_eq_catalan_of_one_le`.
-/

@[expose] public section

open Graph

namespace DV19

variable {α β : Type}

namespace GluingDatum

variable {T : Graph α β} [T.Loopless] [Fintype E(T)] {d : ℕ} {M : GluingDatum T d}

/-- A full-dimensional `M` has `H(M)` trivalent: valency at least 3 in `H(M)`, and at most the
non-dangling valency in `W/∼`, which is at most 3. -/
theorem IsFD.degree_combinatorialType_eq_three {g : ℤ} (hM : M.IsFD g)
    {x : Σ v : V(T), Quotient (M.vertexRel v)} (hx : x ∈ V(combinatorialType M.graph)) :
    (combinatorialType M.graph).degree x = 3 := by
  have hg := hM.two_le_genus
  have : M.graph.deleteDangling.Loopless :=
    ⟨fun e x h ↦ M.graph.not_isLoopAt e x (deleteDangling_isLink.mp h).1⟩
  have h3 := three_le_degree_combinatorialType M.connected_graph hg hx
  rw [degree_combinatorialType M.connected_graph hg hx] at h3 ⊢
  have hnd := hM.ndDegree_le_three x
  rw [degree_eq_incidenceCount]
  exact le_antisymm hnd (by rwa [degree_eq_incidenceCount] at h3)

end GluingDatum

namespace GenusTwoInternal

variable {T : Graph α β} [T.Loopless] {d : ℕ}

omit [T.Loopless] in
theorem isLoopEdge_typeEdgeEquiv {α' β' : Type} {T' : Graph α' β'} [T'.Loopless]
    {M : GluingDatum T d} {M' : GluingDatum T' d} (ψ : M.Iso M')
    {h : E(combinatorialType M.graph)} (hh : ∃ x, (combinatorialType M.graph).IsLoopAt h.val x) :
    ∃ x, (combinatorialType M'.graph).IsLoopAt (ψ.typeEdgeEquiv h).val x := by
  obtain ⟨x, hx⟩ := hh
  refine ⟨ψ.graphVertex x, ?_⟩
  rw [GluingDatum.Iso.typeEdgeEquiv_apply]
  exact isLink_combinatorialType_of_graphIso ψ.toGraphIso M.connected_graph
    (fun _ ↦ (GluingDatum.Iso.toGraphIso_vertexEquiv_apply _ _).symm)
    (fun _ ↦ (GluingDatum.Iso.toGraphIso_edgeEquiv_apply _ _).symm) hx

theorem isLoopEdge_typeEdgeEquiv_symm {α' β' : Type} {T' : Graph α' β'} [T'.Loopless]
    {M : GluingDatum T d} {M' : GluingDatum T' d} (ψ : M.Iso M')
    {h : E(combinatorialType M'.graph)} (hh : ∃ x, (combinatorialType M'.graph).IsLoopAt h.val x) :
    ∃ x, (combinatorialType M.graph).IsLoopAt (ψ.typeEdgeEquiv.symm h).val x := by
  have : ψ.symm.typeEdgeEquiv h = ψ.typeEdgeEquiv.symm h := by
    conv_lhs => rw [← ψ.typeEdgeEquiv.apply_symm_apply h]
    exact GluingDatum.Iso.typeEdgeEquiv_symm_apply ψ _
  exact this ▸ isLoopEdge_typeEdgeEquiv ψ.symm hh

end GenusTwoInternal

open CoreSanity GenusTwo GluingDatum GenusTwoInternal

namespace MarkedRep

variable {H : Graph α β}

theorem isFD_two (P : MarkedRep H 1) : P.datum.IsFD 2 := by
  have := P.isFD
  norm_num at this
  exact this

/-- At genus 2 the datum of a marked branch is isomorphic to a normal form (Var26, Ex. 3.4). -/
theorem nonempty_iso_of_one (P : MarkedRep H 1) :
    Nonempty (P.datum.Iso thetaDatum) ∨ Nonempty (P.datum.Iso dumbbellDatum) :=
  P.isFD_two.nonempty_iso_theta_or_dumbbell

/-- Var26, Ex. 3.4: at genus 2 every marked cone is the open orthant. -/
theorem cone_eq_of_one (P : MarkedRep H 1) (lam : E(H) ≃ Fin (6 * 1 - 3)) :
    (P.labelling lam).cone = {y | ∀ i, 0 < y i} := by
  rcases P.nonempty_iso_of_one with hψ | hψ <;> obtain ⟨ψ⟩ := hψ
  · let L' : thetaDatum.Labelling (6 * 1 - 3) (6 * 1 - 3) :=
      ⟨ψ.tree.edgeEquiv.symm.trans (P.labelling lam).tree,
        ψ.typeEdgeEquiv.symm.trans (P.labelling lam).source⟩
    rw [Labelling.cone_eq_of_iso ψ (L' := L') fun h ↦
      congrArg (P.labelling lam).source (ψ.typeEdgeEquiv.symm_apply_apply h), cone_thetaDatum]
  · let L' : dumbbellDatum.Labelling (6 * 1 - 3) (6 * 1 - 3) :=
      ⟨ψ.tree.edgeEquiv.symm.trans (P.labelling lam).tree,
        ψ.typeEdgeEquiv.symm.trans (P.labelling lam).source⟩
    rw [Labelling.cone_eq_of_iso ψ (L' := L') fun h ↦
      congrArg (P.labelling lam).source (ψ.typeEdgeEquiv.symm_apply_apply h), cone_dumbbellDatum]

/-- Var26, Ex. 3.4: at genus 2 every marked branch has `|Mult| = 1`. -/
theorem abs_signedMult_of_one (P : MarkedRep H 1) (lam : E(H) ≃ Fin (6 * 1 - 3)) :
    |(P.labelling lam).signedMult| = 1 := by
  rcases P.nonempty_iso_of_one with hψ | hψ <;> obtain ⟨ψ⟩ := hψ
  · let L' : thetaDatum.Labelling (6 * 1 - 3) (6 * 1 - 3) :=
      ⟨ψ.tree.edgeEquiv.symm.trans (P.labelling lam).tree,
        ψ.typeEdgeEquiv.symm.trans (P.labelling lam).source⟩
    rw [Labelling.abs_signedMult_eq_of_iso ψ (L' := L') fun h ↦
      congrArg (P.labelling lam).source (ψ.typeEdgeEquiv.symm_apply_apply h)]
    exact abs_signedMult_thetaDatum L'
  · let L' : dumbbellDatum.Labelling (6 * 1 - 3) (6 * 1 - 3) :=
      ⟨ψ.tree.edgeEquiv.symm.trans (P.labelling lam).tree,
        ψ.typeEdgeEquiv.symm.trans (P.labelling lam).source⟩
    rw [Labelling.abs_signedMult_eq_of_iso ψ (L' := L') fun h ↦
      congrArg (P.labelling lam).source (ψ.typeEdgeEquiv.symm_apply_apply h)]
    exact abs_signedMult_dumbbellDatum L'

/-- The edge permutation `ψ_Q ∘ ι_Q ∘ ι_P⁻¹ ∘ ψ_P⁻¹` from `H(N₁)` to `H(N₂)` through `H`. -/
noncomputable def _root_.DV19.GenusTwoInternal.transfer {α₁ β₁ α₂ β₂ : Type} {T₁ : Graph α₁ β₁}
    {T₂ : Graph α₂ β₂}
    [T₁.Loopless] [T₂.Loopless] {N₁ : GluingDatum T₁ 2} {N₂ : GluingDatum T₂ 2}
    (P Q : MarkedRep H 1) (ψP : P.datum.Iso N₁) (ψQ : Q.datum.Iso N₂) :
    E(combinatorialType N₁.graph) ≃ E(combinatorialType N₂.graph) :=
  ψP.typeEdgeEquiv.symm.trans
    (P.marking.edgeEquiv.symm.trans (Q.marking.edgeEquiv.trans ψQ.typeEdgeEquiv))

theorem _root_.DV19.GenusTwoInternal.isLoopEdge_transfer {α₁ β₁ α₂ β₂ : Type} {T₁ : Graph α₁ β₁}
    {T₂ : Graph α₂ β₂}
    [T₁.Loopless] [T₂.Loopless] {N₁ : GluingDatum T₁ 2} {N₂ : GluingDatum T₂ 2}
    (P Q : MarkedRep H 1) (ψP : P.datum.Iso N₁) (ψQ : Q.datum.Iso N₂)
    {h : E(combinatorialType N₁.graph)}
    (hh : ∃ x, (combinatorialType N₁.graph).IsLoopAt h.val x) :
    ∃ x, (combinatorialType N₂.graph).IsLoopAt (transfer P Q ψP ψQ h).val x := by
  -- the loop goes back to `H(P)`, to `H`, to `H(Q)` and to `H(N₂)` (Tau Ceti's
  -- `Graph.Iso.map_isLoopAt_iff` for the markings)
  obtain ⟨x, hx⟩ := isLoopEdge_typeEdgeEquiv_symm ψP hh
  obtain ⟨y, hy⟩ := P.marking.vertexEquiv.surjective ⟨x, hx.left_mem⟩
  have hH := (P.marking.map_isLoopAt_iff (P.marking.edgeEquiv.symm _) y).mp
    (by rw [Equiv.apply_symm_apply, hy]; exact hx)
  exact isLoopEdge_typeEdgeEquiv ψQ ⟨_, (Q.marking.map_isLoopAt_iff _ y).mpr hH⟩

/-- Two marked branches whose datums are isomorphic to one normal form `N` are equivalent once
the transfer permutation of `H(N)` comes from an automorphism of `N`. -/
theorem _root_.DV19.GenusTwoInternal.equiv_of_transfer {α' β' : Type} {T' : Graph α' β'}
    [T'.Loopless] {N : GluingDatum T' 2}
    {P Q : MarkedRep H 1} (ψP : P.datum.Iso N) (ψQ : Q.datum.Iso N) (a : N.Iso N)
    (ha : ∀ h, a.typeEdgeEquiv h = transfer P Q ψP ψQ h) : P.Equiv Q := by
  refine ⟨ψP.trans (a.trans ψQ.symm), fun x ↦ ?_⟩
  rw [Iso.typeEdgeEquiv_trans, Iso.typeEdgeEquiv_trans, ha]
  simp [transfer]

/-- Var26, Theorem 1 at genus 2: any two marked branches over `H` are equivalent. Both datums are
isomorphic to the same normal form (the edge permutation through `H` keeps the loops, and only
the dumbbell has them); the loop-preserving permutations of `H(N)` come from automorphisms of `N`
(all of `S₃` for the theta graph, the swap of the loops for the dumbbell). -/
theorem equiv_of_one (P Q : MarkedRep H 1) : P.Equiv Q := by
  rcases P.nonempty_iso_of_one with hP | hP <;>
    rcases Q.nonempty_iso_of_one with hQ | hQ <;> obtain ⟨ψP⟩ := hP <;> obtain ⟨ψQ⟩ := hQ
  · obtain ⟨a, ha⟩ := exists_typeEdgeEquiv_eq_theta (transfer P Q ψP ψQ)
    exact equiv_of_transfer ψP ψQ a ha
  · -- a loop of the dumbbell would come from a loop of `H(θ)`
    obtain ⟨x, hx⟩ := isLoopEdge_transfer Q P ψQ ψP (dumb_isLoopAt 0 (by decide))
    exact absurd hx (theta_not_isLoopAt _ x)
  · obtain ⟨x, hx⟩ := isLoopEdge_transfer P Q ψP ψQ (dumb_isLoopAt 0 (by decide))
    exact absurd hx (theta_not_isLoopAt _ x)
  · obtain ⟨a, ha⟩ := exists_typeEdgeEquiv_eq_dumbbell (transfer P Q ψP ψQ)
      fun h hh ↦ isLoopEdge_transfer P Q ψP ψQ hh
    exact equiv_of_transfer ψP ψQ a ha

/-- `H(θ-datum)` is the theta graph. -/
theorem _root_.DV19.GenusTwo.nonempty_iso_combinatorialType_theta :
    Nonempty ((ofEnds fun _ : Fin 3 ↦ ((0 : Fin 2), (1 : Fin 2))).Iso
      (combinatorialType thetaDatum.graph)) := by
  have hg2 : 2 ≤ thetaDatum.graph.genus := by rw [MultSanity.theta_genus]
  rcases nonempty_iso_theta_or_dumbbell (connected_combinatorialType thetaDatum.connected_graph hg2)
    (fun x hx ↦ isFD_thetaDatum.degree_combinatorialType_eq_three hx)
    (by rw [genus_combinatorialType thetaDatum.connected_graph (by omega),
      MultSanity.theta_genus]) with h | hf
  · exact h
  · obtain ⟨f⟩ := hf
    have hl : (ofEnds ![((0 : Fin 2), (1 : Fin 2)), (0, 0), (1, 1)]).IsLoopAt (1 : Fin 3) 0 :=
      ofEnds_isLoopAt.mpr ⟨rfl, rfl⟩
    have hx := (f.map_isLoopAt_iff ⟨1, by simp⟩ ⟨0, Set.mem_univ _⟩).mpr hl
    exact absurd hx (theta_not_isLoopAt _ _)

/-- `H(dumbbell datum)` is the dumbbell. -/
theorem _root_.DV19.GenusTwo.nonempty_iso_combinatorialType_dumbbell :
    Nonempty ((ofEnds ![((0 : Fin 2), (1 : Fin 2)), (0, 0), (1, 1)]).Iso
      (combinatorialType dumbbellDatum.graph)) := by
  have hg2 : 2 ≤ dumbbellDatum.graph.genus := by rw [dumb_genus]
  rcases nonempty_iso_theta_or_dumbbell
    (connected_combinatorialType dumbbellDatum.connected_graph hg2)
    (fun x hx ↦ isFD_dumbbellDatum.degree_combinatorialType_eq_three hx)
    (by rw [genus_combinatorialType dumbbellDatum.connected_graph (by omega), dumb_genus])
    with hf | h
  · obtain ⟨f⟩ := hf
    obtain ⟨x, hx⟩ := dumb_isLoopAt 0 (by decide)
    obtain ⟨y, hy⟩ := f.vertexEquiv.surjective ⟨x, hx.left_mem⟩
    have hx := (f.map_isLoopAt_iff (f.edgeEquiv.symm (dumbChain 0)) y).mp
      (by rw [Equiv.apply_symm_apply, hy]; exact hx)
    rw [ofEnds_isLoopAt] at hx
    exact absurd (hx.1.symm.trans hx.2) (by decide)
  · exact h

/-- At genus 2 there is a marked branch over every connected trivalent `H`: `H` is the theta
graph or the dumbbell, `H(N)` of the matching normal form `N`. -/
theorem nonempty_of_one [Finite V(H)] [Finite E(H)] (hH : H.Connected)
    (h3 : ∀ x ∈ V(H), H.degree x = 3) (hg : H.genus = 2) : Nonempty (MarkedRep H 1) := by
  rcases nonempty_iso_theta_or_dumbbell hH h3 hg with hφ | hφ <;> obtain ⟨φ⟩ := hφ
  · obtain ⟨χ⟩ := nonempty_iso_combinatorialType_theta
    have hθ : thetaDatum.IsFD (2 * ((1 : ℕ) : ℤ)) := by
      rw [Nat.cast_one, mul_one]
      exact isFD_thetaDatum
    obtain ⟨P, -, -⟩ := IsFD.exists_markedRep_equiv (n := 1) hθ (φ.symm.trans χ)
    exact ⟨P⟩
  · obtain ⟨χ⟩ := nonempty_iso_combinatorialType_dumbbell
    have hd : dumbbellDatum.IsFD (2 * ((1 : ℕ) : ℤ)) := by
      rw [Nat.cast_one, mul_one]
      exact isFD_dumbbellDatum
    obtain ⟨P, -, -⟩ := IsFD.exists_markedRep_equiv (n := 1) hd (φ.symm.trans χ)
    exact ⟨P⟩

end MarkedRep

/-- Var26, Theorem 1 at genus 2: for every positive `y` (general or not) the marked count is
`C₁ = 1`: there is one marked class, its cone is the open orthant and its `|Mult|` is 1. -/
theorem markedCount_eq_catalan_one (H : Graph α β) [Finite V(H)] [Finite E(H)]
    (hH : H.Connected) (h3 : ∀ x ∈ V(H), H.degree x = 3) (hg : H.genus = 2)
    (lam : E(H) ≃ Fin 3) {y : Fin 3 → ℝ} (hy : ∀ i, 0 < y i) :
    markedCount H 1 lam y = catalan 1 := by
  classical
  obtain ⟨P⟩ := MarkedRep.nonempty_of_one hH h3 hg
  rw [markedCount, finsum_eq_single _ (show MarkedClass H 1 from Quotient.mk _ P) fun Q hQ ↦ ?_]
  · have hyc : y ∈ (P.labelling lam).cone := by
      rw [P.cone_eq_of_one lam]
      exact hy
    simp only [MarkedClass.cone, MarkedClass.absMult, Quotient.lift_mk, hyc, ↓reduceIte,
      P.abs_signedMult_of_one lam, catalan_one, Nat.cast_one]
  · exact absurd (Quotient.inductionOn Q fun Q ↦ Quotient.sound (Q.equiv_of_one P)) hQ

variable {n : ℕ}

/-- Var26, Theorem 1 (marked form) for every even genus `g = 2n ≥ 2`: genus 2 by the direct count
(`DV19.markedCount_eq_catalan_one`), genus at least 4 by the theorem
(`DV19.markedCount_eq_catalan`). -/
theorem markedCount_eq_catalan_of_one_le (H : Graph α β) [Finite V(H)] [Finite E(H)]
    (hH : H.Connected) (h3 : ∀ x ∈ V(H), H.degree x = 3) (hn : 1 ≤ n) (hg : H.genus = 2 * n)
    (lam : E(H) ≃ Fin (6 * n - 3)) {y : Fin (6 * n - 3) → ℝ} (hy : IsGeneral H n lam y) :
    markedCount H n lam y = catalan n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    exact markedCount_eq_catalan_one H hH h3 (by simpa using hg) lam hy.1
  · exact markedCount_eq_catalan H hH h3 h hg lam hy

/-- Var26, (eq:fiber-count), for every even genus `g = 2n ≥ 2`: at general, pairwise distinct
lengths the fibre is finite and `∑_{τ ∈ Π⁻¹(H, y)} |Mult τ| = C_n`. -/
theorem sum_fibre_absMult_eq_catalan_of_one_le (H : Graph α β) [Finite V(H)] [Finite E(H)]
    (hH : H.Connected) (h3 : ∀ x ∈ V(H), H.degree x = 3) (hn : 1 ≤ n) (hg : H.genus = 2 * n)
    {y : E(H) → ℝ} (hy : y ∈ closedCone H) (lam : E(H) ≃ Fin (6 * n - 3))
    (hgen : IsGeneral H n lam (y ∘ lam.symm)) (hinj : Function.Injective y) :
    (fibre H n hy).Finite ∧ ∑ᶠ p ∈ fibre H n hy, fibreAbsMult n p = catalan n := by
  have hpos : ∀ e, 0 < y e := fun e ↦ by simpa using hgen.1 (lam e)
  obtain ⟨hfin, hsum⟩ := sum_fibre_absMult_eq_markedCount H h3 hy hpos lam hinj
  exact ⟨hfin, hsum.trans (markedCount_eq_catalan_of_one_le H hH h3 hn hg lam hgen)⟩

/-- Var26, (eq:fiber-count) with L95, for every even genus `g = 2n ≥ 2`: on the locus, the whole
fibre over `(H, y)` is finite and `∑_{τ ∈ Π⁻¹(H, y)} |Mult τ| = C_n`. -/
theorem sum_fullFibre_absMult_eq_catalan_of_one_le (H : Graph α β) [Finite V(H)] [Finite E(H)]
    (hH : H.Connected) (h3 : ∀ x ∈ V(H), H.degree x = 3) (hn : 1 ≤ n) (hg : H.genus = 2 * n)
    {y : E(H) → ℝ} (hy : y ∈ closedCone H) (lam : E(H) ≃ Fin (6 * n - 3))
    (hgen : IsGeneral H n lam (y ∘ lam.symm)) (hinj : Function.Injective y)
    (hvg : IsVeryGeneral H n y) :
    (fullFibre H n hy).Finite ∧ ∑ᶠ p ∈ fullFibre H n hy, fibreAbsMult n p = catalan n := by
  have hpos : ∀ e, 0 < y e := fun e ↦ by simpa using hgen.1 (lam e)
  rw [fullFibre_eq_fibre H hH h3 hn hg hy hpos hvg]
  exact sum_fibre_absMult_eq_catalan_of_one_le H hH h3 hn hg hy lam hgen hinj

end DV19
