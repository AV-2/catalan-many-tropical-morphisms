/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.OrbitCount

/-!
# Fibres along a general path (Var26, Prop. 4.1)

`DV19.ncard_fibre_eq_of_path`: the two fibres of `Π` at the ends of a path of trivalent graphs of
one type, avoiding the wall locus, have the same number of points, also counted with `|Mult|`.

As in the paper: for each `φ` the orbits of the two ends meet `C_φ` in equally many points
(`DV19.MarkedRep.ncard_orbit_inter_openCone_eq`), so the two fibres have equally many points in
each cell; then sum over the cells.
-/

@[expose] public section

open Graph Matrix

namespace DV19

variable {α β : Type} {n : ℕ}

/-- `|Mult|` on a cell is that of its datum. -/
private theorem fibreAbsMult_eq_of_realizes {H : Graph α β} {P : MarkedRep H n}
    (lam : E(H) ≃ Fin (6 * n - 3)) {y : E(H) → ℝ} {τ : MorphismRealization}
    (h : P.Realizes y τ) :
    fibreAbsMult n (Quot.mk _ τ) = |(P.labelling lam).signedMult| := by
  have hh : ∃ μ : ℝ, ∃ τ', Quot.mk MorphismRealization.TropEquiv τ' = Quot.mk _ τ ∧
      τ'.HasAbsMult n μ := ⟨_, τ, rfl, h.hasAbsMult lam⟩
  rw [fibreAbsMult, dite_eq_left hh]
  obtain ⟨τ', hτ', hμ⟩ := hh.choose_spec
  exact hμ.eq (h.hasAbsMult lam)
    ((Equivalence.eqvGen_iff (Relation.EqvGen.equivalence _)).mp (Quot.eqvGen_exact hτ'))

/-- Over a trivalent `H` with positive lengths the fibre is finite: it lies in finitely many cells,
in each of which the points come from the finitely many elements of `Aut H · y`. -/
private theorem finite_fibre (H : Graph α β) [Finite V(H)] [Finite E(H)]
    (h3 : ∀ x ∈ V(H), H.degree x = 3) {y : E(H) → ℝ} (hy : y ∈ closedCone H)
    (hpos : ∀ x, 0 < y x) : (fibre H n hy).Finite := by
  classical
  choose P τ hq hr using fun p : fibre H n hy ↦
    MarkedRep.exists_realizes_of_mem_fibre h3 hy hpos p.prop
  have : Finite (fibre H n hy) := by
    refine Finite.of_injective (fun p ↦ (⟦P p⟧ : MarkedClass H n)) fun p p' h ↦ Subtype.ext ?_
    rw [← hq p, ← hq p']
    have lam : E(H) ≃ Fin (6 * n - 3) := Finite.equivFinOfCardEq (by
      rw [Nat.card_congr (P p).marking.edgeEquiv, ← (P p).isFD.card_edgeSet_eq,
        (P p).card_edgeSet_tree])
    exact Quot.sound (MarkedRep.Realizes.tropEquiv lam (Quotient.exact h) (hr p) (hr p'))
  exact Set.toFinite _

/-- A point of the fibre over `(H, y)` in the cell of `P` puts an element of `Aut H · y` into
`C_φ`. -/
private theorem exists_comp_mem_openCone (H : Graph α β) [Finite V(H)] [Finite E(H)]
    (h3 : ∀ x ∈ V(H), H.degree x = 3) {y : E(H) → ℝ} (hy : y ∈ closedCone H)
    (hpos : ∀ x, 0 < y x) (P : MarkedRep H n) {p : Quot MorphismRealization.TropEquiv}
    (hp : p ∈ fibre H n hy ∩ P.cell) : ∃ γ : H.Iso H, y ∘ γ.edgeEquiv ∈ P.openCone := by
  obtain ⟨hpf, w, τ, rfl, hr⟩ := hp
  obtain ⟨Q, τ', hq, hr'⟩ := MarkedRep.exists_realizes_of_mem_fibre h3 hy hpos hpf
  have lam : E(H) ≃ Fin (6 * n - 3) := Finite.equivFinOfCardEq (by
    rw [Nat.card_congr P.marking.edgeEquiv, ← P.isFD.card_edgeSet_eq, P.card_edgeSet_tree])
  have hcellQ : Quot.mk MorphismRealization.TropEquiv τ ∈ Q.cell := ⟨y, τ', hq, hr'⟩
  obtain ⟨ψ⟩ : Nonempty (Q.datum.Iso P.datum) := by
    rcases Q.cell_eq_or_disjoint P with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · exact (Set.disjoint_left.mp h hcellQ ⟨w, τ, rfl, hr⟩).elim
  obtain ⟨κ, hκ⟩ := MarkedRep.exists_equiv_withMarking Q P ψ
  have hmem := hr'.mem_cone lam
  rw [MarkedRep.Equiv.cone_eq hκ lam] at hmem
  obtain ⟨τ₂, h₂⟩ := (P.withMarking κ).exists_realizes lam hmem
  obtain ⟨ℓ, hℓ, hy₂, hτ₂⟩ := h₂
  refine ⟨P.marking.trans κ.symm, P.mem_openCone_iff_exists_realizes.mpr
    ⟨τ₂, ℓ, hℓ, fun x ↦ ?_, hτ₂⟩⟩
  have h1 := hy₂ (κ.edgeEquiv.symm (P.marking.edgeEquiv x))
  change ∑ t : E(P.tree), P.datum.toDTMorphism.edgeLengthMatrix
    (κ.edgeEquiv (κ.edgeEquiv.symm (P.marking.edgeEquiv x))) t * ℓ t = _ at h1
  rw [Equiv.apply_symm_apply] at h1
  rw [h1, Function.comp_apply, Graph.Iso.trans_edgeEquiv, Equiv.trans_apply,
    Graph.Iso.symm_edgeEquiv]

/-- Var26, Lemma 3.4, for `y` anywhere in the positive orthant: the points of the fibre in the cell
of `P`, times `|Aut_φ H(φ)|`, are as many as the elements of `Aut H · y` in `C_φ`. -/
private theorem ncard_fibre_inter_cell_mul_of_trivalent (H : Graph α β) [Finite V(H)]
    [Finite E(H)] (h3 : ∀ x ∈ V(H), H.degree x = 3) {y : E(H) → ℝ} (hy : y ∈ closedCone H)
    (hpos : ∀ x, 0 < y x) (hst : HasTrivialStabilizer H y) (P : MarkedRep H n) :
    (fibre H n hy ∩ P.cell).ncard * Nat.card P.autOn =
      (Set.range (fun γ : H.Iso H ↦ y ∘ γ.edgeEquiv) ∩ P.openCone).ncard := by
  rcases (Set.range (fun γ : H.Iso H ↦ y ∘ γ.edgeEquiv) ∩ P.openCone).eq_empty_or_nonempty
    with h | ⟨z, ⟨γ, rfl⟩, hz⟩
  · have h' : fibre H n hy ∩ P.cell = ∅ := Set.eq_empty_of_forall_notMem fun p hp ↦ by
      obtain ⟨δ, hδ⟩ := exists_comp_mem_openCone H h3 hy hpos P hp
      exact (Set.eq_empty_iff_forall_notMem.mp h) _ ⟨⟨δ, rfl⟩, hδ⟩
    rw [h, h', Set.ncard_empty, Set.ncard_empty, zero_mul]
  -- move `y` into the cone by `γ`: the fibre and the orbit stay
  have hy' := closedCone_iso γ.symm hy
  set y' : E(H) → ℝ := fun h ↦ y (γ.symm.edgeEquiv.symm h) with hydef
  have hy'eq : y' = y ∘ γ.edgeEquiv := by
    funext x
    simp [hydef, Graph.Iso.symm_edgeEquiv]
  have hiso : (Realization.ofClosedCone H (Set.toFinite _) (Set.toFinite _) hy).TropEquiv
      (Realization.ofClosedCone H (Set.toFinite _) (Set.toFinite _) hy') :=
    Relation.EqvGen.rel _ _ (.isometry (.iso (isLengthIso_ofClosedCone γ.symm _ _ _ _ hy)))
  have hfib : fibre H n hy = fibre H n hy' := by
    ext p
    constructor
    · rintro ⟨τ, h1, h2, h3⟩
      exact ⟨τ, h1, h2, h3.trans _ _ _ hiso⟩
    · rintro ⟨τ, h1, h2, h3⟩
      exact ⟨τ, h1, h2, h3.trans _ _ _ (Relation.EqvGen.symm _ _ hiso)⟩
  have horb : Set.range (fun δ : H.Iso H ↦ y' ∘ δ.edgeEquiv) =
      Set.range (fun δ : H.Iso H ↦ y ∘ δ.edgeEquiv) := by
    ext w
    constructor
    · rintro ⟨δ, rfl⟩
      refine ⟨δ.trans γ, funext fun x ↦ ?_⟩
      simp [hy'eq, Graph.Iso.trans_edgeEquiv]
    · rintro ⟨δ, rfl⟩
      refine ⟨δ.trans γ.symm, funext fun x ↦ ?_⟩
      simp [hy'eq, Graph.Iso.trans_edgeEquiv, Graph.Iso.symm_edgeEquiv]
  have hst' : HasTrivialStabilizer H y' := by
    intro f hf x
    have h1 := hst (γ.symm.trans (f.trans γ)) fun w ↦ by
      have h2 := hf (γ.edgeEquiv.symm w)
      simp only [hy'eq, Function.comp_apply, Equiv.apply_symm_apply] at h2
      simpa [Graph.Iso.trans_edgeEquiv, Graph.Iso.symm_edgeEquiv] using h2
    have h3 := h1 (γ.edgeEquiv x)
    simp only [Graph.Iso.trans_edgeEquiv, Graph.Iso.symm_edgeEquiv, Equiv.trans_apply,
      Equiv.symm_apply_apply] at h3
    exact γ.edgeEquiv.injective h3
  rw [hfib, ← horb]
  exact P.ncard_fibre_inter_cell_mul hy' (hy'eq ▸ hz) hst'

/-- Var26, Prop. 4.1, for a path `ω` of trivalent graphs of one combinatorial type `H`, given by
its lift to the open cone of `H`. If no `(H, ω s)` lies in `Π(𝕃₁ 𝔽𝔻_{2n})` and the two ends have
trivial stabilisers in `Aut H`, the two fibres of `Π` have the same number of points, and the
same number of points counted with `|Mult|`. (Off `Π(𝕃₁ 𝔽𝔻_{2n})` the fibre of `Π` lies in the
open top cells, so `DV19.fibre` is the whole fibre.) -/
theorem ncard_fibre_eq_of_path (H : Graph α β) [Finite V(H)] [Finite E(H)]
    (h3 : ∀ x ∈ V(H), H.degree x = 3) {ω : unitInterval → E(H) → ℝ} (hω : Continuous ω)
    (hpos : ∀ s x, 0 < ω s x) (hwall : ∀ s, ω s ∉ wallLocus H n)
    (h0 : HasTrivialStabilizer H (ω 0)) (h1 : HasTrivialStabilizer H (ω 1))
    (hc0 : ω 0 ∈ closedCone H) (hc1 : ω 1 ∈ closedCone H) :
    (fibre H n hc0).Finite ∧ (fibre H n hc1).Finite ∧
      (fibre H n hc0).ncard = (fibre H n hc1).ncard ∧
        ∑ᶠ p ∈ fibre H n hc0, fibreAbsMult n p = ∑ᶠ p ∈ fibre H n hc1, fibreAbsMult n p := by
  classical
  have hperm : Finite (Equiv.Perm E(H)) := inferInstance
  -- the count of Lemma 3.4 at one end, for each marked branch
  have hn0 : (fibre H n hc0).Finite := finite_fibre H h3 hc0 (hpos 0)
  have hn1 : (fibre H n hc1).Finite := finite_fibre H h3 hc1 (hpos 1)
  have horbit : ∀ P : MarkedRep H n,
      (fibre H n hc0 ∩ P.cell).ncard = (fibre H n hc1 ∩ P.cell).ncard := by
    intro P
    have e0 := ncard_fibre_inter_cell_mul_of_trivalent H h3 hc0 (hpos 0) h0 P
    have e1 := ncard_fibre_inter_cell_mul_of_trivalent H h3 hc1 (hpos 1) h1 P
    rw [P.ncard_orbit_inter_openCone_eq hω hwall h0 h1, ← e1] at e0
    have : 0 < Nat.card P.autOn := Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_right this e0
  -- the fibre is the disjoint union of its parts in the cells, one for each chamber
  have : Finite (Chamber H n) := Finite.of_surjective (Quot.mk _) Quot.mk_surjective
  have : Fintype (Chamber H n) := Fintype.ofFinite _
  let rep : Chamber H n → MarkedRep H n := fun c ↦ Quotient.out (s := MarkedRep.chamberSetoid H n) c
  have hcover : ∀ (y : E(H) → ℝ) (hy : y ∈ closedCone H), (∀ x, 0 < y x) →
      fibre H n hy = ⋃ c, fibre H n hy ∩ (rep c).cell := by
    intro y hy hp
    refine Set.Subset.antisymm (fun p hpf ↦ ?_) (Set.iUnion_subset fun _ ↦ Set.inter_subset_left)
    obtain ⟨P, hP⟩ := Set.mem_iUnion.mp (fibre_subset_iUnion_cell h3 hy hp hpf)
    refine Set.mem_iUnion.mpr ⟨Quot.mk _ P, hpf, ?_⟩
    have hsame : (rep (Quot.mk _ P)).SameChamber P :=
      Quotient.mk_out (s := MarkedRep.chamberSetoid H n) P
    rcases P.cell_eq_or_disjoint (rep (Quot.mk _ P)) with ⟨-, h⟩ | ⟨h, -⟩
    · exact h ▸ hP
    · exact (h.false (Classical.choice hsame).symm).elim
  have hdisj : ∀ (y : E(H) → ℝ) (hy : y ∈ closedCone H),
      Pairwise (Function.onFun Disjoint fun c ↦ fibre H n hy ∩ (rep c).cell) := by
    intro y hy c c' hne
    rcases (rep c).cell_eq_or_disjoint (rep c') with ⟨h, -⟩ | ⟨-, h⟩
    · refine (hne ?_).elim
      rw [← Quotient.out_eq (s := MarkedRep.chamberSetoid H n) c,
        ← Quotient.out_eq (s := MarkedRep.chamberSetoid H n) c']
      exact Quotient.sound (s := MarkedRep.chamberSetoid H n) h
    · exact h.mono Set.inter_subset_right Set.inter_subset_right
  refine ⟨hn0, hn1, ?_, ?_⟩
  · have hcard : ∀ (y : E(H) → ℝ) (hy : y ∈ closedCone H), (∀ x, 0 < y x) →
        (fibre H n hy).Finite → (fibre H n hy).ncard =
          ∑ c, (fibre H n hy ∩ (rep c).cell).ncard := by
      intro y hy hp hfin
      conv_lhs => rw [hcover y hy hp]
      rw [Set.ncard_iUnion_of_finite (fun c ↦ hfin.subset Set.inter_subset_left) (hdisj y hy),
        finsum_eq_sum_of_fintype]
    rw [hcard _ hc0 (hpos 0) hn0, hcard _ hc1 (hpos 1) hn1]
    exact Finset.sum_congr rfl fun c _ ↦ horbit (rep c)
  · have hsum : ∀ (y : E(H) → ℝ) (hy : y ∈ closedCone H), (∀ x, 0 < y x) →
        (fibre H n hy).Finite → ∑ᶠ p ∈ fibre H n hy, fibreAbsMult n p =
          ∑ c, ∑ᶠ p ∈ fibre H n hy ∩ (rep c).cell, fibreAbsMult n p := by
      intro y hy hp hfin
      conv_lhs => rw [hcover y hy hp]
      rw [finsum_mem_iUnion (hdisj y hy) fun c ↦ hfin.subset Set.inter_subset_left,
        finsum_eq_sum_of_fintype]
    rw [hsum _ hc0 (hpos 0) hn0, hsum _ hc1 (hpos 1) hn1]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    set P := rep c with hP
    have lam : E(H) ≃ Fin (6 * n - 3) := Finite.equivFinOfCardEq (by
      rw [Nat.card_congr P.marking.edgeEquiv, ← P.isFD.card_edgeSet_eq, P.card_edgeSet_tree])
    -- `|Mult|` is that of `P` throughout the cell
    have hconst : ∀ (y : E(H) → ℝ) (hy : y ∈ closedCone H),
        (fibre H n hy ∩ P.cell).Finite → ∑ᶠ p ∈ fibre H n hy ∩ P.cell, fibreAbsMult n p =
          (fibre H n hy ∩ P.cell).ncard * |(P.labelling lam).signedMult| := by
      intro y hy hfin
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Set.ncard_eq_toFinset_card _ hfin,
        Finset.sum_congr rfl (g := fun _ ↦ |(P.labelling lam).signedMult|) fun p hpm ↦ ?_,
        Finset.sum_const, nsmul_eq_mul]
      rw [Set.Finite.mem_toFinset] at hpm
      obtain ⟨-, w, τ, rfl, hr⟩ := hpm
      exact fibreAbsMult_eq_of_realizes lam hr
    rw [hconst _ hc0 (hn0.subset Set.inter_subset_left),
      hconst _ hc1 (hn1.subset Set.inter_subset_left), horbit P]

end DV19
