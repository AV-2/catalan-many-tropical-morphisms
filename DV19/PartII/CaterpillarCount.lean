/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.CaterpillarUnique
public import DV19.PartII.CaterpillarFD
public import DV19.PartII.SlopeDyck
public import DV19.Constructions.Branch

/-!
# The marked count over the caterpillar of loops: `C_{g/2}`

Var26, Prop. 3.10 and Lemma 3.11, in the marked form for Theorem 1. Fix `g = 2n ≥ 4`. A *marked
caterpillar morphism* (`DV19.MarkedCaterpillar n`) is a full-dimensional gluing datum of degree
`n + 1` on `T^CL_g`, with an identification of its combinatorial type with the caterpillar of
loops `H^CL_g`. Two are *equivalent* when an isomorphism of gluing datums carries one
identification to the other (`DV19.MarkedCaterpillar.Equiv`).

* `DV19.MarkedCaterpillar.equiv_iff_slopes_eq`: two marked morphisms are equivalent exactly when
  they have the same slopes (Prop. 3.10(2), uniqueness, and isomorphisms keep indices).
* `DV19.MarkedCaterpillar.nat_card_quotient`: there are `C_n` equivalence classes (Prop. 3.10 with
  Lemma 3.11: the slope sequences are the Dyck paths).
* `DV19.GluingDatum.IsFD.exists_markedCaterpillar_equiv`: nothing is lost by putting the datum on
  `T^CL_g`: a marked full-dimensional morphism over any base tree is equivalent to one of them.

Each class has `|Mult| = 1` (`DV19.GluingDatum.IsFD.caterpillar_abs_signedMult`), so the weighted
count is `C_n` as well. `g = 2` (the dumbbell) is excluded, as in Lemma 3.9.

Not in Mathlib or Tau Ceti (`marked`, Catalan counts of graphs). The setoid follows
`DV19.GluingDatum.CompatibleMember.branchSetoid` (Constructions/Branch), whose
`Iso.typeEdgeEquiv` lemmas it uses.
-/

@[expose] public section

open Graph

namespace DV19

open CatEdge

/-- Var26, Prop. 3.10, in the marked form of Theorem 1: a full-dimensional gluing datum of genus
`2n` and degree `n + 1` on the tree `T^CL_{2n}`, with an identification `marking` of its
combinatorial type with the caterpillar of loops `H^CL_{2n}`. The datum lives on `T^CL_{2n}` so
that the marked morphisms form a type; every marked full-dimensional morphism over another tree
is equivalent to one of them (`DV19.GluingDatum.IsFD.exists_markedCaterpillar_equiv`). -/
structure MarkedCaterpillar (n : ℕ) where
  /-- The gluing datum, on `T^CL_{2n}`. -/
  datum : GluingDatum (caterpillarTree (2 * n)) (n + 1)
  /-- It is full-dimensional of genus `2n`. -/
  isFD : datum.IsFD (2 * n)
  /-- The identification of its combinatorial type with `H^CL_{2n}`. -/
  marking : (caterpillarOfLoops (2 * n)).Iso (combinatorialType datum.graph)

namespace MarkedCaterpillar

variable {n : ℕ}

/-- Two marked caterpillar morphisms are *equivalent* when an isomorphism `ψ` of their gluing
datums carries one marking to the other: `ψ` sends the edge `f(x)` of the combinatorial type to
`f'(x)`, for every edge `x` of `H^CL_{2n}`. -/
def Equiv (P Q : MarkedCaterpillar n) : Prop :=
  ∃ ψ : P.datum.Iso Q.datum, ∀ x, ψ.typeEdgeEquiv (P.marking.edgeEquiv x) = Q.marking.edgeEquiv x

theorem Equiv.refl (P : MarkedCaterpillar n) : P.Equiv P :=
  ⟨GluingDatum.Iso.refl _, fun _ ↦ GluingDatum.Iso.typeEdgeEquiv_refl _ _⟩

theorem Equiv.symm {P Q : MarkedCaterpillar n} (h : P.Equiv Q) : Q.Equiv P := by
  obtain ⟨ψ, hψ⟩ := h
  refine ⟨ψ.symm, fun x ↦ ?_⟩
  rw [← hψ x, GluingDatum.Iso.typeEdgeEquiv_symm_apply]

theorem Equiv.trans {P Q R : MarkedCaterpillar n} (h : P.Equiv Q) (h' : Q.Equiv R) :
    P.Equiv R := by
  obtain ⟨ψ, hψ⟩ := h
  obtain ⟨χ, hχ⟩ := h'
  refine ⟨ψ.trans χ, fun x ↦ ?_⟩
  rw [GluingDatum.Iso.typeEdgeEquiv_trans, hψ x, hχ x]

/-- The equivalence of marked caterpillar morphisms. -/
instance setoid (n : ℕ) : Setoid (MarkedCaterpillar n) where
  r := Equiv
  iseqv := ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

/-- Var26, Prop. 3.10: the *slopes* of a marked caterpillar morphism, `s_i = |h_i|`, the index of
the single edge of `G` in `f(h_i)` for `1 ≤ i ≤ 2n - 1`; set to `1` elsewhere, the normalisation
of `DV19.slopeSeqEquiv`. -/
noncomputable def slopes (P : MarkedCaterpillar n) (i : ℕ) : ℕ :=
  if h : 1 ≤ i ∧ i + 1 ≤ 2 * n then
    P.datum.toDTMorphism.edgeIndex
      (GluingDatum.exists_mem_of_combinatorialType
        (P.marking.edgeEquiv ⟨path i, (h : (path i).IsIn (2 * n))⟩)).choose
  else 1

theorem isFD_cast (P : MarkedCaterpillar n) : P.datum.IsFD ((2 * n : ℕ) : ℤ) := by
  have := P.isFD
  push_cast
  exact this

/-- Every edge of `G` in `f(h_i)` has index `s_i`: `f(h_i)` is a single edge of `G` (Lemma 3.9). -/
theorem edgeIndex_eq_slopes (hn : 2 ≤ n) (P : MarkedCaterpillar n) {i : ℕ}
    (hi : path i ∈ E(caterpillarOfLoops (2 * n))) {ε : E(P.datum.graph)}
    (hε : ε.val ∈ (P.marking.edgeEquiv ⟨path i, hi⟩).val) :
    P.datum.toDTMorphism.edgeIndex ε = P.slopes i := by
  obtain ⟨h₁, h₂⟩ := hi
  have hspec := (GluingDatum.exists_mem_of_combinatorialType
    (P.marking.edgeEquiv ⟨path i, (⟨h₁, h₂⟩ : (path i).IsIn (2 * n))⟩)).choose_spec
  obtain ⟨_, -, huniq⟩ := P.isFD_cast.caterpillar_existsUnique_edge (by omega) P.marking
    ⟨path i, ⟨h₁, h₂⟩⟩ (fun k ↦ by simp)
  have hi : 1 ≤ i ∧ i + 1 ≤ 2 * n := ⟨h₁, h₂⟩
  simp only [slopes, hi, and_self, ↓reduceDIte]
  rw [(huniq ε hε).trans (huniq _ hspec).symm]

/-- Var26, Prop. 3.10(1): the slopes of a marked caterpillar morphism form a slope sequence,
normalised to `1` at `0` and from `2n` on. -/
theorem isSlopeSeq_slopes (hn : 2 ≤ n) (P : MarkedCaterpillar n) :
    IsSlopeSeq (2 * n) P.slopes ∧ P.slopes 0 = 1 ∧ ∀ i, 2 * n ≤ i → P.slopes i = 1 := by
  obtain ⟨s, hs, h₁, h₂, hpos, hstep⟩ := P.isFD_cast.caterpillar_slopes (by omega) P.marking
  refine ⟨IsSlopeSeq.congr (by omega) ⟨h₁, h₂, hpos, hstep⟩ fun i hi hi' ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · have hiE : path i ∈ E(caterpillarOfLoops (2 * n)) := ⟨hi, by omega⟩
    obtain ⟨ε, hε⟩ := GluingDatum.exists_mem_of_combinatorialType (P.marking.edgeEquiv ⟨_, hiE⟩)
    rw [← hs i hiE ε hε, P.edgeIndex_eq_slopes hn hiE hε]
  · simp [slopes]
  · have : ¬ (1 ≤ i ∧ i + 1 ≤ 2 * n) := by omega
    simp only [slopes, this, ↓reduceDIte]

/-- Var26, Prop. 3.10(2): two marked caterpillar morphisms are equivalent exactly when they have
the same slopes. An isomorphism keeps the indices of the edges of `G`
(`DV19.GluingDatum.Iso.edgeIndex_toGraphIso`), and the slopes determine the marked morphism
(`DV19.GluingDatum.IsFD.caterpillar_unique`). -/
theorem equiv_iff_slopes_eq (hn : 2 ≤ n) (P Q : MarkedCaterpillar n) :
    P.Equiv Q ↔ P.slopes = Q.slopes := by
  constructor
  · rintro ⟨ψ, hψ⟩
    funext i
    by_cases hi : 1 ≤ i ∧ i + 1 ≤ 2 * n
    · have hiE : path i ∈ E(caterpillarOfLoops (2 * n)) := hi
      obtain ⟨ε, hε⟩ := GluingDatum.exists_mem_of_combinatorialType (P.marking.edgeEquiv ⟨_, hiE⟩)
      have hψε : (ψ.toGraphIso.edgeEquiv ε).val ∈ (Q.marking.edgeEquiv ⟨_, hiE⟩).val := by
        rw [← hψ, GluingDatum.Iso.typeEdgeEquiv_apply, ψ.toGraphIso_edgeEquiv_apply]
        exact Set.mem_image_of_mem _ hε
      rw [← P.edgeIndex_eq_slopes hn hiE hε, ← Q.edgeIndex_eq_slopes hn hiE hψε]
      exact (ψ.edgeIndex_toGraphIso ε).symm
    · simp only [slopes, hi, ↓reduceDIte]
  · intro h
    exact P.isFD_cast.caterpillar_unique (by omega) Q.isFD_cast P.marking Q.marking
      fun i hi ε ε' hε hε' ↦ by
        rw [P.edgeIndex_eq_slopes hn hi hε, Q.edgeIndex_eq_slopes hn hi hε', h]

/-- The classes of marked caterpillar morphisms correspond to the normalised slope sequences
(Var26, Prop. 3.10): the slopes are an invariant (`equiv_iff_slopes_eq`), and every slope sequence
is realised (`DV19.IsSlopeSeq.exists_isFD_caterpillar`). -/
noncomputable def quotientEquivSlopeSeq (hn : 2 ≤ n) :
    Quotient (setoid n) ≃
      {s : ℕ → ℕ // IsSlopeSeq (2 * n) s ∧ s 0 = 1 ∧ ∀ i, 2 * n ≤ i → s i = 1} :=
  Equiv.ofBijective
    (Quotient.lift (fun P ↦ ⟨P.slopes, P.isSlopeSeq_slopes hn⟩) fun P Q h ↦
      Subtype.ext ((equiv_iff_slopes_eq hn P Q).mp h))
    ⟨fun a b hab ↦ by
      induction a using Quotient.inductionOn with | h P => ?_
      induction b using Quotient.inductionOn with | h Q => ?_
      exact Quotient.sound ((equiv_iff_slopes_eq hn P Q).mpr (congrArg Subtype.val hab)),
    fun ⟨s, hs, hs0, hs1⟩ ↦ by
      obtain ⟨M, hM, f, hf⟩ := hs.exists_isFD_caterpillar (by omega)
      refine ⟨Quotient.mk _ ⟨M, hM, f⟩, Subtype.ext (funext fun i ↦ ?_)⟩
      change slopes ⟨M, hM, f⟩ i = s i
      by_cases hi : 1 ≤ i ∧ i + 1 ≤ 2 * n
      · have hiE : path i ∈ E(caterpillarOfLoops (2 * n)) := hi
        obtain ⟨ε, hε⟩ := GluingDatum.exists_mem_of_combinatorialType (f.edgeEquiv ⟨_, hiE⟩)
        rw [← edgeIndex_eq_slopes hn ⟨M, hM, f⟩ hiE hε]
        exact hf i hiE ε hε
      · simp only [slopes, hi, ↓reduceDIte]
        rcases Nat.lt_or_ge i 1 with h | h
        · rw [show i = 0 by omega, hs0]
        · rw [hs1 i (by omega)]⟩

/-- Var26, Prop. 3.10 and Lemma 3.11 (L846–880), marked form: over the caterpillar of loops of
genus `2n ≥ 4` there are `C_n` classes of marked full-dimensional morphisms. -/
theorem nat_card_quotient (hn : 2 ≤ n) : Nat.card (Quotient (setoid n)) = catalan n := by
  rw [Nat.card_congr (quotientEquivSlopeSeq hn), nat_card_slopeSeq (by omega)]

end MarkedCaterpillar

namespace GluingDatum

variable {α β : Type} {T : Graph α β} [T.Loopless] [Fintype E(T)] {n : ℕ}
  {M : GluingDatum T (n + 1)}

/-- Nothing is lost by putting the marked morphisms on `T^CL_{2n}`: a full-dimensional `M` of genus
`2n ≥ 4` and degree `n + 1` over any tree, marked by `f : H^CL_{2n} ≅ H(M)`, is equivalent to a
marked caterpillar morphism `P`: some `ψ : M ≅ P` carries `f` to the marking of `P`. Take `P` with
the slopes of `M` (Prop. 3.10(2), existence) and apply uniqueness. -/
theorem IsFD.exists_markedCaterpillar_equiv (hn : 2 ≤ n) (hM : M.IsFD (2 * n))
    (f : (caterpillarOfLoops (2 * n)).Iso (combinatorialType M.graph)) :
    ∃ (P : MarkedCaterpillar n) (ψ : M.Iso P.datum),
      ∀ x, ψ.typeEdgeEquiv (f.edgeEquiv x) = P.marking.edgeEquiv x := by
  have hM' : M.IsFD ((2 * n : ℕ) : ℤ) := by
    push_cast
    exact hM
  obtain ⟨s, hs, h₁, h₂, hpos, hstep⟩ := hM'.caterpillar_slopes (by omega) f
  obtain ⟨N, hN, f', hf'⟩ := IsSlopeSeq.exists_isFD_caterpillar (n := n) (by omega)
    ⟨h₁, h₂, hpos, hstep⟩
  let P : MarkedCaterpillar n := ⟨N, hN, f'⟩
  obtain ⟨ψ, hψ⟩ := hM'.caterpillar_unique (by omega) P.isFD_cast f P.marking
    fun i hi ε ε' hε hε' ↦ by rw [hs i hi ε hε, hf' i hi ε' hε']
  exact ⟨P, ψ, hψ⟩

end GluingDatum

/-! ### Sanity examples -/

section Examples

open MarkedCaterpillar

/-- Genus 4: there are `C_2 = 2` classes, with slopes `(2, 1, 2)` and `(2, 3, 2)` (Var26,
Ex. 3.6). -/
example : Nat.card (Quotient (setoid 2)) = 2 := by
  rw [nat_card_quotient le_rfl, catalan_two]

/-- Every marked caterpillar morphism is equivalent to itself. -/
example (P : MarkedCaterpillar 2) : P.Equiv P := MarkedCaterpillar.Equiv.refl P

/-- Marked caterpillar morphisms with different slopes are not equivalent. -/
example (P Q : MarkedCaterpillar 2) (h : P.slopes 2 ≠ Q.slopes 2) : ¬ P.Equiv Q := fun hPQ ↦
  h (congrFun ((equiv_iff_slopes_eq le_rfl P Q).mp hPQ) 2)

end Examples

end DV19
