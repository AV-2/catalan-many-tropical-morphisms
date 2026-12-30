/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.Setup
public import DV19.PartII.W4Slot
public import DV19.PartII.PictureUnique
public import DV19.PartII.MultEq

/-!
# The star at a non-trivalent limit (Var26, Prop. 4.8(2) with §5)

Var26, Prop. 4.8(2) (L1065), the counts of §5 (L1943–1950) and Lemma 5.2: at a limit `M₀` of
`M ∈ 𝔽𝔻_g` that loses one edge of `H`, the full-dimensional morphisms specialising to `M₀`,
counted as branches (`DV19.GluingDatum.CompatibleMember.SameBranchVia`), fall into the three Types
in equal numbers, `N(M₀)` each, and all have the same signed multiplicity.

The proof assembles the case rows of `PartII/V4`, `V3`, `V2` with the general rows of
`PartII/Setup`, `SplitPicture` and `PictureUnique`.

## Main statements

* `DV19.GluingDatum.star_v4`: the valency-4 branch (Var26, §5.2).
* `DV19.GluingDatum.exists_starList_of_listing` (the bookkeeping) and `DV19.GluingDatum.star_v4`;
  `DV19.GluingDatum.star_nontrivalent` itself is in `PartII/Star`.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d}

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- The bookkeeping of `DV19.GluingDatum.star_nontrivalent`. Let `D` be a finite set of data, each
with a Type `typ d : Fin 3`, `n` of each Type, and a member `Nm d` with an identification `fm d`
for each datum, such that the members are compatible, full-dimensional, pairwise distinct branches
and every full-dimensional compatible member is one of them; each has its Type; and all have one
signed multiplicity. Then they can be listed as `N s q`, `q ∈ Fin n` of Type `s`. -/
theorem exists_starList_of_listing {Δ : Type*} (D : Finset Δ) (typ : Δ → Fin 3) (n : ℕ)
    (hn : ∀ s, (D.filter fun d ↦ typ d = s).card = n) {L : M.Labelling m m} {A : V(M₀.graph)}
    (e : Fin 4 ≃ M₀.graph.ndEdges A.val) (Nm : Δ → CompatibleMember L M₀)
    (fm : ∀ d, M₀.Iso (Nm d).limit) (hcompat : ∀ d ∈ D, CompatibleVia L (Nm d).labelling (fm d))
    (hfd : ∀ d ∈ D, (Nm d).datum.IsFD g)
    (hinj : ∀ d ∈ D, ∀ d' ∈ D, (Nm d).SameBranchVia (fm d) (Nm d') (fm d') → d = d')
    (hcomp : ∀ (N' : CompatibleMember L M₀) (f' : M₀.Iso N'.limit),
      CompatibleVia L N'.labelling f' → N'.datum.IsFD g →
        ∃ d ∈ D, (Nm d).SameBranchVia (fm d) N' f')
    (hsplit : ∀ d ∈ D, (Nm d).HasSplitVia (fm d) A {e 0, e (typ d).succ})
    (hmult : ∀ d ∈ D, ∀ d' ∈ D, (Nm d).labelling.signedMult = (Nm d').labelling.signedMult) :
    ∃ (N : Fin 3 → Fin n → CompatibleMember L M₀) (f : ∀ s q, M₀.Iso (N s q).limit),
      IsStarList g L M₀ (fun p : Fin (3 * n) ↦
          N (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
        (fun p ↦ f (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) ∧
      (∀ s q, (N s q).HasSplitVia (f s q) A {e 0, e s.succ}) ∧
      ∀ s q s' q', (N s q).labelling.signedMult = (N s' q').labelling.signedMult := by
  classical
  -- For each Type `s`, number its `n` data.
  let eqv : ∀ s : Fin 3, Fin n ≃ (D.filter fun d ↦ typ d = s) := fun s ↦
    (Finset.equivFinOfCardEq (hn s)).symm
  let dat : Fin 3 → Fin n → Δ := fun s q ↦ (eqv s q).val
  have hdat (s : Fin 3) (q : Fin n) : dat s q ∈ D ∧ typ (dat s q) = s :=
    Finset.mem_filter.mp (eqv s q).prop
  -- The datum at a position of the list, and its injectivity.
  let dat' : Fin (3 * n) → Δ := fun p ↦ dat (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  have hdat'_inj : Function.Injective dat' := by
    intro p p' hd
    obtain ⟨⟨s, q⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨s', q'⟩, rfl⟩ := finProdFinEquiv.surjective p'
    simp only [dat', Equiv.symm_apply_apply] at hd
    have hs : s = s' := by rw [← (hdat s q).2, ← (hdat s' q').2, hd]
    subst hs
    rw [(eqv s).injective (Subtype.ext hd)]
  refine ⟨fun s q ↦ Nm (dat s q), fun s q ↦ fm (dat s q), ⟨fun p ↦ hcompat _ (hdat _ _).1,
    fun p ↦ hfd _ (hdat _ _).1, fun p p' hb ↦ ?_, fun N' f' hf' hN' ↦ ?_⟩,
    fun s q ↦ by
      have := hsplit _ (hdat s q).1
      rwa [(hdat s q).2] at this,
    fun s q s' q' ↦ hmult _ (hdat s q).1 _ (hdat s' q').1⟩
  · -- Distinct indices are distinct branches.
    exact hdat'_inj (hinj _ (hdat _ _).1 _ (hdat _ _).1 hb)
  · -- Every full-dimensional compatible member is one of them.
    obtain ⟨d, hdD, hb⟩ := hcomp N' f' hf' hN'
    let q := (eqv (typ d)).symm ⟨d, Finset.mem_filter.mpr ⟨hdD, rfl⟩⟩
    refine ⟨finProdFinEquiv (typ d, q), ?_⟩
    have hq : dat' (finProdFinEquiv (typ d, q)) = d := by
      change dat (finProdFinEquiv.symm (finProdFinEquiv (typ d, q))).1
        (finProdFinEquiv.symm (finProdFinEquiv (typ d, q))).2 = d
      rw [Equiv.symm_apply_apply]
      change (eqv (typ d) ((eqv (typ d)).symm ⟨d, _⟩)).val = d
      rw [Equiv.apply_symm_apply]
    change (Nm (dat' (finProdFinEquiv (typ d, q)))).SameBranchVia
      (fm (dat' (finProdFinEquiv (typ d, q)))) N' f'
    rw [hq]
    exact hb

namespace V4

/-- Var26, §5.1 (L1229–1234). The Type of a pair `p` of the four edges `e 0, …, e 3` at `A`: the
`s : Fin 3` such that `e 0` and `e (s + 1)` lie together in `p` or together outside it (Type I,
II, III for `s = 0, 1, 2`). -/
def typeOf (p : Finset (Fin 4)) : Fin 3 :=
  if (1 ∈ p ↔ 0 ∈ p) then 0 else if (2 ∈ p ↔ 0 ∈ p) then 1 else 2

/-- The pair `{e 0, e 2}` and its complement `{e 1, e 3}` both have Type II. -/
example : typeOf {0, 2} = 1 ∧ typeOf {1, 3} = 1 := by
  decide

/-- Degenerate: the empty set, not a pair, gets Type I. -/
example : typeOf ∅ = 0 := by
  decide

/-- A pair `p` has Type `s` exactly when `p` or its complement is `{0, s + 1}`. -/
theorem typeOf_eq_iff {p : Finset (Fin 4)} (hp : p.card = 2) (s : Fin 3) :
    typeOf p = s ↔ p = {0, s.succ} ∨ pᶜ = {0, s.succ} := by
  revert p s
  decide

end V4

/-- Var26, §5.2 (L1329–1462) with Prop. 4.8(2) (L1065): the star at a non-trivalent limit with
`val w₀ = 4`. With the four non-dangling edges `e 0, …, e 3` of `G₀` at the 4-valent vertex `A`, in
increasing index, `Star(M₀)` is listed, each branch once, as the members `N s q`, `s ∈ Fin 3`,
`q < min (k₂ - 1, |A| - k₅) + 1`, which put `e 0` and `e (s + 1)` at one end, and all have the same
signed multiplicity. The members are those of the listed data `(p, K)`
(`DV19.GluingDatum.V4.listed`), numbered within each Type. -/
theorem star_v4 (L : M.Labelling m m) {u v : V(T)} (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 4)
    (A : V(M₀.graph)) (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val)
    (he : Monotone fun i ↦ M₀.edgeIndex (e i).val) :
    ∃ (N : Fin 3 → Fin (min (M₀.edgeIndex (e 0).val - 1)
        (M₀.vertexIndex A - M₀.edgeIndex (e 3).val) + 1) → CompatibleMember L M₀)
      (f : ∀ s q, M₀.Iso (N s q).limit),
      IsStarList g L M₀ (fun p ↦ N (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
        (fun p ↦ f (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) ∧
      (∀ s q, (N s q).HasSplitVia (f s q) A {e 0, e s.succ}) ∧
      ∀ s q s' q', (N s q).labelling.signedMult = (N s' q').labelling.signedMult := by
  have hAw : M₀.toDTMorphism.vertexMap A = contractVertex {t.val} u := by
    obtain ⟨A', hA'w, -, -, hB⟩ := h.nontrivalent_vertex huv hM hg hH
    obtain rfl : A = A' := by_contra fun hne ↦ by have := (hB A hne).1; omega
    exact hA'w
  classical
  obtain ⟨h₁, hh₁, -⟩ := h.existsUnique_subset_edgesAbove hg hH
  -- The listed data, and the member of each (E row).
  have hE (d : {pK // pK ∈ V4.listed (fun i ↦ M₀.edgeIndex (e i).val) (M₀.vertexIndex A)}) :=
    V4.exists_member_of_listed L huv hM h hg hH hw hA e he h₁ hh₁ d.val d.property
  choose Nm fm hPN hcN x hx hside hpic using hE
  have hcard (d : {pK // pK ∈ V4.listed (fun i ↦ M₀.edgeIndex (e i).val) (M₀.vertexIndex A)}) :
      d.val.1.card = 2 :=
    (Finset.mem_filter.mp d.property).2.1
  have himg (s : Fin 3) : e '' ↑({0, s.succ} : Finset (Fin 4)) = {e 0, e s.succ} := by
    rw [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
  refine exists_starList_of_listing Finset.univ (fun d ↦ V4.typeOf d.val.1) _ (fun s ↦ ?_) e Nm fm
    (fun d _ ↦ hcN d) (fun d _ ↦ (hPN d).isFD_of_card_add_one hM h hg hH)
    (fun d _ d' _ hb ↦ ?_) (fun N' f' hf' hN' ↦ ?_) (fun d _ ↦ ?_)
    (fun d _ d' _ ↦ CompatibleMember.signedMult_eq_of_card_add_one hM h hg hH _ _ (hPN d)
      (hPN d'))
  · -- Each Type has `min (k₂ - 1, |A| - k₅) + 1` data (N row).
    rw [← V4.card_filter_listed (fun i ↦ M₀.edgeIndex (e i).val) (M₀.vertexIndex A) s]
    refine Finset.card_bij (fun d _ ↦ d.val) (fun d hd ↦ ?_) (fun d _ d' _ hdd ↦ Subtype.ext hdd)
      (fun pK hpK ↦ ?_)
    · exact Finset.mem_filter.mpr ⟨d.property, (V4.typeOf_eq_iff (hcard d) s).mp
        (Finset.mem_filter.mp hd).2⟩
    · obtain ⟨hpK, hs⟩ := Finset.mem_filter.mp hpK
      exact ⟨⟨pK, hpK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (V4.typeOf_eq_iff (hcard ⟨pK, hpK⟩) s).mpr hs⟩, rfl⟩
  · -- Distinct data are distinct branches: one branch has one picture, up to reversal.
    obtain ⟨-, -, -, hP⟩ := CompatibleMember.SameBranchVia.side_picture hM h huv hg (hPN d) (hPN d')
      (hcN d) (hcN d') hb (x d) (hx d)
    exact (Subtype.ext (V4.eq_of_picture_eq_or_eq_reverse e _ d.property d'.property
      ((hP A hAw _ (hpic d)).eq_or_eq_reverse (hpic d')))).symm
  · -- Every full-dimensional compatible member is one of them (C and U rows).
    have hNP : N'.datum.InPStar g M₀ := InCStar.inPStar ⟨hN', N'.edge, N'.limit, N'.isLimit,
      ⟨f'.symm⟩⟩
    obtain ⟨pK, hpK, x', hx', hside', hpic'⟩ :=
      V4.members_complete L huv hM h hg hH hw hA e he h₁ hh₁ N' hNP f' hf'
    exact ⟨⟨pK, hpK⟩, Finset.mem_univ _, CompatibleMember.members_unique_of_card_add_one huv hM h
      hg hH A hA _ N' (hPN _) hNP (fm _) (hcN _) f' hf' (x _) (hx _) x' hx'
      ((hside _).trans hside'.symm) _ (hpic _) hpic'⟩
  · -- The Type of each member (hasSplitVia row).
    have hs := V4.hasSplitVia L hM hg e (Nm d) (hPN d) (fm d) d.val.1 (hcard d) d.val.2 _ (hpic d)
    change (Nm d).HasSplitVia (fm d) A {e 0, e (V4.typeOf d.val.1).succ}
    rcases (V4.typeOf_eq_iff (hcard d) _).mp rfl with hp | hp
    · rwa [hp, himg] at hs
    · rw [← himg, ← hp, Finset.coe_compl, Set.image_compl_eq e.bijective,
        CompatibleMember.hasSplitVia_compl_iff]
      exact hs

end GluingDatum

end DV19
