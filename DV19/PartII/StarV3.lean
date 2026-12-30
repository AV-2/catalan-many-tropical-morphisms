/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.StarNontrivalent
public import DV19.PartII.V3Slot
public import DV19.PartII.Splits
public import DV19.PartII.PictureUnique

/-!
# The star at a valency-3 non-trivalent limit (Var26, §5.3 and Prop. 4.8(2))

Var26, §5.3 (L1468–1632) with Prop. 4.8(2) (L1065) and Lemma 5.2: at a limit `M₀` of
`M ∈ 𝔽𝔻_g` that loses one edge of `H`, with `val w₀ = 3`, `Star(M₀)` has exactly one member of
each Type, and all three have the same signed multiplicity.

The proof assembles the rows of `PartII/V3` with `DV19.GluingDatum.exists_starList_of_listing`.
The case uses the paper's labelling `e'` of the four edges at `A` (`e'₂, e'₅` above one edge of
`T₀`, `DV19.GluingDatum.V3.exists_equiv`), while the statement reads the Types in any numbering
`e`: a split `{S, Sᶜ}` in `e'` is the split `{π S, π Sᶜ}` in `e`, with `π = e⁻¹ ∘ e'`, and its
Type is `DV19.splitIdx (π S)`. The three listed data have three different splits, in either
subcase, so they have three different Types in any numbering.

## Main statements

* `DV19.eq_or_disjoint_of_splitIdx_eq`: two pairs with one Type are equal or disjoint.
* `DV19.GluingDatum.V3.card_listed`, `DV19.GluingDatum.V3.eq_of_mem_listed_of_atU`: the three
  listed data, with three different splits.
* `DV19.GluingDatum.star_v3`: the valency-3 branch of
  `DV19.GluingDatum.star_nontrivalent`.
-/

@[expose] public section

open Graph

namespace DV19


namespace GluingDatum

namespace V3

/-- Var26, §5.3 (L1519–1526): in either subcase there are three listed data. -/
theorem card_listed (k : Fin 4 → ℕ) (a : ℕ) (hsum : k 0 + k 1 + k 2 + k 3 = 2 * a + 1)
    (h₀₃ : k 0 ≤ k 3) (h₁₂ : k 1 ≤ k 2) : (listed k a).card = 3 := by
  rcases le_or_gt (k 2 + k 0) a with hle | hlt
  · rw [listed_eq_of_add_le k a hsum h₁₂ hle]
    decide
  · rw [listed_eq_of_lt_add k a hsum h₀₃ hlt]
    decide

/-- Var26, §5.3 (L1500): a listed datum `some (α, δ)` has `α ≠ δ`. -/
theorem ne_of_mem_listed (k : Fin 4 → ℕ) (a : ℕ) {D : Option (Fin 4 × Fin 4)}
    (hD : D ∈ listed k a) : ∀ p ∈ D, p.1 ≠ p.2 := by
  simp only [listed, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_singleton] at hD
  rcases hD with rfl | ⟨⟨α, δ⟩, ⟨⟨hα, hδ⟩, -⟩, rfl⟩
  · exact fun p hp ↦ absurd hp (by simp)
  · rintro p hp
    obtain rfl : (α, δ) = p := Option.some.inj hp
    rcases hα with rfl | rfl <;> rcases hδ with rfl | rfl <;> decide

/-- The edges of a listed datum that meet `A_u` are two. -/
theorem card_atU_of_mem_listed (k : Fin 4 → ℕ) (a : ℕ) {D : Option (Fin 4 × Fin 4)}
    (hD : D ∈ listed k a) : (atU D).card = 2 := by
  simp only [listed, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_singleton] at hD
  rcases hD with rfl | ⟨⟨α, δ⟩, ⟨⟨hα, hδ⟩, -⟩, rfl⟩
  · decide
  · rcases hα with rfl | rfl <;> rcases hδ with rfl | rfl <;> decide

/-- Var26, §5.3 (L1526, L1632): the three listed data have three different splits. Two listed
data whose sets `atU` are equal or disjoint (one split) are equal. -/
theorem eq_of_mem_listed_of_atU (k : Fin 4 → ℕ) (a : ℕ) (hsum : k 0 + k 1 + k 2 + k 3 = 2 * a + 1)
    (h₀₃ : k 0 ≤ k 3) (h₁₂ : k 1 ≤ k 2) {D D' : Option (Fin 4 × Fin 4)} (hD : D ∈ listed k a)
    (hD' : D' ∈ listed k a) (h : atU D = atU D' ∨ Disjoint (atU D) (atU D')) : D = D' := by
  revert D D'
  rcases le_or_gt (k 2 + k 0) a with hle | hlt
  · rw [listed_eq_of_add_le k a hsum h₁₂ hle]
    decide
  · rw [listed_eq_of_lt_add k a hsum h₀₃ hlt]
    decide

end V3

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d}

/-- Var26, §5.3 (L1468–1632) with Prop. 4.8(2) (L1065) and Lemma 5.2: the star at a valency-3
non-trivalent limit. If `val w₀ = 3`, then, with the four non-dangling edges `e 0, …, e 3` of `G₀`
at the 4-valent vertex `A` numbered in any way, `Star(M₀)` is listed, each branch once, as the
members `N s 0` with the identifications `f s 0`, for `s ∈ Fin 3`: one member of each Type. Read
through `f s 0`, the member `N s 0` puts `e 0` and `e (s + 1)` at one end (Type I, II, III for
`s = 0, 1, 2`), and all three have the same signed multiplicity. -/
theorem star_v3 (L : M.Labelling m m) {u v : V(T)} (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (A : V(M₀.graph)) (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val) :
    ∃ (N : Fin 3 → Fin 1 → CompatibleMember L M₀) (f : ∀ s q, M₀.Iso (N s q).limit),
      IsStarList g L M₀ (fun p ↦ N (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
        (fun p ↦ f (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) ∧
      (∀ s q, (N s q).HasSplitVia (f s q) A {e 0, e s.succ}) ∧
      ∀ s q s' q', (N s q).labelling.signedMult = (N s' q').labelling.signedMult := by
  have hAw : M₀.toDTMorphism.vertexMap A = contractVertex {t.val} u := by
    obtain ⟨A', hA'w, -, -, hB⟩ := h.nontrivalent_vertex huv hM hg hH
    obtain rfl : A = A' := by_contra fun hne ↦ by have := (hB A hne).1; omega
    exact hA'w
  classical
  -- The paper's labelling `e'` (`e'₂, e'₅` above one edge of `T₀`), (⊞), and the edge `h₁`.
  obtain ⟨e', he₂₅, he', h₀₃, h₁₂⟩ := V3.exists_equiv huv hM h hg hH hw hA
  have hsum := V3.sum_edgeIndex huv hM h hg hH hw hA e'
  rw [Fin.sum_univ_four] at hsum
  obtain ⟨h₁, hh₁, -⟩ := h.existsUnique_subset_edgesAbove hg hH
  -- The label `ℓ i` of the edge of `H(M)` through the edge of `G` over `e' i`.
  have hex (i : Fin 4) : ∃ hh : E(combinatorialType M.graph), h.edgeOver (e' i).val.val ∈ hh.val :=
    ⟨⟨_, chain_mem_edgeSet_combinatorialType M.connected_graph hM.two_le_genus
      (h.edgeOver_mem_deleteDangling hg (e' i).prop.2)⟩,
      mem_chain_self (h.edgeOver_mem_deleteDangling hg (e' i).prop.2)⟩
  have hℓ (i : Fin 4) : ∃ hh : E(combinatorialType M.graph), h.edgeOver (e' i).val.val ∈ hh.val ∧
      L.source hh = L.source (hex i).choose :=
    ⟨_, (hex i).choose_spec, rfl⟩
  -- The listed data, and the member of each (E row).
  have hE (D : {D // D ∈ V3.listed (fun i ↦ M₀.edgeIndex (e' i).val) (M₀.vertexIndex A)}) :=
    V3.exists_member_of_listed L huv hM h hg hH hw hA e' he₂₅ he' h₁ hh₁ _ hℓ D.val D.property
  choose Nm fm hPN hcN x hx hside hpic using hE
  have hcard (D : {D // D ∈ V3.listed (fun i ↦ M₀.edgeIndex (e' i).val) (M₀.vertexIndex A)}) :
      ((V3.atU D.val).map (e'.trans e.symm).toEmbedding).card = 2 :=
    (Finset.card_map _).trans (V3.card_atU_of_mem_listed _ _ D.property)
  -- The Type of a datum, read in the numbering `e`; the three data have three Types.
  set typ : {D // D ∈ V3.listed (fun i ↦ M₀.edgeIndex (e' i).val) (M₀.vertexIndex A)} → Fin 3 :=
    fun D ↦ splitIdx ((V3.atU D.val).map (e'.trans e.symm).toEmbedding)
  have hbij : Function.Bijective typ := by
    refine (Fintype.bijective_iff_injective_and_card typ).mpr ⟨fun D D' hDD ↦ ?_, ?_⟩
    · refine Subtype.ext (V3.eq_of_mem_listed_of_atU _ _ hsum h₀₃ h₁₂ D.property D'.property ?_)
      exact (eq_or_disjoint_of_splitIdx_eq (hcard D) (hcard D') hDD).imp Finset.map_inj.mp
        (Finset.disjoint_map _).mp
    · rw [Fintype.card_coe, V3.card_listed _ _ hsum h₀₃ h₁₂, Fintype.card_fin]
  refine exists_starList_of_listing Finset.univ typ 1 (fun s ↦ ?_) e Nm fm (fun D _ ↦ hcN D)
    (fun D _ ↦ (hPN D).isFD_of_card_add_one hM h hg hH) (fun D _ D' _ hb ↦ ?_)
    (fun N' f' hf' hN' ↦ ?_) (fun D _ ↦ ?_)
    (fun D _ D' _ ↦ CompatibleMember.signedMult_eq_of_card_add_one hM h hg hH _ _ (hPN D)
      (hPN D'))
  · -- Each Type has exactly one datum (N row, through the bijection `typ`).
    refine Finset.card_eq_one.mpr ⟨(Equiv.ofBijective typ hbij).symm s, Finset.ext fun D ↦ ?_⟩
    rw [Finset.mem_filter, Finset.mem_singleton, Equiv.eq_symm_apply, Equiv.ofBijective_apply]
    exact and_iff_right (Finset.mem_univ D)
  · -- Distinct data are distinct branches: one branch has one picture, up to reversal.
    obtain ⟨-, -, -, hP⟩ := CompatibleMember.SameBranchVia.side_picture hM h huv hg (hPN D) (hPN D')
      (hcN D) (hcN D') hb (x D) (hx D)
    exact (Subtype.ext (V3.eq_of_picture_eq_or_eq_reverse e' _ _ D.property D'.property
      ((hP A hAw _ (hpic D)).eq_or_eq_reverse (hpic D')))).symm
  · -- Every full-dimensional compatible member is one of them (C and U rows).
    have hNP : N'.datum.InPStar g M₀ := InCStar.inPStar ⟨hN', N'.edge, N'.limit, N'.isLimit,
      ⟨f'.symm⟩⟩
    obtain ⟨D, hD, x', hx', hside', hpic'⟩ :=
      V3.members_complete L huv hM h hg hH hw hA e' he₂₅ he' h₁ hh₁ _ hℓ N' hNP f' hf'
    exact ⟨⟨D, hD⟩, Finset.mem_univ _, CompatibleMember.members_unique_of_card_add_one huv hM h
      hg hH A hA _ N' (hPN _) hNP (fm _) (hcN _) f' hf' (x _) (hx _) x' hx'
      ((hside _).trans hside'.symm) _ (hpic _) hpic'⟩
  · -- The Type of each member (hasSplitVia row), carried from `e'` to `e`.
    have hs := V3.hasSplitVia L hM hg e' (Nm D) (hPN D) (fm D) D.val
      (V3.ne_of_mem_listed _ _ D.property) _ _ (hpic D)
    have himg : e' '' ↑(V3.atU D.val) =
        e '' ↑((V3.atU D.val).map (e'.trans e.symm).toEmbedding) := by
      rw [Finset.coe_map, Set.image_image]
      exact Set.image_congr fun i _ ↦ (e.apply_symm_apply (e' i)).symm
    rw [himg] at hs
    change (Nm D).HasSplitVia (fm D) A
      {e 0, e (splitIdx ((V3.atU D.val).map (e'.trans e.symm).toEmbedding)).succ}
    rcases image_eq_or_compl_eq_of_card_eq_two e _ (hcard D) with hp | hp
    · rwa [hp] at hs
    · rw [← hp, CompatibleMember.hasSplitVia_compl_iff]
      exact hs

end GluingDatum

end DV19
