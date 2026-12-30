/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.StarNontrivalent
public import DV19.PartII.V2Slot
public import DV19.PartII.Splits
public import DV19.PartII.PictureUnique

/-!
# The star at a valency-2 non-trivalent limit (Var26, §5.4 and Prop. 4.8(2))

Var26, §5.4 (L1638–1941) with Prop. 4.8(2) (L1065) and Lemma 5.2: at a limit `M₀` of
`M ∈ 𝔽𝔻_g` that loses one edge of `H`, with `val w₀ = 2`, `Star(M₀)` has exactly one member of
each Type, and all three have the same signed multiplicity.

The proof assembles the rows of `PartII/V2` with `DV19.GluingDatum.exists_starList_of_listing`,
in each of the two configurations of the paper (`e₂` above `t₃`: Configuration A, namespace
`V2.T3`; `e₂` above `t₂`: Configuration B, `V2.T2`). The rows use the paper's labelling `e'` of
the four edges at `A` (`DV19.GluingDatum.V2.exists_labelling`), while the statement reads the
Types in any numbering `e`: a split `{S, Sᶜ}` in `e'` is the split `{π S, π Sᶜ}` in `e`, with
`π = e⁻¹ ∘ e'`, and its Type is `DV19.splitIdx (π S)`. Renumbering permutes the three Types
(`DV19.splitIdx_map_injective`), so one listed shape of each Type in `e'` gives one of each Type
in `e`.

The labels of the pass-through edges of the pictures are those of the edges of `H(M)` through
the lifts of the `e' i`: the lift of a non-dangling edge of `G₀` is non-dangling
(`DV19.GluingDatum.IsLimit.edgeOver_mem_deleteDangling`), so its chain is an edge of `H(M)`.

## Main statements

* `DV19.splitIdx_map_injective`, `DV19.card_filter_splitIdx_map`: renumbering permutes the Types.
* `DV19.GluingDatum.CompatibleMember.hasSplitVia_renumber`: a split read in another numbering.
* `DV19.GluingDatum.star_v2`: the valency-2 branch of `DV19.GluingDatum.star_nontrivalent`.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d}

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- Var26, §5.1 (L1229–1234). A member that puts `e' 0` and `e' (s + 1)` at one end, in one
numbering `e'` of the four edges at `A`, has the Type `splitIdx (π {0, s + 1})` in another
numbering `e`, with `π = e⁻¹ ∘ e'`. -/
theorem CompatibleMember.hasSplitVia_renumber {L : M.Labelling m m} (N : CompatibleMember L M₀)
    (f : M₀.Iso N.limit) {A : V(M₀.graph)} (e e' : Fin 4 ≃ M₀.graph.ndEdges A.val) (s : Fin 3)
    (hs : N.HasSplitVia f A {e' 0, e' s.succ}) :
    N.HasSplitVia f A {e 0, e (splitIdx (({0, s.succ} : Finset (Fin 4)).map
      (e'.trans e.symm).toEmbedding)).succ} := by
  set S := ({0, s.succ} : Finset (Fin 4)).map (e'.trans e.symm).toEmbedding
  have hS : S.card = 2 := by
    rw [Finset.card_map]
    exact Finset.card_pair (Fin.succ_ne_zero s).symm
  have himg : e '' ↑S = {e' 0, e' s.succ} := by
    rw [Finset.coe_map, Set.image_image, Finset.coe_insert, Finset.coe_singleton,
      Set.image_insert_eq, Set.image_singleton]
    simp only [Equiv.coe_toEmbedding, Equiv.trans_apply, Equiv.apply_symm_apply]
  rcases image_eq_or_compl_eq_of_card_eq_two e S hS with h | h
  · rwa [← h, himg]
  · rwa [← h, CompatibleMember.hasSplitVia_compl_iff, himg]

/-- Var26, §5.4 (L1638–1941) with Prop. 4.8(2) (L1065): the star at a non-trivalent limit with
`val w₀ = 2`. With the four non-dangling edges `e 0, …, e 3` of `G₀` at the 4-valent vertex `A`,
in any numbering, `Star(M₀)` is listed, each branch once, as three members `N s 0`, `s ∈ Fin 3`,
where `N s 0` puts `e 0` and `e (s + 1)` at one end, and all have the same signed multiplicity.
They are the members of the three listed shapes of Configuration A
(`DV19.GluingDatum.V2.T3.listed`) or the three shapes of Configuration B
(`DV19.GluingDatum.V2.T2.Shape`), read in the paper's labelling. -/
theorem star_v2 (L : M.Labelling m m) {u v : V(T)} (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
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
  -- The paper's labelling `e'` (L1646) and the edge `h₁` of `H(M)` above `t`.
  obtain ⟨e', t₂, t₃, -, -, he', h1, h2, h3, h0⟩ := V2.exists_labelling huv hM h hg hH hw hA
  obtain ⟨h₁, hh₁, -⟩ := h.existsUnique_subset_edgesAbove hg hH
  -- The labels `ℓ i` of the edges of `H(M)` through the lifts of the `e' i`.
  have hg2 : 2 ≤ M.graph.genus :=
    two_le_genus_of_mem_edgeSet_combinatorialType M.connected_graph h₁.prop
  have hK (i : Fin 4) := h.edgeOver_mem_deleteDangling hg (e' i).prop.2
  let Hl (i : Fin 4) : E(combinatorialType M.graph) :=
    ⟨_, chain_mem_edgeSet_combinatorialType M.connected_graph hg2 (hK i)⟩
  let ℓ : Fin 4 → Fin m := fun i ↦ L.source (Hl i)
  have hℓ (i : Fin 4) : ∃ hh : E(combinatorialType M.graph),
      h.edgeOver (e' i).val.val ∈ hh.val ∧ L.source hh = ℓ i :=
    ⟨Hl i, mem_chain_self (hK i), rfl⟩
  -- A compatible full-dimensional member is in `P*(M₀)`.
  have hNP (N' : CompatibleMember L M₀) (f' : M₀.Iso N'.limit) (hN' : N'.datum.IsFD g) :
      N'.datum.InPStar g M₀ :=
    InCStar.inPStar ⟨hN', N'.edge, N'.limit, N'.isLimit, ⟨f'.symm⟩⟩
  rcases h0 with h0 | h0
  · -- Configuration A ({v2-nd4-t3}): `e' 0, e' 3` above `t₃`, `e' 1, e' 2` above `t₂`.
    have hs := V2.T3.sizes huv hM h hg hH hw hA e' ⟨h1, h2⟩ ⟨h0, h3⟩
    have hE (σ : {σ // σ ∈ V2.T3.listed fun i ↦ M₀.edgeIndex (e' i).val}) :=
      V2.T3.exists_member_of_listed L huv hM h hg hH hw hA e' ⟨h1, h2⟩ ⟨h0, h3⟩ h₁ hh₁ ℓ hℓ σ.val
        σ.property
    choose Nm fm hPN hcN x hx hside hpic using hE
    refine exists_starList_of_listing Finset.univ
      (fun σ ↦ splitIdx (({0, σ.val.type.succ} : Finset (Fin 4)).map (e'.trans e.symm).toEmbedding))
      1 (fun s ↦ ?_) e Nm fm (fun σ _ ↦ hcN σ)
      (fun σ _ ↦ (hPN σ).isFD_of_card_add_one hM h hg hH) (fun σ _ σ' _ hb ↦ ?_)
      (fun N' f' hf' hN' ↦ ?_) (fun σ _ ↦ ?_)
      (fun σ _ σ' _ ↦ CompatibleMember.signedMult_eq_of_card_add_one hM h hg hH _ _ (hPN σ)
        (hPN σ'))
    · -- One shape of each Type (N row), so one of each renumbered Type.
      refine card_filter_splitIdx_map Finset.univ
        (fun σ : {σ // σ ∈ V2.T3.listed fun i ↦ M₀.edgeIndex (e' i).val} ↦ σ.val.type)
        (fun s' ↦ ?_) (e'.trans e.symm) s
      refine Eq.trans ?_ (V2.T3.card_filter_listed _ he' (hs.1.trans hs.2.symm) s')
      refine Finset.card_bij (fun σ _ ↦ σ.val) (fun σ hσ ↦ ?_)
        (fun σ _ σ' _ hσσ' ↦ Subtype.ext hσσ') (fun σ hσ ↦ ?_)
      · exact Finset.mem_filter.mpr ⟨σ.property, (Finset.mem_filter.mp hσ).2⟩
      · obtain ⟨hσ, hs'⟩ := Finset.mem_filter.mp hσ
        exact ⟨⟨σ, hσ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs'⟩, rfl⟩
    · -- Distinct shapes are distinct branches: one branch has one picture, up to reversal.
      obtain ⟨-, -, -, hP⟩ := CompatibleMember.SameBranchVia.side_picture hM h huv hg (hPN σ)
        (hPN σ') (hcN σ) (hcN σ') hb (x σ) (hx σ)
      exact (Subtype.ext (V2.T3.eq_of_picture_eq_or_eq_reverse e' _ _
        ((hP A hAw _ (hpic σ)).eq_or_eq_reverse (hpic σ')))).symm
    · -- Every full-dimensional compatible member is one of them (C and U rows).
      obtain ⟨σ, hσ, x', hx', hside', hpic'⟩ := V2.T3.members_complete L huv hM h hg hH hw hA e'
        he' ⟨h1, h2⟩ ⟨h0, h3⟩ h₁ hh₁ ℓ hℓ N' (hNP N' f' hN') f' hf'
      exact ⟨⟨σ, hσ⟩, Finset.mem_univ _, CompatibleMember.members_unique_of_card_add_one huv hM
        h hg hH A hA _ N' (hPN _) (hNP N' f' hN') (fm _) (hcN _) f' hf' (x _) (hx _) x' hx'
        ((hside _).trans hside'.symm) _ (hpic _) hpic'⟩
    · -- The Type of each member (hasSplitVia row), renumbered.
      exact (Nm σ).hasSplitVia_renumber (fm σ) e e' σ.val.type
        (V2.T3.hasSplitVia L hM hg e' (Nm σ) (hPN σ) (fm σ) σ.val ℓ _ (hpic σ))
  · -- Configuration B ({v2-nd4-t2}): `e' 0, e' 1, e' 2` above `t₂`.
    have hE (σ : V2.T2.Shape) :=
      V2.T2.exists_member_of_shape L huv hM h hg hH hw hA e' ⟨h0, h1, h2⟩ h₁ hh₁ ℓ hℓ σ
    choose Nm fm hPN hcN x hx hside hpic using hE
    refine exists_starList_of_listing Finset.univ
      (fun σ ↦ splitIdx (({0, σ.type.succ} : Finset (Fin 4)).map (e'.trans e.symm).toEmbedding))
      1 (fun s ↦ ?_) e Nm fm
      (fun σ _ ↦ hcN σ) (fun σ _ ↦ (hPN σ).isFD_of_card_add_one hM h hg hH)
      (fun σ _ σ' _ hb ↦ ?_) (fun N' f' hf' hN' ↦ ?_) (fun σ _ ↦ ?_)
      (fun σ _ σ' _ ↦ CompatibleMember.signedMult_eq_of_card_add_one hM h hg hH _ _ (hPN σ)
        (hPN σ'))
    · -- One shape of each Type (N row), so one of each renumbered Type.
      exact card_filter_splitIdx_map Finset.univ V2.T2.Shape.type V2.T2.card_filter_type
        (e'.trans e.symm) s
    · -- Distinct shapes are distinct branches.
      obtain ⟨-, -, -, hP⟩ := CompatibleMember.SameBranchVia.side_picture hM h huv hg (hPN σ)
        (hPN σ') (hcN σ) (hcN σ') hb (x σ) (hx σ)
      exact (V2.T2.eq_of_picture_eq_or_eq_reverse e' _ _
        ((hP A hAw _ (hpic σ)).eq_or_eq_reverse (hpic σ'))).symm
    · -- Every full-dimensional compatible member is one of them (C and U rows).
      obtain ⟨σ, x', hx', hside', hpic'⟩ := V2.T2.members_complete L huv hM h hg hH hw hA e'
        ⟨h0, h1, h2⟩ h₁ hh₁ ℓ hℓ N' (hNP N' f' hN') f' hf'
      exact ⟨σ, Finset.mem_univ _, CompatibleMember.members_unique_of_card_add_one huv hM h hg
        hH A hA _ N' (hPN _) (hNP N' f' hN') (fm _) (hcN _) f' hf' (x _) (hx _) x' hx'
        ((hside _).trans hside'.symm) _ (hpic _) hpic'⟩
    · -- The Type of each member (hasSplitVia row), renumbered.
      exact (Nm σ).hasSplitVia_renumber (fm σ) e e' σ.type
        (V2.T2.hasSplitVia L hM hg e' (Nm σ) (hPN σ) (fm σ) σ ℓ _ (hpic σ))

end GluingDatum

end DV19
