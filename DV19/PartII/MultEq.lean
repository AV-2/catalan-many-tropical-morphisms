/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.Setup
public import DV19.PartII.RowDen

/-!
# Equal signed multiplicities at a non-trivalent limit (Var26, Lemma 5.2(2))

Var26, Lemma 5.2 (L1303–1322) and Prop. 4.8(2) (L1065): at a limit that loses one edge of `H`, in
compatible labellings, all members of `P*(M₀)` have the same signed multiplicity. Part (1), the
determinants, is `DV19.GluingDatum.CompatibleMember.det_mul_eq_of_card_add_one` (PartII/Setup): `det
A^(q)` is the entry of `A^(q)` at the contracted edges times a factor common to all members. Part
(2) multiplies by `D / 2^{l(T)}`: the row denominators other than that of the contracted edge of `H`
agree (proved here), while between Base I and
Base II (`val w₀ = 2`) the leaf count changes by one and `d₁ · a_{h₁t₁}` by a factor `2`, which
cancel.

The proof (`DV19.PartII.RowDen` holds the local facts). Write `ℓ = λ(h₁)` and `k = λ(t)`: in every
member `N` the row `ℓ` of `A_N` is zero off the column `k`, so `det A_N = ± a^N_{ℓk} · C` with `C`
common (Lemma 5.2(1)), and `Mult N = (∏_{i ≠ ℓ} d_i) · (d_ℓ a^N_{ℓk} / 2^{l(T_N)}) · C`.

* **Rows `i ≠ ℓ`** (`matrixRat_den_eq_one_or`, `rowDen_eq_of_ne`): `a^N_{ik}` is an integer or
  equals an entry of row `i` off column `k`; with Lemma 69 (`matrixRat_apply_of_ne`) all members
  have the same `d_i`.
* **Row `ℓ` and the leaves** (`rowDen_mul_matrix_div_eq`): `d_ℓ a^N_{ℓk} = 2` and
  `l(T_N) = l(T₀) + 1` if the contracted edge ends at a leaf (Base II), `d_ℓ a^N_{ℓk} = 1` and
  `l(T_N) = l(T₀)` otherwise; either way `d_ℓ a^N_{ℓk} / 2^{l(T_N)} = 1 / 2^{l(T₀)}`.

## Main statements

* `DV19.GluingDatum.CompatibleMember.signedMult_eq_of_card_add_one`.
* `DV19.GluingDatum.CompatibleMember.rowDen_eq_of_ne`,
  `DV19.GluingDatum.CompatibleMember.rowDen_mul_matrix_div_eq`: the two halves of the proof.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {L : M.Labelling m m}

namespace CompatibleMember

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- The entries of `A^(q)` over `ℚ` are those of the matrix of `M^(q)` at the labelled edges. -/
theorem matrixRat_apply (N : CompatibleMember L M₀) (i j : Fin m) :
    N.labelling.matrixRat i j = N.datum.toDTMorphism.edgeLengthMatrixRat
      (N.labelling.source.symm i) (N.labelling.tree.symm j) :=
  rfl

omit [(T.contract {t.val}).Loopless] in
/-- DV19, Lemma 69 over `ℚ`: in compatible labellings, `A^(q)` and `A_M` agree off the column of
the contracted edge. -/
theorem matrixRat_apply_of_ne (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (i : Fin m) {j : Fin m}
    (hj : j ≠ L.tree t) : N.labelling.matrixRat i j = L.matrixRat i j := by
  obtain ⟨f, -⟩ := N.compatibleAt.2.2.2.2.2
  have h := N.compatibleAt.matrix_apply_of_ne hg (N.genus_limit_eq hM hg hN f) i hj
  rw [Labelling.matrix_eq_map, Labelling.matrix_eq_map, Matrix.map_apply,
    Matrix.map_apply] at h
  exact_mod_cast h.symm

/-- The local properties of a member at a non-trivalent limit that the row denominators need: it
is change-minimal with dangling-no-glue (it lies in `P*(M₀)`), it has pass-once (DV19, Lemma 60:
it is full-dimensional, `DV19.GluingDatum.InPStar.isFD_of_card_add_one`), and its vertices have
`nd ≤ 3` (`|E(H)| = 3g - 3`). -/
theorem localFacts (hM : M.IsFD g) (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) :
    N.datum.graph.Connected ∧ N.datum.toDTMorphism.IsChangeMinimal ∧
      N.datum.toDTMorphism.DanglingNoGlue ∧ N.datum.toDTMorphism.PassOnce ∧
      ∀ x, N.datum.graph.ndDegree x ≤ 3 := by
  have : Finite V(N.tree) := N.datum.finite_vertexSet.to_subtype
  have hFD := hN.isFD_of_card_add_one hM h hg hH
  have hG := N.datum.connected_graph
  have hcm := hN.1.2.2.1
  refine ⟨hG, hcm, hN.1.2.2.2.1,
    DTMorphism.IsChangeMinimal.passOnce _ hG N.datum.isTree hcm hFD.hasFullRank,
    ndDegree_le_three_of_card hG hFD.two_le_genus ?_⟩
  rw [hN.1.2.1]
  exact hN.1.2.2.2.2.2.2

omit [(T.contract {t.val}).Loopless] in
/-- The edges of the edge of `H(N)` labelled `λ(h₁)` lie above the contracted edge `t'`
(`DV19.GluingDatum.CompatibleMember.fst_eq_edge_of_mem_source_symm`), as edges of `G^(q)`. -/
theorem edgeMap_eq_of_mem_free (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) {h₁ : E(combinatorialType M.graph)}
    (hh₁ : h₁.val ⊆ M.edgesAbove t) (e : E(N.datum.graph))
    (he : e.val ∈ (N.labelling.source.symm (L.source h₁)).val) :
    N.datum.toDTMorphism.edgeMap e = N.edge := by
  obtain ⟨f, hf⟩ := N.compatibleAt.2.2.2.2.2
  exact fst_eq_edge_of_mem_source_symm hg (N.genus_limit_eq hM hg hN f) f hf hh₁ he

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- The column of the contracted edge: `λ(t)` labels the contracted edge `t'` of every member. -/
theorem tree_symm_eq_edge (N : CompatibleMember L M₀) : N.labelling.tree.symm (L.tree t) = N.edge :=
  N.labelling.tree.symm_apply_eq.mpr N.compatibleAt.2.2.1

omit [(T.contract {t.val}).Loopless] in
/-- The row `λ(h₁)` of `A^(q)` over `ℚ` vanishes off the column `λ(t)`: the edge of `H(N)` with
that label lies above the contracted edge. -/
theorem matrixRat_free_eq_zero (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) {h₁ : E(combinatorialType M.graph)}
    (hh₁ : h₁.val ⊆ M.edgesAbove t) {j : Fin m} (hj : j ≠ L.tree t) :
    N.labelling.matrixRat (L.source h₁) j = 0 := by
  classical
  rw [matrixRat_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun e ↦ ?_
  rw [finsum_eq_if]
  refine ite_eq_right_iff.mpr fun ⟨he, hmap⟩ ↦ absurd ?_ hj
  rw [← N.labelling.tree.apply_symm_apply j, ← hmap, edgeMap_eq_of_mem_free hM hg N hN hh₁ e he]
  exact N.compatibleAt.2.2.1.symm

/-- Var26, proof of Lemma 5.2(2) (L1316–1322): off the row `λ(h₁)`, the entry of `A^(q)` in the
column `λ(t)` is an integer or equals an entry of the same row in another column
(`DV19.DTMorphism.den_edgeLengthMatrixRat_eq_one_or`). -/
theorem matrixRat_den_eq_one_or (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) {h₁ : E(combinatorialType M.graph)}
    (hh₁ : h₁.val ⊆ M.edgesAbove t) {i : Fin m} (hi : i ≠ L.source h₁) :
    (N.labelling.matrixRat i (L.tree t)).den = 1 ∨
      ∃ j, j ≠ L.tree t ∧ N.labelling.matrixRat i (L.tree t) = N.labelling.matrixRat i j := by
  obtain ⟨f, hf⟩ := N.compatibleAt.2.2.2.2.2
  have hgN := N.genus_limit_eq hM hg hN f
  obtain ⟨hG, hcm, hdng, hpo, h3⟩ := localFacts hM h hg hH N hN
  have hfree := edgeMap_eq_of_mem_free hM hg N hN hh₁
  -- the edge of `H(N)` labelled `i` is not wholly above `t'`: that one is labelled `λ(h₁)`
  have hnot : ¬ ∀ e : E(N.datum.graph), e.val ∈ (N.labelling.source.symm i).val →
      N.datum.toDTMorphism.edgeMap e = N.edge := fun hall ↦ hi (by
    have := free_subsingleton N hgN _ _
      (fun e he ↦ hall ⟨e, N.datum.mem_edgeSet_graph' e⟩ he)
      (fun e he ↦ hfree ⟨e, N.datum.mem_edgeSet_graph' e⟩ he)
    rw [← N.labelling.source.apply_symm_apply i, this, Equiv.apply_symm_apply])
  rw [matrixRat_apply, N.tree_symm_eq_edge]
  rcases N.datum.toDTMorphism.den_edgeLengthMatrixRat_eq_one_or hG hcm hdng hpo h3 hfree hnot with
    h1 | ⟨s, hs, heq⟩
  · exact .inl h1
  · refine .inr ⟨N.labelling.tree s, fun h' ↦ hs ?_, ?_⟩
    · rw [← N.tree_symm_eq_edge, ← h', Equiv.symm_apply_apply]
    · rw [heq, matrixRat_apply, Equiv.symm_apply_apply]

/-- Var26, proof of Lemma 5.2(2): the row denominators `d_i`, `i ≠ λ(h₁)`, are the same for all
members. Off the column `λ(t)` the rows agree (Lemma 69), and the entry in that column adds no
denominator (`matrixRat_den_eq_one_or`). -/
theorem rowDen_eq_of_ne (hM : M.IsFD g) (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (N N' : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (hN' : N'.datum.InPStar g M₀)
    {h₁ : E(combinatorialType M.graph)} (hh₁ : h₁.val ⊆ M.edgesAbove t) {i : Fin m}
    (hi : i ≠ L.source h₁) : N.labelling.rowDen i = N'.labelling.rowDen i := by
  have key : ∀ (N₁ N₂ : CompatibleMember L M₀), N₁.datum.InPStar g M₀ →
      N₂.datum.InPStar g M₀ → N₁.labelling.rowDen i ∣ N₂.labelling.rowDen i := by
    intro N₁ N₂ hN₁ hN₂
    have hdvd : ∀ j, j ≠ L.tree t → (N₁.labelling.matrixRat i j).den ∣ N₂.labelling.rowDen i :=
      fun j hj ↦ by
        rw [matrixRat_apply_of_ne hM hg N₁ hN₁ i hj, ← matrixRat_apply_of_ne hM hg N₂ hN₂ i hj]
        exact Finset.dvd_lcm (Finset.mem_univ j)
    refine Finset.lcm_dvd_iff.mpr fun j _ ↦ ?_
    by_cases hj : j = L.tree t
    · subst hj
      rcases matrixRat_den_eq_one_or hM h hg hH N₁ hN₁ hh₁ hi with h1 | ⟨j', hj', heq⟩
      · rw [h1]
        exact one_dvd _
      · rw [heq]
        exact hdvd j' hj'
    · exact hdvd j hj
  exact Nat.dvd_antisymm (key N N' hN hN') (key N' N hN' hN)

/-- The contracted vertex of every member has valency at least 2 in the contracted tree: the
isomorphism of limits sends `w₀` to it, and `val w₀ ∈ {2, 3, 4}`
(`DV19.GluingDatum.IsLimit.degree_mem_of_card_add_one`). -/
theorem two_le_degree_contract (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (N : CompatibleMember L M₀)
    (hN : N.datum.InPStar g M₀) {x y : V(N.tree)} (hxy : N.tree.IsLink N.edge.val x.val y.val) :
    2 ≤ (N.tree.contract {N.edge.val}).degree (Quot.mk _ x.val) := by
  obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet t.prop
  have huv' : T.IsLink t.val (⟨u, huv.left_mem⟩ : V(T)).val (⟨v, huv.right_mem⟩ : V(T)).val := huv
  have hmem := h.degree_mem_of_card_add_one huv' hM hg
  obtain ⟨f, -⟩ := N.compatibleAt.2.2.2.2.2
  have hf := vertexEquiv_eq_contractVertex h huv' hg hM.isChangeMinimal N hN.1.2.2.1 f hxy
  have hd := f.tree.degree_vertexEquiv (contractVertex {t.val} ⟨u, huv.left_mem⟩)
  rw [hf, contractVertex_val] at hd
  rw [hd]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  omega

/-- Var26, proof of Lemma 5.2(2) (L1309–1322): for every member, `d_ℓ · a_{ℓk} / 2^{l(T_N)} = 1 /
2^{l(T₀)}`, with `ℓ = λ(h₁)` and `k = λ(t)`. If the contracted edge `t'` ends at a leaf (Base II,
`val w₀ = 2`, `S = ∅`), the entry is `2` (`DV19.DTMorphism.edgeLengthMatrixRat_eq_two`) and `T_N`
has one leaf more than `T₀`; otherwise the entry is `1 / |e|` (pass-once,
`DV19.DTMorphism.edgeLengthMatrixRat_eq_inv`) and the leaves are those of `T₀`. -/
theorem rowDen_mul_matrix_div_eq (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) {h₁ : E(combinatorialType M.graph)}
    (hh₁ : h₁.val ⊆ M.edgesAbove t) :
    (N.labelling.rowDen (L.source h₁) : ℝ) * N.labelling.matrix (L.source h₁) (L.tree t) /
      2 ^ {x | N.tree.degree x = 1}.ncard =
      1 / 2 ^ {x | (T.contract {t.val}).degree x = 1}.ncard := by
  have : Finite V(N.tree) := N.datum.finite_vertexSet.to_subtype
  have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
  obtain ⟨f, -⟩ := N.compatibleAt.2.2.2.2.2
  obtain ⟨hG, hcm, -, hpo, -⟩ := localFacts hM h hg hH N hN
  have hfree := edgeMap_eq_of_mem_free hM hg N hN hh₁
  set q := N.labelling.matrixRat (L.source h₁) (L.tree t) with hq
  -- the row's denominator is that of its entry in the column `λ(t)`
  have hden : N.labelling.rowDen (L.source h₁) = q.den := by
    refine Nat.dvd_antisymm (Finset.lcm_dvd_iff.mpr fun j _ ↦ ?_)
      (Finset.dvd_lcm (Finset.mem_univ _))
    by_cases hj : j = L.tree t
    · rw [hj]
    · rw [matrixRat_free_eq_zero hM hg N hN hh₁ hj, Rat.den_zero]
      exact one_dvd _
  have hmat : N.labelling.matrix (L.source h₁) (L.tree t) = (q : ℝ) := by
    rw [Labelling.matrix_eq_map, Matrix.map_apply]
  have hq' : q = N.datum.toDTMorphism.edgeLengthMatrixRat
      (N.labelling.source.symm (L.source h₁)) N.edge := by
    rw [hq, matrixRat_apply, N.tree_symm_eq_edge]
  -- the leaves
  obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet N.edge.prop
  have hw := two_le_degree_contract hM h hg N hN (x := ⟨x, hxy.left_mem⟩)
    (y := ⟨y, hxy.right_mem⟩) hxy
  have hl₀ := f.tree.ncard_setOf_degree_eq_one
  rw [hden, hmat]
  by_cases hleaf : ∃ z, N.tree.Inc N.edge.val z ∧ N.tree.degree z = 1
  · -- Case {Base II}: `a_{ℓk} = 2`, one leaf more
    obtain ⟨z, hz, hz1⟩ := hleaf
    have h2 : q = 2 := by
      rw [hq']
      exact N.datum.toDTMorphism.edgeLengthMatrixRat_eq_two hG hcm (u := ⟨z, hz.vertex_mem⟩) hz
        hz1 hfree
    rw [ncard_setOf_degree_eq_one_contract_of_inc hxy hxy.ne hw hz hz1, hl₀, h2, Rat.den_ofNat,
      pow_succ]
    push_cast
    field_simp
  · -- Case {Base I}: `a_{ℓk} = 1 / |e|`, the same leaves
    push Not at hleaf
    obtain ⟨e₀, he₀D, hh₀⟩ := exists_eq_chain_of_mem_edgeSet
      (N.labelling.source.symm (L.source h₁)).prop
    have he₀h : e₀ ∈ (N.labelling.source.symm (L.source h₁)).val := hh₀ ▸ mem_chain_self he₀D
    set e : E(N.datum.graph) := ⟨e₀, N.datum.mem_edgeSet_graph' e₀⟩
    have h1 : q = (N.datum.toDTMorphism.edgeIndex e : ℚ)⁻¹ := by
      rw [hq', N.datum.toDTMorphism.edgeLengthMatrixRat_eq_inv hpo (fun w hw ↦ hleaf w.val hw)
        he₀h (hfree e he₀h), one_div]
    have hpos := N.datum.toDTMorphism.edgeIndex_pos e
    rw [ncard_setOf_degree_eq_one_contract_of_forall hxy hw hleaf, hl₀, h1,
      Rat.inv_natCast_den_of_pos hpos]
    push_cast
    field_simp

/-- Var26, Lemma 5.2(2) (L1303–1322) and Prop. 4.8(2) (L1065): in compatible labellings, all members
of `P*(M₀)` have the same signed multiplicity. The row denominators other than `d₁` agree; between
Base I and Base II (`val w₀ = 2`) the leaf count changes by one and `d₁ · a_{h₁t₁}` by a factor `2`,
which cancel. -/
theorem signedMult_eq_of_card_add_one (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (N N' : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (hN' : N'.datum.InPStar g M₀) :
    N.labelling.signedMult = N'.labelling.signedMult := by
  classical
  obtain ⟨h₁, hh₁, -⟩ := h.existsUnique_subset_edgesAbove hg hH
  -- `Mult N = (∏_{i ≠ ℓ} d_i) · (d_ℓ a_{ℓk} / 2^{l(T_N)}) · det A_N / a_{ℓk}`
  have hsplit : ∀ N₁ : CompatibleMember L M₀, N₁.labelling.signedMult * N₁.labelling.matrix
      (L.source h₁) (L.tree t) = (∏ i ∈ Finset.univ.erase (L.source h₁),
        (N₁.labelling.rowDen i : ℝ)) * ((N₁.labelling.rowDen (L.source h₁) : ℝ) *
          N₁.labelling.matrix (L.source h₁) (L.tree t) / 2 ^ {x | N₁.tree.degree x = 1}.ncard) *
        N₁.labelling.matrix.det := fun N₁ ↦ by
    rw [Labelling.signedMult, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (L.source h₁))]
    ring
  have hP : ∏ i ∈ Finset.univ.erase (L.source h₁), (N.labelling.rowDen i : ℝ) =
      ∏ i ∈ Finset.univ.erase (L.source h₁), (N'.labelling.rowDen i : ℝ) :=
    Finset.prod_congr rfl fun i hi ↦ by
      rw [rowDen_eq_of_ne hM h hg hH N N' hN hN' hh₁ (Finset.ne_of_mem_erase hi)]
  have hQ := rowDen_mul_matrix_div_eq hM h hg hH N hN hh₁
  have hQ' := rowDen_mul_matrix_div_eq hM h hg hH N' hN' hh₁
  -- `a_{ℓk} ≠ 0` for both members
  have hne : ∀ N₁ : CompatibleMember L M₀, N₁.datum.InPStar g M₀ →
      N₁.labelling.matrix (L.source h₁) (L.tree t) ≠ 0 := fun N₁ hN₁ h0 ↦ by
    have := rowDen_mul_matrix_div_eq hM h hg hH N₁ hN₁ hh₁
    rw [h0, mul_zero, zero_div] at this
    exact one_div_ne_zero (pow_ne_zero _ two_ne_zero) this.symm
  have hdet := det_mul_eq_of_card_add_one hM hg h₁ hh₁ N N' hN hN'
  refine mul_right_cancel₀ (mul_ne_zero (hne N hN) (hne N' hN')) ?_
  calc N.labelling.signedMult * (N.labelling.matrix (L.source h₁) (L.tree t) *
        N'.labelling.matrix (L.source h₁) (L.tree t))
      = (N.labelling.signedMult * N.labelling.matrix (L.source h₁) (L.tree t)) *
          N'.labelling.matrix (L.source h₁) (L.tree t) := by ring
    _ = (∏ i ∈ Finset.univ.erase (L.source h₁), (N'.labelling.rowDen i : ℝ)) *
          (1 / 2 ^ {x | (T.contract {t.val}).degree x = 1}.ncard) *
          (N.labelling.matrix.det * N'.labelling.matrix (L.source h₁) (L.tree t)) := by
      rw [hsplit, hP, hQ]
      ring
    _ = (∏ i ∈ Finset.univ.erase (L.source h₁), (N'.labelling.rowDen i : ℝ)) *
          (1 / 2 ^ {x | (T.contract {t.val}).degree x = 1}.ncard) *
          (N'.labelling.matrix.det * N.labelling.matrix (L.source h₁) (L.tree t)) := by
      rw [hdet]
    _ = (N'.labelling.signedMult * N'.labelling.matrix (L.source h₁) (L.tree t)) *
          N.labelling.matrix (L.source h₁) (L.tree t) := by
      rw [hsplit, hQ']
      ring
    _ = N'.labelling.signedMult * (N.labelling.matrix (L.source h₁) (L.tree t) *
          N'.labelling.matrix (L.source h₁) (L.tree t)) := by ring


end CompatibleMember

end GluingDatum

end DV19
