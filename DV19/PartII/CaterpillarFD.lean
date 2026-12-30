/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.CaterpillarIso
public import DV19.PartII.SlopeDyck
public import DV19.Morphism.FullRank
public import DV19.Deformation.Walk

/-!
# Every slope sequence comes from a full-dimensional morphism (Var26, Prop. 3.10(2))

The gluing datum `caterpillarDatum p hp` of a Dyck word `p` of semilength `n ≥ 1` is
full-dimensional of genus `g = 2n` (`DV19.isFD_caterpillarDatum`), its combinatorial type is the
caterpillar of loops (`DV19.caterpillarIso`), and the index of the edge of `G` in the path edge
`h_i` is `p.height i + 1` (`DV19.edgeIndex_caterpillarDatum_path`). With Lemma 3.11 in slope form
(`DV19.IsSlopeSeq.existsUnique_dyckWord`) this is the existence half of Var26, Prop. 3.10(2):
every slope sequence `s` of genus `2n` is the slope sequence of a full-dimensional `M` over the
caterpillar of loops (`DV19.IsSlopeSeq.exists_isFD_caterpillar`).

The edge-length matrix `A_M` is diagonal up to the bijection `τ : E(H) ≃ E(T)` that sends the
chain of a caterpillar edge to the edge of `T^CL_g` of the same name (`DV19.catTau`); its diagonal
entries are positive, so `A_M` has full rank `|E(T)| = 3g - 3`. Full rank makes `φ_M` a
combinatorial type (DV19, Lemma 26), and full-dimensionality is then `2(n + 1) = g + 2`.

## Main statements

* `DV19.hasFullRank_caterpillarDatum`, `DV19.isFD_caterpillarDatum`.
* `DV19.edgeIndex_caterpillarDatum_path`: the slopes.
* `DV19.exists_isFD_caterpillar_of_dyckWord`, `DV19.IsSlopeSeq.exists_isFD_caterpillar`:
  Var26, Prop. 3.10(2), existence.
-/

@[expose] public section

open Graph Finset

namespace DV19

open CatVertex CatEdge CoolsDraisma

variable (p : DyckWord) (hp : 1 ≤ p.semilength)

theorem zero_mem_edgeCore (e : CatEdge) : 0 ∈ edgeCore p e := by
  cases e with
  | loop i => exact mem_insert_self _ _
  | path i => exact mem_singleton_self _
  | bridge i => exact mem_singleton_self _

/-- `τ : E(H(G)) ≃ E(T)`: the chain of a caterpillar edge goes to the edge of `T^CL_g` of the same
name. -/
noncomputable def catTau : E(combinatorialType (caterpillarDatum p hp).graph) ≃
    E(caterpillarTree (2 * p.semilength)) where
  toFun h := ⟨((caterpillarIso p hp).edgeEquiv.symm h).val,
    ((caterpillarIso p hp).edgeEquiv.symm h).prop⟩
  invFun t := (caterpillarIso p hp).edgeEquiv ⟨t.val, t.prop⟩
  left_inv h := (caterpillarIso p hp).edgeEquiv.apply_symm_apply h
  right_inv t := Subtype.ext (congrArg Subtype.val
    ((caterpillarIso p hp).edgeEquiv.symm_apply_apply ⟨t.val, t.prop⟩))

theorem catTau_val (h : E(combinatorialType (caterpillarDatum p hp).graph)) :
    (catTau p hp h).val = ((caterpillarIso p hp).edgeEquiv.symm h).val := rfl

/-- The edges of `G` in the chain `h` lie over `τ h`. -/
theorem edgeMap_eq_catTau {h : E(combinatorialType (caterpillarDatum p hp).graph)}
    {e : E((caterpillarDatum p hp).graph)} (he : e.val ∈ h.val) :
    (caterpillarDatum p hp).toDTMorphism.edgeMap e = catTau p hp h := by
  have he' : e.val ∈ ((caterpillarIso p hp).edgeEquiv
      ((caterpillarIso p hp).edgeEquiv.symm h)).val := by
    rwa [Equiv.apply_symm_apply]
  exact Subtype.ext ((mem_caterpillarIso_edgeEquiv p hp _).mp he').2

/-- `A_M` is diagonal up to `τ`: its entry at `(h, t)` vanishes unless `t = τ h`. -/
theorem eq_catTau_of_edgeLengthMatrix_ne_zero
    {h : E(combinatorialType (caterpillarDatum p hp).graph)}
    {t : E(caterpillarTree (2 * p.semilength))}
    (hne : (caterpillarDatum p hp).toDTMorphism.edgeLengthMatrix h t ≠ 0) : t = catTau p hp h := by
  classical
  by_contra hne'
  refine hne (finsum_eq_zero_of_forall_eq_zero fun e ↦ ?_)
  rw [finsum_eq_if]
  split_ifs with hc
  · exact absurd (hc.2.symm.trans (edgeMap_eq_catTau p hp hc.1)) hne'
  · rfl

/-- The diagonal entries of `A_M` (in the `τ`-labelling) are positive. -/
theorem edgeLengthMatrix_catTau_pos (h : E(combinatorialType (caterpillarDatum p hp).graph)) :
    0 < (caterpillarDatum p hp).toDTMorphism.edgeLengthMatrix h (catTau p hp h) := by
  set c := (caterpillarIso p hp).edgeEquiv.symm h
  let f₀ : Σ t : E(caterpillarTree (2 * p.semilength)),
      Quotient ((caterpillarDatum p hp).edgeRel t) := ⟨⟨c.val, c.prop⟩, Quotient.mk _ 0⟩
  have hf₀ : f₀ ∈ h.val := by
    have : f₀ ∈ ((caterpillarIso p hp).edgeEquiv c).val :=
      (mem_caterpillarIso_edgeEquiv p hp c).mpr ⟨⟨0, zero_mem_edgeCore p _, rfl⟩, rfl⟩
    rwa [Equiv.apply_symm_apply] at this
  apply finsum_cond_pos
  · exact fun _ _ ↦ by positivity
  · refine ⟨⟨f₀, by simp⟩, ⟨hf₀, Subtype.ext rfl⟩, ?_⟩
    exact one_div_pos.mpr (Nat.cast_pos.mpr ((caterpillarDatum p hp).toDTMorphism.edgeIndex_pos _))
  · exact Set.toFinite _

/-- The edge-length matrix of the caterpillar datum has full rank. -/
theorem hasFullRank_caterpillarDatum : (caterpillarDatum p hp).toDTMorphism.HasFullRank := by
  classical
  set A := (caterpillarDatum p hp).toDTMorphism.edgeLengthMatrix
  set τ := catTau p hp
  set B : Matrix E(caterpillarTree (2 * p.semilength)) E(caterpillarTree (2 * p.semilength)) ℝ :=
    A.submatrix τ.symm (Equiv.refl _)
  have hB : B = Matrix.diagonal fun t ↦ A (τ.symm t) t := by
    ext s t
    simp only [B, Matrix.submatrix_apply, Equiv.refl_apply, Matrix.diagonal_apply]
    split_ifs with hst
    · rw [hst]
    · by_contra hne
      have := eq_catTau_of_edgeLengthMatrix_ne_zero p hp hne
      rw [Equiv.apply_symm_apply] at this
      exact hst this.symm
  have hdet : B.det ≠ 0 := by
    rw [hB, Matrix.det_diagonal]
    refine prod_ne_zero_iff.mpr fun t _ ↦ ?_
    have := edgeLengthMatrix_catTau_pos p hp (τ.symm t)
    rw [Equiv.apply_symm_apply] at this
    exact this.ne'
  have hrk : B.rank = Fintype.card E(caterpillarTree (2 * p.semilength)) :=
    Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit)
  unfold DTMorphism.HasFullRank
  rw [← hrk, Matrix.rank_submatrix]

/-- Var26, Prop. 3.10(2): the caterpillar datum is full-dimensional of genus `2n` (`M ∈ 𝔽𝔻_g`). -/
theorem isFD_caterpillarDatum : (caterpillarDatum p hp).IsFD (2 * p.semilength) := by
  have hg := genus_caterpillarDatum p hp
  have hFR := hasFullRank_caterpillarDatum p hp
  have hT := isTree_caterpillarTree (g := 2 * p.semilength) (by omega)
  have hE : E(caterpillarTree (2 * p.semilength)).Nonempty := ⟨loop 1, le_rfl, by omega⟩
  have hct := DTMorphism.HasFullRank.isCombinatorialType (caterpillarDatum p hp).toDTMorphism
    (caterpillarDatum p hp).connected_graph hT.1 hE hFR
  have hgH : (combinatorialType (caterpillarDatum p hp).graph).genus = 2 * p.semilength := by
    rw [genus_combinatorialType (caterpillarDatum p hp).connected_graph (by omega), hg]
  have hcard : (Fintype.card E(caterpillarTree (2 * p.semilength)) : ℤ) =
      3 * (2 * p.semilength) - 3 := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq,
      caterpillarTree_ncard_edgeSet (by omega)]
    omega
  refine ⟨hct, ⟨p.semilength + 1, (caterpillarDatum p hp).hasDegree_toDTMorphism, ?_, ?_⟩, hg⟩
  · rw [DTMorphism.finrank_span_cone_eq_rank, hFR, hgH, hcard]
  · rw [hgH]
    push_cast
    ring

/-- Var26, Prop. 3.10(2): the index of an edge of `G` in the chain of the path edge `h_i` is
`p.height i + 1`, the slope `s_i`. -/
theorem edgeIndex_caterpillarDatum_path {i : ℕ}
    (hi : path i ∈ E(caterpillarOfLoops (2 * p.semilength))) (e : E((caterpillarDatum p hp).graph))
    (he : e.val ∈ ((caterpillarIso p hp).edgeEquiv ⟨path i, hi⟩).val) :
    (caterpillarDatum p hp).toDTMorphism.edgeIndex e = p.height i + 1 := by
  obtain ⟨⟨a, ha, hc⟩, h1⟩ := (mem_caterpillarIso_edgeEquiv p hp _).mp he
  obtain ⟨⟨⟨t, ht⟩, c⟩, he'⟩ := e
  dsimp only at h1 ha hc
  subst h1
  change a ∈ ({0} : Finset _) at ha
  rw [mem_singleton.mp ha] at hc
  subst hc
  change {j | Quotient.mk (blockSetoid (aliveSheets p i)) j = Quotient.mk _ 0}.ncard = _
  have hset : {j | Quotient.mk (blockSetoid (aliveSheets p i)) j = Quotient.mk _ 0} =
      {j | blockSetoid (aliveSheets p i) 0 j} := by
    ext j
    simp only [Set.mem_ofPred_eq, Quotient.eq]
    exact ⟨fun h ↦ Setoid.symm' _ h, fun h ↦ Setoid.symm' _ h⟩
  rw [hset, setOf_blockSetoid_of_mem (zero_mem_aliveSheets p i), Set.ncard_coe_finset,
    card_aliveSheets]

include hp in
/-- Var26, Prop. 3.10(2), existence: for every Dyck word `p` of semilength `n ≥ 1` there is a
full-dimensional gluing datum of genus `2n` over `T^CL_{2n}`, with an identification of the
caterpillar of loops with its combinatorial type, whose slopes are `p.height i + 1`. -/
theorem exists_isFD_caterpillar_of_dyckWord :
    ∃ M : GluingDatum (caterpillarTree (2 * p.semilength)) (p.semilength + 1),
      M.IsFD (2 * p.semilength) ∧
      ∃ f : (caterpillarOfLoops (2 * p.semilength)).Iso (combinatorialType M.graph),
        ∀ i (hi : path i ∈ E(caterpillarOfLoops (2 * p.semilength))) (e : E(M.graph)),
          e.val ∈ (f.edgeEquiv ⟨path i, hi⟩).val → M.toDTMorphism.edgeIndex e = p.height i + 1 :=
  ⟨caterpillarDatum p hp, isFD_caterpillarDatum p hp, caterpillarIso p hp,
    fun _ hi e he ↦ edgeIndex_caterpillarDatum_path p hp hi e he⟩

/-- Var26, Prop. 3.10(2), existence: every slope sequence `s` of genus `2n` (`n ≥ 1`), as in
Prop. 3.10(1) (`DV19.GluingDatum.IsFD.caterpillar_slopes`), is the slope sequence of a
full-dimensional gluing datum of degree `n + 1` over `T^CL_{2n}` whose combinatorial type is the
caterpillar of loops. -/
theorem IsSlopeSeq.exists_isFD_caterpillar {n : ℕ} {s : ℕ → ℕ} (hn : 1 ≤ n)
    (hs : IsSlopeSeq (2 * n) s) :
    ∃ M : GluingDatum (caterpillarTree (2 * n)) (n + 1), M.IsFD (2 * n) ∧
      ∃ f : (caterpillarOfLoops (2 * n)).Iso (combinatorialType M.graph),
        ∀ i (hi : path i ∈ E(caterpillarOfLoops (2 * n))) (e : E(M.graph)),
          e.val ∈ (f.edgeEquiv ⟨path i, hi⟩).val → M.toDTMorphism.edgeIndex e = s i := by
  obtain ⟨⟨q, rfl⟩, hq⟩ := (hs.existsUnique_dyckWord hn).exists
  obtain ⟨M, hM, f, hf⟩ := exists_isFD_caterpillar_of_dyckWord q hn
  refine ⟨M, hM, f, fun i hi e he ↦ ?_⟩
  rw [hf i hi e he, hq i hi.1 (by have := hi.2; omega)]

/-! ### Sanity examples -/

/-- Genus 4, `U U D D` (slopes `2, 3, 2`): the caterpillar datum is in `𝔽𝔻_4`. -/
example (hp : 1 ≤ (0 : DyckWord).nest.nest.semilength) :
    (caterpillarDatum _ hp).IsFD 4 :=
  isFD_caterpillarDatum _ hp

/-- Degenerate: genus 2 (`U D`, the dumbbell), the single path edge has index `2`. -/
example (hp : 1 ≤ (0 : DyckWord).nest.semilength)
    (hi : path 1 ∈ E(caterpillarOfLoops (2 * (0 : DyckWord).nest.semilength)))
    (e : E((caterpillarDatum _ hp).graph))
    (he : e.val ∈ ((caterpillarIso _ hp).edgeEquiv ⟨path 1, hi⟩).val) :
    (caterpillarDatum _ hp).toDTMorphism.edgeIndex e = 2 :=
  edgeIndex_caterpillarDatum_path _ hp hi e he

/-- Genus 4, slopes `2, 1, 2` (`U D U D`): realised by a full-dimensional morphism. -/
example : ∃ M : GluingDatum (caterpillarTree (2 * 2)) (2 + 1), M.IsFD (2 * 2) ∧
    ∃ f : (caterpillarOfLoops (2 * 2)).Iso (combinatorialType M.graph),
      ∀ i (hi : path i ∈ E(caterpillarOfLoops (2 * 2))) (e : E(M.graph)),
        e.val ∈ (f.edgeEquiv ⟨path i, hi⟩).val →
          M.toDTMorphism.edgeIndex e = if i = 2 then 1 else 2 := by
  refine IsSlopeSeq.exists_isFD_caterpillar (by omega) ⟨rfl, rfl, fun i _ _ ↦ ?_, fun i hi hi' ↦ ?_⟩
  · dsimp only
    split_ifs <;> omega
  · interval_cases i <;> simp

end DV19
