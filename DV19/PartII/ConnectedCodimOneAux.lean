/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.MarkedMove
public import DV19.PartII.MarkedWalk
public import DV19.PartII.SlopeDyck
public import DV19.PartII.GenusTwoCount
public import DV19.ForMathlib.Graph.IncMult
public import DV19.Morphism.WholeCone
public import DV19.Deformation.Segment
public import DV19.Deformation.ShareFace

/-!
# Connected through codimension 1: the walks

The steps of Var26, Theorem 1, "connected through codimension 1", for an arbitrary relation `R`
between marked branches that holds whenever two of them share a face
(`DV19.GluingDatum.ShareFace`):
the walk over one graph `H` (`DV19.MarkedRep.exists_reflTransGen_of_nonneg`), the step along a
Whitehead move (`DV19.MarkedRep.exists_reflTransGen_of_isWhiteheadMove`); and the combinatorics of
slope sequences (`DV19.IsSlopeSeq.exists_swap_chain`).
-/

@[expose] public section

open Graph Metric

open scoped Matrix Topology

namespace DV19

/-! ### Limits -/

namespace GluingDatum

/-- A full-dimensional datum of genus `2n ≥ 2` has a limit at some edge of the base tree that keeps
the genus. A loop of `H(M)` is at a vertex of its own, so there are at most `|V(H)| < |E(H)|` loops,
and each row of the edge-length matrix that lives in one column uses up that column. -/
theorem IsFD.exists_isLimit_genus_eq {α β : Type} {T : Graph α β} [T.Loopless] [Fintype E(T)]
    {n : ℕ} (hn : 1 ≤ n) {M : GluingDatum T (n + 1)} (hM : M.IsFD (2 * n)) :
    ∃ (t : E(T)) (M₀ : GluingDatum (T.contract {t.val}) (n + 1)),
      M₀.IsLimit M ∧ M₀.graph.genus = M.graph.genus := by
  classical
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  set H := combinatorialType M.graph with hHdef
  have h3 : ∀ x ∈ V(H), H.degree x = 3 := fun x hx ↦ hM.degree_combinatorialType_eq_three hx
  have hET : Fintype.card E(T) = 6 * n - 3 := by
    have := hM.isPossiblyFullDim.2.2.2.2.2.1
    omega
  set m := 6 * n - 3 with hm
  have hEH : Nat.card E(H) = m := by rw [hHdef, ← hM.card_edgeSet_eq, hET]
  let L : M.Labelling m m := ⟨Fintype.equivFinOfCardEq hET, Finite.equivFinOfCardEq hEH⟩
  have hdet := L.det_matrix_ne_zero hM
  have hAB : L.matrix * L.matrix⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet.isUnit
  have hnn : ∀ i j, 0 ≤ L.matrix i j := fun i j ↦ M.toDTMorphism.edgeLengthMatrix_nonneg _ _
  -- the entry of `A A⁻¹` for a row that lives in the column `k`
  have hrow : ∀ (i : Fin m) (k : Fin m), (∀ j, j ≠ k → L.matrix i j = 0) → ∀ i' : Fin m,
      L.matrix i k * L.matrix⁻¹ k i' = (1 : Matrix (Fin m) (Fin m) ℝ) i i' := by
    intro i k h i'
    rw [← hAB, Matrix.mul_apply, Finset.sum_eq_single k]
    · intro j _ hj
      rw [h j hj, zero_mul]
    · exact fun hk ↦ (hk (Finset.mem_univ _)).elim
  have huniq : ∀ (i₁ i₂ k : Fin m), (∀ j, j ≠ k → L.matrix i₁ j = 0) →
      (∀ j, j ≠ k → L.matrix i₂ j = 0) → i₁ = i₂ := by
    intro i₁ i₂ k h₁ h₂
    by_contra hne
    have e11 := hrow i₁ k h₁ i₁
    have e12 := hrow i₁ k h₁ i₂
    have e22 := hrow i₂ k h₂ i₂
    rw [Matrix.one_apply_eq] at e11 e22
    rw [Matrix.one_apply_ne hne] at e12
    have h0 : L.matrix⁻¹ k i₂ = 0 := by
      rcases mul_eq_zero.mp e12 with h | h
      · rw [h, zero_mul] at e11
        exact (zero_ne_one e11).elim
      · exact h
    rw [h0, mul_zero] at e22
    exact zero_ne_one e22
  have hcol : ∀ (i k l : Fin m), (∀ j, j ≠ k → L.matrix i j = 0) →
      (∀ j, j ≠ l → L.matrix i j = 0) → k = l := by
    intro i k l hk hl
    by_contra hne
    have e := hrow i k hk i
    rw [hl k hne, zero_mul, Matrix.one_apply_eq] at e
    exact zero_ne_one e
  -- an edge of `T` that carries no loop of `H` alone
  have hex : ∃ k : Fin m, ∀ i : Fin m, (∀ j, j ≠ k → L.matrix i j = 0) →
      ∀ x, ¬ H.IsLink (L.source.symm i).val x x := by
    by_contra hcon
    push Not at hcon
    choose i hi x hx using hcon
    have hxV : ∀ k, x k ∈ V(H) := fun k ↦ (hx k).left_mem
    let f : Fin m → V(H) := fun k ↦ ⟨x k, hxV k⟩
    have hf : Function.Injective f := by
      intro k l hkl
      have hxkl : x k = x l := congrArg Subtype.val hkl
      have hsame : (L.source.symm (i k)).val = (L.source.symm (i l)).val := by
        by_contra hne
        have h1 : H.IsLoopAt (L.source.symm (i k)).val (x k) := hx k
        have h2 : H.IsLoopAt (L.source.symm (i l)).val (x k) := hxkl ▸ hx l
        have : Fintype E(H) := Fintype.ofFinite _
        have h4 : 4 ≤ H.degree (x k) := by
          let e₁ : E(H) := L.source.symm (i k)
          let e₂ : E(H) := L.source.symm (i l)
          have h12 : e₁ ≠ e₂ := fun h ↦ hne (congrArg Subtype.val h)
          rw [H.degree_eq_sum_incMult]
          refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ {e₁, e₂}))
          rw [Finset.sum_pair h12, H.incMult_of_isLoopAt (show H.IsLoopAt e₁.val (x k) from h1),
            H.incMult_of_isLoopAt (show H.IsLoopAt e₂.val (x k) from h2)]
        rw [h3 _ (hxV k)] at h4
        omega
      have hil : i k = i l := L.source.symm.injective (Subtype.ext hsame)
      exact hcol (i k) k l (hi k) (hil ▸ hi l)
    have hle := Nat.card_le_card_of_injective f hf
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hle
    have : Fintype V(H) := Fintype.ofFinite _
    have : Fintype E(H) := Fintype.ofFinite _
    have hs := H.sum_degree_eq_two_mul_card_edgeSet'
    rw [Finset.sum_congr rfl (g := fun _ ↦ 3) fun v _ ↦ h3 _ v.property] at hs
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, hEH] at hs
    omega
  obtain ⟨k, hk⟩ := hex
  set z : Fin m → ℝ := Function.update (fun _ ↦ 1) k 0 with hz
  set y := L.matrix *ᵥ z with hy
  have hyface : y ∈ L.face k := ⟨z, by simp [hz], fun j hj ↦ by simp [hz, hj], rfl⟩
  have hz0 : ∀ j, 0 ≤ z j := fun j ↦ by
    rcases eq_or_ne j k with rfl | h
    · simp [hz]
    · simp [hz, h]
  have hysum : ∀ i, y i = ∑ j, L.matrix i j * z j := fun i ↦ by
    simp only [hy, Matrix.mulVec, dotProduct]
  have hzero : ∀ i, y i = 0 → ∀ j, j ≠ k → L.matrix i j = 0 := by
    intro i hi j hj
    rw [hysum] at hi
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hnn i j) (hz0 j)).mp hi j
      (Finset.mem_univ _)
    simpa [hz, hj] using this
  have hynn : ∀ i, 0 ≤ y i := fun i ↦ by
    rw [hysum]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hnn i j) (hz0 j)
  by_cases hpos : ∀ i, 0 < y i
  · obtain ⟨M₀, h, hg, -⟩ := exists_isLimit_of_mem_face L hM hyface hpos
    exact ⟨_, M₀, h, hg⟩
  push Not at hpos
  obtain ⟨i₀, hi₀⟩ := hpos
  have hy₀ : y i₀ = 0 := le_antisymm hi₀ (hynn i₀)
  have hpos' : ∀ i, i ≠ i₀ → 0 < y i := fun i hi ↦
    lt_of_le_of_ne (hynn i) fun h ↦ hi (huniq i i₀ k (hzero i h.symm) (hzero i₀ hy₀))
  obtain ⟨M₀, h, hg, -⟩ := exists_isLimit_of_mem_face_of_eq_zero L hM hyface hy₀ hpos'
    (hk i₀ (hzero i₀ hy₀))
  exact ⟨_, M₀, h, hg⟩

end GluingDatum

/-! ### Slope sequences -/

namespace IsSlopeSeq

/-- One swap of neighbouring entries of a ballot sequence, in slopes: two slope sequences that
differ at one place, where one goes up and the other down. -/
def Swap (g : ℕ) (a b : ℕ → ℕ) : Prop :=
  IsSlopeSeq g a ∧ IsSlopeSeq g b ∧ ∃ i, 2 ≤ i ∧ i + 2 ≤ g ∧ (∀ j, j ≠ i → a j = b j) ∧
    (a i = a (i - 1) + 1 ∧ b i + 1 = b (i - 1) ∨ b i = b (i - 1) + 1 ∧ a i + 1 = a (i - 1))

theorem Swap.symm {g : ℕ} {a b : ℕ → ℕ} (h : Swap g a b) : Swap g b a := by
  obtain ⟨ha, hb, i, h2, hg, hne, h⟩ := h
  exact ⟨hb, ha, i, h2, hg, fun j hj ↦ (hne j hj).symm, h.symm⟩

/-- A slope sequence with all slopes at most `2` is `2, 1, 2, 1, …, 2`. -/
theorem eq_of_le_two {g : ℕ} {s : ℕ → ℕ} (hs : IsSlopeSeq g s)
    (h2 : ∀ i, 1 ≤ i → i ≤ g - 1 → s i ≤ 2) :
    ∀ i, 1 ≤ i → i ≤ g - 1 → s i = if Even i then 1 else 2 := by
  obtain ⟨h1, -, hpos, hstep⟩ := hs
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact fun _ ↦ by simpa using h1
  | succ i hi ih =>
    intro hig
    have ih' := ih (by omega)
    have := hpos (i + 1) (by omega) hig
    have := h2 (i + 1) (by omega) hig
    have h := hstep (i + 1) (by omega) hig
    rw [Nat.add_sub_cancel] at h
    by_cases he : Even i
    · have : ¬ Even (i + 1) := by rw [Nat.even_add_one]; exact not_not.mpr he
      rw [ite_eq_left he] at ih'
      rw [ite_eq_right this]
      omega
    · have : Even (i + 1) := Nat.even_add_one.mpr he
      rw [ite_eq_right he] at ih'
      rw [ite_eq_left this]
      omega

/-- Every slope sequence is joined by swaps to one with all slopes at most `2`: lower the largest
slope. -/
theorem exists_swap_chain_le_two {g : ℕ} {s : ℕ → ℕ} (hs : IsSlopeSeq g s) :
    ∃ c, Relation.ReflTransGen (Swap g) s c ∧ IsSlopeSeq g c ∧
      (∀ i, 1 ≤ i → i ≤ g - 1 → c i ≤ 2) ∧ ∀ i, i = 0 ∨ g ≤ i → c i = s i := by
  induction hN : ∑ i ∈ Finset.range g, s i using Nat.strong_induction_on generalizing s with
  | _ N ih =>
    by_cases h2 : ∀ i, 1 ≤ i → i ≤ g - 1 → s i ≤ 2
    · exact ⟨s, .refl, hs, h2, fun _ _ ↦ rfl⟩
    push Not at h2
    obtain ⟨i₀, h₀, h₀', h₀3⟩ := h2
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 (g - 1)) s
      ⟨i₀, Finset.mem_Icc.mpr ⟨h₀, h₀'⟩⟩
    rw [Finset.mem_Icc] at hi
    have h3 : 3 ≤ s i := by
      have := hmax i₀ (Finset.mem_Icc.mpr ⟨h₀, h₀'⟩)
      omega
    obtain ⟨hs1, hsg, hpos, hstep⟩ := hs
    have hi1 : i ≠ 1 := fun h ↦ by rw [h] at h3; omega
    have hig : i ≠ g - 1 := fun h ↦ by rw [h] at h3; omega
    have hleft : s i = s (i - 1) + 1 := by
      have := hmax (i - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rcases hstep i (by omega) hi.2 with h | h <;> omega
    have hright : s i = s (i + 1) + 1 := by
      have := hmax (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have h := hstep (i + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at h
      omega
    set t := Function.update s i (s i - 2) with ht
    have hti : t i = s i - 2 := by simp [ht]
    have htne : ∀ j, j ≠ i → t j = s j := fun j hj ↦ by simp [ht, hj]
    have htseq : IsSlopeSeq g t := by
      refine ⟨by rw [htne 1 (Ne.symm hi1), hs1], by rw [htne _ (Ne.symm hig), hsg],
        fun j hj hj' ↦ ?_, fun j hj hj' ↦ ?_⟩
      · rcases eq_or_ne j i with rfl | h
        · rw [hti]; omega
        · rw [htne j h]; exact hpos j hj hj'
      · rcases eq_or_ne j i with rfl | h
        · rw [hti, htne (j - 1) (by omega)]; omega
        rcases eq_or_ne (j - 1) i with h' | h'
        · have hj1 : j = i + 1 := by omega
          rw [h', hti, htne j h, hj1]; omega
        · rw [htne j h, htne _ h']; exact hstep j hj hj'
    have hswap : Swap g s t := by
      refine ⟨⟨hs1, hsg, hpos, hstep⟩, htseq, i, by omega, by omega,
        fun j hj ↦ (htne j hj).symm, .inl ⟨hleft, ?_⟩⟩
      rw [hti, htne (i - 1) (by omega)]
      omega
    have hlt : ∑ j ∈ Finset.range g, t j < N := by
      rw [← hN]
      refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
      · rcases eq_or_ne j i with rfl | h
        · rw [hti]; omega
        · rw [htne j h]
      · rw [hti]; omega
    obtain ⟨c, hc, hcs, hc2, hcout⟩ := ih _ hlt htseq rfl
    exact ⟨c, .head hswap hc, hcs, hc2, fun j hj ↦ (hcout j hj).trans (htne j (by omega))⟩

/-- Any slope sequence is joined to any other by swaps, when they agree at the places that mean
nothing. -/
theorem exists_swap_chain {g : ℕ} {s s' : ℕ → ℕ} (hs : IsSlopeSeq g s) (hs' : IsSlopeSeq g s')
    (h : ∀ i, i = 0 ∨ g ≤ i → s i = s' i) : Relation.ReflTransGen (Swap g) s s' := by
  obtain ⟨c, hc, hcs, hc2, hcout⟩ := hs.exists_swap_chain_le_two
  obtain ⟨c', hc', hcs', hc2', hcout'⟩ := hs'.exists_swap_chain_le_two
  have hcc : c = c' := by
    funext i
    by_cases hi : i = 0 ∨ g ≤ i
    · rw [hcout i hi, hcout' i hi, h i hi]
    · rw [hcs.eq_of_le_two hc2 i (by omega) (by omega),
        hcs'.eq_of_le_two hc2' i (by omega) (by omega)]
  have hrev : ∀ a b, Relation.ReflTransGen (Swap g) a b → Relation.ReflTransGen (Swap g) b a := by
    intro a b hab
    induction hab with
    | refl => exact .refl
    | tail _ h ih => exact .head h.symm ih
  exact hc.trans (hcc ▸ hrev _ _ hc')

end IsSlopeSeq

/-! ### Over one graph, and along a Whitehead move -/

namespace MarkedRep

variable {α β : Type} {H K : Graph α β} {n : ℕ}

/-- `H` is connected and trivalent of genus `2n` when it marks a full-dimensional datum. -/
theorem graph_facts [Finite V(H)] [Finite E(H)] (P : MarkedRep H n) :
    H.Connected ∧ (∀ x ∈ V(H), H.degree x = 3) ∧ H.genus = 2 * n := by
  have hg := P.isFD.two_le_genus
  refine ⟨(Graph.Iso.connected_iff P.marking).mp
    (connected_combinatorialType P.datum.connected_graph hg), fun x hx ↦ ?_, ?_⟩
  · have := P.marking.degree_vertexEquiv ⟨x, hx⟩
    rw [← this]
    exact P.isFD.degree_combinatorialType_eq_three (P.marking.vertexEquiv ⟨x, hx⟩).property
  · rw [← P.marking.genus_eq, genus_combinatorialType P.datum.connected_graph (by omega)]
    exact P.isFD.2.2

/-- The labels of the edges of `H`, when `H` marks a full-dimensional datum. -/
theorem nat_card_edgeSet (P : MarkedRep H n) : Nat.card E(H) = 6 * n - 3 := by
  rw [Nat.card_congr P.marking.edgeEquiv, ← P.isFD.card_edgeSet_eq, P.card_edgeSet_tree]

variable (R : MarkedRep H n → MarkedRep H n → Prop)

/-- **The walk over one graph** (Var26, proof of Theorem 1; DV19, §5.4): every point `y ≥ 0` of
the closed cone of `H` lies in the closed cone of some `Q` over `H` that is joined to `P` by a
chain of the relation `R`, when `R` holds between any two marked branches that have isomorphic
limits of the same genus. -/
theorem exists_reflTransGen_of_nonneg [Finite V(H)] [Finite E(H)]
    (hR : ∀ (Q Q₂ : MarkedRep H n) (t : E(Q.tree)) (t₂ : E(Q₂.tree)),
      Q.datum.ShareFace t Q₂.datum t₂ → R Q Q₂)
    (P : MarkedRep H n) {y : E(H) → ℝ} (hy : ∀ x, 0 ≤ y x) :
    ∃ (Q : MarkedRep H n) (z : E(Q.tree) → ℝ),
      Relation.ReflTransGen R P Q ∧ (∀ t, 0 ≤ z t) ∧
        ∀ x, y x = ∑ t, Q.datum.toDTMorphism.edgeLengthMatrix (Q.marking.edgeEquiv x) t * z t := by
  classical
  set m := 6 * n - 3 with hm
  let lam : E(H) ≃ Fin m := Finite.equivFinOfCardEq P.nat_card_edgeSet
  have hlab : ∀ (Q : MarkedRep H n) e, (Q.labelling lam).source (Q.marking.edgeEquiv e) = lam e :=
    fun Q e ↦ by simp [MarkedRep.labelling]
  -- the members met by the walk
  set Pr : (Fin m → ℝ) → Prop := fun Y ↦ ∃ Q : MarkedRep H n, Relation.ReflTransGen R P Q ∧
    ∃ z : Fin m → ℝ, (∀ i, 0 ≤ z i) ∧ Y = (Q.labelling lam).matrix *ᵥ z with hPr
  -- the end point
  have hend : Pr (y ∘ lam.symm) → ∃ (Q : MarkedRep H n) (z : E(Q.tree) → ℝ),
      Relation.ReflTransGen R P Q ∧ (∀ t, 0 ≤ z t) ∧
        ∀ x, y x = ∑ t, Q.datum.toDTMorphism.edgeLengthMatrix (Q.marking.edgeEquiv x) t * z t := by
    rintro ⟨Q, hQ, z, hz, hY⟩
    refine ⟨Q, z ∘ (Q.labelling lam).tree, hQ, fun t ↦ hz _, fun x ↦ ?_⟩
    have h1 := congrFun hY (lam x)
    rw [← hlab Q x, GluingDatum.Labelling.matrix_mulVec_apply] at h1
    rw [hlab, Function.comp_apply, Equiv.symm_apply_apply] at h1
    exact h1
  set Ω : Set (Matrix (Fin m) (Fin m) ℝ) :=
    Set.range fun Q : MarkedRep H n ↦ (Q.labelling lam).matrix with hΩ
  have hΩfin : Ω.Finite := Set.finite_range _
  have hPclosed : IsClosed {Y | Pr Y} := by
    have hPset : {Y | Pr Y} = ⋃ Q ∈ {Q : MarkedRep H n | Relation.ReflTransGen R P Q},
        {Y : Fin m → ℝ | ∃ z : Fin m → ℝ, (∀ j, 0 ≤ z j) ∧
          Y = (Q.labelling lam).matrix *ᵥ z} := by
      ext Y
      simp only [hPr, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    rw [hPset]
    exact (Set.toFinite _).isClosed_biUnion fun Q _ ↦ Matrix.isClosed_setOf_mulVec _
  -- the faces of codimension two
  set W : Matrix (Fin m) (Fin m) ℝ × Fin m × Fin m → AffineSubspace ℝ (Fin m → ℝ) := fun p ↦
    (Submodule.span ℝ (Set.range fun j : {j : Fin m // j ≠ p.2.1 ∧ j ≠ p.2.2} ↦
      fun i ↦ p.1 i j.val)).toAffineSubspace with hW
  set 𝓕 := W '' (Ω ×ˢ {kl : Fin m × Fin m | kl.1 ≠ kl.2}) with h𝓕
  have h𝓕c : 𝓕.Countable := ((hΩfin.prod (Set.toFinite _)).image W).countable
  have hcodim : ∀ L ∈ 𝓕, Module.finrank ℝ L.direction + 2 ≤ m := by
    rintro _ ⟨⟨A, k, l⟩, ⟨-, hkl⟩, rfl⟩
    rw [hW, Submodule.toAffineSubspace_direction]
    exact Matrix.finrank_span_add_two_le A hkl
  -- the starting point `y*`, general in `C_P`
  set L₀ := P.labelling lam with hL₀
  have hdet₀ := L₀.det_matrix_ne_zero P.isFD
  have hU : IsOpen {y' : Fin m → ℝ | ∀ j, 0 < (L₀.matrix⁻¹ *ᵥ y') j} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const
      ((continuous_apply j).comp (continuous_const.matrix_mulVec continuous_id))
  have hy₀ : L₀.matrix.mulVec (fun _ ↦ 1) ∈ {y' : Fin m → ℝ | ∀ j, 0 < (L₀.matrix⁻¹ *ᵥ y') j} :=
    (L₀.mem_cone_iff hdet₀ _).mp ⟨_, fun _ ↦ one_pos, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU _ hy₀
  obtain ⟨ys, hys, havoid⟩ := exists_lineMap_notMem_iUnion 𝓕 h𝓕c hcodim _ (y ∘ lam.symm) hε
  have hysC : ys ∈ L₀.cone := (L₀.mem_cone_iff hdet₀ ys).mpr (hball hys)
  have hyspos := L₀.pos_of_mem_cone hysC
  -- the segment
  set σ : ℝ → Fin m → ℝ := fun s ↦ AffineMap.lineMap ys (y ∘ lam.symm) s with hσ
  have hσc : Continuous σ := AffineMap.lineMap_continuous
  have hσpos : ∀ s, 0 ≤ s → s < 1 → ∀ i, 0 < σ s i := fun s h0 h1 i ↦ by
    simp only [hσ, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply]
    exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (hyspos i)) (mul_nonneg h0 (hy _))
  set S := {s : ℝ | Pr (σ s)} with hS
  have hSclosed : IsClosed S := hPclosed.preimage hσc
  have h0 : (0 : ℝ) ∈ S := by
    change Pr (σ 0)
    obtain ⟨z, hz, hzeq⟩ := hysC
    refine ⟨P, .refl, z, fun i ↦ (hz i).le, ?_⟩
    change AffineMap.lineMap ys (y ∘ lam.symm) (0 : ℝ) = _
    rw [AffineMap.lineMap_apply_zero, hzeq]
  have hstep : ∀ s ∈ S ∩ Set.Ico 0 1, S ∈ 𝓝[>] s := by
    rintro s ⟨hsP, hs0, hs1⟩
    obtain ⟨Q, hQ, z, hz, hY⟩ := hsP
    set L := Q.labelling lam with hL
    have hdet := L.det_matrix_ne_zero Q.isFD
    have hmem : ∀ s', (∃ z' : Fin m → ℝ, (∀ i, 0 ≤ z' i) ∧ σ s' = L.matrix.mulVec z') →
        s' ∈ S := fun s' ⟨z', hz', hY'⟩ ↦ ⟨Q, hQ, z', hz', hY'⟩
    by_cases hall : ∀ i, 0 < z i
    · -- inside the cone: the matrix is invertible
      have hzY : L.matrix⁻¹ *ᵥ σ s = z := by
        rw [hY, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet.isUnit, Matrix.one_mulVec]
      have hopen : IsOpen {s' | ∀ j, 0 < (L.matrix⁻¹ *ᵥ σ s') j} := by
        rw [Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const
          ((continuous_apply j).comp (continuous_const.matrix_mulVec hσc))
      refine mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset
        (hopen.mem_nhds (show ∀ j, 0 < (L.matrix⁻¹ *ᵥ σ s) j by rw [hzY]; exact hall))
        fun s' hs' ↦ hmem s' ⟨_, fun i ↦ (hs' i).le, ?_⟩)
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet.isUnit, Matrix.one_mulVec]
    push Not at hall
    obtain ⟨k, hk⟩ := hall
    have hk0 : z k = 0 := le_antisymm hk (hz k)
    by_cases hone : ∀ l, l ≠ k → 0 < z l
    · -- on the facet `k`
      have hface : σ s ∈ L.face k := ⟨z, hk0, hone, hY⟩
      obtain ⟨M₀, h, hg, hH⟩ :=
        GluingDatum.exists_isLimit_of_mem_face L Q.isFD hface (hσpos s hs0 hs1)
      have : (Q.tree.contract {(L.tree.symm k).val}).Loopless :=
        (Q.datum.isTree.contract _).loopless
      have hface' : σ s ∈ L.face (L.tree (L.tree.symm k)) := by rwa [Equiv.apply_symm_apply]
      obtain ⟨δ, hδ, hV⟩ := GluingDatum.deformation_one L Q.isFD h hg hH hface'
      have hopen : IsOpen ({s' | dist (σ s) (σ s') < δ} ∩ Set.Iio 1) :=
        (isOpen_lt (continuous_const.dist hσc) continuous_const).inter isOpen_Iio
      refine mem_nhdsWithin.mpr ⟨_, hopen,
        ⟨show dist (σ s) (σ s) < δ by rw [dist_self]; exact hδ, hs1⟩,
        fun s' ⟨⟨hd, hs'1⟩, hs's⟩ ↦ ?_⟩
      have hs'0 : 0 ≤ s' := hs0.trans (le_of_lt hs's)
      by_cases hfc : σ s' ∈ L.face (L.tree (L.tree.symm k))
      · obtain ⟨z', hz'k, hz'pos, hY'⟩ := hfc
        refine hmem s' ⟨z', fun i ↦ ?_, hY'⟩
        by_cases hi : i = L.tree (L.tree.symm k)
        · rw [hi, hz'k]
        · exact (hz'pos i hi).le
      · obtain ⟨α₂, β₂, T₂, i3, i4, M₂, L₂, t₂, i5, M₂₀, hM₂, hc, hcone⟩ :=
          hV (σ s') (hσpos s' hs'0 hs'1) hfc hd
        obtain ⟨f₂, hf₂⟩ :=
          GluingDatum.exists_iso_of_compatibleAt Q.isFD hM₂ hc hg hH lam Q.marking (hlab Q)
        obtain ⟨Q₂, ψ, hψ⟩ := GluingDatum.IsFD.exists_markedRep_equiv (n := n) (H := H) hM₂ f₂
        have hsrc : ∀ h', (Q₂.labelling lam).source (ψ.typeEdgeEquiv h') = L₂.source h' := by
          intro h'
          obtain ⟨x, rfl⟩ := f₂.edgeEquiv.surjective h'
          rw [hψ x, hlab, hf₂]
        have hcone_eq : L₂.cone = (Q₂.labelling lam).cone :=
          GluingDatum.Labelling.cone_eq_of_iso ψ hsrc
        -- `Q` and `Q₂` have isomorphic limits
        obtain ⟨-, h₂, -, -, -, f, -⟩ := hc
        have hg₂ : M₂₀.graph.genus = M₂.graph.genus := by
          rw [f.toGraphIso.genus_eq, hg, Q.isFD.2.2, hM₂.2.2]
        have hface₂ : Q.datum.ShareFace (L.tree.symm k) M₂ t₂ :=
          ⟨M₀, M₂₀, h, hg, h₂, hg₂, ⟨f⟩⟩
        have hadj : R Q Q₂ :=
          hR Q Q₂ _ _ (hface₂.of_iso (GluingDatum.Iso.refl _) ψ)
        rw [hcone_eq] at hcone
        obtain ⟨z', hz', hY'⟩ := hcone
        exact ⟨Q₂, hQ.tail hadj, z', fun i ↦ (hz' i).le, hY'⟩
    · -- on a face of codimension two: excluded by the choice of `y*`
      push Not at hone
      obtain ⟨l, hlk, hl⟩ := hone
      have hl0 : z l = 0 := le_antisymm hl (hz l)
      exfalso
      refine havoid s ⟨hs0, hs1⟩ (Set.mem_iUnion₂.mpr ⟨W (L.matrix, k, l),
        ⟨(L.matrix, k, l), ⟨⟨Q, rfl⟩, hlk.symm⟩, rfl⟩, ?_⟩)
      change σ s ∈ W (L.matrix, k, l)
      rw [hW, Submodule.mem_toAffineSubspace, hY]
      exact L.matrix.mulVec_mem_span_of_eq_zero hk0 hl0
  have h1 : (1 : ℝ) ∈ S := (hSclosed.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin h0
    hstep ⟨zero_le_one, le_rfl⟩
  change Pr (AffineMap.lineMap ys (y ∘ lam.symm) (1 : ℝ)) at h1
  rw [AffineMap.lineMap_apply_one] at h1
  exact hend h1

/-- **The step along a Whitehead move** (Var26, proof of Theorem 1): if `K` arises from `H` by a
Whitehead move at `h`, every `P` over `H` is joined by a chain of `R` to some `Q₁` over `H` that
has a limit isomorphic, with the genus kept, to a limit of some `Q₂` over `K`. -/
theorem exists_reflTransGen_of_isWhiteheadMove [Finite V(H)] [Finite E(H)] (hn : 2 ≤ n)
    (hm : IsWhiteheadMove H K)
    (hR : ∀ (Q Q₂ : MarkedRep H n) (t : E(Q.tree)) (t₂ : E(Q₂.tree)),
      Q.datum.ShareFace t Q₂.datum t₂ → R Q Q₂)
    (P : MarkedRep H n) :
    ∃ (Q₁ : MarkedRep H n) (Q₂ : MarkedRep K n) (t : E(Q₁.tree)) (t₂ : E(Q₂.tree)),
      Relation.ReflTransGen R P Q₁ ∧ Q₁.datum.ShareFace t Q₂.datum t₂ := by
  classical
  obtain ⟨hHc, h3, hg⟩ := P.graph_facts
  obtain ⟨h, a, c, u, v, hmAt⟩ := hm
  have hVe := hmAt.vertexSet_eq
  have hEe := hmAt.edgeSet_eq
  have : Finite V(K) := by rw [hVe]; infer_instance
  have : Finite E(K) := by rw [hEe]; infer_instance
  have hKc := hmAt.connected hHc
  have h3' : ∀ x ∈ V(K), K.degree x = 3 := fun x hx ↦ by
    rw [hmAt.degree_eq x]
    exact h3 x (hVe ▸ hx)
  have hg' : K.genus = 2 * n := hmAt.genus_eq.trans hg
  have hV := Graph.three_lt_encard_vertexSet h3 (by rw [hg]; omega)
  have hV' := Graph.three_lt_encard_vertexSet h3' (by rw [hg']; omega)
  let lam : E(H) ≃ Fin (6 * n - 3) := Finite.equivFinOfCardEq P.nat_card_edgeSet
  set lam' : E(K) ≃ Fin (6 * n - 3) :=
    (Equiv.subtypeEquivRight (p := (· ∈ E(K))) (q := (· ∈ E(H))) fun e ↦ by rw [hEe]).trans
      lam with hlamdef
  have hlab : ∀ e (h1 : e ∈ E(H)) (h2 : e ∈ E(K)), lam ⟨e, h1⟩ = lam' ⟨e, h2⟩ :=
    fun _ _ _ ↦ rfl
  have hk' : K.IsLink h u v := hmAt.isLink_h
  set i₀ := lam ⟨h, hmAt.1.edge_mem⟩ with hi₀
  have hval : (lam.symm i₀).val = h := by rw [hi₀, Equiv.symm_apply_apply]
  have hval' : (lam'.symm i₀).val = h := by
    rw [show lam'.symm i₀ = ⟨h, hk'.edge_mem⟩ from lam'.symm_apply_eq.mpr rfl]
  have hkH : H.IsLink (lam.symm i₀).val u v := by rw [hval]; exact hmAt.1
  have hkK : K.IsLink (lam'.symm i₀).val u v := by rw [hval']; exact hk'
  have huv : u ≠ v := hmAt.2.1
  obtain ⟨χ, hχ⟩ : ∃ χ : (K.contract {(lam'.symm i₀).val}).Iso
      (H.contract {(lam.symm i₀).val}), ∀ e, (χ.edgeEquiv e).val = e.val := by
    rw [hval, hval']
    obtain ⟨φ, hφ⟩ := hmAt.exists_contractIso
    refine ⟨φ.symm, fun e ↦ ?_⟩
    have := hφ (φ.symm.edgeEquiv e)
    rw [Graph.Iso.symm_edgeEquiv, Equiv.apply_symm_apply] at this
    rw [Graph.Iso.symm_edgeEquiv]
    exact this.symm
  -- a point of the wall of `h` on no other wall of `H` or `K`
  obtain ⟨y₀, hy₀, hpos, hker⟩ := Module.Dual.exists_eq_zero_forall_pos_ker_eq i₀
    (Sum.elim (fun p : MarkedRep H n × Fin (6 * n - 3) ↦ p.1.wall lam p.2)
      (fun p : MarkedRep K n × Fin (6 * n - 3) ↦ p.1.wall lam' p.2))
    (by rintro (p | p) <;> exact p.1.wall_ne_zero _ p.2)
  have hone : ∀ (P : MarkedRep H n) j, P.wall lam j y₀ = 0 →
      LinearMap.ker (P.wall lam j) = LinearMap.ker (LinearMap.proj i₀) := fun P j h ↦
    hker (Sum.inl (P, j)) h
  have hynn : ∀ i, 0 ≤ y₀ i := fun i ↦ by
    rcases eq_or_ne i i₀ with rfl | h
    · exact hy₀.ge
    · exact (hpos i h).le
  -- the walk over `H` to the point `y₀`
  obtain ⟨Q, z, hQ, hz, hQy⟩ :=
    exists_reflTransGen_of_nonneg R hR P (y := y₀ ∘ lam) fun _ ↦ hynn _
  set L := Q.labelling lam with hL
  have hsrc : ∀ e, L.source (Q.marking.edgeEquiv e) = lam e := fun e ↦ by
    simp [hL, MarkedRep.labelling]
  have hy₀eq : y₀ = L.matrix *ᵥ (z ∘ L.tree.symm) := by
    funext i
    obtain ⟨x, rfl⟩ := lam.surjective i
    have h1 := hQy x
    rw [Function.comp_apply] at h1
    rw [h1, ← hsrc x, GluingDatum.Labelling.matrix_mulVec_apply]
    have : (z ∘ L.tree.symm) ∘ L.tree = z := by
      funext t
      simp
    rw [this]
    rfl
  have hQmem : (⟦Q⟧ : MarkedClass H n) ∈ facetClasses H n lam y₀ := by
    refine ⟨?_, fun hc ↦ (L.pos_of_mem_cone hc i₀).ne' hy₀⟩
    set p : ℝ → Fin (6 * n - 3) → ℝ := fun s ↦ L.matrix *ᵥ (z ∘ L.tree.symm + s • 1) with hp
    have hpc : Continuous p := continuous_const.matrix_mulVec
      (continuous_const.add (continuous_id.smul continuous_const))
    have h0 : p 0 = y₀ := by rw [hy₀eq]; simp [hp]
    have hcl := hpc.continuousWithinAt.mem_closure_image (s := Set.Ioi 0) (x := 0)
      (by rw [closure_Ioi]; exact Set.mem_Ici.mpr le_rfl)
    rw [h0] at hcl
    refine closure_mono ?_ hcl
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨z ∘ L.tree.symm + s • 1, fun j ↦ ?_, rfl⟩
    have h1 : (0 : ℝ) < s := hs
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Function.comp_apply]
    exact add_pos_of_nonneg_of_pos (hz _) h1
  have hloop : ∀ x, ¬ H.IsLink (lam.symm i₀).val x x := fun x hx ↦ by
    rcases hx.eq_and_eq_or_eq_and_eq hkH with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact huv (h1.symm.trans h2)
    · exact huv (h2.symm.trans h1)
  obtain ⟨X, hX⟩ := NFacetRep.exists_rep hy₀ hpos hone hloop hQmem
  obtain ⟨n', μ, hn', -, hK2, -⟩ := X.exists_count_pair (K₂ := K) hn hy₀ hpos hHc hV h3 hKc hV' h3'
    lam' hkH huv hkK huv χ hχ hlab
  obtain ⟨-, Y, -, f, -⟩ := Set.nonempty_of_ncard_ne_zero (hK2.trans_ne hn'.ne')
  exact ⟨X.rep, Y.rep, X.edge, Y.edge, hX ▸ hQ, X.limit, Y.limit, X.isLimit, X.genus_eq,
    Y.isLimit, Y.genus_eq, ⟨f⟩⟩

end MarkedRep

end DV19
