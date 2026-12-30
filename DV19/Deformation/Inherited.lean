/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Deformation.Limit
public import DV19.Morphism.Cone
public import DV19.Background.ChainContract

/-!
# Properties inherited by limits

DV19, §5.2. Which of the conditions of Def. 48 and full rank pass from `M` to its limit `M₀` at
`t`, with ends `u`, `v` contracting to `w₀`.

The limits of the paper arise along paths inside `C_H`, where the genus is kept, and the proofs
(through Lemma 69) restrict the edge-length map to `{x_k = 0}`, which needs that no cycle above `t`
is contracted; we assume `g(G₀) = g(G)`, as Lemmas 65–67 and 74 do.

## Main statements

* `DV19.GluingDatum.IsLimit.hasFullRank` (Lemma 70), `.passOnce` (Lemma 71), `.noReturn`
  (Lemma 73), `.change_add_degree` (Eq. (C)), `.limit_properties` (Lemma 74).
-/

@[expose] public section

open Graph

namespace DV19

namespace DTMorphism

variable {α β α' β' : Type*} {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless]
  (φ : DTMorphism G T)

/-- DV19, the count in the proofs of Lemmas 55 and 73. With dangling-no-glue, if all the
non-dangling edges at `A` lie above one edge of `T`, then `r_φ(A) ≥ 2 nd(A) - 2` (Lemma 54, with
`∑ |e| ≤ |A|` over the edges above one edge and `|e| ≥ 1`). -/
theorem two_mul_ndDegree_sub_two_le_r [Finite E(G)] [Finite E(T)] (hdng : φ.DanglingNoGlue)
    {A : V(G)} {s : E(T)} (hs : T.Inc s.val (φ.vertexMap A).val)
    (hall : ∀ e ∈ G.ndEdges A.val, φ.edgeMap e = s) :
    2 * (G.ndDegree A.val : ℤ) - 2 ≤ φ.r A := by
  classical
  have := Fintype.ofFinite E(G)
  have hreq := DanglingNoGlue.r_eq φ hdng A
  set N : Finset E(G) := {e | e ∈ G.ndEdges A.val}
  have hN : G.ndEdges A.val = (N : Set E(G)) := by ext; simp [N]
  have hcard : G.ndDegree A.val = N.card := by
    rw [ndDegree_eq_ncard_ndEdges, hN, Set.ncard_coe_finset]
  rw [finsum_cond_eq_sum_of_cond_iff _ (t := N) (by simp [N]), hcard] at hreq
  rw [hcard]
  have hle : ∑ e ∈ N, φ.edgeIndex e ≤ φ.vertexIndex A := by
    rw [← φ.sum_edgeIndex_filter A hs]
    exact Finset.sum_le_sum_of_subset fun e he ↦ by
      simpa using ⟨(Finset.mem_filter.mp he).2.1, hall e (Finset.mem_filter.mp he).2⟩
  have hge : N.card ≤ ∑ e ∈ N, φ.edgeIndex e := by
    simpa using Finset.card_nsmul_le_sum N φ.edgeIndex 1 fun e _ ↦ φ.edgeIndex_pos e
  have hcast : ∑ e ∈ N, (φ.edgeIndex e : ℤ) = ((∑ e ∈ N, φ.edgeIndex e : ℕ) : ℤ) := by
    push_cast; rfl
  rw [hcast] at hreq
  omega

/-- Two distinct vertices over `v` have `r_φ` values adding up to at most `ch v`. -/
theorem r_add_r_le_change [Finite V(G)] {A B : V(G)} (hAB : A ≠ B)
    (h : φ.vertexMap A = φ.vertexMap B) : φ.r A + φ.r B ≤ φ.change (φ.vertexMap A) := by
  classical
  have := Fintype.ofFinite V(G)
  rw [change, finsum_cond_eq_sum_of_cond_iff _
    (t := {C | φ.vertexMap C = φ.vertexMap A}) (by simp)]
  rw [← Finset.sum_pair hAB]
  exact Finset.sum_le_sum_of_subset_of_nonneg (by simp [Finset.insert_subset_iff, h])
    fun C _ _ ↦ φ.r_nonneg C

end DTMorphism

namespace GluingDatum

namespace IsLimit

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] {t : E(T)}
  [(T.contract {t.val}).Loopless] {M₀ : GluingDatum (T.contract {t.val}) d}
  {M : GluingDatum T d}

/-! ### The chains of the limit

Contracting the edges `F` of `G` above `t` gives `G / F ≅ G₀` (`IsLimit.contractIso`), and when the
genus is kept every cycle of `G` leaves `F`; so the chains of `G₀`, the edges of `H(M₀)`, are those
of `G` without the edges above `t` (`DV19.chain_contract`, `Graph.Iso.mem_chain_iff`). This is what
the paper uses when it restricts the edge-length map of `M` to `{x_t = 0}` (proof of Lemma 69). -/

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- The chains of `G₀` are the chains of `G` without the edges above `t`. -/
theorem mem_chain_iff (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    {e₀ : Σ e : E(T.contract {t.val}), Quotient (M₀.edgeRel e)}
    (he₀ : ¬ M₀.graph.IsDanglingEdge e₀)
    (e₀' : Σ e : E(T.contract {t.val}), Quotient (M₀.edgeRel e)) :
    e₀' ∈ chain M₀.graph e₀ ↔ h.edgeOver e₀' ∈ chain M.graph (h.edgeOver e₀) := by
  have hG := M.connected_graph
  have := h.loopless_contract
  have hι := h.contractIso.mem_chain_iff hG.contract
    (h.contractEdgeEquiv ⟨e₀, mem_edgeSet_graph' M₀ e₀⟩)
    (h.contractEdgeEquiv ⟨e₀', mem_edgeSet_graph' M₀ e₀'⟩)
  simp only [contractIso_edgeEquiv, Equiv.symm_apply_apply, contractEdgeEquiv_val] at hι
  have he : h.edgeOver e₀ ∈ E(M.graph.deleteDangling) := by
    rw [edgeSet_deleteDangling]
    exact ⟨(h.edgeOver_mem e₀).1, (h.isDanglingEdge_edgeOver_iff hg e₀).not.mpr he₀⟩
  rw [hι, chain_contract hG (h.cyclesLeave hg) he (h.edgeOver_mem e₀).2]
  exact ⟨fun h' ↦ h'.1, fun h' ↦ ⟨h', (h.edgeOver_mem e₀').2⟩⟩

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- The edge of `G` over an edge of `G₀` has the same index. -/
theorem edgeIndex_edgeOver (h : M₀.IsLimit M) (e₀ : E(M₀.graph)) :
    M.edgeIndex ⟨h.edgeOver e₀.val, M.mem_edgeSet_graph' _⟩ = M₀.edgeIndex e₀ := by
  obtain ⟨⟨s, c⟩, he₀⟩ := e₀
  obtain ⟨j, rfl⟩ := Quotient.exists_rep c
  change {i | Quotient.mk (M.edgeRel (ofContractEdge s)) i = Quotient.mk _ j}.ncard =
    {i | Quotient.mk (M₀.edgeRel s) i = Quotient.mk _ j}.ncard
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq, Quotient.eq]
  rw [h.edgeRel_eq]

/-- DV19, proof of Lemma 69: restricting the edge-length map of `M` to `{x_t = 0}` gives that of
`M₀`. For the chain `h₀` of a non-dangling edge `e₀` of `G₀` and the chain `h` of the edge of `G`
over it, the entry of `A_{M₀}` at `(h₀, s)` is the entry of `A_M` at `(h, s)`. -/
theorem edgeLengthMatrix_entry_eq (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    {e₀ : Σ e : E(T.contract {t.val}), Quotient (M₀.edgeRel e)}
    (he₀ : ¬ M₀.graph.IsDanglingEdge e₀) (s : E(T.contract {t.val})) :
    (∑ᶠ (e : E(M₀.graph)) (_ : e.val ∈ chain M₀.graph e₀ ∧ M₀.toDTMorphism.edgeMap e = s),
        (1 : ℝ) / M₀.toDTMorphism.edgeIndex e) =
      ∑ᶠ (e : E(M.graph)) (_ : e.val ∈ chain M.graph (h.edgeOver e₀) ∧
        M.toDTMorphism.edgeMap e = ofContractEdge s), (1 : ℝ) / M.toDTMorphism.edgeIndex e := by
  change ∑ᶠ e ∈ {e : E(M₀.graph) | e.val ∈ chain M₀.graph e₀ ∧ M₀.toDTMorphism.edgeMap e = s},
      (1 : ℝ) / M₀.toDTMorphism.edgeIndex e =
    ∑ᶠ e ∈ {e : E(M.graph) | e.val ∈ chain M.graph (h.edgeOver e₀) ∧
      M.toDTMorphism.edgeMap e = ofContractEdge s}, (1 : ℝ) / M.toDTMorphism.edgeIndex e
  refine finsum_mem_eq_of_bijOn (fun e ↦ ⟨h.edgeOver e.val, M.mem_edgeSet_graph' _⟩)
    ⟨?_, ?_, ?_⟩ fun e _ ↦ ?_
  · rintro e ⟨hc, hs⟩
    refine ⟨(h.mem_chain_iff hg he₀ e.val).mp hc, ?_⟩
    change ofContractEdge e.val.1 = ofContractEdge s
    rw [← hs]
    rfl
  · intro e _ e' _ hee
    exact Subtype.ext (h.edgeOver_injective (congrArg Subtype.val hee))
  · rintro e ⟨hc, hs⟩
    change e.val.1 = ofContractEdge s at hs
    have heF : e.val ∈ E(M.graph.contract (M.edgesAbove t)) := by
      refine ⟨M.mem_edgeSet_graph' _, fun hF ↦ ?_⟩
      have h1 : e.val.1 = t := hF
      have h2 := congrArg Subtype.val (hs.symm.trans h1)
      exact s.prop.2 h2
    obtain ⟨e₀', he₀'⟩ := h.exists_edgeOver_eq heF
    refine ⟨⟨e₀', M₀.mem_edgeSet_graph' _⟩, ⟨(h.mem_chain_iff hg he₀ e₀').mpr (he₀' ▸ hc), ?_⟩,
      Subtype.ext he₀'⟩
    change e₀'.1 = s
    have h3 : (h.edgeOver e₀').1 = e.val.1 := congrArg Sigma.fst he₀'
    have h4 : ofContractEdge e₀'.1 = ofContractEdge s := h3.trans hs
    have h5 : (ofContractEdge e₀'.1).val = (ofContractEdge s).val := congrArg Subtype.val h4
    exact Subtype.ext h5
  · change (1 : ℝ) / M₀.edgeIndex e = 1 / M.edgeIndex ⟨h.edgeOver e.val, _⟩
    rw [h.edgeIndex_edgeOver]

open scoped Classical in
/-- Columns of `A_M` against columns of `A_{M₀}`: if coefficients `c` on `E(T₀)` give a relation
between the columns of `A_{M₀}`, then `c`, extended by `0` at `t`, gives one between the columns of
`A_M`. At a chain `hH` of `G` the combination is that of `A_{M₀}` at the chain of `G₀` below `hH`,
or `0` if `hH` lies above `t`. -/
theorem sum_mul_edgeLengthMatrix_eq_zero [Fintype E(T)] [Fintype E(T.contract {t.val})]
    (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus) (c : E(T.contract {t.val}) → ℝ)
    (hc : ∑ s, c s • M₀.toDTMorphism.edgeLengthMatrix.col s = 0)
    (hH : E(combinatorialType M.graph)) :
    ∑ t', (if ht' : t'.val ∈ E(T.contract {t.val}) then c ⟨t'.val, ht'⟩ else 0) *
      M.toDTMorphism.edgeLengthMatrix hH t' = 0 := by
  classical
  set c' : E(T) → ℝ := fun t' ↦ if ht' : t'.val ∈ E(T.contract {t.val}) then c ⟨t'.val, ht'⟩ else 0
    with hc'
  -- reindex the sum over `E(T)` by `E(T₀)`
  have hre : ∀ X : E(T) → ℝ, ∑ t', c' t' * X t' = ∑ s, c s * X (ofContractEdge s) := by
    intro X
    have hcs : ∀ s : E(T.contract {t.val}), c' (ofContractEdge s) = c s := fun s ↦ by
      simp only [hc', ofContractEdge_val]
      exact dite_eq_left s.prop
    simp_rw [← hcs]
    rw [← Finset.sum_image (f := fun t' ↦ c' t' * X t') (g := ofContractEdge)
      (fun a _ b _ hab ↦ Subtype.ext (by simpa using congrArg Subtype.val hab))]
    refine (Finset.sum_subset (Finset.subset_univ _) fun t' _ ht' ↦ ?_).symm
    have : ¬ t'.val ∈ E(T.contract {t.val}) := fun hm ↦
      ht' (Finset.mem_image.mpr ⟨⟨t'.val, hm⟩, Finset.mem_univ _, rfl⟩)
    simp only [hc', this, dite_false, zero_mul]
  rw [hre (fun t' ↦ M.toDTMorphism.edgeLengthMatrix hH t')]
  by_cases hF : ∃ e ∈ hH.val, e ∉ M.edgesAbove t
  · obtain ⟨e, heh, heF⟩ := hF
    have heG' : e ∈ E(M.graph.contract (M.edgesAbove t)) := ⟨M.mem_edgeSet_graph' e, heF⟩
    obtain ⟨e₀, rfl⟩ := h.exists_edgeOver_eq heG'
    have heK : h.edgeOver e₀ ∈ E(M.graph.deleteDangling) := mem_edgeSet_deleteDangling_of_mem heh
    rw [edgeSet_deleteDangling] at heK
    have he₀ : ¬ M₀.graph.IsDanglingEdge e₀ := (h.isDanglingEdge_edgeOver_iff hg e₀).not.mp heK.2
    have hval := val_eq_chain_of_mem heh
    obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet hH.prop
    have hg2 : 2 ≤ M.graph.genus :=
      two_le_genus_of_mem_essentialVertices M.connected_graph huv.2.1
    have he₀K : e₀ ∈ E(M₀.graph.deleteDangling) := by
      rw [edgeSet_deleteDangling]
      exact ⟨M₀.mem_edgeSet_graph' e₀, he₀⟩
    let h₀ : E(combinatorialType M₀.graph) := ⟨chain M₀.graph e₀,
      chain_mem_edgeSet_combinatorialType M₀.connected_graph (hg ▸ hg2) he₀K⟩
    have hc₀ := congrFun hc h₀
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul,
      Pi.zero_apply] at hc₀
    rw [← hc₀]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    simp only [DTMorphism.edgeLengthMatrix, hval]
    exact (h.edgeLengthMatrix_entry_eq hg he₀ s).symm
  · refine Finset.sum_eq_zero fun s _ ↦ ?_
    have h0 : M.toDTMorphism.edgeLengthMatrix hH (ofContractEdge s) = 0 := by
      have hne : ∀ e : E(M.graph),
          ¬ (e.val ∈ hH.val ∧ M.toDTMorphism.edgeMap e = ofContractEdge s) := by
        rintro e ⟨he, hes⟩
        have het : e.val.1 = t := by
          by_contra hne
          exact hF ⟨e.val, he, hne⟩
        have h1 : ofContractEdge s = t := hes.symm.trans het
        exact s.prop.2 (congrArg Subtype.val h1)
      unfold DTMorphism.edgeLengthMatrix
      simp only [hne, finsum_false, finsum_zero]
    rw [h0, mul_zero]

/-- DV19, Lemma 70. If `M` has full rank, so has its limit (keeping the genus). Restricting the
edge-length map of `M` to `{x_t = 0}` gives that of `M₀` (`edgeLengthMatrix_entry_eq`), and the
chains of `G` inside the edges above `t` contribute nothing off column `t`; so a linear relation
between the columns of `A_{M₀}` is one between the columns of `A_M` other than `t`. -/
theorem hasFullRank [Fintype E(T)] [Fintype E(T.contract {t.val})] (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hM : M.toDTMorphism.HasFullRank) :
    M₀.toDTMorphism.HasFullRank := by
  classical
  have hliM := Fintype.linearIndependent_iff.mp hM.linearIndependent
  have hli₀ : LinearIndependent ℝ M₀.toDTMorphism.edgeLengthMatrix.col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc s
    have hc' : ∑ t', (if ht' : t'.val ∈ E(T.contract {t.val}) then c ⟨t'.val, ht'⟩ else 0) •
        M.toDTMorphism.edgeLengthMatrix.col t' = 0 := by
      funext hH
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, Pi.zero_apply]
      exact sum_mul_edgeLengthMatrix_eq_zero h hg c hc hH
    have := hliM _ hc' (ofContractEdge s)
    rw [dite_eq_left (show (ofContractEdge s).val ∈ E(T.contract {t.val}) from s.prop)] at this
    exact this
  rw [DTMorphism.HasFullRank, ← Matrix.finrank_span_range_col, ← Set.finrank]
  exact (linearIndependent_iff_card_eq_finrank_span.mp hli₀).symm


omit [(T.contract {t.val}).Loopless] in
/-- An edge of `T / t` incident to no leaf of `T / t` is, in `T`, incident to no leaf: a leaf of
`T` at it is not an end of `t` (its only edge would be `t`), so it stays a leaf of `T / t`. -/
theorem degree_ne_one_of_contract [Finite E(T)] {s : E(T.contract {t.val})}
    (hs : ∀ v : V(T.contract {t.val}), (T.contract {t.val}).Inc s.val v.val →
      (T.contract {t.val}).degree v.val ≠ 1) :
    ∀ v : V(T), T.Inc (ofContractEdge s).val v.val → T.degree v.val ≠ 1 := by
  intro v hv hdeg
  obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet t.prop
  have hsne : (ofContractEdge s).val ≠ t.val := fun h' ↦ s.prop.2 h'
  -- `v` is not an end of `t`
  have hend : ∀ w : V(T), T.Inc t.val w.val → T.degree w.val = 1 →
      T.Inc (ofContractEdge s).val w.val → False := by
    intro w hw hw1 hsw
    obtain ⟨t₁, ht₁⟩ := Graph.exists_inc_iff_of_degree_eq_one hw1
    have h1 := (ht₁ t).mp hw
    have h2 := (ht₁ (ofContractEdge s)).mp hsw
    exact hsne (congrArg Subtype.val (h2.trans h1.symm))
  have hva : v.val ≠ a := fun h' ↦ hend v (h' ▸ hab.inc_left) hdeg hv
  have hvb : v.val ≠ b := fun h' ↦ hend v (h' ▸ hab.inc_right) hdeg hv
  obtain ⟨y, hvy⟩ := hv
  have hinc : (T.contract {t.val}).Inc s.val (Quot.mk _ v.val) :=
    ⟨Quot.mk _ y, ⟨v.val, y, hvy, rfl, rfl⟩, s.prop.2⟩
  exact hs ⟨Quot.mk _ v.val, v.val, v.prop, rfl⟩ hinc
    ((degree_contract_singleton_of_ne hab hva hvb).trans hdeg)

/-- DV19, Lemma 71. If `M` satisfies pass-once, so does its limit (keeping the genus). The paper
derives it from Lemma 69 and Prop. 61. Directly: the edges of a chain of `G₀` are those of a chain
of `G` (`mem_chain_iff`), their images are the same edges of `T`, and an edge of `T / t` at no leaf
is at no leaf of `T` (`degree_ne_one_of_contract`). -/
theorem passOnce (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hM : M.toDTMorphism.PassOnce) : M₀.toDTMorphism.PassOnce := by
  have := M.finite_edgeSet.to_subtype
  intro h₀ e₀ ⟨he₀h, hl₀⟩ e₀' ⟨he₀'h, hl₀'⟩ heq
  have hval := val_eq_chain_of_mem he₀h
  have he₀K := mem_edgeSet_deleteDangling_of_mem he₀h
  have he₀nd : ¬ M₀.graph.IsDanglingEdge e₀.val := by
    rw [edgeSet_deleteDangling] at he₀K
    exact he₀K.2
  obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet h₀.prop
  have hg2 : 2 ≤ M.graph.genus :=
    hg ▸ two_le_genus_of_mem_essentialVertices M₀.connected_graph huv.2.1
  have heK : h.edgeOver e₀.val ∈ E(M.graph.deleteDangling) := by
    rw [edgeSet_deleteDangling]
    exact ⟨M.mem_edgeSet_graph' _, (h.isDanglingEdge_edgeOver_iff hg e₀.val).not.mpr he₀nd⟩
  let hH : E(combinatorialType M.graph) :=
    ⟨chain M.graph (h.edgeOver e₀.val),
      chain_mem_edgeSet_combinatorialType M.connected_graph hg2 heK⟩
  have key := hM hH (x₁ := ⟨h.edgeOver e₀.val, M.mem_edgeSet_graph' _⟩)
    ⟨mem_chain_self heK, degree_ne_one_of_contract hl₀⟩
    (x₂ := ⟨h.edgeOver e₀'.val, M.mem_edgeSet_graph' _⟩)
    ⟨(h.mem_chain_iff hg he₀nd e₀'.val).mp (hval ▸ he₀'h), degree_ne_one_of_contract hl₀'⟩
    (by
      change ofContractEdge e₀.val.1 = ofContractEdge e₀'.val.1
      rw [show e₀.val.1 = e₀'.val.1 from heq])
  exact Subtype.ext (h.edgeOver_injective (congrArg Subtype.val key))


/-- Away from `w₀`, `r_{φ₀}` of `[[y], i]` is `r_φ` of `[y, i]`. -/
theorem r_contractVertex_of_ne (h : M₀.IsLimit M) {u v y : V(T)}
    (huv : T.IsLink t.val u.val v.val) (hyu : y ≠ u) (hyv : y ≠ v) (i : Fin d) :
    M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} y, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ =
      M.toDTMorphism.r ⟨⟨y, Quotient.mk _ i⟩, M.mem_vertexSet_graph _⟩ := by
  have := M.finite_edgeSet.to_subtype
  have hrel : M₀.vertexRel (contractVertex {t.val} y) = M.vertexRel y := by
    rw [h.vertexRel_eq, M.iSup_contractVertex_of_ne huv hyu hyv]
  have hf := finsum_inc_contractVertex_of_ne huv hyu hyv
    (fun e ↦ (Quotient.mk (M.edgeRel e) '' {j | M.vertexRel y i j}).ncard)
  rw [M₀.toDTMorphism_r_mk, M.toDTMorphism_r_mk, hrel,
    show M₀.edgeRel = fun e ↦ M.edgeRel (ofContractEdge e) from funext h.edgeRel_eq, hf,
    contractVertex_val, degree_contract_singleton_of_ne huv (fun h' ↦ hyu (Subtype.ext h'))
      (fun h' ↦ hyv (Subtype.ext h'))]

/-- Away from `w₀`, the change of the limit is that of `M`. -/
theorem change_contractVertex_of_ne (h : M₀.IsLimit M) {u v y : V(T)}
    (huv : T.IsLink t.val u.val v.val) (hyu : y ≠ u) (hyv : y ≠ v) :
    M₀.toDTMorphism.change (contractVertex {t.val} y) = M.toDTMorphism.change y := by
  have hrel : M₀.vertexRel (contractVertex {t.val} y) = M.vertexRel y := by
    rw [h.vertexRel_eq, M.iSup_contractVertex_of_ne huv hyu hyv]
  unfold DTMorphism.change
  change ∑ᶠ A₀ ∈ {A₀ : V(M₀.graph) | A₀.val.1 = contractVertex {t.val} y},
      M₀.toDTMorphism.r A₀ = ∑ᶠ A ∈ {A : V(M.graph) | A.val.1 = y}, M.toDTMorphism.r A
  symm
  refine finsum_mem_eq_of_bijOn (fun A ↦ ⟨h.below A.val, M₀.mem_vertexSet_graph _⟩)
    ⟨?_, ?_, ?_⟩ ?_
  · rintro ⟨⟨y', a⟩, hA⟩ (hy' : y' = y)
    subst hy'
    rfl
  · rintro ⟨⟨y₁, a₁⟩, h₁⟩ (hy₁ : y₁ = y) ⟨⟨y₂, a₂⟩, h₂⟩ (hy₂ : y₂ = y) heq
    subst hy₁ hy₂
    obtain ⟨i₁, rfl⟩ := Quotient.exists_rep a₁
    obtain ⟨i₂, rfl⟩ := Quotient.exists_rep a₂
    have h3 := congrArg Subtype.val heq
    simp only [below_mk] at h3
    obtain ⟨-, h4⟩ := Setoid.sigma_mk_eq_mk_iff.mp h3
    rw [hrel] at h4
    exact Subtype.ext (Setoid.sigma_mk_eq_mk_iff.mpr ⟨rfl, h4⟩)
  · rintro ⟨⟨x, b⟩, hX⟩ (hx : x = contractVertex {t.val} y)
    subst hx
    obtain ⟨i, rfl⟩ := Quotient.exists_rep b
    exact ⟨⟨⟨y, Quotient.mk _ i⟩, M.mem_vertexSet_graph _⟩, rfl, rfl⟩
  · rintro ⟨⟨y', a⟩, hA⟩ (hy' : y' = y)
    subst hy'
    obtain ⟨i, rfl⟩ := Quotient.exists_rep a
    exact (h.r_contractVertex_of_ne huv hyu hyv i).symm

/-- DV19, proof of Lemma 73, away from `w₀`: a non-dangling vertex `A₀` of `G₀` not above `w₀`
comes from a non-dangling vertex `A` of `G` with the same non-dangling edges (Lemma 65), so
no-return at `A` gives no-return at `A₀`. -/
theorem noReturnAt_of_ne (h : M₀.IsLimit M) {u v : V(T)} (huv : T.IsLink t.val u.val v.val)
    (hg : M₀.graph.genus = M.graph.genus) (hNR : M.toDTMorphism.NoReturn) (A₀ : V(M₀.graph))
    (hw₀ : M₀.toDTMorphism.vertexMap A₀ ≠ contractVertex {t.val} u)
    (hnd : ¬ M₀.graph.IsDanglingVertex A₀.val)
    (hdeg : (T.contract {t.val}).degree (M₀.toDTMorphism.vertexMap A₀).val ≠ 1) :
    M₀.toDTMorphism.NoReturnAt A₀ := by
  have := M.finite_edgeSet.to_subtype
  -- a non-dangling vertex `A` of `G` contracting to `A₀`
  obtain ⟨A, hA, hAnd⟩ : ∃ A : V(M.graph), ContractsTo M₀ M A A₀ ∧
      ¬ M.graph.IsDanglingVertex A.val := by
    by_contra hno
    push Not at hno
    exact hnd ((h.isDanglingVertex_iff hg A₀).mpr hno)
  have hbelow : h.below A.val = A₀.val := (h.contractsTo_iff_below_eq A A₀).mp hA
  set y := A.val.1 with hy
  have hyA₀ : contractVertex {t.val} y = M₀.toDTMorphism.vertexMap A₀ := hA.1
  have hcvv : contractVertex {t.val} v = contractVertex {t.val} u :=
    Subtype.ext (mk_eq_mk_of_isLink (Set.mem_singleton _) huv).symm
  have hyu : y ≠ u := fun h' ↦ hw₀ (by rw [← hyA₀, h'])
  have hyv : y ≠ v := fun h' ↦ hw₀ (by rw [← hyA₀, h', hcvv])
  have hdegT : T.degree (M.toDTMorphism.vertexMap A).val ≠ 1 := by
    have := degree_contract_singleton_of_ne huv (fun h' ↦ hyu (Subtype.ext h'))
      (fun h' ↦ hyv (Subtype.ext h'))
    rw [← hyA₀, contractVertex_val] at hdeg
    change T.degree y.val ≠ 1
    omega
  have h2 := hNR A hAnd hdegT
  unfold DTMorphism.NoReturnAt at h2 ⊢
  -- the images of the non-dangling edges at `A` come from those at `A₀`
  have hsub : M.toDTMorphism.edgeMap '' M.graph.ndEdges A.val ⊆
      ofContractEdge '' (M₀.toDTMorphism.edgeMap '' M₀.graph.ndEdges A₀.val) := by
    rintro _ ⟨e, ⟨he, hend⟩, rfl⟩
    have hF : e.val ∉ M.edgesAbove t := by
      intro hF
      have hinc := M.toDTMorphism.map_inc he
      change T.Inc e.val.1.val y.val at hinc
      rw [show e.val.1 = t from hF] at hinc
      rcases hinc.eq_or_eq_of_isLink huv with h' | h'
      exacts [hyu (Subtype.ext h'), hyv (Subtype.ext h')]
    obtain ⟨e₀, he₀⟩ := h.exists_edgeOver_eq ⟨M.mem_edgeSet_graph' _, hF⟩
    obtain ⟨b, hb⟩ := he
    have hlink : M₀.graph.IsLink e₀ (h.below A.val) (h.below b) := by
      rw [← contractBelow_mk, ← contractBelow_mk, h.isLink_contractBelow_iff, he₀]
      exact ⟨⟨A.val, b, hb, rfl, rfl⟩, hF⟩
    rw [hbelow] at hlink
    refine ⟨M₀.toDTMorphism.edgeMap ⟨e₀, M₀.mem_edgeSet_graph' _⟩,
      ⟨⟨e₀, M₀.mem_edgeSet_graph' _⟩, ⟨⟨_, hlink⟩, ?_⟩, rfl⟩, ?_⟩
    · rw [← h.isDanglingEdge_edgeOver_iff hg, he₀]
      exact hend
    · apply Subtype.ext
      change e₀.1.val = e.val.1.val
      rw [← he₀]
      rfl
  have hfin := Set.toFinite (M₀.toDTMorphism.edgeMap '' M₀.graph.ndEdges A₀.val)
  calc 2 ≤ (M.toDTMorphism.edgeMap '' M.graph.ndEdges A.val).ncard := h2
    _ ≤ (ofContractEdge '' (M₀.toDTMorphism.edgeMap '' M₀.graph.ndEdges A₀.val)).ncard :=
        Set.ncard_le_ncard hsub (hfin.image _)
    _ = _ := Set.ncard_image_of_injective _ fun a b hab ↦ Subtype.ext (by
        simpa using congrArg Subtype.val hab)


/-- DV19, Lemma 73, in the form in which it is used. If `M` satisfies dangling-no-glue, no-return
and pass-once, has full rank, and `ch x ≤ 2` at every leaf `x` of `T`, then its limit `M₀` (keeping
the genus) satisfies no-return if `w₀` is a leaf or `ch w₀ ≤ 2`.

The proof applies Lemma 55 and the formula of Lemma 54 to `M₀`, and both need `M₀` to satisfy
dangling-no-glue, which Lemma 66 gives. An edge of `H(M₀)` passing twice over the edge `t' = w₀x`
violates pass-once when `x` is not a leaf. When `x` is a leaf, `ch x ≤ 2` makes the core of `G₀` a
digon over `t'`, which contradicts full rank of `M₀` (Lemma 70). Lemma 74 has both hypotheses:
change-minimality gives `ch x = 2` at the leaves.
-/
theorem noReturn [Fintype E(T)] (h : M₀.IsLimit M) {u v : V(T)}
    (huv : T.IsLink t.val u.val v.val) (hg : M₀.graph.genus = M.graph.genus)
    (hDNG : M.toDTMorphism.DanglingNoGlue) (hNR : M.toDTMorphism.NoReturn)
    (hPO : M.toDTMorphism.PassOnce) (hfr : M.toDTMorphism.HasFullRank)
    (hleaf : ∀ x : V(T), T.degree x.val = 1 → M.toDTMorphism.change x ≤ 2)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 1 ∨
      M₀.toDTMorphism.change (contractVertex {t.val} u) ≤ 2) :
    M₀.toDTMorphism.NoReturn := by
  classical
  have := Fintype.ofFinite E(T.contract {t.val})
  set φ₀ := M₀.toDTMorphism with hφ₀
  intro A₀ hnd hdeg
  by_cases hw₀ : φ₀.vertexMap A₀ = contractVertex {t.val} u
  swap
  · exact h.noReturnAt_of_ne huv hg hNR A₀ hw₀ hnd hdeg
  -- `A₀` is above `w₀`, which is not a leaf, so `ch w₀ ≤ 2`
  have hch : φ₀.change (φ₀.vertexMap A₀) ≤ 2 := by
    rw [hw₀]
    exact hw.resolve_left (hw₀ ▸ hdeg)
  have hdng₀ := h.danglingNoGlue hg hDNG
  have hG₀ := M₀.connected_graph
  -- genus at least 2 (full rank gives an edge of `H(M)`)
  have hg2 : 2 ≤ M₀.graph.genus := by
    obtain ⟨h₁, -⟩ := DTMorphism.HasFullRank.exists_passesOver _ hfr t
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet h₁.prop
    exact hg ▸ two_le_genus_of_mem_essentialVertices M.connected_graph hab.2.1
  by_contra hNRA
  unfold DTMorphism.NoReturnAt at hNRA
  have h2 := two_le_ndDegree_of_not_isDanglingVertex hG₀ A₀.prop hnd
  rw [ndDegree_eq_ncard_ndEdges] at h2
  obtain ⟨e₁, he₁⟩ : (M₀.graph.ndEdges A₀.val).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  set t' := φ₀.edgeMap e₁ with ht'
  have hall : ∀ e ∈ M₀.graph.ndEdges A₀.val, φ₀.edgeMap e = t' := fun e he ↦
    (Set.ncard_le_one (Set.toFinite (φ₀.edgeMap '' M₀.graph.ndEdges A₀.val))).mp (by omega)
      _ ⟨e, he, rfl⟩ _ ⟨e₁, he₁, rfl⟩
  have ht'w : (T.contract {t.val}).Inc t'.val (φ₀.vertexMap A₀).val := φ₀.map_inc he₁.1
  -- `nd(A₀) = 2`
  have hr := φ₀.two_mul_ndDegree_sub_two_le_r hdng₀ ht'w hall
  have hrc := φ₀.r_le_change A₀
  rw [ndDegree_eq_ncard_ndEdges] at hr
  have hnd2 : (M₀.graph.ndEdges A₀.val).ncard = 2 := by omega
  obtain ⟨a, b, hab, hset⟩ := Set.ncard_eq_two.mp hnd2
  have ha : a ∈ M₀.graph.ndEdges A₀.val := hset ▸ Set.mem_insert _ _
  have hb : b ∈ M₀.graph.ndEdges A₀.val := hset ▸ Set.mem_insert_of_mem _ rfl
  have hφab : φ₀.edgeMap a = φ₀.edgeMap b := (hall a ha).trans (hall b hb).symm
  -- the other end `x` of `t'`
  obtain ⟨x, hx⟩ := ht'w
  have hxV : x ∈ V(T.contract {t.val}) := hx.right_mem
  by_cases hxl : (T.contract {t.val}).degree x ≠ 1
  · -- `x` is not a leaf: the chain through `a` and `b` passes twice over `t'`
    have hK₀ : M₀.graph.deleteDangling.Loopless := Loopless.anti deleteDangling_le
    have hdegK : M₀.graph.deleteDangling.degree A₀.val = 2 := by
      rw [degree_eq_incidenceCount, ← ndDegree, ndDegree_eq_ncard_ndEdges, hnd2]
    have hKa : M₀.graph.deleteDangling.Inc a.val A₀.val := ha.1.deleteDangling ha.2
    have hKb : M₀.graph.deleteDangling.Inc b.val A₀.val := hb.1.deleteDangling hb.2
    let h₀ : E(combinatorialType M₀.graph) :=
      ⟨chain M₀.graph a.val, chain_mem_edgeSet_combinatorialType hG₀ hg2 hKa.edge_mem⟩
    have hleafc : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ w : V(T.contract {t.val}),
        (T.contract {t.val}).Inc (φ₀.edgeMap e).val w.val →
        (T.contract {t.val}).degree w.val ≠ 1 := by
      intro e he w hw
      rw [hall e he] at hw
      rcases hw.eq_or_eq_of_isLink hx with h' | h'
      · rw [h']; exact hdeg
      · rw [h']; exact hxl
    exact hab (h.passOnce hg hPO h₀ (x₁ := a) ⟨mem_chain_self hKa.edge_mem, hleafc a ha⟩
      (x₂ := b) ⟨mem_chain_of_inc hdegK hKa hKb, hleafc b hb⟩ hφab)
  -- `x` is a leaf
  push Not at hxl
  have hxw : x ≠ (φ₀.vertexMap A₀).val := fun h' ↦ hx.ne h'.symm
  obtain ⟨x', hx'V, rfl⟩ := hxV
  set X' : V(T) := ⟨x', hx'V⟩ with hX'
  have hw₀val : (φ₀.vertexMap A₀).val = Quot.mk (T.ContractLink {t.val}) u.val := by
    rw [hw₀]; rfl
  have hcvv : Quot.mk (T.ContractLink {t.val}) v.val = Quot.mk _ u.val :=
    (mk_eq_mk_of_isLink (Set.mem_singleton _) huv).symm
  have hx'u : X' ≠ u := fun h' ↦ hxw (by rw [hw₀val, ← h'])
  have hx'v : X' ≠ v := fun h' ↦ hxw (by rw [hw₀val, ← hcvv, ← h'])
  have hdegx' : T.degree X'.val = 1 := by
    have := degree_contract_singleton_of_ne huv (fun h' ↦ hx'u (Subtype.ext h'))
      (fun h' ↦ hx'v (Subtype.ext h'))
    change (T.contract {t.val}).degree (Quot.mk _ x') = T.degree x' at this
    change T.degree x' = 1
    omega
  have hchx : φ₀.change (contractVertex {t.val} X') ≤ 2 := by
    rw [h.change_contractVertex_of_ne huv hx'u hx'v]
    exact hleaf X' hdegx'
  obtain ⟨t₁, ht₁⟩ := Graph.exists_inc_iff_of_degree_eq_one hxl
  have ht't₁ : t' = t₁ := (ht₁ t').mp hx.inc_right
  -- the far end of a non-dangling edge at `A₀` is a non-dangling vertex over `x` with all its
  -- non-dangling edges over `t'`, so `r ≥ 2 nd - 2 ≥ 2` there
  have hfar : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∃ X : V(M₀.graph),
      M₀.graph.IsLink e.val A₀.val X.val ∧ φ₀.vertexMap X = contractVertex {t.val} X' ∧
      e ∈ M₀.graph.ndEdges X.val ∧
      2 * ((M₀.graph.ndEdges X.val).ncard : ℤ) - 2 ≤ φ₀.r X ∧
      2 ≤ (M₀.graph.ndEdges X.val).ncard := by
    intro e he
    obtain ⟨Y, hY⟩ := he.1
    set X : V(M₀.graph) := ⟨Y, hY.right_mem⟩
    have hmap := φ₀.map_isLink (x := A₀) (y := X) hY
    rw [hall e he] at hmap
    have hXx : φ₀.vertexMap X = contractVertex {t.val} X' := by
      rcases hmap.eq_and_eq_or_eq_and_eq hx with ⟨-, h'⟩ | ⟨h', -⟩
      · exact Subtype.ext h'
      · exact absurd h' (Ne.symm hxw ∘ Eq.symm ∘ Eq.symm)
    have heX : e ∈ M₀.graph.ndEdges X.val := ⟨hY.inc_right, he.2⟩
    have hXnd : ¬ M₀.graph.IsDanglingVertex X.val := fun hd ↦ he.2 (hd.2 e.val hY.inc_right)
    have hallX : ∀ e' ∈ M₀.graph.ndEdges X.val, φ₀.edgeMap e' = t' := by
      intro e' he'
      have hi := φ₀.map_inc he'.1
      rw [hXx] at hi
      rw [ht't₁]
      exact (ht₁ _).mp hi
    have hinc : (T.contract {t.val}).Inc t'.val (φ₀.vertexMap X).val := by
      rw [← hallX e heX]
      exact φ₀.map_inc heX.1
    have hrX := φ₀.two_mul_ndDegree_sub_two_le_r hdng₀ hinc hallX
    rw [ndDegree_eq_ncard_ndEdges] at hrX
    have h2X := two_le_ndDegree_of_not_isDanglingVertex hG₀ X.prop hXnd
    rw [ndDegree_eq_ncard_ndEdges] at h2X
    exact ⟨X, hY, hXx, heX, hrX, h2X⟩
  obtain ⟨X₁, ha₁, hX₁x, haX₁, hr₁, h2₁⟩ := hfar a ha
  obtain ⟨X₂, hb₂, hX₂x, hbX₂, hr₂, h2₂⟩ := hfar b hb
  by_cases hX : X₁ = X₂
  swap
  · have := φ₀.r_add_r_le_change hX (hX₁x.trans hX₂x.symm)
    rw [hX₁x] at this
    omega
  subst hX
  have hrc₁ := φ₀.r_le_change X₁
  rw [hX₁x] at hrc₁
  -- `X₁` has the two edges `a`, `b` only: the core of `G₀` is a digon over `t'`
  have hsetX : M₀.graph.ndEdges X₁.val = {a, b} := by
    refine (Set.eq_of_subset_of_ncard_le
      (Set.insert_subset_iff.mpr ⟨haX₁, Set.singleton_subset_iff.mpr hbX₂⟩)
      ?_ (Set.toFinite _)).symm
    rw [Set.ncard_pair hab]
    omega
  have hK₀c : M₀.graph.deleteDangling.Connected :=
    connected_deleteDangling hG₀ (by omega)
  have hA₀K : A₀.val ∈ V(M₀.graph.deleteDangling) := by
    simp only [vertexSet_deleteDangling, Set.mem_sdiff, Set.mem_ofPred_eq]
    exact ⟨A₀.prop, hnd⟩
  have hclosed : ∀ e p q, M₀.graph.deleteDangling.IsLink e p q → p ∈ ({A₀.val, X₁.val} : Set _) →
      q ∈ ({A₀.val, X₁.val} : Set _) := by
    intro e p q hpq hp
    obtain ⟨hl, hend, -, -⟩ := deleteDangling_isLink.mp hpq
    have hpV : p ∈ V(M₀.graph) := hl.left_mem
    have hep : (⟨e, hl.edge_mem⟩ : E(M₀.graph)) ∈ M₀.graph.ndEdges p := ⟨hl.inc_left, hend⟩
    have heab : (⟨e, hl.edge_mem⟩ : E(M₀.graph)) = a ∨ (⟨e, hl.edge_mem⟩ : E(M₀.graph)) = b := by
      rcases hp with rfl | rfl
      · rw [hset] at hep; exact hep
      · rw [hsetX] at hep; exact hep
    have hab' : M₀.graph.IsLink e A₀.val X₁.val := by
      rcases heab with h' | h'
      · rw [show e = a.val from congrArg Subtype.val h']; exact ha₁
      · rw [show e = b.val from congrArg Subtype.val h']; exact hb₂
    rcases hl.eq_and_eq_or_eq_and_eq hab' with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hcore : ∀ e : E(M₀.graph), e.val ∈ E(M₀.graph.deleteDangling) → φ₀.edgeMap e = t' := by
    intro e he
    obtain ⟨p, q, hpq⟩ := exists_isLink_of_mem_edgeSet he
    have hp : p ∈ ({A₀.val, X₁.val} : Set _) :=
      ((connected_iff_forall_reachable.mp hK₀c).2 hA₀K hpq.left_mem).mem_of_forall_isLink
        (Set.mem_insert _ _) hclosed
    obtain ⟨hl, hend, -, -⟩ := deleteDangling_isLink.mp hpq
    rcases hp with rfl | rfl
    · exact hall e ⟨hl.inc_left, hend⟩
    · have hmem : e ∈ M₀.graph.ndEdges X₁.val := ⟨hl.inc_left, hend⟩
      rw [hsetX] at hmem
      rcases hmem with rfl | rfl
      · exact hall _ ha
      · exact hall _ hb
  -- another edge `s` at `w₀`, over which no edge of the core passes: `M₀` is not of full rank
  obtain ⟨s, hs, hst⟩ : ∃ s : E(T.contract {t.val}),
      (T.contract {t.val}).Inc s.val (φ₀.vertexMap A₀).val ∧ s ≠ t' := by
    by_contra hno
    push Not at hno
    apply hdeg
    have hT₀ : (T.contract {t.val}).incidenceSet (φ₀.vertexMap A₀).val = {t'.val} := by
      ext e
      simp only [mem_incidenceSet, Set.mem_singleton_iff]
      constructor
      · intro he
        exact congrArg Subtype.val (hno ⟨e, he.edge_mem⟩ he)
      · rintro rfl
        exact ⟨_, hx⟩
    rw [degree_eq_incidenceCount, incidenceCount_def, hT₀, Set.ncard_singleton]
  obtain ⟨h', e, he, hes⟩ :=
    DTMorphism.HasFullRank.exists_passesOver _ (h.hasFullRank hg hfr) s
  exact hst (hes.symm.trans (hcore e (mem_edgeSet_deleteDangling_of_mem he)))


/-- DV19, Eq. (C). If `M` is change-minimal and the limit keeps the genus, then
`ch w₀ + val w₀ - 3 = (ch u + val u - 3) + (ch v + val v - 3) + 1 = 1`; so `ch w₀ ≤ 3`, with
equality only if `w₀` is a leaf. -/
theorem change_add_degree (h : M₀.IsLimit M) {u v : V(T)} (huv : T.IsLink t.val u.val v.val)
    (hg : M₀.graph.genus = M.graph.genus) (hM : M.toDTMorphism.IsChangeMinimal) :
    M₀.toDTMorphism.change (contractVertex {t.val} u) +
      (T.contract {t.val}).degree (contractVertex {t.val} u).val - 3 = 1 := by
  have := M.finite_edgeSet.to_subtype
  -- `val w₀ + 2 = val u + val v` and `ch w₀ = ch u + ch v` (Prop. 64)
  have hdeg := degree_contract_singleton huv huv.ne
  have hu := hM u
  have hv := hM v
  unfold DTMorphism.IsChangeMinimalAt at hu hv
  rw [h.change_eq_add huv hg, contractVertex_val]
  omega

/-- DV19, Lemma 74. Let `M` be change-minimal with full rank, and `M₀` a limit of `M` with `g(H(M))
= g(H(M₀))`. Then `M₀` has full rank and satisfies dangling-no-glue, no-return and pass-once.
(Change-minimal with full rank gives pass-once and dangling-no-glue for `M`: Lemmas 53 and 60,
through Lemma 26.) If `val w₀ = 0`, then `T` is the single edge `t`, so every edge of `G` lies above
`t`. Keeping the genus then makes `G` a forest, which full rank excludes (it needs genus at least
2). -/
theorem limit_properties [Fintype E(T)] [Fintype E(T.contract {t.val})] (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hcm : M.toDTMorphism.IsChangeMinimal)
    (hfr : M.toDTMorphism.HasFullRank) :
    M₀.toDTMorphism.HasFullRank ∧ M₀.toDTMorphism.DanglingNoGlue ∧ M₀.toDTMorphism.NoReturn ∧
      M₀.toDTMorphism.PassOnce := by
  have hG := M.connected_graph
  have hDNG := DTMorphism.IsChangeMinimal.danglingNoGlue _ hG hcm hfr
  have hNR := DTMorphism.IsChangeMinimal.noReturn _ hG hcm hDNG
  have hPO := DTMorphism.IsChangeMinimal.passOnce _ hG M.isTree hcm hfr
  obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet t.prop
  set u : V(T) := ⟨a, hab.left_mem⟩
  set v : V(T) := ⟨b, hab.right_mem⟩
  have huv : T.IsLink t.val u.val v.val := hab
  have hleaf : ∀ x : V(T), T.degree x.val = 1 → M.toDTMorphism.change x ≤ 2 := by
    intro x hx
    have := hcm x
    unfold DTMorphism.IsChangeMinimalAt at this
    omega
  have hC := h.change_add_degree huv hg hcm
  -- `w₀` has valency `≥ 1`: otherwise `T = {t}`, every edge of `G` lies above `t`, and `G` is a
  -- forest, against full rank (genus `≥ 2`)
  have hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 1 ∨
      M₀.toDTMorphism.change (contractVertex {t.val} u) ≤ 2 := by
    by_cases h0 : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 0
    · exfalso
      have hg2 : 2 ≤ M.graph.genus := by
        obtain ⟨h₁, -⟩ := DTMorphism.HasFullRank.exists_passesOver _ hfr t
        obtain ⟨p, q, hpq⟩ := exists_isLink_of_mem_edgeSet h₁.prop
        exact two_le_genus_of_mem_essentialVertices hG hpq.2.1
      -- `T / t` has no edge
      have hT₀ : ∀ s : E(T.contract {t.val}), False := by
        intro s
        obtain ⟨p, q, hpq⟩ := exists_isLink_of_mem_edgeSet s.prop
        have hconn := (M₀.isTree).connected
        have hiso : ∀ y, (T.contract {t.val}).Reachable (contractVertex {t.val} u).val y →
            y = (contractVertex {t.val} u).val := by
          intro y hy
          obtain ⟨-, ⟨w⟩⟩ := reachable_def.mp hy
          cases w with
          | nil => rfl
          | cons e he w =>
            exfalso
            have hne :
                ((T.contract {t.val}).incidenceSet (contractVertex {t.val} u).val).Nonempty :=
              ⟨e, he.inc_left⟩
            have hfin : ((T.contract {t.val}).incidenceSet (contractVertex {t.val} u).val).Finite :=
              (Set.toFinite E(T.contract {t.val})).subset fun e he ↦ he.edge_mem
            rw [degree_eq_incidenceCount, incidenceCount_def] at h0
            exact (Set.ncard_pos hfin).mpr hne |>.ne' h0
        have hp := hiso p ((connected_iff_forall_reachable.mp hconn).2
          (contractVertex {t.val} u).prop hpq.left_mem)
        have hq := hiso q ((connected_iff_forall_reachable.mp hconn).2
          (contractVertex {t.val} u).prop hpq.right_mem)
        exact hpq.ne (hp.trans hq.symm)
      -- so every edge of `G` lies above `t`, and `G` is a forest
      have hall : ∀ e : E(M.graph), e.val ∈ M.edgesAbove t := by
        intro e
        by_contra hne
        exact hT₀ ⟨e.val.1.val, e.val.1.prop, fun h' ↦ hne (Subtype.ext h')⟩
      have hS := h.cyclesLeave hg
      have hF : M.graph.IsForest := isForest_def.mpr fun w p hp ↦ by
        obtain ⟨f, hf, hfF⟩ := hS p hp
        exact hfF (hall ⟨f, p.edges_subset_edgeSet hf⟩)
      have h0g := ((isTree_iff_connected_and_genus_eq_zero M.graph).mp ⟨hG, hF⟩).2
      omega
    · by_cases h1 : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 1
      · exact .inl h1
      · exact .inr (by omega)
  exact ⟨h.hasFullRank hg hfr, h.danglingNoGlue hg hDNG,
    h.noReturn huv hg hDNG hNR hPO hfr hleaf hw, h.passOnce hg hPO⟩


end IsLimit

end GluingDatum

end DV19
