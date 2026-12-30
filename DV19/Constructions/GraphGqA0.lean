/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Deformation.Limit
public import DV19.Background.ChainContract

/-!
# The graph `nd G_{A₀}`

DV19, §6.5. Let `M₀` be the limit of `M` at `t = uv` and `A₀` a vertex of `G₀` above `w₀`.
"Let `nd G_{A₀}` be the subgraph of non-dangling elements of `G` that contract to `A₀`": its
vertices are the non-dangling vertices of `G` that contract to `A₀`, and its edges the
non-dangling edges of `G` above `t` (an edge above `t` contracts to the vertex its ends contract
to). "Since `g(H(M)) = g(H(M₀))`, the graph `nd G_{A₀}` is a forest; moreover, by Lemma 67 it is a
tree" (`DV19.GluingDatum.isTree_ndFibre`).

Lemma 85 is for a non-dangling `A₀`, as in §6.7.

## Main definitions

* `DV19.GluingDatum.ndFibre` (`nd G_{A₀}`).

## Main statements

* `DV19.GluingDatum.isTree_ndFibre` (§6.5), `.ndDegree_eq_finsum` (Lemma 85),
  `.card_edgeSet_ndFibre_le` (Lemma 86), `.vertexSet_ndFibre` (Lemma 87).
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] {t : E(T)}

/-- DV19, §6.5. `nd G_{A₀}`: the non-dangling vertices of `G` that contract to `A₀`, with the
non-dangling edges of `G` above `t` between them. -/
def ndFibre (M₀ : GluingDatum (T.contract {t.val}) d) (M : GluingDatum T d) (A₀ : V(M₀.graph)) :
    Graph (Σ x : V(T), Quotient (M.vertexRel x)) (Σ s : E(T), Quotient (M.edgeRel s)) :=
  (M.graph.deleteDangling.restrict (M.edgesAbove t)).induce
    {A | ¬ M.graph.IsDanglingVertex A ∧ ∃ hA : A ∈ V(M.graph), ContractsTo M₀ M ⟨A, hA⟩ A₀}

variable [(T.contract {t.val}).Loopless] {M₀ : GluingDatum (T.contract {t.val}) d}
  {M : GluingDatum T d} {u v : V(T)}

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- `nd G_{A₀}` is the core fibre of `G / F` (`F` the edges above `t`) over a non-dangling vertex
`A` that contracts to `A₀`. An edge outside `F` inside a fibre would be a loop of `G / F`. -/
theorem exists_ndFibre_eq (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (A₀ : V(M₀.graph)) (hnd : ¬ M₀.graph.IsDanglingVertex A₀.val) :
    ∃ A : V(M.graph), ContractsTo M₀ M A A₀ ∧ A.val ∈ V(M.graph.deleteDangling) ∧
      ndFibre M₀ M A₀ =
        M.graph.deleteDangling.induce (M.graph.coreFiber (M.edgesAbove t) A.val) := by
  classical
  have := h.loopless_contract
  obtain ⟨A, hA, hAnd⟩ : ∃ A : V(M.graph), ContractsTo M₀ M A A₀ ∧
      ¬ M.graph.IsDanglingVertex A.val := by
    by_contra hc
    exact hnd ((h.isDanglingVertex_iff hg A₀).mpr fun A hA ↦ by_contra fun hd ↦ hc ⟨A, hA, hd⟩)
  have hAcore : A.val ∈ V(M.graph.deleteDangling) := by
    rw [vertexSet_deleteDangling]; exact ⟨A.prop, hAnd⟩
  -- `B` contracts to `A₀` iff it is identified with `A` in `G / F`.
  have hmk : ∀ B : V(M.graph), ContractsTo M₀ M B A₀ ↔
      Quot.mk (M.graph.ContractLink (M.edgesAbove t)) B.val = Quot.mk _ A.val := fun B ↦ by
    rw [h.contractsTo_iff_below_eq, ← (h.contractsTo_iff_below_eq A A₀).mp hA,
      ← h.contractBelow_mk, ← h.contractBelow_mk]
    exact h.contractBelow_injective.eq_iff
  have hX : {B | ¬ M.graph.IsDanglingVertex B ∧ ∃ hB : B ∈ V(M.graph),
      ContractsTo M₀ M ⟨B, hB⟩ A₀} = M.graph.coreFiber (M.edgesAbove t) A.val := by
    ext B
    rw [mem_coreFiber, vertexSet_deleteDangling]
    exact ⟨fun ⟨hd, hB, hc⟩ ↦ ⟨⟨hB, hd⟩, (hmk ⟨B, hB⟩).mp hc⟩,
      fun ⟨⟨hB, hd⟩, hc⟩ ↦ ⟨hd, hB, (hmk ⟨B, hB⟩).mpr hc⟩⟩
  refine ⟨A, hA, hAcore, ?_⟩
  unfold ndFibre
  rw [hX]
  refine Graph.ext rfl fun e x y ↦ ?_
  simp only [induce_isLink, restrict_isLink]
  constructor
  · rintro ⟨⟨-, hl⟩, hx, hy⟩
    exact ⟨hl, hx, hy⟩
  · rintro ⟨hl, hx, hy⟩
    refine ⟨⟨?_, hl⟩, hx, hy⟩
    by_contra heF
    exact mk_ne_mk_of_isLink (deleteDangling_isLink.mp hl).1 heF (hx.2.trans hy.2.symm)

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- DV19, §6.5, L2870: if the limit keeps the genus and `A₀` is non-dangling, `nd G_{A₀}` is a tree.
The paper takes `A₀` above `w₀`; over any other vertex the fibre is a single vertex, so the
statement holds for every non-dangling `A₀`. -/
theorem isTree_ndFibre (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (A₀ : V(M₀.graph)) (hnd : ¬ M₀.graph.IsDanglingVertex A₀.val) :
    (ndFibre M₀ M A₀).IsTree := by
  have : Finite V(T) := Set.finite_coe_iff.mpr M.finite_vertexSet
  have : Finite V(M.graph) := by rw [vertexSet_graph]; infer_instance
  have := h.loopless_contract
  obtain ⟨A, -, hAcore, key⟩ := exists_ndFibre_eq h hg A₀ hnd
  rw [key]
  exact isTree_induce_coreFiber M.connected_graph
    (h.cyclesLeave hg) hAcore

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- DV19, Lemma 85, for non-dangling `A₀`. If the limit keeps the genus, `nd(A₀) = ∑_{A ∈ V(nd
G_{A₀})} (nd(A) - 2) + 2`. The paper takes `A₀` above `w₀`; the formula holds for every
non-dangling `A₀`. -/
theorem ndDegree_eq_finsum (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (A₀ : V(M₀.graph)) (hnd : ¬ M₀.graph.IsDanglingVertex A₀.val) :
    (M₀.graph.ndDegree A₀.val : ℤ) =
      ∑ᶠ (A) (_ : A ∈ V(ndFibre M₀ M A₀)), ((M.graph.ndDegree A : ℤ) - 2) + 2 := by
  -- `nd(A₀)` is the valency of `[A]` in the core of `G / F ≅ G₀`, and A's
  -- `degree_deleteDangling_contract_add` counts it over the core fibre.
  classical
  have : Finite V(T) := Set.finite_coe_iff.mpr M.finite_vertexSet
  have : Finite E(T) := Set.finite_coe_iff.mpr M.finite_edgeSet
  have : Finite V(M.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(M.graph) := by rw [edgeSet_graph]; infer_instance
  have := h.loopless_contract
  have hS := h.cyclesLeave hg
  obtain ⟨A, hA, hAcore, key⟩ := exists_ndFibre_eq h hg A₀ hnd
  set W := (coreFiber_finite (G := M.graph) (S := M.edgesAbove t) A.val).toFinset with hWdef
  have hW : (W : Set _) = M.graph.coreFiber (M.edgesAbove t) A.val := by simp [hWdef]
  have hadd := degree_deleteDangling_contract_add M.connected_graph hS hAcore W hW
  -- `A₀` is the image of `[A]` under `G / F ≅ G₀`.
  have hA₀ : h.contractIso.vertexEquiv ⟨Quot.mk _ A.val, ⟨A.val, A.prop, rfl⟩⟩ = A₀ := by
    rw [h.contractIso_vertexEquiv]
    exact Subtype.ext ((h.contractsTo_iff_below_eq A A₀).mp hA)
  have hdeg := h.contractIso.degree_deleteDangling M.connected_graph.contract
    ⟨Quot.mk _ A.val, ⟨A.val, A.prop, rfl⟩⟩
  rw [hA₀] at hdeg
  rw [ndDegree, ← degree_eq_incidenceCount, hdeg, key, vertexSet_induce, ← hW,
    finsum_mem_coe_finset]
  simp only [ndDegree, ← degree_eq_incidenceCount]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith [congrArg (fun n : ℕ ↦ (n : ℤ)) hadd]

/-- A vertex of `G` contracting to `A₀` above `w₀` has `r ≤ r₀(A₀)`: `r₀(A₀)` is the sum of the
`r`s over them (Prop. 64), each non-negative. -/
theorem IsLimit.r_le_of_contractsTo (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hg : M₀.graph.genus = M.graph.genus) (A₀ : V(M₀.graph))
    (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u) {A : V(M.graph)}
    (hA : ContractsTo M₀ M A A₀) : M.toDTMorphism.r A ≤ M₀.toDTMorphism.r A₀ := by
  classical
  have : Finite V(T) := Set.finite_coe_iff.mpr M.finite_vertexSet
  have : Finite V(M.graph) := by rw [vertexSet_graph]; infer_instance
  rw [h.r_eq_finsum huv hg A₀ hA₀]
  change _ ≤ ∑ᶠ B ∈ {B | ContractsTo M₀ M B A₀}, M.toDTMorphism.r B
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  exact Finset.single_le_sum (f := M.toDTMorphism.r) (fun B _ ↦ M.toDTMorphism.r_nonneg B)
    ((Set.Finite.mem_toFinset (Set.toFinite {B | ContractsTo M₀ M B A₀})).mpr hA)

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- A vertex of `nd G_{A₀}` has `nd ≤ nd(A₀)` (Lemma 85: the terms `nd - 2` are non-negative). -/
theorem ndDegree_le_of_mem_ndFibre (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (A₀ : V(M₀.graph)) (hnd : ¬ M₀.graph.IsDanglingVertex A₀.val) {B}
    (hB : B ∈ V(ndFibre M₀ M A₀)) : M.graph.ndDegree B ≤ M₀.graph.ndDegree A₀.val := by
  classical
  have : Finite V(T) := Set.finite_coe_iff.mpr M.finite_vertexSet
  have : Finite E(T) := Set.finite_coe_iff.mpr M.finite_edgeSet
  have : Finite V(M.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(M.graph) := by rw [edgeSet_graph]; infer_instance
  have hfin : V(ndFibre M₀ M A₀).Finite :=
    (Set.toFinite V(M.graph)).subset fun B hB ↦ hB.2.1
  have hge2 : ∀ C ∈ V(ndFibre M₀ M A₀), 2 ≤ M.graph.ndDegree C := fun C hC ↦
    two_le_ndDegree_of_not_isDanglingVertex M.connected_graph hC.2.1 hC.1
  have h85 := ndDegree_eq_finsum h hg A₀ hnd
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at h85
  have hle := Finset.single_le_sum (f := fun C ↦ ((M.graph.ndDegree C : ℤ) - 2))
    (fun C hC ↦ by have := hge2 C ((Set.Finite.mem_toFinset _).mp hC); omega)
    ((Set.Finite.mem_toFinset hfin).mpr hB)
  have := hge2 B hB
  omega

/-- DV19, Lemma 86. Let `M` be change-minimal with dangling-no-glue, the limit keeping the genus,
and `r` the number of vertices of `G` contracting to `A₀` in case (r1-nd3) or (r2-nd2) of
Prop. 57. Then `nd G_{A₀}` is a path (its vertices have valency at most 2) and
`|E(nd G_{A₀})| ≤ r + 1 ≤ r₀(A₀) + 1`. We assume `nd(A₀) ≤ 3`, the standing assumption of §6
from L2807 (`DV19.GluingDatum.IsLimit.ndDegree_mem`): through Lemma 85 it gives `nd(A) ∈ {2, 3}`
on the fibre, which Prop. 57 needs; without it a vertex of `nd G_{A₀}` can have valency 3. -/
theorem card_edgeSet_ndFibre_le (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hg : M₀.graph.genus = M.graph.genus) (hcm : M.toDTMorphism.IsChangeMinimal)
    (hdng : M.toDTMorphism.DanglingNoGlue) (A₀ : V(M₀.graph))
    (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hnd : ¬ M₀.graph.IsDanglingVertex A₀.val) (hnd₃ : M₀.graph.ndDegree A₀.val ≤ 3) :
    let r := {A : V(M.graph) | ContractsTo M₀ M A A₀ ∧
      ((M.toDTMorphism.r A = 1 ∧ M.graph.ndDegree A.val = 3) ∨
        (M.toDTMorphism.r A = 2 ∧ M.graph.ndDegree A.val = 2))}.ncard
    (∀ A ∈ V(ndFibre M₀ M A₀), (ndFibre M₀ M A₀).degree A ≤ 2) ∧
      (Nat.card E(ndFibre M₀ M A₀) : ℤ) ≤ r + 1 ∧ (r : ℤ) ≤ M₀.toDTMorphism.r A₀ := by
  -- Each vertex of the fibre has `nd ∈ {2, 3}` (Lemma 85), so by Prop. 57 at most two of its
  -- non-dangling edges lie above `t`, and two only in the cases (r1-nd3), (r2-nd2). The fibre is
  -- a tree whose vertices have valency at most 2: a path with at most `r` inner vertices.
  intro r
  classical
  have : Finite V(T) := Set.finite_coe_iff.mpr M.finite_vertexSet
  have : Finite E(T) := Set.finite_coe_iff.mpr M.finite_edgeSet
  have : Finite V(M.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(M.graph) := by rw [edgeSet_graph]; infer_instance
  have : Finite V(T.contract {t.val}) := Set.finite_coe_iff.mpr M₀.finite_vertexSet
  have : Finite E(T.contract {t.val}) := Set.finite_coe_iff.mpr M₀.finite_edgeSet
  set Fb := ndFibre M₀ M A₀ with hFb
  have hFbV : V(Fb) = {B | ¬ M.graph.IsDanglingVertex B ∧ ∃ hB : B ∈ V(M.graph),
      ContractsTo M₀ M ⟨B, hB⟩ A₀} := rfl
  have hX : {B | ¬ M.graph.IsDanglingVertex B ∧ ∃ hB : B ∈ V(M.graph),
      ContractsTo M₀ M ⟨B, hB⟩ A₀} ⊆ V(M.graph.deleteDangling.restrict (M.edgesAbove t)) :=
    fun B hB ↦ by
      change B ∈ V(M.graph.deleteDangling)
      rw [vertexSet_deleteDangling]
      exact ⟨hB.2.1, hB.1⟩
  have hFb_le : Fb ≤ M.graph := ((induce_le hX).trans restrict_le).trans deleteDangling_le
  have : Fb.Loopless := Loopless.anti hFb_le
  have : Finite V(Fb) :=
    Set.Finite.to_subtype ((Set.toFinite V(M.graph)).subset hFb_le.vertexSet_mono)
  have : Finite E(Fb) :=
    Set.Finite.to_subtype ((Set.toFinite E(M.graph)).subset hFb_le.edgeSet_mono)
  -- `nd ∈ {2, 3}` on the fibre.
  have h85 := ndDegree_eq_finsum h hg A₀ hnd
  have hge2 : ∀ B ∈ V(Fb), 2 ≤ M.graph.ndDegree B := fun B hB ↦ by
    obtain ⟨hd, hB', -⟩ := hB
    exact two_le_ndDegree_of_not_isDanglingVertex M.connected_graph hB' hd
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite V(Fb))] at h85
  have hnd23 : ∀ B ∈ V(Fb), M.graph.ndDegree B = 2 ∨ M.graph.ndDegree B = 3 := fun B hB ↦ by
    have hle := Finset.single_le_sum (f := fun B ↦ ((M.graph.ndDegree B : ℤ) - 2))
      (fun C hC ↦ by have := hge2 C ((Set.Finite.mem_toFinset _).mp hC); omega)
      ((Set.Finite.mem_toFinset (Set.toFinite V(Fb))).mpr hB)
    have := hge2 B hB
    omega
  -- The valency in the fibre is at most the number of non-dangling edges above `t`.
  have hdeg : ∀ B (hB : B ∈ V(M.graph)), B ∈ V(Fb) → Fb.degree B ≤
      {e ∈ M.graph.ndEdges B | M.toDTMorphism.edgeMap e = t}.ncard := fun B hB' hB ↦ by
    rw [degree_eq_incidenceCount, incidenceCount_def]
    have hsub : Fb.incidenceSet B ⊆
        Subtype.val '' {e ∈ M.graph.ndEdges B | M.toDTMorphism.edgeMap e = t} := by
      rintro e ⟨y, hl⟩
      obtain ⟨⟨heF, hl'⟩, -, -⟩ := hl
      refine ⟨⟨e, (deleteDangling_isLink.mp hl').1.edge_mem⟩,
        ⟨⟨⟨y, (deleteDangling_isLink.mp hl').1⟩,
          not_isDanglingEdge_of_mem hl'.edge_mem⟩, (heF : e.1 = t)⟩, rfl⟩
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (Set.ncard_image_of_injective _ Subtype.val_injective).le
  have hloc : ∀ B (hB : B ∈ V(M.graph)), B ∈ V(Fb) → Fb.degree B ≤ 2 ∧
      (Fb.degree B = 2 → ⟨B, hB⟩ ∈ {A : V(M.graph) | ContractsTo M₀ M A A₀ ∧
        ((M.toDTMorphism.r A = 1 ∧ M.graph.ndDegree A.val = 3) ∨
          (M.toDTMorphism.r A = 2 ∧ M.graph.ndDegree A.val = 2))}) := fun B hB' hB ↦ by
    have hl := DTMorphism.ncard_ndEdges_edgeMap_le hcm hdng (A := ⟨B, hB'⟩)
      ((hnd23 B hB).elim .inl .inr) t
    have hd := hdeg B hB' hB
    refine ⟨hd.trans hl.1, fun h2 ↦ ⟨?_, hl.2 (h2 ▸ hd)⟩⟩
    obtain ⟨-, hB'', hc⟩ := hB
    exact hc
  refine ⟨fun B hB ↦ (hloc B (hFb_le.vertexSet_mono hB) hB).1, ?_, ?_⟩
  · -- `2 |E| = ∑ val ≤ |V| + #(valency 2) ≤ |V| + r`, and `|E| = |V| - 1`.
    have hs := Fb.sum_toFinset_degree
    set VF := (Set.toFinite V(Fb)).toFinset with hVF
    set K := VF.filter fun B ↦ Fb.degree B = 2 with hK
    have hsum : ∑ B ∈ VF, Fb.degree B ≤ VF.card + K.card := by
      rw [hK, Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun B hB ↦ by
        have := (hloc B (hFb_le.vertexSet_mono ((Set.Finite.mem_toFinset _).mp hB))
          ((Set.Finite.mem_toFinset _).mp hB)).1
        split_ifs <;> omega
    have hKr : K.card ≤ r := by
      have hsub : (K : Set _) ⊆ Subtype.val '' {A : V(M.graph) | ContractsTo M₀ M A A₀ ∧
          ((M.toDTMorphism.r A = 1 ∧ M.graph.ndDegree A.val = 3) ∨
            (M.toDTMorphism.r A = 2 ∧ M.graph.ndDegree A.val = 2))} := fun B hB ↦ by
        rw [Finset.coe_filter] at hB
        obtain ⟨hBV, h2⟩ := hB
        have hBV' := (Set.Finite.mem_toFinset _).mp hBV
        have hB' := hFb_le.vertexSet_mono hBV'
        exact ⟨⟨B, hB'⟩, (hloc B hB' hBV').2 h2, rfl⟩
      rw [← Set.ncard_coe_finset]
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        (Set.ncard_image_of_injective _ Subtype.val_injective).le
    have hT0 := ((isTree_iff_connected_and_genus_eq_zero Fb).mp (isTree_ndFibre h hg A₀ hnd)).2
    rw [genus_def] at hT0
    rw [Nat.card_coe_set_eq]
    have hVc : VF.card = V(Fb).ncard := (Set.ncard_eq_toFinset_card _ _).symm
    omega
  · -- `r₀(A₀) = ∑ r(A)` over the vertices contracting to `A₀` (Prop. 64), each `r(A) ≥ 0`.
    rw [h.r_eq_finsum huv hg A₀ hA₀]
    set Rs := {A : V(M.graph) | ContractsTo M₀ M A A₀ ∧
      ((M.toDTMorphism.r A = 1 ∧ M.graph.ndDegree A.val = 3) ∨
        (M.toDTMorphism.r A = 2 ∧ M.graph.ndDegree A.val = 2))}
    have hsub : Rs ⊆ {A | ContractsTo M₀ M A A₀} := fun A hA ↦ hA.1
    change ((Rs.ncard : ℕ) : ℤ) ≤ ∑ᶠ A ∈ {A | ContractsTo M₀ M A A₀}, M.toDTMorphism.r A
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _),
      Set.ncard_eq_toFinset_card _ (Set.toFinite _), Finset.card_eq_sum_ones, Nat.cast_sum]
    calc ∑ A ∈ (Set.toFinite Rs).toFinset, ((1 : ℕ) : ℤ)
        ≤ ∑ A ∈ (Set.toFinite Rs).toFinset, M.toDTMorphism.r A :=
          Finset.sum_le_sum fun A hA ↦ by
            rcases ((Set.Finite.mem_toFinset _).mp hA).2 with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp [h1]
      _ ≤ ∑ A ∈ (Set.toFinite {A | ContractsTo M₀ M A A₀}).toFinset, M.toDTMorphism.r A :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun A hA ↦ (Set.Finite.mem_toFinset _).mpr
              (hsub ((Set.Finite.mem_toFinset _).mp hA)))
            (fun A _ _ ↦ M.toDTMorphism.r_nonneg A)

omit [T.Loopless] in
/-- The class of an edge of `W/∼` lies in the class of each of its ends (refinement). -/
theorem edgeClass_subset (M : GluingDatum T d) {e : E(M.graph)} {A : V(M.graph)}
    (hinc : M.graph.Inc e.val A.val) :
    {k | Quotient.mk (M.edgeRel e.val.1) k = e.val.2} ⊆
      {k | Quotient.mk (M.vertexRel A.val.1) k = A.val.2} := by
  obtain ⟨hT, i, hi, ha⟩ := M.graph_inc.mp hinc
  intro k hk
  exact (M.mk_eq_mk_of_mk_eq_mk hT (hk.trans hi.symm)).trans ha

/-- DV19, Prop. 57 (r0-nd2), as classes: at a vertex `A` with `r = 0` and `nd = 2`, the class of
a non-dangling edge at `A` is the class of `A`. -/
theorem class_edge_eq_of_r_eq_zero (M : GluingDatum T d) (hcm : M.toDTMorphism.IsChangeMinimal)
    (hdng : M.toDTMorphism.DanglingNoGlue) {A : V(M.graph)} (hr : M.toDTMorphism.r A = 0)
    (hnd : M.graph.ndDegree A.val = 2) {e : E(M.graph)} (he : e ∈ M.graph.ndEdges A.val) :
    {k | Quotient.mk (M.edgeRel e.val.1) k = e.val.2} =
      {k | Quotient.mk (M.vertexRel A.val.1) k = A.val.2} := by
  have : Finite V(T) := Set.finite_coe_iff.mpr M.finite_vertexSet
  have : Finite E(T) := Set.finite_coe_iff.mpr M.finite_edgeSet
  have : Finite V(M.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(M.graph) := by rw [edgeSet_graph]; infer_instance
  have hidx : M.edgeIndex e = M.vertexIndex A :=
    (DTMorphism.local_r0_nd2 hcm hdng hr hnd).2.2 e he
  exact Set.eq_of_subset_of_ncard_le (edgeClass_subset M he.1) hidx.ge (Set.toFinite _)

/-- {aux-r0-nd2}, the classes: if `r₀(A₀) = 0` and `nd(A₀) = 2`, every vertex of `nd G_{A₀}` has the
class of `A₀`, as a subset of `[d]`. -/
theorem IsLimit.ndFibre_class_eq (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hg : M₀.graph.genus = M.graph.genus) (hcm : M.toDTMorphism.IsChangeMinimal)
    (hdng : M.toDTMorphism.DanglingNoGlue) (A₀ : V(M₀.graph))
    (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hnd : ¬ M₀.graph.IsDanglingVertex A₀.val) (hr : M₀.toDTMorphism.r A₀ = 0)
    (hnd2 : M₀.graph.ndDegree A₀.val = 2) {B} (hB : B ∈ V(ndFibre M₀ M A₀)) :
    {k | Quotient.mk (M.vertexRel B.1) k = B.2} = {k | Quotient.mk _ k = A₀.val.2} := by
  classical
  have : Finite V(T) := Set.finite_coe_iff.mpr M.finite_vertexSet
  have : Finite E(T) := Set.finite_coe_iff.mpr M.finite_edgeSet
  have : Finite V(M.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(M.graph) := by rw [edgeSet_graph]; infer_instance
  -- every vertex of the fibre has `r = 0` and `nd = 2`
  have hfib : ∀ C (hC : C ∈ V(ndFibre M₀ M A₀)),
      M.toDTMorphism.r ⟨C, hC.2.1⟩ = 0 ∧ M.graph.ndDegree C = 2 := fun C hC ↦ by
    have h1 := h.r_le_of_contractsTo huv hg A₀ hA₀ hC.2.2
    have h2 := M.toDTMorphism.r_nonneg ⟨C, hC.2.1⟩
    have h3 := ndDegree_le_of_mem_ndFibre h hg A₀ hnd hC
    have h4 := two_le_ndDegree_of_not_isDanglingVertex M.connected_graph hC.2.1 hC.1
    omega
  have hU := h.class_eq_iUnion hg hdng A₀ hnd
  apply Set.Subset.antisymm
  · intro k hk
    rw [hU]
    exact Set.mem_iUnion₂.mpr ⟨⟨B, hB.2.1⟩, ⟨hB.2.2, hB.1⟩, hk⟩
  intro k hk
  rw [hU] at hk
  obtain ⟨B'', ⟨hc'', hd''⟩, hk''⟩ := Set.mem_iUnion₂.mp hk
  have hB'' : B''.val ∈ V(ndFibre M₀ M A₀) := ⟨hd'', B''.prop, hc''⟩
  by_cases hBB : B''.val = B
  · subst hBB; exact hk''
  -- the fibre is a tree with at most one edge, so `B` and `B''` are joined by an edge `e₀`
  have hT := isTree_ndFibre h hg A₀ hnd
  obtain ⟨-, hE, hrr⟩ := card_edgeSet_ndFibre_le h huv hg hcm hdng A₀ hA₀ hnd (by omega)
  have hfinV : V(ndFibre M₀ M A₀).Finite := (Set.toFinite V(M.graph)).subset fun C hC ↦ hC.2.1
  have hfinE : E(ndFibre M₀ M A₀).Finite :=
    (Set.toFinite E(M.graph)).subset fun e he ↦ by
      obtain ⟨a, b, hl⟩ := exists_isLink_of_mem_edgeSet he
      exact (deleteDangling_isLink.mp hl.1.2).1.edge_mem
  have : Finite V(ndFibre M₀ M A₀) := hfinV.to_subtype
  have : Finite E(ndFibre M₀ M A₀) := hfinE.to_subtype
  have hT0 := ((isTree_iff_connected_and_genus_eq_zero _).mp hT).2
  rw [genus_def] at hT0
  rw [Nat.card_coe_set_eq] at hE
  have hV2 : V(ndFibre M₀ M A₀).ncard ≤ 2 := by omega
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp ((connected_iff_forall_reachable.mp hT.connected).2 hB hB'')
  cases p with
  | nil => exact absurd rfl hBB
  | cons e₀ hl p =>
    rename_i C
    have hC : C ∈ V(ndFibre M₀ M A₀) := hl.right_mem
    have hCB : C ≠ B := fun h' ↦ (Loopless.anti (show ndFibre M₀ M A₀ ≤ M.graph from
      ((induce_le fun _ hX ↦ by
          change _ ∈ V(M.graph.deleteDangling)
          rw [vertexSet_deleteDangling]
          exact ⟨hX.2.1, hX.1⟩).trans restrict_le).trans deleteDangling_le)).not_isLoopAt e₀ B
        (h' ▸ hl)
    have hCB'' : C = B''.val := by
      by_contra hne
      have : 2 < V(ndFibre M₀ M A₀).ncard :=
        (Set.two_lt_ncard_iff hfinV).mpr
          ⟨B, C, B''.val, hB, hC, hB'', Ne.symm hCB, hBB ∘ Eq.symm, hne⟩
      omega
    subst hCB''
    -- `e₀` is a non-dangling edge at both ends, so its class is the class of each
    obtain ⟨⟨-, hlD⟩, -, -⟩ := hl
    obtain ⟨hlG, hnde, -, -⟩ := deleteDangling_isLink.mp hlD
    let e : E(M.graph) := ⟨e₀, hlG.edge_mem⟩
    have heB : e ∈ M.graph.ndEdges B := ⟨hlG.inc_left, hnde⟩
    have heB'' : e ∈ M.graph.ndEdges B''.val := ⟨hlG.inc_right, hnde⟩
    have h1 := class_edge_eq_of_r_eq_zero M hcm hdng (A := ⟨B, hB.2.1⟩) (hfib B hB).1
      (hfib B hB).2 heB
    have h2 := class_edge_eq_of_r_eq_zero M hcm hdng (A := B'') (hfib _ hB'').1 (hfib _ hB'').2
      heB''
    change k ∈ {k | Quotient.mk (M.vertexRel B.1) k = B.2}
    rw [← h1, h2]
    exact hk''

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- An edge `e₀` of `G₀` at `A₀`: the edge of `G` over it has an end contracting to `A₀`. -/
theorem IsLimit.exists_inc_edgeOver (h : M₀.IsLimit M) {e₀ : E(M₀.graph)} {A₀ : V(M₀.graph)}
    (hinc : M₀.graph.Inc e₀.val A₀.val) :
    ∃ B : V(M.graph), ContractsTo M₀ M B A₀ ∧ M.graph.Inc (h.edgeOver e₀.val) B.val := by
  set X := h.contractIso.vertexEquiv.symm A₀
  have hE : h.contractIso.edgeEquiv (h.contractEdgeEquiv e₀) = e₀ :=
    h.contractEdgeEquiv.symm_apply_apply e₀
  have hX : h.contractIso.vertexEquiv X = A₀ := h.contractIso.vertexEquiv.apply_symm_apply A₀
  have hF := (h.contractIso.map_inc_iff (h.contractEdgeEquiv e₀) X).mp (by rw [hE, hX]; exact hinc)
  obtain ⟨Y, hl⟩ := hF
  obtain ⟨⟨a, b, hab, ha, -⟩, -⟩ := contract_isLink.mp hl
  refine ⟨⟨a, hab.left_mem⟩, ?_, hab.inc_left⟩
  rw [h.contractsTo_iff_below_eq, ← h.contractBelow_mk, ha, ← h.contractVertexEquiv_val]
  exact congrArg Subtype.val hX

omit [T.Loopless] in
/-- The vertices of `G` contracting to `A₀` above `w₀ = [u] = [v]` lie above `u` or `v`. -/
theorem IsLimit.fst_eq_or_eq_of_contractsTo (huv : T.IsLink t.val u.val v.val)
    {A₀ : V(M₀.graph)} (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    {B : V(M.graph)} (hB : ContractsTo M₀ M B A₀) : B.val.1 = u ∨ B.val.1 = v := by
  have h1 : contractVertex {t.val} B.val.1 = contractVertex {t.val} u := hB.1.trans hA₀
  rcases (mk_eq_mk_iff_of_isLink huv).mp (congrArg Subtype.val h1) with h' | h'
  · exact .inl (Subtype.ext h')
  · exact .inr (Subtype.ext h')

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- An edge of `nd G_{A₀}` joins a vertex above `u` to a vertex above `v`. -/
theorem fst_of_isLink_ndFibre (huv : T.IsLink t.val u.val v.val) {e} {B C}
    (hl : (ndFibre M₀ M A₀).IsLink e B C) :
    (B.1 = u ∧ C.1 = v) ∨ (B.1 = v ∧ C.1 = u) := by
  obtain ⟨⟨heF, hlD⟩, -, -⟩ := hl
  have hT : T.IsLink t.val B.1.val C.1.val := by
    have := (M.graph_isLink.mp (deleteDangling_isLink.mp hlD).1).1
    rwa [show e.1 = t from heF] at this
  rcases huv.isLink_iff.mp hT with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨Subtype.ext h1.symm, Subtype.ext h2.symm⟩
  · exact .inr ⟨Subtype.ext h2.symm, Subtype.ext h1.symm⟩

/-- DV19, Lemma 87. Let `M` satisfy dangling-no-glue, the limit keeping the genus: if
`r₀(A₀) ≤ 1`, the vertices of `nd G_{A₀}` are the ends contracting to `A₀` of the edges `e` of
`G` that correspond to the non-dangling edges `e₀ = ⟨s, [j]⟩` of `G₀` at `A₀`
(`e = ⟨s, [j]⟩` in `G`). The paper's setting (Lemma 86's hypotheses, no-return, `A₀`
non-dangling) is not needed: no-return at the fibre vertices follows from `r ≤ 1` (Lemma 55). -/
theorem vertexSet_ndFibre (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hg : M₀.graph.genus = M.graph.genus) (hdng : M.toDTMorphism.DanglingNoGlue)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ ≤ 1) :
    V(ndFibre M₀ M A₀) = {A | ∃ hA : A ∈ V(M.graph), ContractsTo M₀ M ⟨A, hA⟩ A₀ ∧
      ∃ e₀ ∈ M₀.graph.ndEdges A₀.val, ∃ (e : E(M.graph)) (j : Fin d),
        e₀.val = ⟨e₀.val.1, Quotient.mk _ j⟩ ∧
        e.val = ⟨ofContractEdge e₀.val.1, Quotient.mk _ j⟩ ∧ M.graph.Inc e.val A} := by
  -- A vertex `A` of the fibre has `r(A) ≤ r₀(A₀) ≤ 1`, so it satisfies no-return (Lemma 55): one
  -- of its non-dangling edges is not above `t`, and it comes from a non-dangling edge of `G₀` at
  -- `A₀` (Lemma 65). Conversely an end of such an edge is non-dangling.
  classical
  have : Finite V(T) := Set.finite_coe_iff.mpr M.finite_vertexSet
  have : Finite E(T) := Set.finite_coe_iff.mpr M.finite_edgeSet
  have : Finite V(M.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(M.graph) := by rw [edgeSet_graph]; infer_instance
  -- the vertex of `G / F` over which the fibre lies
  have hA₀' : ∀ B : V(M.graph), ContractsTo M₀ M B A₀ →
      h.contractIso.vertexEquiv ⟨Quot.mk _ B.val, ⟨B.val, B.prop, rfl⟩⟩ = A₀ := fun B hc ↦ by
    rw [h.contractIso_vertexEquiv]
    exact Subtype.ext ((h.contractsTo_iff_below_eq B A₀).mp hc)
  ext B
  constructor
  · rintro ⟨hBd, hB, hc⟩
    -- `r(B) ≤ r₀(A₀) ≤ 1`
    have hrB : M.toDTMorphism.r ⟨B, hB⟩ ≤ 1 := by
      rw [h.r_eq_finsum huv hg A₀ hA₀] at hr
      change ∑ᶠ A ∈ {A | ContractsTo M₀ M A A₀}, M.toDTMorphism.r A ≤ 1 at hr
      rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)] at hr
      have := Finset.single_le_sum (f := M.toDTMorphism.r) (fun A _ ↦ M.toDTMorphism.r_nonneg A)
        ((Set.Finite.mem_toFinset (Set.toFinite {A | ContractsTo M₀ M A A₀})).mpr hc)
      omega
    have hNR : 2 ≤ (M.toDTMorphism.edgeMap '' M.graph.ndEdges B).ncard :=
      DTMorphism.DanglingNoGlue.noReturnAt _ M.connected_graph hdng hBd hrB
    -- a non-dangling edge at `B` not above `t`
    obtain ⟨e, he, het⟩ : ∃ e ∈ M.graph.ndEdges B, M.toDTMorphism.edgeMap e ≠ t := by
      by_contra hc'
      push Not at hc'
      have : M.toDTMorphism.edgeMap '' M.graph.ndEdges B ⊆ {t} := by
        rintro _ ⟨e, he, rfl⟩; exact hc' e he
      have := (Set.ncard_le_ncard this (Set.finite_singleton t)).trans_eq (Set.ncard_singleton t)
      omega
    obtain ⟨⟨s', c⟩, he'⟩ := e
    obtain ⟨j, rfl⟩ := Quotient.exists_rep c
    have hs' : s'.val ∉ ({t.val} : Set _) := fun hs ↦ het (Subtype.ext hs)
    let s₀ : E(T.contract {t.val}) := ⟨s'.val, s'.prop, hs'⟩
    let e₀ : E(M₀.graph) := ⟨⟨s₀, Quotient.mk _ j⟩, by rw [edgeSet_graph]; exact Set.mem_univ _⟩
    have hover : h.edgeOver e₀.val = ⟨s', Quotient.mk _ j⟩ := rfl
    have hmem : (⟨s', Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
        E(M.graph.contract (M.edgesAbove t)) := hover ▸ h.edgeOver_mem e₀.val
    -- `e₀` is a non-dangling edge of `G₀` at `A₀`
    have hinc₀ : M₀.graph.Inc e₀.val A₀.val := by
      have hincF : (M.graph.contract (M.edgesAbove t)).Inc ⟨s', Quotient.mk _ j⟩
          (Quot.mk _ B) := by
        obtain ⟨y, hy⟩ := he.1
        exact ⟨Quot.mk _ y, contract_isLink.mpr ⟨⟨B, y, hy, rfl, rfl⟩, hmem.2⟩⟩
      have := (h.contractIso.map_inc_iff ⟨_, hmem⟩ ⟨Quot.mk _ B, ⟨B, hB, rfl⟩⟩).mpr hincF
      rw [hA₀' ⟨B, hB⟩ hc] at this
      have hE : h.contractIso.edgeEquiv ⟨_, hmem⟩ = e₀ := by
        change h.contractEdgeEquiv.symm _ = e₀
        rw [Equiv.symm_apply_eq]
        exact Subtype.ext hover.symm
      rwa [hE] at this
    have hnd₀ : ¬ M₀.graph.IsDanglingEdge e₀.val := fun hd ↦
      he.2 ((h.isDanglingEdge_edgeOver_iff hg e₀.val).mpr hd)
    exact ⟨hB, hc, e₀, ⟨hinc₀, hnd₀⟩, ⟨⟨s', Quotient.mk _ j⟩, he'⟩, j, rfl, rfl, he.1⟩
  · rintro ⟨hB, hc, ⟨⟨s₀, c₀⟩, he₀m⟩, ⟨-, hnd₀⟩, e, j, he₀, he, hinc⟩
    obtain ⟨-, hcj⟩ := Sigma.mk.inj_iff.mp he₀
    have hc₀ : c₀ = Quotient.mk _ j := eq_of_heq hcj
    have hover : h.edgeOver ⟨s₀, c₀⟩ = e.val := by rw [hc₀]; exact he.symm
    have hnde : ¬ M.graph.IsDanglingEdge e.val := fun hd ↦
      hnd₀ ((h.isDanglingEdge_edgeOver_iff hg _).mp (hover ▸ hd))
    refine ⟨not_isDanglingVertex_of_inc ?_ hinc, hB, hc⟩
    rw [edgeSet_deleteDangling]
    exact ⟨e.prop, hnde⟩

end GluingDatum

end DV19
