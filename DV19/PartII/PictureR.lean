/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.SplitPicture

/-!
# Lemma 2.20 at the vertices of a picture

Var26, Lemma `lem-rphi-nd` (DV19, Lemma 54) at a vertex `B_a` of a picture of a member: its
non-dangling edges are the path edges at `B_a` and the edges over the edges of `G₀` at `A₀`
attached to it (`DV19.GluingDatum.CompatibleMember.HasPictureVia.ndDegree_eq`), so
`r(B_a) = nd(B_a) - 2 + 2 |B_a| - ∑ |e_j| - ∑ k_i`, over the path edges `e_j` at `B_a` and the
edges `e i` of `G₀` at `A₀` attached to `B_a`. For the C rows of Var26, §5.2–§5.4.

## Main statements

* `DV19.GluingDatum.CompatibleMember.HasPictureVia.r_eq_sum`.
* `DV19.GluingDatum.IsLimit.r_add_r_le_of_contractsTo`: two vertices contracting to `A₀` above
  `w₀` have `r + r' ≤ r₀(A₀)` (Prop. 64).
* `DV19.GluingDatum.CompatibleMember.HasPictureVia.sum_r_eq`: for a full-rank member, the `r`s of
  the vertices of a picture add up to `r₀(A₀)` (Prop. 64; dangling vertices have `r = 0`).
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type*} {T : Graph α β} {d : ℕ} {t : E(T)} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {L : M.Labelling m m}

/-- Two distinct vertices of `G` contracting to `A₀` above `w₀` have `r(A) + r(B) ≤ r₀(A₀)`:
`r₀(A₀)` is the sum of the `r`s over the vertices contracting to it (Prop. 64), each
non-negative (as `DV19.GluingDatum.IsLimit.r_le_of_contractsTo`). -/
theorem IsLimit.r_add_r_le_of_contractsTo [T.Loopless] [(T.contract {t.val}).Loopless]
    (h : M₀.IsLimit M) {u v : V(T)} (huv : T.IsLink t.val u.val v.val)
    (hg : M₀.graph.genus = M.graph.genus) (A₀ : V(M₀.graph))
    (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u) {A B : V(M.graph)}
    (hA : ContractsTo M₀ M A A₀) (hB : ContractsTo M₀ M B A₀) (hAB : A ≠ B) :
    M.toDTMorphism.r A + M.toDTMorphism.r B ≤ M₀.toDTMorphism.r A₀ := by
  classical
  have : Finite V(T) := Set.finite_coe_iff.mpr M.finite_vertexSet
  have : Finite V(M.graph) := by rw [vertexSet_graph]; infer_instance
  rw [h.r_eq_finsum huv hg A₀ hA₀]
  change _ ≤ ∑ᶠ C ∈ {C | ContractsTo M₀ M C A₀}, M.toDTMorphism.r C
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _), ← Finset.sum_pair hAB]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun C hC ↦ ?_)
    (fun C _ _ ↦ M.toDTMorphism.r_nonneg C)
  rw [Set.Finite.mem_toFinset]
  rcases Finset.mem_insert.mp hC with rfl | hC
  · exact hA
  · rw [Finset.mem_singleton.mp hC]
    exact hB

namespace CompatibleMember

/-- Var26, Lemma `lem-rphi-nd` at a vertex `B_a` of a picture: `r(B_a)` is
`nd(B_a) - 2 + 2 |B_a|` minus the sizes of the path edges at `B_a` and those of the edges `e i` of
`G₀` at `A₀` attached to `B_a` (each the size of the edge of `G^(q)` over it). -/
theorem HasPictureVia.r_eq_sum {N : CompatibleMember L M₀} {f : M₀.Iso N.limit}
    {A₀ : V(M₀.graph)} {P : LocalPicture M₀ A₀ m}
    (hgN : N.limit.graph.genus = N.datum.graph.genus)
    (hdngN : N.datum.toDTMorphism.DanglingNoGlue) {n₀ : ℕ} (e : Fin n₀ ≃ M₀.graph.ndEdges A₀.val)
    {B : Fin (P.length + 1) → V(N.datum.graph)} {ep : Fin P.length → E(N.datum.graph)}
    (hB : Function.Injective B) (he : Function.Injective ep)
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingVertex A.val)
    (her : ∀ x, x ∈ Set.range ep ↔ x ∈ N.edgesAboveInto (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingEdge x.val)
    (hl : ∀ i, N.datum.graph.IsLink (ep i).val (B i.castSucc).val (B i.succ).val)
    (hatt : ∀ (x : M₀.graph.ndEdges A₀.val) (s : E(N.tree.contract {N.edge.val})) (j : Fin d),
      f.graphEdge x.val.val = ⟨s, Quotient.mk _ j⟩ →
      N.datum.graph.Inc ⟨ofContractEdge s, Quotient.mk _ j⟩ (B (P.attach x)).val)
    (hvs : ∀ i, N.datum.vertexIndex (B i) = P.vertexSize i)
    (hes : ∀ i, N.datum.edgeIndex (ep i) = P.edgeSize i) (a : Fin (P.length + 1)) :
    N.datum.toDTMorphism.r (B a) = (N.datum.graph.ndDegree (B a).val : ℤ) - 2 +
      2 * (P.vertexSize a : ℤ) -
      ∑ j ∈ Finset.univ.filter (fun j : Fin P.length ↦ j.castSucc = a ∨ j.succ = a),
        (P.edgeSize j : ℤ) -
      ∑ i ∈ Finset.univ.filter (fun i ↦ P.attach (e i) = a), (M₀.edgeIndex (e i).val : ℤ) := by
  classical
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
  have : Finite E(N.datum.graph) := by rw [edgeSet_graph]; infer_instance
  -- the non-dangling edges at `B a`, as in `HasPictureVia.ndDegree_eq`
  set F : {j : Fin P.length // j.castSucc = a ∨ j.succ = a} ⊕ {i : Fin n₀ // P.attach (e i) = a} →
      E(N.datum.graph) := Sum.elim (fun j ↦ ep j.val)
    (fun i ↦ ⟨N.isLimit.edgeOver (f.graphEdge (e i.val).val.val), N.datum.mem_edgeSet_graph' _⟩)
    with hFdef
  have he1 : ∀ j, (ep j).val.1 = N.edge := fun j ↦ ((her (ep j)).mp ⟨j, rfl⟩).1.1
  have hFinj : Function.Injective F := by
    rintro (j | x) (j' | x') h
    · exact congrArg Sum.inl (Subtype.ext (he h))
    · have h' : (ep j.val).val = N.isLimit.edgeOver _ := congrArg Subtype.val h
      exact absurd (show (ep j.val).val.1 = N.edge from he1 _) (h' ▸ (N.isLimit.edgeOver_mem _).2)
    · have h' : N.isLimit.edgeOver _ = (ep j'.val).val := congrArg Subtype.val h
      exact absurd (show (ep j'.val).val.1 = N.edge from he1 _) (h' ▸ (N.isLimit.edgeOver_mem _).2)
    · have h' : N.isLimit.edgeOver _ = N.isLimit.edgeOver _ := congrArg Subtype.val h
      have h'' := f.graphEdge_bijective.1 (N.isLimit.edgeOver_injective h')
      exact congrArg Sum.inr (Subtype.ext (e.injective (Subtype.ext (Subtype.ext h''))))
  have hrange : N.datum.graph.ndEdges (B a).val = Set.range F := by
    ext ε
    constructor
    · rintro ⟨hε, hnd⟩
      rcases HasPictureVia.inc_cases hgN hB hBr her hl hatt hε hnd with ⟨j, hj, rfl⟩ |
        ⟨x, hx, hεx⟩
      · exact ⟨.inl ⟨j, hj⟩, rfl⟩
      · refine ⟨.inr ⟨e.symm x, by rw [Equiv.apply_symm_apply]; exact hx⟩, Subtype.ext ?_⟩
        simp only [hFdef, Sum.elim_inr, Equiv.apply_symm_apply]
        exact hεx.symm
    · rintro ⟨j | x, rfl⟩
      · obtain ⟨j, hj⟩ := j
        refine ⟨?_, ((her (ep j)).mp ⟨_, rfl⟩).2⟩
        change N.datum.graph.Inc (ep j).val (B a).val
        rcases hj with rfl | rfl
        · exact (hl j).inc_left
        · exact (hl j).inc_right
      · refine ⟨?_, ?_⟩
        · have := N.inc_edgeOver_of_forall (hatt (e x.val))
          rwa [x.prop] at this
        · change ¬ N.datum.graph.IsDanglingEdge (N.isLimit.edgeOver _)
          rw [N.isLimit.isDanglingEdge_edgeOver_iff hgN, f.isDanglingEdge_graphEdge_iff]
          exact (e x.val).prop.2
  have hreq := DTMorphism.DanglingNoGlue.r_eq _ hdngN (B a)
  rw [hrange, finsum_mem_range hFinj, finsum_eq_sum_of_fintype, Fintype.sum_sum_type] at hreq
  rw [hreq, Finset.sum_subtype (Finset.univ.filter fun j : Fin P.length ↦ j.castSucc = a ∨
      j.succ = a) (p := fun j ↦ j.castSucc = a ∨ j.succ = a) (by simp),
    Finset.sum_subtype (Finset.univ.filter fun i ↦ P.attach (e i) = a)
      (p := fun i ↦ P.attach (e i) = a) (by simp), ← hvs a]
  all_goals try infer_instance
  have h1 : ∀ j : {j : Fin P.length // j.castSucc = a ∨ j.succ = a},
      (N.datum.toDTMorphism.edgeIndex (F (.inl j)) : ℤ) = (P.edgeSize j.val : ℤ) := fun j ↦ by
    rw [← hes]
    rfl
  have h2 : ∀ i : {i : Fin n₀ // P.attach (e i) = a},
      (N.datum.toDTMorphism.edgeIndex (F (.inr i)) : ℤ) = (M₀.edgeIndex (e i.val).val : ℤ) :=
    fun i ↦ by
      have := N.isLimit.edgeIndex_edgeOver (f.toGraphIso.edgeEquiv (e i.val).val)
      rw [f.edgeIndex_toGraphIso] at this
      exact congrArg Nat.cast this
  simp only [h1, h2]
  rw [sub_sub]
  rfl

/-- Var26, Prop. 64 on a picture: for a change-minimal member of full rank, the vertices `B_k` of
a picture above `A₀` over `w₀` have `∑ r(B_k) = r₀(A₀)`. The vertices contracting to `f(A₀)` are
the `B_k` and dangling vertices, which have `r = 0`
(`DV19.DTMorphism.r_eq_zero_of_isDanglingVertex`). -/
theorem HasPictureVia.sum_r_eq [T.Loopless] [(T.contract {t.val}).Loopless]
    {N : CompatibleMember L M₀} {f : M₀.Iso N.limit} {A₀ : V(M₀.graph)} {P : LocalPicture M₀ A₀ m}
    (hgN : N.limit.graph.genus = N.datum.graph.genus)
    (hcmN : N.datum.toDTMorphism.IsChangeMinimal) (hfrN : N.datum.toDTMorphism.HasFullRank)
    {x y : V(N.tree)} (hxy : N.tree.IsLink N.edge.val x.val y.val)
    (hA' : N.limit.toDTMorphism.vertexMap (f.toGraphIso.vertexEquiv A₀) =
      contractVertex {N.edge.val} x)
    {B : Fin (P.length + 1) → V(N.datum.graph)} (hB : Function.Injective B)
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingVertex A.val) :
    ∑ k, N.datum.toDTMorphism.r (B k) = N.limit.toDTMorphism.r (f.toGraphIso.vertexEquiv A₀) := by
  classical
  have : Finite V(N.tree) := N.datum.finite_vertexSet.to_subtype
  have : Finite V(N.datum.graph) := by rw [vertexSet_graph]; infer_instance
  rw [N.isLimit.r_eq_finsum hxy hgN _ hA']
  change _ = ∑ᶠ C ∈ {C | N.limit.ContractsTo N.datum C (f.toGraphIso.vertexEquiv A₀)},
    N.datum.toDTMorphism.r C
  have hset : {C | N.limit.ContractsTo N.datum C (f.toGraphIso.vertexEquiv A₀)} =
      Set.range B ∪ {C | N.limit.ContractsTo N.datum C (f.toGraphIso.vertexEquiv A₀) ∧
        N.datum.graph.IsDanglingVertex C.val} := by
    ext C
    simp only [Set.mem_ofPred_eq, Set.mem_union, hBr]
    tauto
  have hdisj : Disjoint (Set.range B) {C | N.limit.ContractsTo N.datum C
      (f.toGraphIso.vertexEquiv A₀) ∧ N.datum.graph.IsDanglingVertex C.val} :=
    Set.disjoint_left.mpr fun C h₁ h₂ ↦ ((hBr C).mp h₁).2 (show _ ∧ _ from h₂).2
  rw [hset, finsum_mem_union hdisj (Set.toFinite _) (Set.toFinite _), finsum_mem_range hB,
    finsum_eq_sum_of_fintype]
  rw [finsum_mem_eq_zero_of_forall_eq_zero fun C hC ↦
    N.datum.toDTMorphism.r_eq_zero_of_isDanglingVertex N.datum.connected_graph hcmN hfrN
      (show _ ∧ _ from hC).2, add_zero]

end CompatibleMember

end GluingDatum

end DV19
