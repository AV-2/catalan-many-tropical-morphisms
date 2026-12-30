/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.LocalPicture

/-!
# The auxiliary cases {aux-r0}

DV19, §6.7, Case {aux-r0} (L2935–2946). Let `A₀` be a non-dangling vertex of `G₀` above `w₀`
with `r₀(A₀) = 0`. Then `φ₀` is injective on `Neigh_nd(A₀)`, and the tree `T^(q) = T_{S^(q)}`
of a member determines its picture `ndG^q_{A₀}`:

* {aux-r0-nd2}, `nd(A₀) = 2` with `e_α`, `e_β`. If `α`, `β` are on the same side of `t₁`, the
  picture is one vertex, equal to `A₀` as a subset of `[d]`. Otherwise it is
  `A_u –e'– A_v`, where `e_α`, `A_u`, `e'`, `A_v`, `e_β` are equal as subsets, and `e'` lies in
  the edge of `H` of `e_α` and `e_β`.
* {aux-r0-nd3}, `nd(A₀) = 3`. One side meets `φ₀(Neigh_nd(A₀))` in a single `t_α`. The picture is
  `A₂ –e'– A₃`: `A₂` is the end of `e_α`, with `e_α = A₂ = e'` as subsets and `e'` in the edge of
  `H` of `e_α`, and `A₃ = A₀` is the common end of `e_β` and `e_γ`.

The pictures are `DV19.GluingDatum.LocalPicture`s, read through the isomorphism `f` of limits
(`DV19.GluingDatum.CompatibleMember.HasPictureVia`). The sides are
`DV19.GluingDatum.CompatibleMember.side`.

## Main statements

* `DV19.GluingDatum.IsLimit.injOn_ndEdges_of_r_eq_zero` ({aux-r0}).
* `DV19.GluingDatum.IsLimit.aux_r0_nd2`, `DV19.GluingDatum.IsLimit.aux_r0_nd3`.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u v : V(T)} {m : ℕ}

namespace IsLimit

/-- As `DV19.GluingDatum.IsLimit.injOn_ndEdges_of_r_eq_zero`, with `nd(A₀) ∈ {0, 2, 3}` for the
vertex `A₀` in place of `H(M₀) ≅ H(M)` (its only use): for Var26's walls, where it holds off the
4-valent vertex. -/
theorem injOn_ndEdges_of_r_eq_zero' (h : M₀.IsLimit M) (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus)
    (A₀ : V(M₀.graph)) (hnd₃ : M₀.graph.ndDegree A₀.val ∈ ({0, 2, 3} : Set ℕ))
    (hr : M₀.toDTMorphism.r A₀ = 0) :
    Set.InjOn M₀.toDTMorphism.edgeMap (M₀.graph.ndEdges A₀.val) := by
  classical
  have : Finite E(T.contract {t.val}) := Set.finite_coe_iff.mpr M₀.finite_edgeSet
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have := Fintype.ofFinite E(M₀.graph)
  set φ := M₀.toDTMorphism
  -- `M₀` satisfies dangling-no-glue (Lemma 66), as `M ∈ P*(M₀)` does.
  have hdngM : M.toDTMorphism.DanglingNoGlue :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.2.1
  have hdng : φ.DanglingNoGlue := h.danglingNoGlue hg hdngM
  have hfin : (M₀.graph.ndEdges A₀.val).Finite := Set.toFinite _
  -- Without non-dangling edges there is nothing to prove.
  rcases (M₀.graph.ndEdges A₀.val).eq_empty_or_nonempty with he | ⟨e₀, he₀⟩
  · rw [he]; exact Set.injOn_empty _
  have hnd : ¬ M₀.graph.IsDanglingVertex A₀.val :=
    not_isDanglingVertex_of_inc (by rw [edgeSet_deleteDangling]; exact ⟨he₀.1.edge_mem, he₀.2⟩)
      he₀.1
  -- No-return at `A₀` (Lemma 55): at least two directions.
  have hNR := DTMorphism.DanglingNoGlue.noReturnAt φ (M₀.connected_graph) hdng hnd (by omega)
  unfold DTMorphism.NoReturnAt at hNR
  have hmem := hnd₃
  rw [ndDegree_eq_ncard_ndEdges] at hmem
  have himle := Set.ncard_image_le (f := φ.edgeMap) hfin
  refine Set.injOn_of_ncard_image_eq ?_ hfin
  rcases hmem with h0 | h2 | h3
  · omega
  · omega
  -- `nd(A₀) = 3`: two directions would give `∑ |e| ≤ 2 |A₀|`, so `r₀(A₀) ≥ 1` (Lemma 54).
  rw [Set.mem_singleton_iff] at h3
  by_contra hne
  have him2 : (φ.edgeMap '' M₀.graph.ndEdges A₀.val).ncard = 2 := by omega
  set N : Finset E(M₀.graph) := {e | e ∈ M₀.graph.ndEdges A₀.val}
  have hmemN : ∀ e, e ∈ N ↔ e ∈ M₀.graph.ndEdges A₀.val := fun e ↦ by
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
  have hN : M₀.graph.ndEdges A₀.val = (N : Set E(M₀.graph)) := by
    ext e; rw [Finset.mem_coe, hmemN]
  have hreq := DTMorphism.DanglingNoGlue.r_eq φ hdng A₀
  rw [finsum_cond_eq_sum_of_cond_iff _ (t := N) fun {e} _ ↦ (hmemN e).symm,
    ndDegree_eq_ncard_ndEdges, h3, hr] at hreq
  have hdir : (N.image φ.edgeMap).card = 2 := by
    rw [← Set.ncard_coe_finset, Finset.coe_image, ← hN, him2]
  have hle : ∑ e ∈ N, φ.edgeIndex e ≤ 2 * φ.vertexIndex A₀ := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun e he ↦ Finset.mem_image_of_mem φ.edgeMap he)]
    calc ∑ s ∈ N.image φ.edgeMap, ∑ e ∈ N with φ.edgeMap e = s, φ.edgeIndex e
        ≤ ∑ _s ∈ N.image φ.edgeMap, φ.vertexIndex A₀ := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
          have hi : M₀.graph.Inc e.val A₀.val := (Finset.mem_filter.mp he).2.1
          exact φ.sum_edgeIndex_le_vertexIndex (φ.map_inc hi) _ fun e' he' ↦
            ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he').1).2.1,
              (Finset.mem_filter.mp he').2⟩
      _ = 2 * φ.vertexIndex A₀ := by rw [Finset.sum_const, hdir, smul_eq_mul]
  have hcast : ∑ e ∈ N, (φ.edgeIndex e : ℤ) = ((∑ e ∈ N, φ.edgeIndex e : ℕ) : ℤ) := by
    push_cast; rfl
  rw [hcast] at hreq
  omega

/-- DV19, §6.7, Case {aux-r0} (L2937). Let `M ∈ 𝔽𝔻_g` have the limit `M₀` at `t`, keeping the
genus, with `H(M₀) ≅ H(M)`. If a vertex `A₀` of `G₀` has `r₀(A₀) = 0`, then `φ₀` is injective on
`Neigh_nd(A₀)`. The paper states it for `A₀` above `w₀` and uses `val w₀ ≥ 2`. Our Lemma 55 does
not need that, so the statement holds for every `A₀`. -/
theorem injOn_ndEdges_of_r_eq_zero (h : M₀.IsLimit M) (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (A₀ : V(M₀.graph)) (hr : M₀.toDTMorphism.r A₀ = 0) :
    Set.InjOn M₀.toDTMorphism.edgeMap (M₀.graph.ndEdges A₀.val) :=
  h.injOn_ndEdges_of_r_eq_zero' hM hg A₀ (ndDegree_mem h hM hg hH A₀) hr

/-- DV19, §6.7, Case {aux-r0-nd2} (L2939–2943). In the setting of
`injOn_ndEdges_of_r_eq_zero`, let `nd(A₀) = 2`, and let `N` be a member of `P*(M₀)` with a
labelling compatible with `L`, whose picture above `A₀` through `f` is `P`. Then:
* the picture has at most one edge, and none exactly when the two edges of `Neigh_nd(A₀)` go to
  the same end of the contracted edge of `N`;
* every vertex and edge of the picture has size `|A₀|`;
* its edge lies in the edge of `H(M)` of `e_α` and `e_β`: the edge of `H(M)` containing the edge
  of `G` that `e ∈ Neigh_nd(A₀)` comes from has the label of the picture's edge. -/
theorem aux_r0_nd2 (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus) (A₀ : V(M₀.graph))
    (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 0) (hnd : M₀.graph.ndDegree A₀.val = 2)
    {L : M.Labelling m m} (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) {P : LocalPicture M₀ A₀ m}
    (hP : N.HasPictureVia f A₀ P) :
    P.length ≤ 1 ∧
      (P.length = 0 ↔ ∃ x : V(N.tree), N.tree.Inc N.edge.val x.val ∧
        ∀ e ∈ M₀.graph.ndEdges A₀.val, M₀.toDTMorphism.edgeMap e ∈ N.side f x) ∧
      (∀ i, P.vertexSize i = M₀.vertexIndex A₀) ∧ (∀ i, P.edgeSize i = M₀.vertexIndex A₀) ∧
      ∀ i, ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
        ∃ h : E(combinatorialType M.graph),
          (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
            h.val ∧ L.source h = P.edgeLabel i := by
  classical
  -- The member side: `A' = f(A₀)` is a non-dangling vertex of the member's limit above its
  -- contracted vertex, with `r = 0` and `nd = 2`.
  have hcmM : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  have hcmN := hN.1.2.2.1
  have hdngN := hN.1.2.2.2.1
  have hgN := N.genus_limit hM hg hN f
  obtain ⟨x, y, hxy⟩ : ∃ x y : V(N.tree), N.tree.IsLink N.edge.val x.val y.val := by
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet N.edge.prop
    exact ⟨⟨a, hab.left_mem⟩, ⟨b, hab.right_mem⟩, hab⟩
  have hA' : N.limit.toDTMorphism.vertexMap (f.toGraphIso.vertexEquiv A₀) =
      contractVertex {N.edge.val} x := by
    rw [N.vertexMap_vertexEquiv, hA₀, N.vertexEquiv_eq_contractVertex h huv hg hcmM hcmN f hxy]
  have hrA' : N.limit.toDTMorphism.r (f.toGraphIso.vertexEquiv A₀) = 0 := by
    rw [f.r_toGraphIso]; exact hr
  have hndA' : N.limit.graph.ndDegree (f.toGraphIso.vertexEquiv A₀).val = 2 := by
    rw [N.ndDegree_vertexEquiv]; exact hnd
  have hndgA' : ¬ N.limit.graph.IsDanglingVertex (f.toGraphIso.vertexEquiv A₀).val := fun hd ↦ by
    have := ndDegree_eq_zero_of_isDanglingVertex hd
    omega
  -- (i) at most one edge (Lemma 86 for the member: `r ≤ r(A') = 0`).
  have hlen : P.length ≤ 1 := by
    obtain ⟨-, hE, hrr⟩ := card_edgeSet_ndFibre_le N.isLimit hxy hgN hcmN hdngN _ hA' hndgA'
      (by omega)
    rw [Nat.card_coe_set_eq, hP.ncard_ndFibre.1] at hE
    omega
  -- the fibre vertices: `r = 0`, `nd = 2`, and the class of `A'` (as subsets of `[d]`)
  have hP' := hP
  obtain ⟨B, e, hBi, hei, hBr, her, hlink, hvs, hes, hlab, hatt⟩ := hP'
  have hBfib : ∀ i, (B i).val ∈ V(ndFibre N.limit N.datum (f.toGraphIso.vertexEquiv A₀)) :=
    fun i ↦ by
      obtain ⟨hc, hd⟩ := (hBr (B i)).mp ⟨i, rfl⟩
      exact ⟨hd, (B i).prop, hc⟩
  have hrB : ∀ i, N.datum.toDTMorphism.r (B i) = 0 := fun i ↦ by
    have h1 : N.datum.toDTMorphism.r (B i) ≤ _ :=
      N.isLimit.r_le_of_contractsTo hxy hgN _ hA' (hBfib i).2.2
    have h2 := N.datum.toDTMorphism.r_nonneg (B i)
    omega
  have hndB : ∀ i, N.datum.graph.ndDegree (B i).val = 2 := fun i ↦ by
    have h1 := ndDegree_le_of_mem_ndFibre N.isLimit hgN _ hndgA' (hBfib i)
    have h2 := two_le_ndDegree_of_not_isDanglingVertex N.datum.connected_graph (B i).prop
      (hBfib i).1
    omega
  have hsizeB : ∀ i, N.datum.vertexIndex (B i) = M₀.vertexIndex A₀ := fun i ↦ by
    have hcl := N.isLimit.ndFibre_class_eq hxy hgN hcmN hdngN _ hA' hndgA' hrA' hndA' (hBfib i)
    rw [← f.vertexIndex_toGraphIso A₀]
    unfold vertexIndex
    rw [hcl]
  -- (iii), (iv): the sizes
  have hvsz : ∀ i, P.vertexSize i = M₀.vertexIndex A₀ := fun i ↦ by rw [← hvs i, hsizeB i]
  have hesz : ∀ i, P.edgeSize i = M₀.vertexIndex A₀ := fun i ↦ by
    have hnde : ¬ N.datum.graph.IsDanglingEdge (e i).val := ((her (e i)).mp ⟨i, rfl⟩).2
    have hidx : N.datum.edgeIndex (e i) = N.datum.vertexIndex (B i.castSucc) :=
      (DTMorphism.local_r0_nd2 hcmN hdngN (hrB _) (hndB _)).2.2 (e i)
        ⟨(hlink i).inc_left, hnde⟩
    rw [← hes i, hidx, hsizeB]
  -- (ii): no edge exactly when both edges of `Neigh_nd(A₀)` go to one end of the contracted edge.
  have hfinM₀ : Finite V(T.contract {t.val}) := M₀.finite_vertexSet.to_subtype
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  -- the edge of the member over (the image under `f` of) an edge `e` of `Neigh_nd(A₀)`
  have hover : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∃ C : V(N.datum.graph),
      ContractsTo N.limit N.datum C (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingVertex C.val ∧
      N.tree.Inc (ofContractEdge (f.tree.edgeEquiv e.val.1)).val C.val.1.val := by
    intro e he
    have hinc' : N.limit.graph.Inc (f.toGraphIso.edgeEquiv e).val
        (f.toGraphIso.vertexEquiv A₀).val := (f.toGraphIso.map_inc_iff e A₀).mpr he.1
    obtain ⟨C, hC, hCinc⟩ := N.isLimit.exists_inc_edgeOver hinc'
    have hnde : ¬ N.datum.graph.IsDanglingEdge
        (N.isLimit.edgeOver (f.toGraphIso.edgeEquiv e).val) :=
      fun hd ↦ he.2 ((f.toGraphIso.isDanglingEdge_edgeEquiv_iff M₀.connected_graph e).mp
        ((N.isLimit.isDanglingEdge_edgeOver_iff hgN _).mp hd))
    have hmemE : N.isLimit.edgeOver (f.toGraphIso.edgeEquiv e).val ∈
        E(N.datum.graph.deleteDangling) := by
      rw [edgeSet_deleteDangling]; exact ⟨hCinc.edge_mem, hnde⟩
    exact ⟨C, hC, not_isDanglingVertex_of_inc hmemE hCinc, (N.datum.graph_inc.mp hCinc).1⟩
  have : Finite V(N.tree) := N.datum.finite_vertexSet.to_subtype
  have : Finite V(N.datum.graph) := by rw [vertexSet_graph]; infer_instance
  have hfinF : (V(ndFibre N.limit N.datum (f.toGraphIso.vertexEquiv A₀))).Finite :=
    (Set.toFinite V(N.datum.graph)).subset fun D hD ↦ hD.2.1
  -- a tree edge at both ends of the contracted edge is the contracted edge
  have hpar : ∀ s'' : E(N.tree), N.tree.Inc s''.val x.val → N.tree.Inc s''.val y.val →
      s''.val = N.edge.val := fun s'' hx' hy' ↦ by
    obtain ⟨w, hw⟩ := hx'
    rcases hy'.eq_or_eq_of_isLink hw with hyx | hyw
    · exact absurd hyx.symm hxy.ne
    · rw [hyw] at hxy
      exact N.datum.isTree.isForest.eq_of_isLink hxy hw
  have hsides : P.length = 0 ↔ ∃ z : V(N.tree), N.tree.Inc N.edge.val z.val ∧
      ∀ e ∈ M₀.graph.ndEdges A₀.val, M₀.toDTMorphism.edgeMap e ∈ N.side f z := by
    have hcard := hP.ncard_ndFibre
    constructor
    · intro h0
      rw [h0] at hcard
      have hV1 := hcard.2
      obtain ⟨e₁, he₁⟩ : (M₀.graph.ndEdges A₀.val).Nonempty := by
        rw [← Set.ncard_pos (Set.toFinite _), ← ndDegree_eq_ncard_ndEdges, hnd]; omega
      obtain ⟨C₀, hC₀, hC₀d, -⟩ := hover e₁ he₁
      refine ⟨C₀.val.1, ?_, fun e he ↦ ?_⟩
      · rcases IsLimit.fst_eq_or_eq_of_contractsTo hxy hA' hC₀ with h' | h'
        · rw [h']; exact hxy.inc_left
        · rw [h']; exact hxy.inc_right
      · obtain ⟨C, hC, hCd, hCinc⟩ := hover e he
        have hCC : C = C₀ := by
          have hmem : ∀ D : V(N.datum.graph), ContractsTo N.limit N.datum D
              (f.toGraphIso.vertexEquiv A₀) → ¬ N.datum.graph.IsDanglingVertex D.val →
              D.val ∈ V(ndFibre N.limit N.datum (f.toGraphIso.vertexEquiv A₀)) :=
            fun D hD hDd ↦ ⟨hDd, D.prop, hD⟩
          exact Subtype.ext ((Set.ncard_le_one hfinF).mp (by omega)
            _ (hmem C hC hCd) _ (hmem C₀ hC₀ hC₀d))
        rw [← hCC]
        exact hCinc
    · rintro ⟨z, hz, hside⟩
      rw [← hcard.1, Set.ncard_eq_zero (Set.toFinite _)]
      refine Set.eq_empty_of_forall_notMem fun ε hε ↦ ?_
      obtain ⟨C, C', hl⟩ := exists_isLink_of_mem_edgeSet hε
      have h87 := vertexSet_ndFibre N.isLimit hxy hgN hdngN _ hA' (by omega)
      -- every vertex of the fibre lies above `z`
      have habove : ∀ D ∈ V(ndFibre N.limit N.datum (f.toGraphIso.vertexEquiv A₀)), D.1 = z := by
        intro D hD
        rw [h87] at hD
        obtain ⟨hDV, hDc, e₀, he₀, E, j, he₀j, hEj, hEinc⟩ := hD
        set e := f.toGraphIso.edgeEquiv.symm e₀
        have hee : f.toGraphIso.edgeEquiv e = e₀ := f.toGraphIso.edgeEquiv.apply_symm_apply e₀
        have he : e ∈ M₀.graph.ndEdges A₀.val := by
          refine ⟨(f.toGraphIso.map_inc_iff e A₀).mp (hee ▸ he₀.1), fun hd ↦ he₀.2 ?_⟩
          rw [← hee]
          exact (f.toGraphIso.isDanglingEdge_edgeEquiv_iff M₀.connected_graph e).mpr hd
        have hz' := hside e he
        have hs' : (f.toGraphIso.edgeEquiv e).val.1 = f.tree.edgeEquiv e.val.1 := rfl
        rw [hee] at hs'
        have hEt : N.tree.Inc (ofContractEdge (f.tree.edgeEquiv e.val.1)).val D.1.val := by
          have := (N.datum.graph_inc.mp hEinc).1
          rw [hEj] at this
          simpa [hs'] using this
        have hz'' : N.tree.Inc (ofContractEdge (f.tree.edgeEquiv e.val.1)).val z.val := hz'
        have hne' := (f.tree.edgeEquiv e.val.1).prop.2
        rcases IsLimit.fst_eq_or_eq_of_contractsTo hxy hA' (B := ⟨D, hDV⟩) hDc with hD1 | hD1 <;>
        rcases hz.eq_or_eq_of_isLink hxy with hzx | hzy
        all_goals first
          | exact hD1.trans (Subtype.ext hzx).symm
          | exact hD1.trans (Subtype.ext hzy).symm
          | exact absurd (Set.mem_singleton_iff.mpr (hpar _ (hD1 ▸ hEt) (hzy ▸ hz''))) hne'
          | exact absurd (Set.mem_singleton_iff.mpr (hpar _ (hzx ▸ hz'') (hD1 ▸ hEt))) hne'
      rcases fst_of_isLink_ndFibre hxy hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hx : x = z := h1.symm.trans (habove C hl.left_mem)
        have hy : y = z := h2.symm.trans (habove C' hl.right_mem)
        exact hxy.ne (congrArg Subtype.val (hx.trans hy.symm))
      · have hy : y = z := h1.symm.trans (habove C hl.left_mem)
        have hx : x = z := h2.symm.trans (habove C' hl.right_mem)
        exact hxy.ne (congrArg Subtype.val (hx.trans hy.symm))
  -- (v): the picture's edge `e'` lies in the edge of `H` of `e_α`, `e_β`: the member's edge over
  -- `f(e)` and `e'` meet at a divalent vertex of the fibre, so they are in one chain, and
  -- `CompatibleVia` matches its label with that of the chain of `e` in `M`.
  have hlab' : ∀ i, ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h₁ : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h₁.val ∧ L.source h₁ = P.edgeLabel i := by
    intro i ε hε j hj
    have hl1 : P.length = 1 := by have := i.pos; omega
    obtain ⟨h₂, he₂, hl₂⟩ := hlab i
    -- the chain of the edge of `M` over `e`
    have hMe : h.edgeOver ε.val = ⟨ofContractEdge ε.val.1, Quotient.mk _ j⟩ := by
      obtain ⟨⟨s, c⟩, hsc⟩ := ε
      change Quotient.mk _ j = c at hj
      subst hj
      rfl
    have hMnd : h.edgeOver ε.val ∈ E(M.graph.deleteDangling) := by
      rw [edgeSet_deleteDangling]
      refine ⟨by rw [edgeSet_graph]; exact Set.mem_univ _, fun hd ↦ hε.2 ?_⟩
      exact (h.isDanglingEdge_edgeOver_iff hg ε.val).mp hd
    have hgM := IsFD.two_le_genus hM
    refine ⟨⟨chain M.graph (h.edgeOver ε.val),
      chain_mem_edgeSet_combinatorialType M.connected_graph hgM hMnd⟩,
      hMe ▸ mem_chain_self hMnd, ?_⟩
    rw [← hl₂]
    refine hf.2 _ h₂ ε.val.1 j (hMe ▸ mem_chain_self hMnd) ?_
    -- the member's edge over `f(e)`, at a fibre vertex `C` where `e'` also is
    have hinc' : N.limit.graph.Inc (f.toGraphIso.edgeEquiv ε).val
        (f.toGraphIso.vertexEquiv A₀).val := (f.toGraphIso.map_inc_iff ε A₀).mpr hε.1
    obtain ⟨C, hC, hCinc⟩ := N.isLimit.exists_inc_edgeOver hinc'
    have hNE : N.isLimit.edgeOver (f.toGraphIso.edgeEquiv ε).val =
        ⟨ofContractEdge (f.tree.edgeEquiv ε.val.1), Quotient.mk _ (f.edgePerm ε.val.1 j)⟩ := by
      obtain ⟨⟨s, c⟩, hsc⟩ := ε
      change Quotient.mk _ j = c at hj
      subst hj
      rfl
    have hnde : ¬ N.datum.graph.IsDanglingEdge
        (N.isLimit.edgeOver (f.toGraphIso.edgeEquiv ε).val) :=
      fun hd ↦ hε.2 ((f.toGraphIso.isDanglingEdge_edgeEquiv_iff M₀.connected_graph ε).mp
        ((N.isLimit.isDanglingEdge_edgeOver_iff hgN _).mp hd))
    have hmemE : N.isLimit.edgeOver (f.toGraphIso.edgeEquiv ε).val ∈
        E(N.datum.graph.deleteDangling) := by
      rw [edgeSet_deleteDangling]; exact ⟨hCinc.edge_mem, hnde⟩
    have hCnd := not_isDanglingVertex_of_inc hmemE hCinc
    obtain ⟨k, hk⟩ : C ∈ Set.range B := (hBr C).mpr ⟨hC, hCnd⟩
    subst hk
    -- `B k` is an end of `e i`
    have hek : N.datum.graph.Inc (e i).val (B k).val := by
      have hk01 : k = i.castSucc ∨ k = i.succ := by
        have := k.isLt
        have := i.isLt
        rcases Nat.lt_or_ge k.val 1 with hk | hk
        · exact .inl (Fin.ext (by simp; omega))
        · exact .inr (Fin.ext (by simp; omega))
      rcases hk01 with hk | hk
      · rw [hk]; exact (hlink i).inc_left
      · rw [hk]; exact (hlink i).inc_right
    have hdeg : N.datum.graph.deleteDangling.degree (B k).val = 2 := by
      rw [degree_eq_incidenceCount]; exact hndB k
    have hnde' : ¬ N.datum.graph.IsDanglingEdge (e i).val := ((her (e i)).mp ⟨i, rfl⟩).2
    rw [val_eq_chain_of_mem he₂, ← hNE]
    exact mem_chain_of_inc hdeg (deleteDangling_inc_iff.mpr ⟨hek, hnde'⟩)
      (deleteDangling_inc_iff.mpr ⟨hCinc, hnde⟩)
  exact ⟨hlen, hsides, hvsz, hesz, hlab'⟩

/-- DV19, §6.7, Case {aux-r0-nd3} (L2945). In the setting of `injOn_ndEdges_of_r_eq_zero`, let
`nd(A₀) = 3`, and let `N` be a member of `P*(M₀)` with a labelling compatible with `L`, whose
picture above `A₀` through `f` is `P`. There is an `e_α ∈ Neigh_nd(A₀)` such that:
* one end of the contracted edge of `N` has, of the directions `φ₀(Neigh_nd(A₀))`, only
  `φ₀(e_α)`;
* the picture is one edge `e'`, with `e_α` at one end `A₂` and the other two edges of
  `Neigh_nd(A₀)` at the other end `A₃`;
* `|e'| = |A₂| = |e_α|` and `|A₃| = |A₀|`;
* `e'` lies in the edge of `H(M)` of `e_α`. -/
theorem aux_r0_nd3 (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 0) (hnd : M₀.graph.ndDegree A₀.val = 3)
    {L : M.Labelling m m} (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) {P : LocalPicture M₀ A₀ m}
    (hP : N.HasPictureVia f A₀ P) :
    ∃ eα : M₀.graph.ndEdges A₀.val,
      (∃ x : V(N.tree), N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ M₀.toDTMorphism.edgeMap '' M₀.graph.ndEdges A₀.val =
          {M₀.toDTMorphism.edgeMap eα.val}) ∧
      P.length = 1 ∧
      (∀ e : M₀.graph.ndEdges A₀.val, e ≠ eα → P.attach e ≠ P.attach eα) ∧
      (∀ e e' : M₀.graph.ndEdges A₀.val, e ≠ eα → e' ≠ eα → P.attach e = P.attach e') ∧
      (∀ i, P.edgeSize i = M₀.edgeIndex eα.val) ∧
      P.vertexSize (P.attach eα) = M₀.edgeIndex eα.val ∧
      (∀ e : M₀.graph.ndEdges A₀.val, e ≠ eα → P.vertexSize (P.attach e) = M₀.vertexIndex A₀) ∧
      ∀ i, ∀ j : Fin d, Quotient.mk _ j = eα.val.val.2 →
        ∃ h : E(combinatorialType M.graph),
          (⟨ofContractEdge eα.val.val.1, Quotient.mk _ j⟩ :
            Σ s : E(T), Quotient (M.edgeRel s)) ∈ h.val ∧ L.source h = P.edgeLabel i := by
  classical
  -- The member side, as in {aux-r0-nd2}: `A' = f(A₀)` has `r = 0` and `nd = 3`.
  have hcmM : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  have hcmN := hN.1.2.2.1
  have hdngN := hN.1.2.2.2.1
  have hgN := N.genus_limit hM hg hN f
  obtain ⟨x, y, hxy⟩ : ∃ x y : V(N.tree), N.tree.IsLink N.edge.val x.val y.val := by
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet N.edge.prop
    exact ⟨⟨a, hab.left_mem⟩, ⟨b, hab.right_mem⟩, hab⟩
  have hA' : N.limit.toDTMorphism.vertexMap (f.toGraphIso.vertexEquiv A₀) =
      contractVertex {N.edge.val} x := by
    rw [N.vertexMap_vertexEquiv, hA₀, N.vertexEquiv_eq_contractVertex h huv hg hcmM hcmN f hxy]
  have hrA' : N.limit.toDTMorphism.r (f.toGraphIso.vertexEquiv A₀) = 0 := by
    rw [f.r_toGraphIso]; exact hr
  have hndA' : N.limit.graph.ndDegree (f.toGraphIso.vertexEquiv A₀).val = 3 := by
    rw [N.ndDegree_vertexEquiv]; exact hnd
  have hndgA' : ¬ N.limit.graph.IsDanglingVertex (f.toGraphIso.vertexEquiv A₀).val := fun hd ↦ by
    have := ndDegree_eq_zero_of_isDanglingVertex hd
    omega
  have : Finite V(N.tree) := N.datum.finite_vertexSet.to_subtype
  have : Finite V(N.datum.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
  have : Finite E(N.datum.graph) := by rw [edgeSet_graph]; infer_instance
  have : Finite V(T.contract {t.val}) := M₀.finite_vertexSet.to_subtype
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  -- `φ₀` is injective on `Neigh_nd(A₀)` ({aux-r0}), which has three edges
  have hinjA := injOn_ndEdges_of_r_eq_zero' h hM hg A₀ (by rw [hnd]; simp) hr
  -- the picture
  have hcard := hP.ncard_ndFibre
  obtain ⟨B, ep, hBi, hepi, hBr, her, hlink, hvs, hes, hlab, hatt⟩ := id hP
  have hBfib : ∀ k, (B k).val ∈ V(ndFibre N.limit N.datum (f.toGraphIso.vertexEquiv A₀)) :=
    fun k ↦ by
      obtain ⟨hc, hd⟩ := (hBr (B k)).mp ⟨k, rfl⟩
      exact ⟨hd, (B k).prop, hc⟩
  have hrB : ∀ k, N.datum.toDTMorphism.r (B k) = 0 := fun k ↦ by
    have h1 : N.datum.toDTMorphism.r (B k) ≤ _ :=
      N.isLimit.r_le_of_contractsTo hxy hgN _ hA' (hBfib k).2.2
    have h2 := N.datum.toDTMorphism.r_nonneg (B k)
    omega
  have hndB : ∀ k, 2 ≤ N.datum.graph.ndDegree (B k).val ∧ N.datum.graph.ndDegree (B k).val ≤ 3 :=
    fun k ↦ ⟨two_le_ndDegree_of_not_isDanglingVertex N.datum.connected_graph (B k).prop
      (hBfib k).1, (ndDegree_le_of_mem_ndFibre N.isLimit hgN _ hndgA' (hBfib k)).trans hndA'.le⟩
  -- the edge `NE e` of the member over `f(e)`, for `e ∈ Neigh_nd(A₀)`, meets `B (attach e)`
  set NE : E(M₀.graph) → Σ s : E(N.tree), Quotient (N.datum.edgeRel s) :=
    fun e ↦ N.isLimit.edgeOver (f.toGraphIso.edgeEquiv e).val with hNEdef
  have hNEinc : ∀ e : M₀.graph.ndEdges A₀.val,
      N.datum.graph.Inc (NE e.val) (B (P.attach e)).val := by
    rintro ⟨⟨⟨s, c⟩, hsc⟩, he⟩
    induction c using Quotient.inductionOn with | h j => ?_
    exact hatt ⟨⟨⟨s, Quotient.mk _ j⟩, hsc⟩, he⟩ (f.tree.edgeEquiv s) (f.edgePerm s j) rfl
  have hNEnd : ∀ e ∈ M₀.graph.ndEdges A₀.val, ¬ N.datum.graph.IsDanglingEdge (NE e) :=
    fun e he hd ↦ he.2 ((f.toGraphIso.isDanglingEdge_edgeEquiv_iff M₀.connected_graph e).mp
      ((N.isLimit.isDanglingEdge_edgeOver_iff hgN _).mp hd))
  have hNEt : ∀ e, (NE e).1 ≠ N.edge := fun e hE ↦
    (f.tree.edgeEquiv e.val.1).prop.2 (Set.mem_singleton_iff.mpr (congrArg Subtype.val hE))
  have hNEinj : Function.Injective NE := fun e e' hee ↦
    f.toGraphIso.edgeEquiv.injective (Subtype.ext (N.isLimit.edgeOver_injective hee))
  have hNEtree : ∀ e : M₀.graph.ndEdges A₀.val, N.tree.Inc
      (ofContractEdge (f.tree.edgeEquiv e.val.val.1)).val (B (P.attach e)).val.1.val :=
    fun e ↦ (N.datum.graph_inc.mp (hNEinc e)).1
  -- a tree edge at both ends of the contracted edge is the contracted edge
  have hpar : ∀ s'' : E(N.tree), N.tree.Inc s''.val x.val → N.tree.Inc s''.val y.val →
      s''.val = N.edge.val := fun s'' hx' hy' ↦ by
    obtain ⟨w, hw⟩ := hx'
    rcases hy'.eq_or_eq_of_isLink hw with hyx | hyw
    · exact absurd hyx.symm hxy.ne
    · rw [hyw] at hxy
      exact N.datum.isTree.isForest.eq_of_isLink hxy hw
  have hend : ∀ k, (B k).val.1 = x ∨ (B k).val.1 = y := fun k ↦
    IsLimit.fst_eq_or_eq_of_contractsTo hxy hA' (hBfib k).2.2
  -- the three non-dangling edges at `A₀`
  have h3 : (M₀.graph.ndEdges A₀.val).ncard = 3 := by rw [← ndDegree_eq_ncard_ndEdges, hnd]
  -- (1) the picture has one edge: otherwise all three directions go to one end, of valency `≤ 3`
  have hle1 : P.length ≤ 1 := by
    obtain ⟨-, hE, hrr⟩ := card_edgeSet_ndFibre_le N.isLimit hxy hgN hcmN hdngN _ hA' hndgA'
      (by omega)
    rw [Nat.card_coe_set_eq, hcard.1] at hE
    omega
  have hlen1 : P.length = 1 := by
    by_contra h0
    have hl0 : P.length = 0 := by omega
    have hk : ∀ k k' : Fin (P.length + 1), k = k' := fun k k' ↦ Fin.ext (by omega)
    set k₀ : Fin (P.length + 1) := ⟨0, by omega⟩
    have hz : N.tree.Inc N.edge.val (B k₀).val.1.val := by
      rcases hend k₀ with h' | h'
      · rw [h']; exact hxy.inc_left
      · rw [h']; exact hxy.inc_right
    have hsub : M₀.toDTMorphism.edgeMap '' M₀.graph.ndEdges A₀.val ⊆ N.side f (B k₀).val.1 := by
      rintro _ ⟨e, he, rfl⟩
      have := hNEtree ⟨e, he⟩
      rwa [hk (P.attach ⟨e, he⟩) k₀] at this
    have h3' : (M₀.toDTMorphism.edgeMap '' M₀.graph.ndEdges A₀.val).ncard = 3 := by
      rw [hinjA.ncard_image, h3]
    have := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (N.ncard_side_le hcmN f hz)
    omega
  -- (2) the two vertices `B k₀`, `B k₁` of the picture, joined by `ep i₀`
  set i₀ : Fin P.length := ⟨0, by omega⟩
  set k₀ := i₀.castSucc
  set k₁ := i₀.succ
  have hk0v : k₀.val = 0 := rfl
  have hk1v : k₁.val = 1 := rfl
  have hk01 : ∀ k, k = k₀ ∨ k = k₁ := fun k ↦ by
    have := k.isLt
    rcases Nat.lt_or_ge k.val 1 with hk | hk
    · exact .inl (Fin.ext (by omega))
    · exact .inr (Fin.ext (by omega))
  have hk0ne1 : k₀ ≠ k₁ := fun h' ↦ by
    have := congrArg Fin.val h'
    omega
  have hepnd : ¬ N.datum.graph.IsDanglingEdge (ep i₀).val := ((her (ep i₀)).mp ⟨i₀, rfl⟩).2
  have hept : (ep i₀).val.1 = N.edge := ((her (ep i₀)).mp ⟨i₀, rfl⟩).1.1
  have hep0 : ep i₀ ∈ N.datum.graph.ndEdges (B k₀).val := ⟨(hlink i₀).inc_left, hepnd⟩
  have hep1 : ep i₀ ∈ N.datum.graph.ndEdges (B k₁).val := ⟨(hlink i₀).inc_right, hepnd⟩
  -- Lemma 85: `nd(B k₀) + nd(B k₁) = 5`
  have hsum : N.datum.graph.ndDegree (B k₀).val + N.datum.graph.ndDegree (B k₁).val = 5 := by
    have h85 := ndDegree_eq_finsum N.isLimit hgN _ hndgA'
    have hV : V(ndFibre N.limit N.datum (f.toGraphIso.vertexEquiv A₀)) =
        {(B k₀).val, (B k₁).val} := by
      ext C
      constructor
      · rintro ⟨hd, hC, hc⟩
        obtain ⟨k, hk⟩ := (hBr ⟨C, hC⟩).mpr ⟨hc, hd⟩
        rcases hk01 k with rfl | rfl
        · exact .inl (congrArg Subtype.val hk).symm
        · exact .inr (congrArg Subtype.val hk).symm
      · rintro (rfl | rfl)
        · exact hBfib k₀
        · exact hBfib k₁
    rw [hV, finsum_mem_pair (fun h' ↦ hk0ne1 (hBi (Subtype.ext h'))), hndA'] at h85
    omega
  -- the edges at `B k` other than `ep i₀`: at most `nd(B k) - 1` of the `NE e` attach there
  have hK : ∀ k, {e : M₀.graph.ndEdges A₀.val | P.attach e = k}.ncard + 1 ≤
      N.datum.graph.ndDegree (B k).val := fun k ↦ by
    have hepk : ep i₀ ∈ N.datum.graph.ndEdges (B k).val := by
      rcases hk01 k with rfl | rfl
      · exact hep0
      · exact hep1
    have hmaps : Set.MapsTo (fun e : M₀.graph.ndEdges A₀.val ↦
        (⟨NE e.val, N.datum.mem_edgeSet_graph' _⟩ : E(N.datum.graph)))
        {e | P.attach e = k} (N.datum.graph.ndEdges (B k).val \ {ep i₀}) := fun e he ↦ by
      refine ⟨⟨he ▸ hNEinc e, hNEnd e.val e.prop⟩, fun h' ↦ hNEt e.val ?_⟩
      have := congrArg (fun z : E(N.datum.graph) ↦ z.val.1) (Set.mem_singleton_iff.mp h')
      simpa [hept] using this
    have hinj : Set.InjOn (fun e : M₀.graph.ndEdges A₀.val ↦
        (⟨NE e.val, N.datum.mem_edgeSet_graph' _⟩ : E(N.datum.graph))) {e | P.attach e = k} :=
      fun e _ e' _ hee ↦ Subtype.ext (hNEinj (congrArg Subtype.val hee))
    have hle := Set.ncard_le_ncard_of_injOn _ hmaps hinj (Set.toFinite _)
    rw [Set.ncard_sdiff_singleton_of_mem hepk, ← ndDegree_eq_ncard_ndEdges] at hle
    have := (hndB k).1
    omega
  have hKsum : {e : M₀.graph.ndEdges A₀.val | P.attach e = k₀}.ncard +
      {e : M₀.graph.ndEdges A₀.val | P.attach e = k₁}.ncard = 3 := by
    rw [← Set.ncard_union_eq (Set.disjoint_left.mpr fun e h₀ h₁ ↦
      hk0ne1 ((show P.attach e = k₀ from h₀).symm.trans h₁))
      (Set.toFinite _) (Set.toFinite _)]
    have hU : {e : M₀.graph.ndEdges A₀.val | P.attach e = k₀} ∪ {e | P.attach e = k₁} =
        Set.univ := Set.eq_univ_of_forall fun e ↦ (hk01 (P.attach e)).elim .inl .inr
    rw [hU, Set.ncard_univ, Nat.card_coe_set_eq, h3]
  -- (3) the vertex `B k₂` with `nd = 2` takes one edge `e_α`, the vertex `B k₃` the other two
  obtain ⟨k₂, k₃, h23, hcov, hnd2, hnd3, hK2⟩ : ∃ k₂ k₃ : Fin (P.length + 1), k₂ ≠ k₃ ∧
      (∀ k, k = k₂ ∨ k = k₃) ∧ N.datum.graph.ndDegree (B k₂).val = 2 ∧
      N.datum.graph.ndDegree (B k₃).val = 3 ∧
      {e : M₀.graph.ndEdges A₀.val | P.attach e = k₂}.ncard = 1 := by
    have h0 := hK k₀
    have h1 := hK k₁
    have hb0 := hndB k₀
    have hb1 := hndB k₁
    rcases Nat.lt_or_ge (N.datum.graph.ndDegree (B k₀).val) 3 with hlt | hge
    · exact ⟨k₀, k₁, hk0ne1, fun k ↦ hk01 k, by omega, by omega, by omega⟩
    · exact ⟨k₁, k₀, hk0ne1.symm, fun k ↦ (hk01 k).symm, by omega, by omega, by omega⟩
  obtain ⟨eα, heα⟩ := Set.ncard_eq_one.mp hK2
  have hattα : P.attach eα = k₂ := (Set.ext_iff.mp heα eα).mpr rfl
  have hatt3 : ∀ e, e ≠ eα → P.attach e = k₃ := fun e he ↦
    (hcov (P.attach e)).resolve_left fun h' ↦ he ((Set.ext_iff.mp heα e).mp h')
  have hep2 : ep i₀ ∈ N.datum.graph.ndEdges (B k₂).val := by
    rcases hk01 k₂ with h' | h' <;> rw [h'] <;> assumption
  have hep3 : ep i₀ ∈ N.datum.graph.ndEdges (B k₃).val := by
    rcases hk01 k₃ with h' | h' <;> rw [h'] <;> assumption
  -- `B k₂` and `B k₃` lie above different ends
  have hne23 : (B k₂).val.1 ≠ (B k₃).val.1 := by
    have hT : N.tree.IsLink N.edge.val (B k₀).val.1.val (B k₁).val.1.val := by
      have := (N.datum.graph_isLink.mp (hlink i₀)).1
      rwa [hept] at this
    have hne01 : (B k₀).val.1 ≠ (B k₁).val.1 := fun h' ↦ hT.ne (congrArg Subtype.val h')
    rcases hk01 k₂ with rfl | rfl <;> rcases hk01 k₃ with rfl | rfl
    · exact absurd rfl h23
    · exact hne01
    · exact hne01.symm
    · exact absurd rfl h23
  -- the sizes at `B k₂`: `|ep i₀| = |B k₂| = |NE e_α| = |e_α|`
  have hloc2 := (DTMorphism.local_r0_nd2 hcmN hdngN (hrB k₂) hnd2).2.2
  have hNEα : (⟨NE eα.val, N.datum.mem_edgeSet_graph' _⟩ : E(N.datum.graph)) ∈
      N.datum.graph.ndEdges (B k₂).val := ⟨hattα ▸ hNEinc eα, hNEnd eα.val eα.prop⟩
  have hloc2' : ∀ e ∈ N.datum.graph.ndEdges (B k₂).val,
      N.datum.edgeIndex e = N.datum.vertexIndex (B k₂) := hloc2
  have hsizeα : N.datum.vertexIndex (B k₂) = M₀.edgeIndex eα.val := by
    rw [← hloc2' _ hNEα, N.isLimit.edgeIndex_edgeOver, f.edgeIndex_toGraphIso]
  -- the class of `B k₃` is that of `A'`
  have hcl3 : N.datum.vertexIndex (B k₃) = M₀.vertexIndex A₀ := by
    have hU := N.isLimit.class_eq_iUnion hgN hdngN _ hndgA'
    have h2sub3 : {k | Quotient.mk (N.datum.vertexRel (B k₂).val.1) k = (B k₂).val.2} ⊆
        {k | Quotient.mk (N.datum.vertexRel (B k₃).val.1) k = (B k₃).val.2} := by
      rw [← class_edge_eq_of_r_eq_zero N.datum hcmN hdngN (hrB k₂) hnd2 hep2]
      exact edgeClass_subset N.datum hep3.1
    have hcl : {k | Quotient.mk (N.datum.vertexRel (B k₃).val.1) k = (B k₃).val.2} =
        {k | Quotient.mk _ k = (f.toGraphIso.vertexEquiv A₀).val.2} := by
      rw [hU]
      ext k
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · intro hk
        exact ⟨B k₃, ⟨(hBfib k₃).2.2, (hBfib k₃).1⟩, hk⟩
      · rintro ⟨C, ⟨hc, hd⟩, hk⟩
        obtain ⟨kc, rfl⟩ := (hBr C).mpr ⟨hc, hd⟩
        rcases hcov kc with rfl | rfl
        · exact h2sub3 hk
        · exact hk
    rw [← f.vertexIndex_toGraphIso A₀]
    unfold vertexIndex
    rw [hcl]
  refine ⟨eα, ⟨(B k₂).val.1, ?_, ?_⟩, hlen1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hend k₂ with h' | h'
    · rw [h']; exact hxy.inc_left
    · rw [h']; exact hxy.inc_right
  · -- the side of `B k₂` meets the directions of `Neigh_nd(A₀)` in `φ₀(e_α)` only
    ext a
    constructor
    · rintro ⟨ha, ⟨e, he, rfl⟩⟩
      by_cases heq : (⟨e, he⟩ : M₀.graph.ndEdges A₀.val) = eα
      · rw [← heq]; rfl
      exfalso
      have h3' := hNEtree ⟨e, he⟩
      rw [hatt3 _ heq] at h3'
      have h2' : N.tree.Inc (ofContractEdge (f.tree.edgeEquiv e.val.1)).val
          (B k₂).val.1.val := ha
      have hne' := (f.tree.edgeEquiv e.val.1).prop.2
      rcases hend k₂ with hx2 | hy2 <;> rcases hend k₃ with hx3 | hy3
      · exact hne23 (hx2.trans hx3.symm)
      · exact hne' (Set.mem_singleton_iff.mpr (hpar _ (hx2 ▸ h2') (hy3 ▸ h3')))
      · exact hne' (Set.mem_singleton_iff.mpr (hpar _ (hx3 ▸ h3') (hy2 ▸ h2')))
      · exact hne23 (hy2.trans hy3.symm)
    · rintro rfl
      refine ⟨?_, eα.val, eα.prop, rfl⟩
      have := hNEtree eα
      rwa [hattα] at this
  · intro e he
    rw [hatt3 e he, hattα]
    exact h23.symm
  · intro e e' he he'
    rw [hatt3 e he, hatt3 e' he']
  · intro i
    have hi : i = i₀ := Fin.ext (by have := i.isLt; simp [i₀]; omega)
    rw [hi, ← hes i₀, hloc2' _ hep2, hsizeα]
  · rw [hattα, ← hvs k₂, hsizeα]
  · intro e he
    rw [hatt3 e he, ← hvs k₃, hcl3]
  · -- the label: `ep i` and `NE e_α` meet at the divalent vertex `B k₂`
    intro i j hj
    have hi : i = i₀ := Fin.ext (by have := i.isLt; simp [i₀]; omega)
    subst hi
    obtain ⟨h₂, he₂, hl₂⟩ := hlab i₀
    have hMe : h.edgeOver eα.val.val = ⟨ofContractEdge eα.val.val.1, Quotient.mk _ j⟩ := by
      obtain ⟨⟨⟨s, c⟩, hsc⟩, he⟩ := eα
      change Quotient.mk _ j = c at hj
      subst hj
      rfl
    have hMnd : h.edgeOver eα.val.val ∈ E(M.graph.deleteDangling) := by
      rw [edgeSet_deleteDangling]
      refine ⟨by rw [edgeSet_graph]; exact Set.mem_univ _, fun hd ↦ eα.prop.2 ?_⟩
      exact (h.isDanglingEdge_edgeOver_iff hg eα.val.val).mp hd
    refine ⟨⟨chain M.graph (h.edgeOver eα.val.val),
      chain_mem_edgeSet_combinatorialType M.connected_graph (IsFD.two_le_genus hM) hMnd⟩,
      hMe ▸ mem_chain_self hMnd, ?_⟩
    rw [← hl₂]
    refine hf.2 _ h₂ eα.val.val.1 j (hMe ▸ mem_chain_self hMnd) ?_
    have hNE : NE eα.val = ⟨ofContractEdge (f.tree.edgeEquiv eα.val.val.1),
        Quotient.mk _ (f.edgePerm eα.val.val.1 j)⟩ := by
      obtain ⟨⟨⟨s, c⟩, hsc⟩, he⟩ := eα
      change Quotient.mk _ j = c at hj
      subst hj
      rfl
    have hdeg : N.datum.graph.deleteDangling.degree (B k₂).val = 2 := by
      rw [degree_eq_incidenceCount]; exact hnd2
    rw [val_eq_chain_of_mem he₂, ← hNE]
    exact mem_chain_of_inc hdeg (deleteDangling_inc_iff.mpr ⟨hep2.1, hep2.2⟩)
      (deleteDangling_inc_iff.mpr ⟨hNEα.1, hNEα.2⟩)

/-- DV19, §6.6 (Lemma 86 with `r₀(A₀) = 0`): above a non-dangling `A₀` over `w₀` with `r₀(A₀) = 0`,
every member of `P*(M₀)` has a local picture, through any isomorphism `f` of limits. Its graph
`nd G^(q)_{f(A₀)}` is a tree with at most one edge (Lemma 86): one vertex, or one edge with its two
ends. -/
theorem exists_hasPictureVia_of_r_eq_zero (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus) (A₀ : V(M₀.graph))
    (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 0) (hnd : ¬ M₀.graph.IsDanglingVertex A₀.val)
    (hnd₃ : M₀.graph.ndDegree A₀.val ≤ 3) {L : M.Labelling m m} (N : CompatibleMember L M₀)
    (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit) :
    ∃ P : LocalPicture M₀ A₀ m, N.HasPictureVia f A₀ P := by
  classical
  have hcmM : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  have hcmN := hN.1.2.2.1
  have hdngN := hN.1.2.2.2.1
  have hgN := N.genus_limit hM hg hN f
  obtain ⟨x, y, hxy⟩ : ∃ x y : V(N.tree), N.tree.IsLink N.edge.val x.val y.val := by
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet N.edge.prop
    exact ⟨⟨a, hab.left_mem⟩, ⟨b, hab.right_mem⟩, hab⟩
  set A' := f.toGraphIso.vertexEquiv A₀ with hA'def
  have hA' : N.limit.toDTMorphism.vertexMap A' = contractVertex {N.edge.val} x := by
    rw [N.vertexMap_vertexEquiv, hA₀, N.vertexEquiv_eq_contractVertex h huv hg hcmM hcmN f hxy]
  have hrA' : N.limit.toDTMorphism.r A' = 0 := by rw [f.r_toGraphIso]; exact hr
  have hndgA' : ¬ N.limit.graph.IsDanglingVertex A'.val := by
    rw [N.isDanglingVertex_vertexEquiv_iff]; exact hnd
  have hnd₃' : N.limit.graph.ndDegree A'.val ≤ 3 := by rw [N.ndDegree_vertexEquiv]; exact hnd₃
  set F := ndFibre N.limit N.datum A' with hFdef
  -- `F` is a tree with at most one edge (Lemma 86).
  obtain ⟨-, hE, hrr⟩ := card_edgeSet_ndFibre_le N.isLimit hxy hgN hcmN hdngN _ hA' hndgA' hnd₃'
  rw [hrA'] at hrr
  rw [← hFdef] at hE
  have hT := isTree_ndFibre N.isLimit hgN A' hndgA'
  have : Finite V(N.tree) := N.datum.finite_vertexSet.to_subtype
  have : Finite V(N.datum.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
  have : Finite E(N.datum.graph) := by rw [edgeSet_graph]; infer_instance
  have hVfin : V(F).Finite := (Set.toFinite V(N.datum.graph)).subset fun D hD ↦ hD.2.1
  have hEfin : E(F).Finite := (Set.toFinite E(N.datum.graph)).subset fun e he ↦ by
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet he
    exact (deleteDangling_isLink.mp hab.1.2).1.edge_mem
  have : Finite V(F) := hVfin.to_subtype
  have : Finite E(F) := hEfin.to_subtype
  have hE1 : E(F).ncard ≤ 1 := by rw [← Nat.card_coe_set_eq]; omega
  have hVE : (V(F).ncard : ℤ) = E(F).ncard + 1 := by
    have := ((isTree_iff_connected_and_genus_eq_zero F).mp hT).2
    rw [genus_def] at this
    omega
  -- membership in `F`
  have hmemV : ∀ A : V(N.datum.graph), A.val ∈ V(F) ↔
      N.limit.ContractsTo N.datum A A' ∧ ¬ N.datum.graph.IsDanglingVertex A.val :=
    fun A ↦ ⟨fun ⟨hd, _, hc⟩ ↦ ⟨hc, hd⟩, fun ⟨hc, hd⟩ ↦ ⟨hd, A.prop, hc⟩⟩
  have hmemE : ∀ z : E(N.datum.graph), z.val ∈ E(F) ↔
      z ∈ N.edgesAboveInto A' ∧ ¬ N.datum.graph.IsDanglingEdge z.val := by
    intro z
    rw [edge_mem_iff_exists_isLink]
    constructor
    · rintro ⟨a, b, ⟨⟨hzF, hl⟩, ha, hb⟩⟩
      obtain ⟨hlG, hzd, -, -⟩ := deleteDangling_isLink.mp hl
      exact ⟨⟨hzF, ⟨a, ha.2.1⟩, hlG.inc_left, ha.2.2⟩, hzd⟩
    · rintro ⟨⟨hz1, b, hinc, hc⟩, hzd⟩
      obtain ⟨w, hl⟩ := hinc
      have hwV : w ∈ V(N.datum.graph) := hl.right_mem
      have hze : z.val ∈ E(N.datum.graph.deleteDangling) := by
        rw [edgeSet_deleteDangling]; exact ⟨z.prop, hzd⟩
      have hcw : ContractsTo N.limit N.datum ⟨w, hwV⟩ A' := by
        rw [N.isLimit.contractsTo_iff_below_eq] at hc ⊢
        rw [← hc]
        exact (N.isLimit.below_eq_of_contractLink ⟨z.val, hz1, hl⟩).symm
      exact ⟨b.val, w, ⟨⟨hz1, deleteDangling_isLink.mpr ⟨hl, hzd,
        not_isDanglingVertex_of_inc hze hl.inc_left,
        not_isDanglingVertex_of_inc hze hl.inc_right⟩⟩,
        ⟨not_isDanglingVertex_of_inc hze hl.inc_left, b.prop, hc⟩,
        ⟨not_isDanglingVertex_of_inc hze hl.inc_right, hwV, hcw⟩⟩⟩
  -- an edge of `F` is an edge of `H`
  have hg2N : 2 ≤ N.datum.graph.genus := by
    have := hN.1.2.1
    have := IsFD.two_le_genus hM
    have := hM.2.2
    omega
  have hch : ∀ z : E(N.datum.graph), z.val ∈ E(F) →
      ∃ hh : E(combinatorialType N.datum.graph), z.val ∈ hh.val := fun z hz ↦ by
    have hze : z.val ∈ E(N.datum.graph.deleteDangling) := by
      rw [edgeSet_deleteDangling]; exact ⟨z.prop, ((hmemE z).mp hz).2⟩
    exact ⟨⟨_, chain_mem_edgeSet_combinatorialType N.datum.connected_graph hg2N hze⟩,
      mem_chain_self hze⟩
  -- each carried edge of `Neigh_nd(A₀)` meets a vertex of `F`
  have hover : ∀ e : M₀.graph.ndEdges A₀.val, ∃ C : V(N.datum.graph), C.val ∈ V(F) ∧
      ∀ (s : E(N.tree.contract {N.edge.val})) (j : Fin d),
        f.graphEdge e.val.val = ⟨s, Quotient.mk _ j⟩ →
        N.datum.graph.Inc ⟨ofContractEdge s, Quotient.mk _ j⟩ C.val := by
    intro e
    have hinc' : N.limit.graph.Inc (f.toGraphIso.edgeEquiv e.val).val A'.val :=
      (f.toGraphIso.map_inc_iff e.val A₀).mpr e.prop.1
    obtain ⟨C, hC, hCinc⟩ := N.isLimit.exists_inc_edgeOver hinc'
    have hnde : ¬ N.datum.graph.IsDanglingEdge
        (N.isLimit.edgeOver (f.toGraphIso.edgeEquiv e.val).val) :=
      fun hd ↦ e.prop.2 ((f.toGraphIso.isDanglingEdge_edgeEquiv_iff M₀.connected_graph e.val).mp
        ((N.isLimit.isDanglingEdge_edgeOver_iff hgN _).mp hd))
    have hmE : N.isLimit.edgeOver (f.toGraphIso.edgeEquiv e.val).val ∈
        E(N.datum.graph.deleteDangling) := by
      rw [edgeSet_deleteDangling]; exact ⟨hCinc.edge_mem, hnde⟩
    refine ⟨C, (hmemV C).mpr ⟨hC, not_isDanglingVertex_of_inc hmE hCinc⟩, fun s j hsj ↦ ?_⟩
    rw [Iso.toGraphIso_edgeEquiv_apply, hsj] at hCinc
    exact hCinc
  -- the two shapes of `F`
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hE1 with h0 | h1
  · -- one vertex `b`, no edge
    obtain ⟨b, hb⟩ := Set.ncard_eq_one.mp (show V(F).ncard = 1 by omega)
    have hbV : b ∈ V(N.datum.graph) := (hb ▸ Set.mem_singleton b : b ∈ V(F)).2.1
    have hE0 : E(F) = ∅ := (Set.ncard_eq_zero hEfin).mp h0
    refine CompatibleMember.HasPictureVia.exists_of_enum N f A₀ (n := 0) (fun _ ↦ ⟨b, hbV⟩)
      Fin.elim0      (fun i j _ ↦ Fin.ext (by omega)) (fun i ↦ i.elim0) (fun A ↦ ?_) (fun z ↦ ?_)
      (fun i ↦ i.elim0) (fun i ↦ i.elim0) (fun e ↦ ⟨0, ?_⟩)
    · rw [← hmemV, hb, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hA⟩ ↦ hA ▸ rfl, fun hA ↦ ⟨0, Subtype.ext hA.symm⟩⟩
    · rw [← hmemE, hE0]
      simp
    · obtain ⟨C, hCF, hC⟩ := hover e
      rw [hb, Set.mem_singleton_iff] at hCF
      have : C = ⟨b, hbV⟩ := Subtype.ext hCF
      exact this ▸ hC
  · -- one edge `a` joining `p ≠ q`
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h1
    have haF : a ∈ E(F) := ha ▸ Set.mem_singleton a
    obtain ⟨p, q, hpq⟩ := exists_isLink_of_mem_edgeSet haF
    have := hT.isForest.loopless
    have hpqne := hpq.ne
    have hV2 : V(F) = {p, q} := by
      symm
      refine Set.eq_of_subset_of_ncard_le (by
        rintro z (rfl | rfl)
        exacts [hpq.left_mem, hpq.right_mem]) (by rw [Set.ncard_pair hpqne]; omega) hVfin
    obtain ⟨⟨haF', hl⟩, hp, hq⟩ := hpq
    have hlG := (deleteDangling_isLink.mp hl).1
    let B : Fin 2 → V(N.datum.graph) := ![⟨p, hp.2.1⟩, ⟨q, hq.2.1⟩]
    let ea : E(N.datum.graph) := ⟨a, hlG.edge_mem⟩
    refine CompatibleMember.HasPictureVia.exists_of_enum N f A₀ (n := 1) B (fun _ ↦ ea)
      (fun i j hij ↦ ?_) (fun i j _ ↦ Fin.ext (by omega)) (fun A ↦ ?_) (fun z ↦ ?_)
      (fun i ↦ ?_) (fun i ↦ hch ea haF) (fun e ↦ ?_)
    · fin_cases i <;> fin_cases j <;> simp_all [B, Subtype.ext_iff]
    · rw [← hmemV, hV2]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (hA | hA)
        · exact ⟨0, Subtype.ext hA.symm⟩
        · exact ⟨1, Subtype.ext hA.symm⟩
    · rw [← hmemE, ha, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hz⟩ ↦ hz ▸ rfl, fun hz ↦ ⟨0, Subtype.ext hz.symm⟩⟩
    · fin_cases i
      exact hlG
    · obtain ⟨C, hCF, hC⟩ := hover e
      rw [hV2] at hCF
      rcases hCF with hCp | hCq
      · exact ⟨0, fun s j hsj ↦ (show C = B 0 from Subtype.ext hCp) ▸ hC s j hsj⟩
      · exact ⟨1, fun s j hsj ↦ (show C = B 1 from Subtype.ext hCq) ▸ hC s j hsj⟩

end IsLimit

end GluingDatum

end DV19
