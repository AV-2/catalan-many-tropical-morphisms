/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.BranchIso
public import DV19.Constructions.W2Pictures

/-!
# A branch carries the pictures above `w₀` (Var26, §5)

Let `ψ : N → N'` be an isomorphism of members that witnesses that they are one branch
(`DV19.GluingDatum.CompatibleMember.SameBranchVia`): it sends the contracted edge to the contracted
edge and follows `f' ∘ f⁻¹` on the non-dangling edges over the other edges of the base tree. Then
`ψ` carries the fibre of `N` over `f(A₀)` to the fibre of `N'` over `f'(A₀)`, for every vertex `A₀`
of `G₀` above `w₀`, and so a picture of `N` through `f` at `A₀` to the same picture of `N'` through
`f'`.

The fibre: a non-dangling edge `z` of `G₀` at `A₀` arrives at a vertex `C` of `G^(q)` over `f(A₀)`;
`ψ` sends the edge over `f(z)` to the edge over `f'(z)`, so `ψ(C)` is at that edge, and it lies
above an end of the contracted edge, as `C` does. The two ends of `f'(z)` lie above different
vertices of the contracted tree, and `f'(A₀)` lies above the contracted vertex
(`DV19.GluingDatum.CompatibleMember.vertexEquiv_eq_contractVertex`), so `ψ(C)` contracts to
`f'(A₀)`. Every other vertex of the fibre is joined to `C` by edges above the contracted edge,
which `ψ` keeps above the contracted edge.

## Main statements

* `DV19.GluingDatum.Iso.graphVertex_symm_graphVertex`.
* `DV19.GluingDatum.CompatibleMember.contractsTo_of_iso`: `ψ` carries the fibre over `f(A₀)`.
* `DV19.GluingDatum.CompatibleMember.hasPictureVia_of_iso`: `ψ` carries the pictures at `A₀`.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

namespace Iso

variable {α β α' β' : Type*} {T : Graph α β} {T' : Graph α' β'} {d : ℕ} {M : GluingDatum T d}
  {M' : GluingDatum T' d}

/-- The vertex map of the inverse undoes the vertex map. -/
theorem graphVertex_symm_graphVertex (f : M.Iso M') (A : Σ v : V(T), Quotient (M.vertexRel v)) :
    f.symm.graphVertex (f.graphVertex A) = A := by
  obtain ⟨v, a⟩ := A
  obtain ⟨i, rfl⟩ := Quotient.exists_rep a
  rw [graphVertex_mk, graphVertex_mk, symm_tree, Graph.Iso.symm_vertexEquiv]
  change (⟨f.tree.vertexEquiv.symm (f.tree.vertexEquiv v), Quotient.mk _
    ((f.vertexPerm (f.tree.vertexEquiv.symm (f.tree.vertexEquiv v))).symm (f.vertexPerm v i))⟩ :
      Σ v : V(T), Quotient (M.vertexRel v)) = ⟨v, Quotient.mk _ i⟩
  generalize hs : f.tree.vertexEquiv.symm (f.tree.vertexEquiv v) = w
  rw [Equiv.symm_apply_apply] at hs
  subst hs
  rw [Equiv.symm_apply_apply]

end Iso

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] {t : E(T)}
  [(T.contract {t.val}).Loopless] {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {L : M.Labelling m m}

namespace CompatibleMember

variable {N N' : CompatibleMember L M₀} {f : M₀.Iso N.limit} {f' : M₀.Iso N'.limit}
  {ψ : N.datum.Iso N'.datum}

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- `ψ` sends the edge of `G^(q)` over `f(z)` to the edge of `G^(q')` over `f'(z)`, for a
non-dangling edge `z` of `G₀`. -/
theorem graphEdge_edgeOver_of_iso
    (hψs : ∀ (s : E(T.contract {t.val})) (j : Fin d),
      ¬ N.datum.graph.IsDanglingEdge
          ⟨ofContractEdge (f.tree.edgeEquiv s), Quotient.mk _ (f.edgePerm s j)⟩ →
        ψ.graphEdge ⟨ofContractEdge (f.tree.edgeEquiv s), Quotient.mk _ (f.edgePerm s j)⟩ =
          ⟨ofContractEdge (f'.tree.edgeEquiv s), Quotient.mk _ (f'.edgePerm s j)⟩)
    (hgN : N.limit.graph.genus = N.datum.graph.genus)
    {z : Σ s : E(T.contract {t.val}), Quotient (M₀.edgeRel s)}
    (hz : ¬ M₀.graph.IsDanglingEdge z) :
    ψ.graphEdge (N.isLimit.edgeOver (f.graphEdge z)) = N'.isLimit.edgeOver (f'.graphEdge z) := by
  obtain ⟨s, c⟩ := z
  obtain ⟨j, rfl⟩ := Quotient.exists_rep c
  exact hψs s j fun hd ↦ hz ((f.isDanglingEdge_graphEdge_iff _).mp
    ((N.isLimit.isDanglingEdge_edgeOver_iff hgN _).mp hd))

/-- An isomorphism of members that witnesses one branch carries the fibre over `f(A₀)` into the
fibre over `f'(A₀)`, for `A₀` above `w₀`. -/
theorem contractsTo_of_iso (h : M₀.IsLimit M) {u v : V(T)} (huv : T.IsLink t.val u.val v.val)
    (hg : M₀.graph.genus = M.graph.genus) (hcm : M.toDTMorphism.IsChangeMinimal)
    (hcmN : N.datum.toDTMorphism.IsChangeMinimal) (hcmN' : N'.datum.toDTMorphism.IsChangeMinimal)
    (hgN : N.limit.graph.genus = N.datum.graph.genus)
    (hψt : ψ.tree.edgeEquiv N.edge = N'.edge)
    (hψs : ∀ (s : E(T.contract {t.val})) (j : Fin d),
      ¬ N.datum.graph.IsDanglingEdge
          ⟨ofContractEdge (f.tree.edgeEquiv s), Quotient.mk _ (f.edgePerm s j)⟩ →
        ψ.graphEdge ⟨ofContractEdge (f.tree.edgeEquiv s), Quotient.mk _ (f.edgePerm s j)⟩ =
          ⟨ofContractEdge (f'.tree.edgeEquiv s), Quotient.mk _ (f'.edgePerm s j)⟩)
    {A₀ : V(M₀.graph)} (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    {B : V(N.datum.graph)} (hBnd : ¬ N.datum.graph.IsDanglingVertex B.val)
    (hB : N.limit.ContractsTo N.datum B (f.toGraphIso.vertexEquiv A₀)) :
    N'.limit.ContractsTo N'.datum (ψ.toGraphIso.vertexEquiv B) (f'.toGraphIso.vertexEquiv A₀) := by
  classical
  -- the ends of the contracted edges, and the vertices above `w₀`
  obtain ⟨x₁, y₁, hxy⟩ : ∃ x y : V(N.tree), N.tree.IsLink N.edge.val x.val y.val := by
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet N.edge.prop
    exact ⟨⟨a, hab.left_mem⟩, ⟨b, hab.right_mem⟩, hab⟩
  obtain ⟨x₂, y₂, hxy'⟩ : ∃ x y : V(N'.tree), N'.tree.IsLink N'.edge.val x.val y.val := by
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet N'.edge.prop
    exact ⟨⟨a, hab.left_mem⟩, ⟨b, hab.right_mem⟩, hab⟩
  have hA' : N.limit.toDTMorphism.vertexMap (f.toGraphIso.vertexEquiv A₀) =
      contractVertex {N.edge.val} x₁ := by
    rw [N.vertexMap_vertexEquiv, hA₀, N.vertexEquiv_eq_contractVertex h huv hg hcm hcmN f hxy]
  have hA'' : N'.limit.toDTMorphism.vertexMap (f'.toGraphIso.vertexEquiv A₀) =
      contractVertex {N'.edge.val} x₂ := by
    rw [N'.vertexMap_vertexEquiv, hA₀,
      N'.vertexEquiv_eq_contractVertex h huv hg hcm hcmN' f' hxy']
  -- `A₀` is not dangling, so it has a non-dangling edge `z`
  have hndA' : ¬ N.limit.graph.IsDanglingVertex (f.toGraphIso.vertexEquiv A₀).val := fun hd ↦
    hBnd ((N.isLimit.isDanglingVertex_iff hgN _).mp hd B hB)
  have hndA : ¬ M₀.graph.IsDanglingVertex A₀.val := by
    rwa [N.isDanglingVertex_vertexEquiv_iff] at hndA'
  obtain ⟨z, hz⟩ : (M₀.graph.ndEdges A₀.val).Nonempty := by
    have := two_le_ndDegree_of_not_isDanglingVertex M₀.connected_graph A₀.prop hndA
    rw [ndDegree_eq_ncard_ndEdges] at this
    exact Set.nonempty_of_ncard_ne_zero (by omega)
  -- the vertex `C` at which `z` arrives, and its image
  have hinc' : N.limit.graph.Inc (f.toGraphIso.edgeEquiv z).val
      (f.toGraphIso.vertexEquiv A₀).val := (f.toGraphIso.map_inc_iff z A₀).mpr hz.1
  obtain ⟨C, hC, hCinc⟩ := N.isLimit.exists_inc_edgeOver hinc'
  rw [Iso.toGraphIso_edgeEquiv_apply] at hCinc
  have hCe := graphEdge_edgeOver_of_iso hψs hgN hz.2
  have hψC : N'.datum.graph.Inc (N'.isLimit.edgeOver (f'.graphEdge z.val))
      (ψ.toGraphIso.vertexEquiv C).val := by
    have := (ψ.toGraphIso.map_inc_iff ⟨_, hCinc.edge_mem⟩ C).mpr hCinc
    rwa [Iso.toGraphIso_edgeEquiv_apply, hCe] at this
  -- `ψ(C)` lies above an end of the contracted edge of `N'`
  have hψCt : contractVertex {N'.edge.val} (ψ.toGraphIso.vertexEquiv C).val.1 =
      contractVertex {N'.edge.val} x₂ := by
    have hl := (ψ.tree.map_isLink_iff N.edge x₁ y₁).mpr hxy
    rw [hψt] at hl
    have hC1 : (ψ.toGraphIso.vertexEquiv C).val.1 = ψ.tree.vertexEquiv C.val.1 := by
      rw [Iso.toGraphIso_vertexEquiv_apply]
      obtain ⟨⟨c, a⟩, hc⟩ := C
      obtain ⟨i, rfl⟩ := Quotient.exists_rep a
      rfl
    have hends : (ψ.toGraphIso.vertexEquiv C).val.1 = ψ.tree.vertexEquiv x₁ ∨
        (ψ.toGraphIso.vertexEquiv C).val.1 = ψ.tree.vertexEquiv y₁ := by
      rw [hC1]
      rcases IsLimit.fst_eq_or_eq_of_contractsTo hxy hA' hC with h1 | h1 <;> rw [h1]
      exacts [.inl rfl, .inr rfl]
    have key : ∀ a : V(N'.tree), (a.val = (ψ.tree.vertexEquiv x₁).val ∨
        a.val = (ψ.tree.vertexEquiv y₁).val) →
        contractVertex {N'.edge.val} a = contractVertex {N'.edge.val} x₂ := by
      intro a ha
      have hx₂ : Quot.mk (N'.tree.ContractLink {N'.edge.val}) a.val =
          Quot.mk _ (ψ.tree.vertexEquiv x₁).val :=
        (mk_eq_mk_iff_of_isLink hl).mpr ha
      have hx₂' : Quot.mk (N'.tree.ContractLink {N'.edge.val}) x₂.val =
          Quot.mk _ (ψ.tree.vertexEquiv x₁).val := by
        exact (mk_eq_mk_iff_of_isLink hl).mpr (hxy'.left_eq_or_eq hl)
      exact Subtype.ext (hx₂.trans hx₂'.symm)
    rcases hends with h1 | h1 <;> rw [h1]
    exacts [key _ (.inl rfl), key _ (.inr rfl)]
  -- so `ψ(C)` contracts to `f'(A₀)`: the other end of `f'(z)` lies above another vertex
  set A'' : V(N'.limit.graph) := ⟨N'.isLimit.below (ψ.toGraphIso.vertexEquiv C).val,
    N'.limit.mem_vertexSet_graph _⟩ with hA''def
  have hcA'' : N'.limit.ContractsTo N'.datum (ψ.toGraphIso.vertexEquiv C) A'' :=
    (N'.isLimit.contractsTo_iff_below_eq _ _).mpr rfl
  have hinc₁ := N'.isLimit.inc_of_inc_edgeOver hcA'' hψC
  have hinc₂ : N'.limit.graph.Inc (f'.graphEdge z.val) (f'.toGraphIso.vertexEquiv A₀).val := by
    have := (f'.toGraphIso.map_inc_iff z A₀).mpr hz.1
    rwa [Iso.toGraphIso_edgeEquiv_apply] at this
  have hψCA : N'.limit.ContractsTo N'.datum (ψ.toGraphIso.vertexEquiv C)
      (f'.toGraphIso.vertexEquiv A₀) := by
    rw [N'.isLimit.contractsTo_iff_below_eq]
    by_contra hne
    have hlk : N'.limit.graph.IsLink (f'.graphEdge z.val) A''.val
        (f'.toGraphIso.vertexEquiv A₀).val := by
      obtain ⟨w, hw⟩ := hinc₁
      rcases hinc₂.eq_or_eq_of_isLink hw with h' | h'
      · exact absurd h'.symm hne
      · rw [h']; exact hw
    have hT := (N'.limit.graph_isLink.mp hlk).1
    have : (N'.tree.contract {N'.edge.val}).Loopless := N'.limit.isTree.isForest.loopless
    refine hT.ne (congrArg Subtype.val ?_)
    change contractVertex {N'.edge.val} (ψ.toGraphIso.vertexEquiv C).val.1 =
      N'.limit.toDTMorphism.vertexMap (f'.toGraphIso.vertexEquiv A₀)
    rw [hψCt, hA'']
  -- `B` is joined to `C` in the fibre, by edges above the contracted edge
  set F := ndFibre N.limit N.datum (f.toGraphIso.vertexEquiv A₀) with hF
  have hTF := isTree_ndFibre N.isLimit hgN _ hndA'
  have hnde : ¬ N.datum.graph.IsDanglingEdge (N.isLimit.edgeOver (f.graphEdge z.val)) :=
    fun hd ↦ hz.2 ((f.isDanglingEdge_graphEdge_iff _).mp
      ((N.isLimit.isDanglingEdge_edgeOver_iff hgN _).mp hd))
  have hCnd : ¬ N.datum.graph.IsDanglingVertex C.val := by
    have hmE : N.isLimit.edgeOver (f.graphEdge z.val) ∈ E(N.datum.graph.deleteDangling) := by
      rw [edgeSet_deleteDangling]; exact ⟨hCinc.edge_mem, hnde⟩
    exact not_isDanglingVertex_of_inc hmE hCinc
  have hBF : B.val ∈ V(F) := ⟨hBnd, B.prop, hB⟩
  have hCF : C.val ∈ V(F) := ⟨hCnd, C.prop, hC⟩
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (hTF.connected.reachable hBF hCF)
  have hwalk : ∀ {a b} (_ : F.Walk a b), N'.isLimit.below (ψ.graphVertex a) =
      N'.isLimit.below (ψ.graphVertex b) := by
    intro a b q
    induction q with
    | nil => rfl
    | cons e hl q ih =>
      obtain ⟨⟨he, hl'⟩, -, -⟩ := hl
      have hlG := (deleteDangling_isLink.mp hl').1
      have hlψ := ψ.toGraphIso.map_isLink hlG
      simp only [Iso.toGraphIso_edgeEquiv_apply, Iso.toGraphIso_vertexEquiv_apply] at hlψ
      have hmem : ψ.graphEdge e ∈ N'.datum.edgesAbove N'.edge := by
        change ψ.tree.edgeEquiv e.1 = N'.edge
        rw [show e.1 = N.edge from he, hψt]
      exact (N'.isLimit.below_eq_of_contractLink ⟨_, hmem, hlψ⟩).trans ih
  rw [N'.isLimit.contractsTo_iff_below_eq, Iso.toGraphIso_vertexEquiv_apply, hwalk p,
    ← Iso.toGraphIso_vertexEquiv_apply]
  exact (N'.isLimit.contractsTo_iff_below_eq _ _).mp hψCA

/-- An isomorphism of members that witnesses one branch carries a picture of `N` through `f` at a
vertex `A₀` above `w₀` to the same picture of `N'` through `f'`: the fibres correspond
(`DV19.GluingDatum.CompatibleMember.contractsTo_of_iso`, for `ψ` and for `ψ⁻¹`), `ψ` keeps sizes
and links, carries the labels of `H` (`DV19.GluingDatum.CompatibleMember.labels_of_iso`), and sends
the edge over `f(x)` to the edge over `f'(x)`. -/
theorem hasPictureVia_of_iso (h : M₀.IsLimit M) {u v : V(T)} (huv : T.IsLink t.val u.val v.val)
    (hg : M₀.graph.genus = M.graph.genus) (hcm : M.toDTMorphism.IsChangeMinimal)
    (hcmN : N.datum.toDTMorphism.IsChangeMinimal) (hcmN' : N'.datum.toDTMorphism.IsChangeMinimal)
    (hgN : N.limit.graph.genus = N.datum.graph.genus)
    (hgN' : N'.limit.graph.genus = N'.datum.graph.genus)
    (hf : CompatibleVia L N.labelling f) (hf' : CompatibleVia L N'.labelling f')
    (hψt : ψ.tree.edgeEquiv N.edge = N'.edge)
    (hψc : ∀ s : E(T.contract {t.val}),
      ψ.tree.edgeEquiv (ofContractEdge (f.tree.edgeEquiv s)) =
        ofContractEdge (f'.tree.edgeEquiv s))
    (hψs : ∀ (s : E(T.contract {t.val})) (j : Fin d),
      ¬ N.datum.graph.IsDanglingEdge
          ⟨ofContractEdge (f.tree.edgeEquiv s), Quotient.mk _ (f.edgePerm s j)⟩ →
        ψ.graphEdge ⟨ofContractEdge (f.tree.edgeEquiv s), Quotient.mk _ (f.edgePerm s j)⟩ =
          ⟨ofContractEdge (f'.tree.edgeEquiv s), Quotient.mk _ (f'.edgePerm s j)⟩)
    {A₀ : V(M₀.graph)} (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P) : N'.HasPictureVia f' A₀ P := by
  classical
  obtain ⟨B, e, hB, he, hBr, her, hl, hsz, hesz, hlab, hatt⟩ := hP
  have : Finite V(N.tree) := N.datum.finite_vertexSet.to_subtype
  have : Finite V(N.datum.graph) := by rw [vertexSet_graph]; infer_instance
  -- the clauses for `ψ⁻¹`
  have hψt' : ψ.symm.tree.edgeEquiv N'.edge = N.edge := by
    rw [Iso.symm_tree, Graph.Iso.symm_edgeEquiv, Equiv.symm_apply_eq, hψt]
  have hψs' : ∀ (s : E(T.contract {t.val})) (j : Fin d),
      ¬ N'.datum.graph.IsDanglingEdge
          ⟨ofContractEdge (f'.tree.edgeEquiv s), Quotient.mk _ (f'.edgePerm s j)⟩ →
        ψ.symm.graphEdge
            ⟨ofContractEdge (f'.tree.edgeEquiv s), Quotient.mk _ (f'.edgePerm s j)⟩ =
          ⟨ofContractEdge (f.tree.edgeEquiv s), Quotient.mk _ (f.edgePerm s j)⟩ :=
    fun s j hnd ↦ by
      rw [← hψs s j ((SameBranchVia.not_isDanglingEdge_iff f f' hgN hgN' s j).not.mpr hnd),
        Iso.graphEdge_symm_graphEdge]
  -- the fibres correspond
  have hfib : ∀ Y : V(N.datum.graph),
      (N'.limit.ContractsTo N'.datum (ψ.toGraphIso.vertexEquiv Y) (f'.toGraphIso.vertexEquiv A₀) ∧
        ¬ N'.datum.graph.IsDanglingVertex (ψ.toGraphIso.vertexEquiv Y).val) ↔
      (N.limit.ContractsTo N.datum Y (f.toGraphIso.vertexEquiv A₀) ∧
        ¬ N.datum.graph.IsDanglingVertex Y.val) := by
    intro Y
    have hdng := ψ.toGraphIso.isDanglingVertex_vertexEquiv_iff N.datum.connected_graph Y
    have hsymm : ψ.symm.toGraphIso.vertexEquiv (ψ.toGraphIso.vertexEquiv Y) = Y :=
      Subtype.ext (by
        simp only [Iso.toGraphIso_vertexEquiv_apply, Iso.graphVertex_symm_graphVertex])
    constructor
    · rintro ⟨hc, hnd⟩
      refine ⟨?_, hdng.not.mp hnd⟩
      rw [← hsymm]
      exact contractsTo_of_iso h huv hg hcm hcmN' hcmN hgN' hψt' hψs' hA₀ hnd hc
    · rintro ⟨hc, hnd⟩
      exact ⟨contractsTo_of_iso h huv hg hcm hcmN hcmN' hgN hψt hψs hA₀ hnd hc,
        hdng.not.mpr hnd⟩
  -- the edges above the contracted edge into the fibre correspond
  have hfibE : ∀ y : E(N.datum.graph),
      (ψ.toGraphIso.edgeEquiv y ∈ N'.edgesAboveInto (f'.toGraphIso.vertexEquiv A₀) ∧
        ¬ N'.datum.graph.IsDanglingEdge (ψ.toGraphIso.edgeEquiv y).val) ↔
      (y ∈ N.edgesAboveInto (f.toGraphIso.vertexEquiv A₀) ∧
        ¬ N.datum.graph.IsDanglingEdge y.val) := by
    intro y
    have hdng : N'.datum.graph.IsDanglingEdge (ψ.toGraphIso.edgeEquiv y).val ↔
        N.datum.graph.IsDanglingEdge y.val := by
      rw [Iso.toGraphIso_edgeEquiv_apply]
      exact ψ.isDanglingEdge_graphEdge_iff y.val
    rw [hdng]
    refine and_congr_left fun hnd ↦ ?_
    have hye : y.val ∈ E(N.datum.graph.deleteDangling) := by
      rw [edgeSet_deleteDangling]; exact ⟨y.prop, hnd⟩
    have h1 : (ψ.toGraphIso.edgeEquiv y).val.1 = ψ.tree.edgeEquiv y.val.1 := by
      rw [Iso.toGraphIso_edgeEquiv_apply]; rfl
    constructor
    · rintro ⟨hy1, Z, hZi, hZc⟩
      obtain ⟨Y, rfl⟩ := ψ.toGraphIso.vertexEquiv.surjective Z
      have hYi : N.datum.graph.Inc y.val Y.val := (ψ.toGraphIso.map_inc_iff y Y).mp hZi
      refine ⟨ψ.tree.edgeEquiv.injective ?_, Y, hYi, ((hfib Y).mp ⟨hZc, ?_⟩).1⟩
      · rw [← h1, hy1, hψt]
      · exact (ψ.toGraphIso.isDanglingVertex_vertexEquiv_iff N.datum.connected_graph Y).not.mpr
          (not_isDanglingVertex_of_inc hye hYi)
    · rintro ⟨hy1, Y, hYi, hYc⟩
      refine ⟨?_, ψ.toGraphIso.vertexEquiv Y, (ψ.toGraphIso.map_inc_iff y Y).mpr hYi,
        ((hfib Y).mpr ⟨hYc, not_isDanglingVertex_of_inc hye hYi⟩).1⟩
      rw [h1, show y.val.1 = N.edge from hy1, hψt]
  have hlabψ := (labels_of_iso hg hgN f hf f' hf' ψ hψt hψc hψs (N.free_subsingleton hgN)).2
  refine ⟨fun i ↦ ψ.toGraphIso.vertexEquiv (B i), fun i ↦ ψ.toGraphIso.edgeEquiv (e i),
    ψ.toGraphIso.vertexEquiv.injective.comp hB, ψ.toGraphIso.edgeEquiv.injective.comp he,
    fun Z ↦ ?_, fun z ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_,
    fun x s j hsj ↦ ?_⟩
  · obtain ⟨Y, rfl⟩ := ψ.toGraphIso.vertexEquiv.surjective Z
    rw [hfib, ← hBr]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, ψ.toGraphIso.vertexEquiv.injective hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, by simp only [hi]⟩⟩
  · obtain ⟨y, rfl⟩ := ψ.toGraphIso.edgeEquiv.surjective z
    rw [hfibE, ← her]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, ψ.toGraphIso.edgeEquiv.injective hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, by simp only [hi]⟩⟩
  · exact (ψ.toGraphIso.map_isLink_iff _ _ _).mpr (hl i)
  · rw [ψ.vertexIndex_toGraphIso]; exact hsz i
  · rw [ψ.edgeIndex_toGraphIso]; exact hesz i
  · obtain ⟨hh, hmem, hsrc⟩ := hlab i
    refine ⟨ψ.typeEdgeEquiv hh, ?_, by rw [hlabψ, hsrc]⟩
    rw [Iso.toGraphIso_edgeEquiv_apply, Iso.typeEdgeEquiv_apply]
    exact ⟨_, hmem, rfl⟩
  · rcases hfx : f.graphEdge x.val.val with ⟨σ, c⟩
    obtain ⟨k, rfl⟩ := Quotient.exists_rep c
    have h1 : N.datum.graph.Inc (N.isLimit.edgeOver (f.graphEdge x.val.val))
        (B (P.attach x)).val := by
      rw [hfx]; exact hatt x σ k hfx
    have h2 := (ψ.toGraphIso.map_inc_iff ⟨_, h1.edge_mem⟩ (B (P.attach x))).mpr h1
    rw [Iso.toGraphIso_edgeEquiv_apply, graphEdge_edgeOver_of_iso hψs hgN x.prop.2,
      hsj] at h2
    exact h2

end CompatibleMember

end GluingDatum

end DV19
