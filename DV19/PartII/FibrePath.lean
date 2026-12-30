/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.PathTree
public import DV19.PartII.Rigidity
public import DV19.Constructions.LocalPicture

/-!
# Every member has a picture (Var26, §5.1; DV19, Lemma 86)

DV19's Lemma 86 (`DV19.GluingDatum.card_edgeSet_ndFibre_le`) shows that `nd G_{A₀}` is a path
when `nd(A₀) ≤ 3`. Its proof only uses that the vertices of the fibre have `nd ∈ {2, 3}`; then
Prop. 57 puts at most two of their non-dangling edges above `t`. At Var26's non-trivalent limits
`nd(A) = 4`, but a member `N ∈ P*(M₀)` has `|E(H(N))| = 3g - 3`, so every vertex of `G^(q)` has
`nd ≤ 3` (`DV19.ndDegree_le_three_of_card`), and the fibre is again a path
(`Graph.IsTree.exists_path_enum`). So every member has a picture above every non-dangling vertex
of `G₀` (Var26, L1194: "the graph `nd G^q_A` is a path").

## Main statements

* `DV19.GluingDatum.degree_ndFibre_le_two`: valency at most 2 in `nd G_{A₀}`.
* `DV19.GluingDatum.CompatibleMember.exists_hasPictureVia`: a picture above every non-dangling
  `A₀`, for every member (DV19's `W3.exists_hasPictureVia_of_card_le_two` without the bound on
  the edges of the fibre).
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type*} {T : Graph α β} {d : ℕ} {t : E(T)} {M₀ : GluingDatum (T.contract {t.val}) d}
  {M : GluingDatum T d}

/-- DV19, Lemma 86, first claim, from `nd ≤ 3` on the fibre instead of `nd(A₀) ≤ 3`: if every
vertex of `nd G_{A₀}` has non-dangling valency at most 3, each has valency at most 2 in
`nd G_{A₀}` (Prop. 57: at most two non-dangling edges at a vertex with `nd ∈ {2, 3}` lie above
`t`). -/
theorem degree_ndFibre_le_two [T.Loopless] (hcm : M.toDTMorphism.IsChangeMinimal)
    (hdng : M.toDTMorphism.DanglingNoGlue) (A₀ : V(M₀.graph))
    (h3 : ∀ B ∈ V(ndFibre M₀ M A₀), M.graph.ndDegree B ≤ 3) :
    ∀ B ∈ V(ndFibre M₀ M A₀), (ndFibre M₀ M A₀).degree B ≤ 2 := by
  classical
  have : Finite V(T) := Set.finite_coe_iff.mpr M.finite_vertexSet
  have : Finite E(T) := Set.finite_coe_iff.mpr M.finite_edgeSet
  have : Finite V(M.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(M.graph) := by rw [edgeSet_graph]; infer_instance
  set Fb := ndFibre M₀ M A₀ with hFb
  have hX : {B | ¬ M.graph.IsDanglingVertex B ∧ ∃ hB : B ∈ V(M.graph),
      ContractsTo M₀ M ⟨B, hB⟩ A₀} ⊆ V(M.graph.deleteDangling.restrict (M.edgesAbove t)) :=
    fun B hB ↦ by
      change B ∈ V(M.graph.deleteDangling)
      rw [vertexSet_deleteDangling]
      exact ⟨hB.2.1, hB.1⟩
  have hFb_le : Fb ≤ M.graph := ((induce_le hX).trans restrict_le).trans deleteDangling_le
  have : Fb.Loopless := Loopless.anti hFb_le
  have : Finite E(Fb) :=
    Set.Finite.to_subtype ((Set.toFinite E(M.graph)).subset hFb_le.edgeSet_mono)
  intro B hB
  obtain ⟨hd, hB', hc⟩ := hB
  have h2 := two_le_ndDegree_of_not_isDanglingVertex M.connected_graph hB' hd
  have hl := DTMorphism.ncard_ndEdges_edgeMap_le hcm hdng (A := ⟨B, hB'⟩)
    (show M.graph.ndDegree B = 2 ∨ M.graph.ndDegree B = 3 by
      have := h3 B ⟨hd, hB', hc⟩; omega) t
  refine le_trans ?_ hl.1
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

namespace CompatibleMember

variable [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ}
  {L : M.Labelling m m}

/-- DV19, §6.5–§6.7, and Var26, L1194: a member of `P*(M₀)` has a picture above every
non-dangling vertex `A₀` of `G₀`. Its fibre `nd G^q_{A₀}` is a tree (`isTree_ndFibre`) whose
vertices have valency at most 2 (`DV19.GluingDatum.degree_ndFibre_le_two`, since
`|E(H(N))| = 3g - 3` gives `nd ≤ 3` on `G^(q)`), so a path (`Graph.IsTree.exists_path_enum`). -/
theorem exists_hasPictureVia (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (A₀ : V(M₀.graph)) (hnd : ¬ M₀.graph.IsDanglingVertex A₀.val)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit) :
    ∃ P : LocalPicture M₀ A₀ m, N.HasPictureVia f A₀ P := by
  classical
  have hgN := N.genus_limit hM hg hN f
  set A' := f.toGraphIso.vertexEquiv A₀ with hA'def
  have hndgA' : ¬ N.limit.graph.IsDanglingVertex A'.val := by
    rw [N.isDanglingVertex_vertexEquiv_iff]; exact hnd
  set F := ndFibre N.limit N.datum A' with hFdef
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
  -- `F` is a path
  have h3 : ∀ B ∈ V(F), N.datum.graph.ndDegree B ≤ 3 := fun B _ ↦
    ndDegree_le_three_of_card N.datum.connected_graph hg2N
      (by rw [hN.1.2.1]; exact hN.1.2.2.2.2.2.2) B
  have hdeg := degree_ndFibre_le_two (M₀ := N.limit) hN.1.2.2.1 hN.1.2.2.2.1 A' h3
  obtain ⟨n, B, e, hB, he, hBr, her, hl⟩ := hT.exists_path_enum hdeg
  have hBV : ∀ i, B i ∈ V(N.datum.graph) := fun i ↦ (show B i ∈ V(F) from hBr ▸ ⟨i, rfl⟩).2.1
  have heF : ∀ i, e i ∈ E(F) := fun i ↦ her ▸ ⟨i, rfl⟩
  have hlG : ∀ i, N.datum.graph.IsLink (e i) (B i.castSucc) (B i.succ) := fun i ↦
    (deleteDangling_isLink.mp (hl i).1.2).1
  have heE : ∀ i, e i ∈ E(N.datum.graph) := fun i ↦ (hlG i).edge_mem
  refine HasPictureVia.exists_of_enum N f A₀ (fun i ↦ ⟨B i, hBV i⟩) (fun i ↦ ⟨e i, heE i⟩)
    (fun i j hij ↦ hB (congrArg Subtype.val hij)) (fun i j hij ↦ he (congrArg Subtype.val hij))
    (fun A ↦ ?_) (fun z ↦ ?_) hlG (fun i ↦ hch _ (heF i)) (fun x ↦ ?_)
  · rw [← hmemV, ← hBr]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, congrArg Subtype.val hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩
  · rw [← hmemE, ← her]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, congrArg Subtype.val hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩
  · obtain ⟨C, hCF, hC⟩ := hover x
    obtain ⟨k, hk⟩ : C.val ∈ Set.range B := hBr ▸ hCF
    exact ⟨k, fun s j hsj ↦ (show C = ⟨B k, hBV k⟩ from Subtype.ext hk.symm) ▸ hC s j hsj⟩

end CompatibleMember

end GluingDatum

end DV19
