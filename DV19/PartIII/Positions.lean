/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.BranchIso
public import DV19.Constructions.LocalPicture
public import DV19.Deformation.LimitIso
public import DV19.PartII.Star
public import DV19.PartII.SplitUnique
public import DV19.Gluing.CoreExtension
public import DV19.Constructions.RegrowFD

/-!
# Positions: the X-maps, `Aut X` and the action on branches

One counts the positions of a chamber at a wall by orbit–stabiliser under `Aut X`, where
`X` is the base tree `T` with the core `G̃` of `G`. Isomorphisms of gluing datums have no ext
lemma (the permutations `π` are free inside a class), so we work with their *X-maps*: the action
on the edges of `T` and on the edges of `G̃`. The branch relation
`DV19.GluingDatum.CompatibleMember.SameBranchVia` sees an identification only through its X-map.

Edge level against vertex level: the group `Aut X` acts on vertices too. Restricting to edges is
injective once `T` has at least two edges (an automorphism fixing every edge of such a tree fixes
its vertices, and two vertices of `G` over one vertex of `T` joined only by parallel edges would
lie over a loop of `T`); members of `𝔽𝔻_g` have `3g − 3 ≥ 3` edges. A single-edge `T` has the
swap of its ends, which fixes the edge. We keep the edge-level group only.

## Main definitions

* `DV19.GluingDatum.Iso.coreEdgeEquiv`, `DV19.GluingDatum.Iso.xMap`.
* `DV19.GluingDatum.autX`, `DV19.GluingDatum.autX.iso`.
* `DV19.GluingDatum.labelAut`, `DV19.GluingDatum.mem_labelAut_iff_compatibleVia`.
* `DV19.GluingDatum.BranchRep`, `DV19.GluingDatum.Branch`, `DV19.GluingDatum.branchMulAction`
  `labelAut M₀` acts on the branches by `σ · [N, f] = [N, σ̂⁻¹ ∘ f]`.
* `DV19.GluingDatum.sameBranch_iff_exists_labelAut`, `.sameBranch_iff_mem_orbit`: two
  compatible members carry the same labelled datum exactly when their branches are in one
  `labelAut`-orbit (star to fibre).
* `DV19.GluingDatum.IsStarList.exists_mulAction_sameBranch`: on a star list the
  `SameBranch` classes are the orbits of `labelAut M₀` acting on the indices.
* `DV19.GluingDatum.exists_sheetSwap`: the sheet swap of a loop over a leaf edge fixes the
  labels; `DV19.GluingDatum.CompatibleMember.hasSplitVia_trans_iff`;
  `DV19.GluingDatum.loopWall_sameBranch`: at a loop wall the swap exchanges the two Types
  that split the loop and keeps the third (`typeSwap_of_splitIdx_eq`).
* `DV19.GluingDatum.autXMap`, `DV19.GluingDatum.autX_eq_autXMap`: `autX` is
  `Aut X`, built back through `DV19.GluingDatum.exists_iso_of_core`.
* `DV19.GluingDatum.CompatibleMember.sameBranchVia_congr_xMap`: `SameBranchVia` sees the
  identifications only through their X-maps.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

namespace Iso

variable {α β α' β' α'' β'' : Type*} {T : Graph α β} {T' : Graph α' β'} {T'' : Graph α'' β''}
  [T.Loopless] [T'.Loopless] [T''.Loopless] {d : ℕ} {M : GluingDatum T d}
  {M' : GluingDatum T' d} {M'' : GluingDatum T'' d}

omit [T.Loopless] [T'.Loopless] in
/-- The edge map of an isomorphism undoes the edge map of its inverse. -/
theorem graphEdge_graphEdge_symm (f : M.Iso M') (e : Σ t : E(T'), Quotient (M'.edgeRel t)) :
    f.graphEdge (f.symm.graphEdge e) = e := by
  obtain ⟨t, a⟩ := e
  obtain ⟨j, rfl⟩ := Quotient.exists_rep a
  rw [graphEdge_mk, graphEdge_mk, symm_tree, Graph.Iso.symm_edgeEquiv]
  change (⟨f.tree.edgeEquiv (f.tree.edgeEquiv.symm t), Quotient.mk _
    ((f.edgePerm (f.tree.edgeEquiv.symm t)) ((f.edgePerm (f.tree.edgeEquiv.symm t)).symm j))⟩ :
      Σ t : E(T'), Quotient (M'.edgeRel t)) = ⟨t, Quotient.mk _ j⟩
  generalize hs : f.tree.edgeEquiv.symm t = s
  rw [Equiv.apply_symm_apply]
  obtain rfl : t = f.tree.edgeEquiv s := by rw [← hs, Equiv.apply_symm_apply]
  rfl

omit [T.Loopless] [T'.Loopless] in
/-- An isomorphism maps the core to the core (`isDanglingEdge_graphEdge_iff`). -/
theorem graphEdge_mem_core (f : M.Iso M') {e : Σ t : E(T), Quotient (M.edgeRel t)}
    (he : e ∈ E(M.graph.deleteDangling)) : f.graphEdge e ∈ E(M'.graph.deleteDangling) := by
  rw [edgeSet_deleteDangling] at he ⊢
  exact ⟨M'.mem_edgeSet_graph' _, (f.isDanglingEdge_graphEdge_iff e).not.mpr he.2⟩

/-- The bijection of the edges of the cores `G̃ → G̃'` induced by `f`: `graphEdge` restricted. -/
noncomputable def coreEdgeEquiv (f : M.Iso M') :
    E(M.graph.deleteDangling) ≃ E(M'.graph.deleteDangling) where
  toFun e := ⟨f.graphEdge e.val, f.graphEdge_mem_core e.prop⟩
  invFun e := ⟨f.symm.graphEdge e.val, f.symm.graphEdge_mem_core e.prop⟩
  left_inv e := Subtype.ext (f.graphEdge_symm_graphEdge e.val)
  right_inv e := Subtype.ext (f.graphEdge_graphEdge_symm e.val)

omit [T.Loopless] [T'.Loopless] in
@[simp]
theorem coe_coreEdgeEquiv (f : M.Iso M') (e : E(M.graph.deleteDangling)) :
    (f.coreEdgeEquiv e).val = f.graphEdge e.val :=
  rfl

/-- The X-map of `f`, its action on `X = T ∪ G̃` at the level of edges. Isomorphisms
of gluing datums have no ext lemma; the X-map is what the branch relations see
(`DV19.GluingDatum.CompatibleMember.sameBranchVia_congr_xMap`). -/
noncomputable def xMap (f : M.Iso M') :
    (E(T) ≃ E(T')) × (E(M.graph.deleteDangling) ≃ E(M'.graph.deleteDangling)) :=
  (f.tree.edgeEquiv, f.coreEdgeEquiv)

omit [T.Loopless] in
theorem xMap_refl (M : GluingDatum T d) : (Iso.refl M).xMap = (Equiv.refl _, Equiv.refl _) := by
  refine Prod.ext rfl (Equiv.ext fun e ↦ Subtype.ext ?_)
  exact refl_graphEdge M e.val

omit [T.Loopless] [T'.Loopless] [T''.Loopless] in
theorem xMap_trans (f : M.Iso M') (g : M'.Iso M'') :
    (f.trans g).xMap = (f.xMap.1.trans g.xMap.1, f.xMap.2.trans g.xMap.2) := by
  refine Prod.ext ?_ (Equiv.ext fun e ↦ Subtype.ext ?_)
  · exact Graph.Iso.trans_edgeEquiv _ _
  · exact graphEdge_trans f g e.val

omit [T.Loopless] [T'.Loopless] in
theorem xMap_symm (f : M.Iso M') : f.symm.xMap = (f.xMap.1.symm, f.xMap.2.symm) := by
  refine Prod.ext ?_ (Equiv.ext fun e ↦ rfl)
  exact Graph.Iso.symm_edgeEquiv _

end Iso

variable {α β : Type*} {T : Graph α β} [T.Loopless] {d : ℕ}

/-- `Aut X(M)`, the X-maps of the self-isomorphisms of `M` (`xMap_refl`,
`xMap_trans`, `xMap_symm`). Multiplication is composition in `Equiv.Perm`, so
`(f.trans g).xMap = g.xMap * f.xMap`. -/
noncomputable def autX (M : GluingDatum T d) :
    Subgroup (Equiv.Perm E(T) × Equiv.Perm E(M.graph.deleteDangling)) where
  carrier := Set.range fun f : M.Iso M ↦ f.xMap
  one_mem' := ⟨Iso.refl M, Iso.xMap_refl M⟩
  mul_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨g.trans f, Iso.xMap_trans g f⟩
  inv_mem' := by
    rintro _ ⟨f, rfl⟩
    exact ⟨f.symm, Iso.xMap_symm f⟩

omit [T.Loopless] in
theorem mem_autX {M : GluingDatum T d}
    {σ : Equiv.Perm E(T) × Equiv.Perm E(M.graph.deleteDangling)} :
    σ ∈ autX M ↔ ∃ f : M.Iso M, f.xMap = σ :=
  Iff.rfl

instance (M : GluingDatum T d) [Finite E(T)] : Finite (autX M) := by
  have : Finite E(M.graph) := by rw [edgeSet_graph]; infer_instance
  have : Finite E(M.graph.deleteDangling) :=
    Set.Finite.to_subtype ((Set.toFinite E(M.graph)).subset edgeSet_deleteDangling_subset)
  infer_instance

/-- A self-isomorphism with X-map `σ`, chosen. It is unique up to X-equality, which is all the
branch relations see. -/
noncomputable def autX.iso {M : GluingDatum T d} (σ : autX M) : M.Iso M :=
  σ.prop.choose

omit [T.Loopless] in
@[simp]
theorem autX.xMap_iso {M : GluingDatum T d} (σ : autX M) : (autX.iso σ).xMap = σ.val :=
  σ.prop.choose_spec

omit [T.Loopless] in
/-- The chosen isomorphism of `σ ∈ autX M` maps each core edge as `σ` does. -/
theorem autX.graphEdge_iso {M : GluingDatum T d} (σ : autX M) (e : E(M.graph.deleteDangling)) :
    (autX.iso σ).graphEdge e.val = (σ.val.2 e).val := by
  rw [← autX.xMap_iso σ]
  rfl

/-- D3, Var26 Rem. 4.6: the automorphisms of `M` that fix every label. They act trivially on `E(T)`,
and each edge of the core `G̃` stays in its chain (its edge of `H(M)`). This is the design's
`labelAut L M₀` without the labelling: at a limit keeping the genus, fixing the chains is fixing the
labels induced by any `L` (`DV19.GluingDatum.mem_labelAut_iff_compatibleVia`). -/
noncomputable def labelAut (M : GluingDatum T d) :
    Subgroup (Equiv.Perm E(T) × Equiv.Perm E(M.graph.deleteDangling)) where
  carrier := {σ | σ ∈ autX M ∧ σ.1 = 1 ∧
    ∀ e, chain M.graph (σ.2 e).val = chain M.graph e.val}
  one_mem' := ⟨(autX M).one_mem, rfl, fun _ ↦ rfl⟩
  mul_mem' := by
    rintro σ τ ⟨hσ, hσ1, hσ2⟩ ⟨hτ, hτ1, hτ2⟩
    refine ⟨(autX M).mul_mem hσ hτ, by rw [Prod.fst_mul, hσ1, hτ1, mul_one], fun e ↦ ?_⟩
    change chain M.graph (σ.2 (τ.2 e)).val = _
    rw [hσ2, hτ2]
  inv_mem' := by
    rintro σ ⟨hσ, hσ1, hσ2⟩
    refine ⟨(autX M).inv_mem hσ, by rw [Prod.fst_inv, hσ1, inv_one], fun e ↦ ?_⟩
    have := hσ2 (σ.2⁻¹ e)
    rw [show σ.2 (σ.2⁻¹ e) = e from σ.2.apply_symm_apply e] at this
    exact this.symm

omit [T.Loopless] in
theorem labelAut_le_autX (M : GluingDatum T d) : labelAut M ≤ autX M :=
  fun _ hσ ↦ hσ.1

section Bridge

variable {α β : Type*} {T : Graph α β} {d m : ℕ} {t : E(T)} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d}

/-- D3, the bridge, backwards, for any automorphism: an automorphism of `M₀` carrying the labels
induced by `L` to themselves has its X-map in `labelAut M₀` (the chains of `G₀` and `G`
correspond, `DV19.GluingDatum.IsLimit.mem_chain_iff`). -/
theorem xMap_mem_labelAut_of_compatibleVia (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hgM : 2 ≤ M.graph.genus) {L : M.Labelling m m}
    {g : M₀.Iso M₀} (hc : CompatibleVia L L g) : g.xMap ∈ labelAut M₀ := by
  have hcore : ∀ {e₀ : Σ s : E(T.contract {t.val}), Quotient (M₀.edgeRel s)},
      e₀ ∈ E(M₀.graph.deleteDangling) → h.edgeOver e₀ ∈ E(M.graph.deleteDangling) := by
    intro e₀ he₀
    rw [edgeSet_deleteDangling] at he₀ ⊢
    exact ⟨M.mem_edgeSet_graph' _, (h.isDanglingEdge_edgeOver_iff hg e₀).not.mpr he₀.2⟩
  refine ⟨⟨g, rfl⟩, Equiv.ext fun s ↦ ?_, fun e ↦ ?_⟩
  · have h3 := congrArg Subtype.val (L.tree.injective (hc.1 s))
    exact Subtype.ext h3
  · obtain ⟨⟨s, a⟩, he⟩ := e
    obtain ⟨j, rfl⟩ := Quotient.exists_rep a
    set e₀ : Σ s : E(T.contract {t.val}), Quotient (M₀.edgeRel s) := ⟨s, Quotient.mk _ j⟩
    change chain M₀.graph (g.graphEdge e₀) = chain M₀.graph e₀
    have hm₁ := hcore he
    have hm₂ := hcore (g.graphEdge_mem_core he)
    have hH' := hc.2 ⟨_, chain_mem_edgeSet_combinatorialType M.connected_graph hgM hm₁⟩
      ⟨_, chain_mem_edgeSet_combinatorialType M.connected_graph hgM hm₂⟩ s j
      (mem_chain_self hm₁) (mem_chain_self hm₂)
    have heq := congrArg Subtype.val (L.source.injective hH')
    dsimp only at heq
    have hmem : h.edgeOver (g.graphEdge e₀) ∈ chain M.graph (h.edgeOver e₀) := by
      rw [heq]
      exact mem_chain_self hm₂
    rw [edgeSet_deleteDangling] at he
    exact chain_eq_of_mem ((h.mem_chain_iff hg he.2 (g.graphEdge e₀)).mpr hmem)

/-- D3, the bridge, forwards, for any automorphism: an automorphism of `M₀` whose X-map fixes every
chain carries the labels induced by `L` to themselves (`CompatibleVia`), since the chains of `G₀`
and `G` correspond (`DV19.GluingDatum.IsLimit.mem_chain_iff`). -/
theorem compatibleVia_of_xMap_mem_labelAut (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (L : M.Labelling m m) {g : M₀.Iso M₀}
    (hgl : g.xMap ∈ labelAut M₀) : CompatibleVia L L g := by
  obtain ⟨-, h1, h2⟩ := hgl
  refine ⟨fun s ↦ ?_, fun h₁ h₂ s j hm₁ hm₂ ↦ ?_⟩
  · change L.tree (ofContractEdge (g.xMap.1 s)) = _
    rw [h1]
    rfl
  · set e₀ : Σ s : E(T.contract {t.val}), Quotient (M₀.edgeRel s) := ⟨s, Quotient.mk _ j⟩
    change h.edgeOver e₀ ∈ h₁.val at hm₁
    change h.edgeOver (g.graphEdge e₀) ∈ h₂.val at hm₂
    have hmD : h.edgeOver e₀ ∈ E(M.graph.deleteDangling) := by
      have := hm₁
      rw [val_eq_chain_of_mem hm₁] at this
      exact this.1
    have he₀ : e₀ ∈ E(M₀.graph.deleteDangling) := by
      rw [edgeSet_deleteDangling] at hmD ⊢
      exact ⟨M₀.mem_edgeSet_graph' _, (h.isDanglingEdge_edgeOver_iff hg e₀).not.mp hmD.2⟩
    have hch : chain M₀.graph (g.graphEdge e₀) = chain M₀.graph e₀ := h2 ⟨e₀, he₀⟩
    have hmem : g.graphEdge e₀ ∈ chain M₀.graph e₀ := by
      rw [← hch]
      exact mem_chain_self (g.graphEdge_mem_core he₀)
    rw [edgeSet_deleteDangling] at he₀
    have hM := (h.mem_chain_iff hg he₀.2 (g.graphEdge e₀)).mp hmem
    have : h₁ = h₂ := Subtype.ext (by
      rw [val_eq_chain_of_mem hm₁, val_eq_chain_of_mem hm₂, chain_eq_of_mem hM])
    rw [this]

/-- D3, the bridge to the labels: at a limit keeping the genus, `σ ∈ autX M₀` fixes every chain
(`labelAut`) exactly when its isomorphism carries the labels induced by `L` to themselves
(`CompatibleVia`, Def. 68), since the chains of `G₀` and of `G` correspond
(`DV19.GluingDatum.IsLimit.mem_chain_iff`). The genus `≥ 2` puts every core edge of `G` in an
edge of `H(M)`. -/
theorem mem_labelAut_iff_compatibleVia (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hgM : 2 ≤ M.graph.genus) (L : M.Labelling m m) (σ : autX M₀) :
    σ.val ∈ labelAut M₀ ↔ CompatibleVia L L (autX.iso σ) := by
  set f := autX.iso σ
  constructor
  · intro hσ
    exact compatibleVia_of_xMap_mem_labelAut h hg L (g := f) (by rwa [autX.xMap_iso])
  · intro hc
    have := xMap_mem_labelAut_of_compatibleVia h hg hgM hc
    rwa [autX.xMap_iso] at this

end Bridge

namespace CompatibleMember

variable {α β : Type*} {T : Graph α β} {d m : ℕ} {t : E(T)}
  {M : GluingDatum T d} {L : M.Labelling m m} {M₀ : GluingDatum (T.contract {t.val}) d}

/-- The sheet `[f(s), π_s(j)]` of a member over the identification `f` is the edge over
`f([s, j])` of `G^{(q)}₀`. -/
theorem edgeOver_graphEdge_mk (N : CompatibleMember L M₀) (f : M₀.Iso N.limit)
    (s : E(T.contract {t.val})) (j : Fin d) :
    N.isLimit.edgeOver (f.graphEdge ⟨s, Quotient.mk _ j⟩) =
      ⟨ofContractEdge (f.tree.edgeEquiv s), Quotient.mk _ (f.edgePerm s j)⟩ :=
  rfl

/-- A sheet of a member named by an identification is dangling exactly when the sheet of `M₀` is
(the limit keeping the genus). -/
theorem isDanglingEdge_sheet_iff (N : CompatibleMember L M₀)
    (hgN : N.limit.graph.genus = N.datum.graph.genus) (f : M₀.Iso N.limit)
    (s : E(T.contract {t.val})) (j : Fin d) :
    N.datum.graph.IsDanglingEdge
        ⟨ofContractEdge (f.tree.edgeEquiv s), Quotient.mk _ (f.edgePerm s j)⟩ ↔
      M₀.graph.IsDanglingEdge ⟨s, Quotient.mk _ j⟩ := by
  rw [← edgeOver_graphEdge_mk, N.isLimit.isDanglingEdge_edgeOver_iff hgN,
    f.isDanglingEdge_graphEdge_iff]

/-- If two identifications have one X-map, the sheets they name over a non-dangling sheet
`[s, j]` of `M₀` coincide. -/
theorem sheet_eq_of_xMap_eq (N : CompatibleMember L M₀) {f₁ f₂ : M₀.Iso N.limit}
    (h : f₁.xMap = f₂.xMap) (s : E(T.contract {t.val})) (j : Fin d)
    (hnd : ¬ M₀.graph.IsDanglingEdge ⟨s, Quotient.mk _ j⟩) :
    (⟨ofContractEdge (f₁.tree.edgeEquiv s), Quotient.mk _ (f₁.edgePerm s j)⟩ :
        Σ t' : E(N.tree), Quotient (N.datum.edgeRel t')) =
      ⟨ofContractEdge (f₂.tree.edgeEquiv s), Quotient.mk _ (f₂.edgePerm s j)⟩ := by
  have he₀ : (⟨s, Quotient.mk _ j⟩ : Σ s : E(T.contract {t.val}), Quotient (M₀.edgeRel s)) ∈
      E(M₀.graph.deleteDangling) := by
    rw [edgeSet_deleteDangling]
    exact ⟨M₀.mem_edgeSet_graph' _, hnd⟩
  have h₂ := congrArg Subtype.val (Equiv.ext_iff.mp (congrArg Prod.snd h) ⟨_, he₀⟩)
  simp only [Iso.xMap, Iso.coe_coreEdgeEquiv] at h₂
  rw [← edgeOver_graphEdge_mk, ← edgeOver_graphEdge_mk]
  exact congrArg N.isLimit.edgeOver h₂

/-- D1: `SameBranchVia` sees the identifications only through their X-maps (the limits keeping
the genus, so that non-dangling sheets correspond). -/
theorem SameBranchVia.of_xMap_eq {N N' : CompatibleMember L M₀}
    (hgN : N.limit.graph.genus = N.datum.graph.genus)
    {f₁ f₂ : M₀.Iso N.limit} {f₁' f₂' : M₀.Iso N'.limit}
    (h : f₁.xMap = f₂.xMap) (h' : f₁'.xMap = f₂'.xMap) (hb : N.SameBranchVia f₁ N' f₁') :
    N.SameBranchVia f₂ N' f₂' := by
  obtain ⟨ψ, h₁, h₂, h₃⟩ := hb
  have ht : f₁.tree.edgeEquiv = f₂.tree.edgeEquiv := congrArg Prod.fst h
  have ht' : f₁'.tree.edgeEquiv = f₂'.tree.edgeEquiv := congrArg Prod.fst h'
  refine ⟨ψ, h₁, fun s ↦ ?_, fun s j hnd ↦ ?_⟩
  · rw [← ht, ← ht']
    exact h₂ s
  · have h₀ := (N.isDanglingEdge_sheet_iff hgN f₂ s j).not.mp hnd
    have hnd₁ := (N.isDanglingEdge_sheet_iff hgN f₁ s j).not.mpr h₀
    rw [← N.sheet_eq_of_xMap_eq h s j h₀, h₃ s j hnd₁, N'.sheet_eq_of_xMap_eq h' s j h₀]

/-- D1, as an iff. -/
theorem sameBranchVia_congr_xMap {N N' : CompatibleMember L M₀}
    (hgN : N.limit.graph.genus = N.datum.graph.genus)
    {f₁ f₂ : M₀.Iso N.limit} {f₁' f₂' : M₀.Iso N'.limit}
    (h : f₁.xMap = f₂.xMap) (h' : f₁'.xMap = f₂'.xMap) :
    N.SameBranchVia f₁ N' f₁' ↔ N.SameBranchVia f₂ N' f₂' :=
  ⟨SameBranchVia.of_xMap_eq hgN h h', SameBranchVia.of_xMap_eq hgN h.symm h'.symm⟩

end CompatibleMember

section Branches

variable {α β : Type*} {T : Graph α β} {d m : ℕ} {t : E(T)}
  {M : GluingDatum T d} {L : M.Labelling m m} {M₀ : GluingDatum (T.contract {t.val}) d}

/-- The tree map of a composite isomorphism. -/
theorem trans_tree_edgeEquiv_apply {α' β' αx βx : Type*} {T' : Graph α' β'}
    {M' : GluingDatum T' d} {Tx : Graph αx βx} {X : GluingDatum Tx d}
    (g : M₀.Iso X) (f : X.Iso M') (s : E(T.contract {t.val})) :
    (g.trans f).tree.edgeEquiv s = f.tree.edgeEquiv (g.tree.edgeEquiv s) := by
  change (g.tree.trans f.tree).edgeEquiv s = _
  rw [Graph.Iso.trans_edgeEquiv]
  rfl

/-- The sheet named by a composite identification. -/
theorem sheet_trans {α' β' αx βx : Type*} {T' : Graph α' β'} {M' : GluingDatum T' d}
    {t' : E(T')} {M'₀ : GluingDatum (T'.contract {t'.val}) d} {Tx : Graph αx βx}
    {X : GluingDatum Tx d} (g : M₀.Iso X) (f : X.Iso M'₀)
    (s : E(T.contract {t.val})) (j : Fin d) :
    (⟨ofContractEdge ((g.trans f).tree.edgeEquiv s), Quotient.mk _ ((g.trans f).edgePerm s j)⟩ :
        Σ t : E(T'), Quotient (M'.edgeRel t)) =
      ⟨ofContractEdge (f.tree.edgeEquiv (g.tree.edgeEquiv s)),
        Quotient.mk _ (f.edgePerm (g.tree.edgeEquiv s) (g.edgePerm s j))⟩ := by
  have key : ∀ X Y : E(T'), X = Y → ∀ a : Fin d,
      (⟨X, Quotient.mk (M'.edgeRel X) a⟩ : Σ t : E(T'), Quotient (M'.edgeRel t)) =
        ⟨Y, Quotient.mk _ a⟩ := by
    rintro X _ rfl a
    rfl
  exact key _ _ (congrArg ofContractEdge (trans_tree_edgeEquiv_apply g f s)) _

/-- Precomposing a compatible identification with a label-fixing automorphism of `M₀` keeps it
compatible. The intermediate edge of `H(M)` is the chain of the sheet over `g([s, j])`, which is
in the core because `[s, j]` is (the limit keeping the genus). -/
theorem CompatibleVia.trans_of_self {α' β' : Type*} {T' : Graph α' β'} {M' : GluingDatum T' d}
    {t' : E(T')} {M'₀ : GluingDatum (T'.contract {t'.val}) d} {L' : M'.Labelling m m}
    (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus) (hgM : 2 ≤ M.graph.genus)
    {g : M₀.Iso M₀} (hgc : CompatibleVia L L g) {f : M₀.Iso M'₀} (hf : CompatibleVia L L' f) :
    CompatibleVia L L' (g.trans f) := by
  refine ⟨fun s ↦ ?_, fun h₁ h₃ s j hm₁ hm₃ ↦ ?_⟩
  · rw [trans_tree_edgeEquiv_apply]
    exact (hf.1 (g.tree.edgeEquiv s)).trans (hgc.1 s)
  rw [sheet_trans] at hm₃
  set e₀ : Σ s : E(T.contract {t.val}), Quotient (M₀.edgeRel s) := ⟨s, Quotient.mk _ j⟩
  change h.edgeOver e₀ ∈ h₁.val at hm₁
  have hmD : h.edgeOver e₀ ∈ E(M.graph.deleteDangling) := by
    have := hm₁
    rw [val_eq_chain_of_mem hm₁] at this
    exact this.1
  have he₀ : e₀ ∈ E(M₀.graph.deleteDangling) := by
    rw [edgeSet_deleteDangling] at hmD ⊢
    exact ⟨M₀.mem_edgeSet_graph' _, (h.isDanglingEdge_edgeOver_iff hg e₀).not.mp hmD.2⟩
  have hm₂ : h.edgeOver (g.graphEdge e₀) ∈ E(M.graph.deleteDangling) := by
    have := g.graphEdge_mem_core he₀
    rw [edgeSet_deleteDangling] at this ⊢
    exact ⟨M.mem_edgeSet_graph' _, (h.isDanglingEdge_edgeOver_iff hg _).not.mpr this.2⟩
  let h₂ : E(combinatorialType M.graph) :=
    ⟨_, chain_mem_edgeSet_combinatorialType M.connected_graph hgM hm₂⟩
  exact (hgc.2 h₁ h₂ s j hm₁ (mem_chain_self hm₂)).trans
    (hf.2 h₂ h₃ (g.tree.edgeEquiv s) (g.edgePerm s j) (mem_chain_self hm₂) hm₃)

/-- Precomposing both identifications with one automorphism of `M₀` keeps the branch relation. -/
theorem CompatibleMember.SameBranchVia.trans_left {N N' : CompatibleMember L M₀}
    {f : M₀.Iso N.limit} {f' : M₀.Iso N'.limit} (g : M₀.Iso M₀) (hb : N.SameBranchVia f N' f') :
    N.SameBranchVia (g.trans f) N' (g.trans f') := by
  obtain ⟨ψ, h₁, h₂, h₃⟩ := hb
  refine ⟨ψ, h₁, fun s ↦ ?_, fun s j hnd ↦ ?_⟩
  · rw [trans_tree_edgeEquiv_apply, trans_tree_edgeEquiv_apply]
    exact h₂ (g.tree.edgeEquiv s)
  · rw [sheet_trans] at hnd ⊢
    rw [sheet_trans]
    exact h₃ (g.tree.edgeEquiv s) (g.edgePerm s j) hnd

variable (L M₀) in
/-- A branch representative: a compatible member with its identification, the limit keeping
the genus (as `SameBranchVia.symm` needs). -/
def BranchRep : Type _ :=
  {p : Σ N : CompatibleMember L M₀, M₀.Iso N.limit //
    CompatibleVia L p.1.labelling p.2 ∧ p.1.limit.graph.genus = p.1.datum.graph.genus}

variable (L M₀) in
/-- `SameBranchVia` on branch representatives, an equivalence. -/
def branchViaSetoid : Setoid (BranchRep L M₀) where
  r p q := p.val.1.SameBranchVia p.val.2 q.val.1 q.val.2
  iseqv := ⟨fun _ ↦ CompatibleMember.SameBranchVia.refl _ _,
    fun {p q} hb ↦ hb.symm p.prop.2 q.prop.2, fun hb hb' ↦ hb.trans hb'⟩

variable (L M₀) in
/-- D4, Var26 Rem. 4.6: the branches at `M₀`, compatible members with their identifications up
to `SameBranchVia` (the `Aut(φ)`-orbits of `(t, ι)`). -/
def Branch : Type _ := Quotient (branchViaSetoid L M₀)

/-- The branch of a representative. -/
def Branch.mk (p : BranchRep L M₀) : Branch L M₀ :=
  Quotient.mk _ p

/-- The automorphism of `M₀` chosen for `σ ∈ labelAut M₀`. -/
noncomputable def labelIso (σ : labelAut M₀) : M₀.Iso M₀ :=
  autX.iso ⟨σ.val, labelAut_le_autX M₀ σ.prop⟩

/-- `σ · (N, f) = (N, σ̂⁻¹ ∘ f)` on representatives. -/
noncomputable def smulRep (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hgM : 2 ≤ M.graph.genus) (σ : labelAut M₀) (p : BranchRep L M₀) : BranchRep L M₀ :=
  ⟨⟨p.val.1, (labelIso σ⁻¹).trans p.val.2⟩,
    CompatibleVia.trans_of_self h hg hgM
      ((mem_labelAut_iff_compatibleVia h hg hgM L _).mp (σ⁻¹).prop) p.prop.1, p.prop.2⟩

theorem xMap_trans_eq {α' β' : Type*} {T' : Graph α' β'} {M' : GluingDatum T' d}
    {g₁ g₂ : M₀.Iso M₀} (hg : g₁.xMap = g₂.xMap) (f : M₀.Iso M') :
    (g₁.trans f).xMap = (g₂.trans f).xMap := by
  rw [Iso.xMap_trans, Iso.xMap_trans, hg]

/-- D4: the action of the label-fixing automorphisms on the branches,
`σ · [N, f] = [N, σ̂⁻¹ ∘ f]`. Well defined by `SameBranchVia.trans_left`; lawful because
`SameBranchVia` sees identifications only through X-maps (`sameBranchVia_congr_xMap`). A `def`,
since keeping `CompatibleVia` needs the limit keeping the genus. -/
@[instance_reducible]
noncomputable def branchMulAction (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hgM : 2 ≤ M.graph.genus) : MulAction (labelAut M₀) (Branch L M₀) where
  smul σ := Quotient.map (smulRep h hg hgM σ) fun _ _ hb ↦ hb.trans_left _
  one_smul := by
    rintro ⟨p⟩
    refine Quotient.sound ?_
    change p.val.1.SameBranchVia ((labelIso 1⁻¹).trans p.val.2) p.val.1 p.val.2
    refine (CompatibleMember.SameBranchVia.refl p.val.1 p.val.2).of_xMap_eq p.prop.2 ?_ rfl
    rw [Iso.xMap_trans, labelIso, autX.xMap_iso]
    rfl
  mul_smul σ τ := by
    rintro ⟨p⟩
    refine Quotient.sound ?_
    change p.val.1.SameBranchVia ((labelIso (σ * τ)⁻¹).trans p.val.2) p.val.1
      ((labelIso σ⁻¹).trans ((labelIso τ⁻¹).trans p.val.2))
    refine (CompatibleMember.SameBranchVia.refl p.val.1
      ((labelIso σ⁻¹).trans ((labelIso τ⁻¹).trans p.val.2))).of_xMap_eq p.prop.2 ?_ rfl
    rw [Iso.xMap_trans, Iso.xMap_trans, Iso.xMap_trans, labelIso, labelIso, labelIso,
      autX.xMap_iso, autX.xMap_iso, autX.xMap_iso]
    rfl

/-- Composing a compatible identification with the isomorphism of limits induced by a
label-preserving isomorphism `ψ : N ≅ N'` of members keeps it compatible. -/
theorem CompatibleVia.trans_limitIso {N N' : CompatibleMember L M₀} {f : M₀.Iso N.limit}
    (hf : CompatibleVia L N.labelling f) (ψ : N.datum.Iso N'.datum)
    (hψT : ∀ s, N'.labelling.tree (ψ.tree.edgeEquiv s) = N.labelling.tree s)
    (hψH : ∀ h, N'.labelling.source (ψ.typeEdgeEquiv h) = N.labelling.source h)
    {ψ₀ : N.limit.Iso N'.limit}
    (hψ₀t : ∀ s, ofContractEdge (ψ₀.tree.edgeEquiv s) = ψ.tree.edgeEquiv (ofContractEdge s))
    (hψ₀e : ∀ e₀, N'.isLimit.edgeOver (ψ₀.graphEdge e₀) = ψ.graphEdge (N.isLimit.edgeOver e₀)) :
    CompatibleVia L N'.labelling (f.trans ψ₀) := by
  refine ⟨fun s ↦ ?_, fun h₁ h₂ s j hm₁ hm₂ ↦ ?_⟩
  · rw [trans_tree_edgeEquiv_apply, hψ₀t, hψT]
    exact hf.1 s
  · rw [sheet_trans] at hm₂
    change N'.isLimit.edgeOver (ψ₀.graphEdge (f.graphEdge ⟨s, Quotient.mk _ j⟩)) ∈ h₂.val at hm₂
    rw [hψ₀e] at hm₂
    set hN := ψ.typeEdgeEquiv.symm h₂
    have hh₂ : ψ.typeEdgeEquiv hN = h₂ := ψ.typeEdgeEquiv.apply_symm_apply h₂
    rw [← hh₂, Iso.typeEdgeEquiv_apply] at hm₂
    obtain ⟨y, hy, hyx⟩ := hm₂
    have hyx' : y = N.isLimit.edgeOver (f.graphEdge ⟨s, Quotient.mk _ j⟩) := by
      rw [← ψ.graphEdge_symm_graphEdge y, hyx, ψ.graphEdge_symm_graphEdge]
    rw [hyx'] at hy
    rw [hf.2 h₁ hN s j hm₁ hy, ← hψH hN, hh₂]

/-- Two compatible identifications into one limit differ by an automorphism of `M₀` that keeps
the labels (the limits keeping the genus, of genus `≥ 2` at the target). -/
theorem CompatibleVia.trans_symm {α' β' : Type*} {T' : Graph α' β'} {M' : GluingDatum T' d}
    {t' : E(T')} {M'₀ : GluingDatum (T'.contract {t'.val}) d} {L' : M'.Labelling m m}
    (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus) (h' : M'₀.IsLimit M')
    (hg' : M'₀.graph.genus = M'.graph.genus) (hgM' : 2 ≤ M'.graph.genus)
    {a b : M₀.Iso M'₀} (ha : CompatibleVia L L' a) (hb : CompatibleVia L L' b) :
    CompatibleVia L L (a.trans b.symm) := by
  have hbb : ∀ x, b.tree.edgeEquiv (b.symm.tree.edgeEquiv x) = x := fun x ↦ by
    rw [Iso.symm_tree, Graph.Iso.symm_edgeEquiv, Equiv.apply_symm_apply]
  refine ⟨fun s ↦ ?_, fun h₁ h₃ s j hm₁ hm₃ ↦ ?_⟩
  · rw [trans_tree_edgeEquiv_apply, ← hb.1, hbb, ha.1]
  · rw [sheet_trans] at hm₃
    set e₀ : Σ s : E(T.contract {t.val}), Quotient (M₀.edgeRel s) := ⟨s, Quotient.mk _ j⟩
    change h.edgeOver e₀ ∈ h₁.val at hm₁
    have hmD : h.edgeOver e₀ ∈ E(M.graph.deleteDangling) := by
      have := hm₁
      rw [val_eq_chain_of_mem hm₁] at this
      exact this.1
    have he₀ : e₀ ∈ E(M₀.graph.deleteDangling) := by
      rw [edgeSet_deleteDangling] at hmD ⊢
      exact ⟨M₀.mem_edgeSet_graph' _, (h.isDanglingEdge_edgeOver_iff hg e₀).not.mp hmD.2⟩
    have hm₂ : h'.edgeOver (a.graphEdge e₀) ∈ E(M'.graph.deleteDangling) := by
      have := a.graphEdge_mem_core he₀
      rw [edgeSet_deleteDangling] at this ⊢
      exact ⟨M'.mem_edgeSet_graph' _, (h'.isDanglingEdge_edgeOver_iff hg' _).not.mpr this.2⟩
    let h₂ : E(combinatorialType M'.graph) :=
      ⟨_, chain_mem_edgeSet_combinatorialType M'.connected_graph hgM' hm₂⟩
    have hsheet : h'.edgeOver (b.graphEdge (b.symm.graphEdge (a.graphEdge e₀))) ∈ h₂.val := by
      rw [Iso.graphEdge_graphEdge_symm]
      exact mem_chain_self hm₂
    exact (ha.2 h₁ h₂ s j hm₁ (mem_chain_self hm₂)).trans
      (hb.2 h₃ h₂ _ _ hm₃ hsheet).symm

/-- S1 (Var26 Rem. 4.6): two compatible members carry the same labelled datum (`SameBranch`) exactly
when a label-fixing automorphism of `M₀` moves one branch onto the other. Forwards: the isomorphism
`ψ` of datums sends `t′` to `t′` (both carry the label of `t`), induces `ψ₀` on the limits
(`DV19.GluingDatum.IsLimit.exists_iso`), and `f′ ∘ (ψ₀ ∘ f)⁻¹` fixes the labels; backwards:
`SameBranchVia.sameBranch`. -/
theorem sameBranch_iff_exists_labelAut (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hgM : 2 ≤ M.graph.genus) (p p' : BranchRep L M₀) :
    p.val.1.SameBranch p'.val.1 ↔ ∃ σ : labelAut M₀,
      (smulRep h hg hgM σ p).val.1.SameBranchVia (smulRep h hg hgM σ p).val.2 p'.val.1
        p'.val.2 := by
  obtain ⟨⟨N, f⟩, hf, hgN⟩ := p
  obtain ⟨⟨N', f'⟩, hf', hgN'⟩ := p'
  constructor
  · rintro ⟨ψ, hψT, hψH⟩
    have ht : ψ.tree.edgeEquiv N.edge = N'.edge := N'.labelling.tree.injective (by
      rw [hψT, ← N.compatibleAt.2.2.1, N'.compatibleAt.2.2.1])
    obtain ⟨ψ₀, hψ₀t, hψ₀e⟩ := IsLimit.exists_iso N.isLimit N'.isLimit ψ ht
    have hk := CompatibleVia.trans_limitIso hf ψ hψT hψH hψ₀t hψ₀e
    have hgN'2 : 2 ≤ N'.datum.graph.genus := by
      rw [← hgN', f'.toGraphIso.genus_eq, hg]
      exact hgM
    have hgc := CompatibleVia.trans_symm h hg N'.isLimit hgN' hgN'2 hf' hk
    set g := f'.trans (f.trans ψ₀).symm with hgdef
    have hmem := xMap_mem_labelAut_of_compatibleVia h hg hgM hgc
    refine ⟨⟨g.xMap⁻¹, (labelAut M₀).inv_mem hmem⟩, ?_⟩
    have hx1 : (labelIso (⟨g.xMap⁻¹, (labelAut M₀).inv_mem hmem⟩ : labelAut M₀)⁻¹).xMap =
        g.xMap := by
      rw [labelIso, autX.xMap_iso]
      exact inv_inv _
    -- the branch through `f′ ∘ ψ₀⁻¹`
    have hbase : N.SameBranchVia (f'.trans ψ₀.symm) N' f' := by
      refine ⟨ψ, ht, fun s ↦ ?_, fun s j _ ↦ ?_⟩
      · rw [trans_tree_edgeEquiv_apply, ← hψ₀t, Iso.symm_tree, Graph.Iso.symm_edgeEquiv,
          Equiv.apply_symm_apply]
      · rw [sheet_trans]
        change ψ.graphEdge (N.isLimit.edgeOver (ψ₀.symm.graphEdge (f'.graphEdge
          ⟨s, Quotient.mk _ j⟩))) = N'.isLimit.edgeOver (f'.graphEdge ⟨s, Quotient.mk _ j⟩)
        rw [← hψ₀e, Iso.graphEdge_graphEdge_symm]
    refine hbase.of_xMap_eq hgN ?_ rfl
    change (f'.trans ψ₀.symm).xMap = ((labelIso _).trans f).xMap
    rw [xMap_trans_eq hx1 f, hgdef]
    simp only [Iso.xMap_trans, Iso.xMap_symm, Prod.mk.injEq]
    constructor <;> refine Equiv.ext fun x ↦ ?_ <;>
      simp only [Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
  · rintro ⟨σ, hb⟩
    exact hb.sameBranch hg hgN (smulRep h hg hgM σ ⟨⟨N, f⟩, hf, hgN⟩).prop.1 hf'

/-- S1 in orbit form: two compatible members carry the same labelled datum exactly when their
branches lie in one orbit of `labelAut M₀` (`branchMulAction`). -/
theorem sameBranch_iff_mem_orbit (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hgM : 2 ≤ M.graph.genus) (p p' : BranchRep L M₀) :
    p.val.1.SameBranch p'.val.1 ↔ Branch.mk p' ∈
      @MulAction.orbit (labelAut M₀) (Branch L M₀) (branchMulAction h hg hgM).toSMul
        (Branch.mk p) := by
  rw [sameBranch_iff_exists_labelAut h hg hgM]
  exact ⟨fun ⟨σ, hb⟩ ↦ ⟨σ, Quotient.sound hb⟩, fun ⟨σ, hσ⟩ ↦ ⟨σ, Quotient.exact hσ⟩⟩

end Branches

section StarOrbits

variable {α β : Type*} {T : Graph α β} [T.Loopless] [Fintype E(T)] {t : E(T)} {d m : ℕ}
  {g : ℤ} {M : GluingDatum T d} {L : M.Labelling m m} {M₀ : GluingDatum (T.contract {t.val}) d}

/-- On a star list `N₁, …, N_r` (`IsStarList`), the label-fixing automorphisms of
`M₀` act on the indices, and the `SameBranch` classes (one labelled datum, one point of the fibre)
are exactly the orbits. An index goes to the index of the branch `σ · (N_q, f_q)`, which is
full-dimensional (same datum) and so listed exactly once; S1 (`sameBranch_iff_mem_orbit`) gives the
classes. With Mathlib's orbit–stabiliser (`MulAction.card_orbit_mul_card_stabilizer_eq_card_group`)
a branch's class has `|labelAut M₀| / |Stab|` members. -/
theorem IsStarList.exists_mulAction_sameBranch (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) {r : ℕ} {N : Fin r → CompatibleMember L M₀}
    {f : ∀ q, M₀.Iso (N q).limit} (hs : IsStarList g L M₀ N f) :
    ∃ A : MulAction (labelAut M₀) (Fin r), ∀ q q',
      (N q).SameBranch (N q') ↔ q' ∈ @MulAction.orbit (labelAut M₀) (Fin r) A.toSMul q := by
  classical
  have hgM : 2 ≤ M.graph.genus := hM.two_le_genus
  have hgen : ∀ q, (N q).limit.graph.genus = (N q).datum.graph.genus := fun q ↦
    (N q).genus_limit hM hg (InCStar.inPStar ⟨hs.2.1 q, (N q).edge, (N q).limit, (N q).isLimit,
      ⟨(f q).symm⟩⟩) (f q)
  let rep : Fin r → BranchRep L M₀ := fun q ↦ ⟨⟨N q, f q⟩, hs.1 q, hgen q⟩
  let A := branchMulAction (L := L) h hg hgM
  let b : Fin r → Branch L M₀ := fun q ↦ Branch.mk (rep q)
  have hb : Function.Injective b := fun q q' hqq ↦ hs.2.2.1 q q' (Quotient.exact hqq)
  have hex : ∀ (σ : labelAut M₀) q, ∃ q'', b q'' = σ • b q := by
    intro σ q
    let p := smulRep h hg hgM σ (rep q)
    obtain ⟨q'', hq''⟩ := hs.2.2.2 p.val.1 p.val.2 p.prop.1 (hs.2.1 q)
    exact ⟨q'', Quotient.sound hq''⟩
  choose act hact using hex
  let B : MulAction (labelAut M₀) (Fin r) :=
    { smul := act
      one_smul := fun q ↦ hb (by
        change b (act 1 q) = b q
        rw [hact, one_smul])
      mul_smul := fun σ τ q ↦ hb (by
        change b (act (σ * τ) q) = b (act σ (act τ q))
        rw [hact, mul_smul, ← hact τ q, ← hact]) }
  refine ⟨B, fun q q' ↦ ?_⟩
  · rw [sameBranch_iff_mem_orbit h hg hgM (rep q) (rep q')]
    constructor
    · rintro ⟨σ, hσ⟩
      exact ⟨σ, hb ((hact σ q).trans hσ)⟩
    · rintro ⟨σ, hσ⟩
      exact ⟨σ, (hact σ q).symm.trans (congrArg b hσ)⟩

end StarOrbits

section SheetSwap

variable {α β : Type*} {T₀ : Graph α β} [T₀.Loopless] [Finite E(T₀)] {d : ℕ}
  {M₀ : GluingDatum T₀ d}

/-- The transposition of two related elements moves each element within its class. -/
theorem swap_rel_self (r : Setoid (Fin d)) {i j : Fin d} (h : r i j) (k : Fin d) :
    r (Equiv.swap i j k) k := by
  rcases eq_or_ne k i with rfl | hki
  · rw [Equiv.swap_apply_left]
    exact r.iseqv.symm h
  rcases eq_or_ne k j with rfl | hkj
  · rw [Equiv.swap_apply_right]
    exact h
  rw [Equiv.swap_apply_of_ne_of_ne hki hkj]

/-- The transposition of two related elements keeps the relation. -/
theorem swap_rel_iff (r : Setoid (Fin d)) {i j : Fin d} (h : r i j) (a b : Fin d) :
    r a b ↔ r (Equiv.swap i j a) (Equiv.swap i j b) :=
  ⟨fun hab ↦ r.iseqv.trans (swap_rel_self r h a) (r.iseqv.trans hab
    (r.iseqv.symm (swap_rel_self r h b))), fun hab ↦ r.iseqv.trans
    (r.iseqv.symm (swap_rel_self r h a)) (r.iseqv.trans hab (swap_rel_self r h b))⟩

/-- S3a (Var26, the sheet swap): two sheets `i`, `j` over a leaf edge `ℓ = uv` of `T₀` (`v` the
leaf), in one class at `u` and at `v`, with `swap i j` keeping `∼_ℓ`, whose edges lie on one edge of
`H(M₀)` (the loop), give an automorphism of `M₀` fixing every label: `π_ℓ = π_v = swap i j`, the
identity elsewhere. It swaps `[ℓ, i]` and `[ℓ, j]`, fixes every other edge and the vertices over
`u`. -/
theorem exists_sheetSwap {ℓ : E(T₀)} {u v : V(T₀)} (hl : T₀.IsLink ℓ.val u.val v.val)
    (hv : T₀.degree v.val = 1) {i j : Fin d} (hu : M₀.vertexRel u i j)
    (hvv : M₀.vertexRel v i j)
    (hℓ : ∀ k k', M₀.edgeRel ℓ k k' ↔ M₀.edgeRel ℓ (Equiv.swap i j k) (Equiv.swap i j k'))
    (hch : chain M₀.graph ⟨ℓ, Quotient.mk _ i⟩ = chain M₀.graph ⟨ℓ, Quotient.mk _ j⟩) :
    ∃ ψ : M₀.Iso M₀, ψ.xMap ∈ labelAut M₀ ∧ ψ.tree = (Iso.refl M₀).tree ∧
      ψ.graphEdge ⟨ℓ, Quotient.mk _ i⟩ = ⟨ℓ, Quotient.mk _ j⟩ ∧
      ψ.graphEdge ⟨ℓ, Quotient.mk _ j⟩ = ⟨ℓ, Quotient.mk _ i⟩ ∧
      (∀ e, e ≠ ⟨ℓ, Quotient.mk _ i⟩ → e ≠ ⟨ℓ, Quotient.mk _ j⟩ → ψ.graphEdge e = e) ∧
      ∀ a, ψ.graphVertex ⟨u, Quotient.mk _ a⟩ = ⟨u, Quotient.mk _ a⟩ := by
  classical
  have huv : u ≠ v := fun h' ↦ hl.ne (congrArg Subtype.val h')
  obtain ⟨f₀, -, hinc, -, -⟩ := exists_incidenceSet_eq_singleton_of_degree_eq_one hv
  have hleaf : ∀ e : E(T₀), T₀.Inc e.val v.val → e = ℓ := fun e he ↦ by
    have h1 : e.val ∈ T₀.incidenceSet v.val := he
    have h2 : ℓ.val ∈ T₀.incidenceSet v.val := hl.inc_right
    rw [hinc] at h1 h2
    exact Subtype.ext (h1.trans h2.symm)
  let ψ : M₀.Iso M₀ :=
    { tree := (Iso.refl M₀).tree
      vertexPerm := fun x ↦ if x = v then Equiv.swap i j else Equiv.refl _
      edgePerm := fun e ↦ if e = ℓ then Equiv.swap i j else Equiv.refl _
      vertexRel_iff := fun x a b ↦ by
        change _ ↔ M₀.vertexRel x _ _
        split_ifs with hx
        · subst hx
          exact swap_rel_iff (M₀.vertexRel _) hvv a b
        · exact Iff.rfl
      edgeRel_iff := fun e a b ↦ by
        change _ ↔ M₀.edgeRel e _ _
        split_ifs with he
        · subst he
          exact hℓ a b
        · exact Iff.rfl
      subset_iff := fun x e hinc' a b ↦ by
        change _ ↔ {k | M₀.edgeRel e _ k} ⊆ {k | M₀.vertexRel x _ k}
        rw [M₀.setOf_edgeRel_subset_iff hinc', M₀.setOf_edgeRel_subset_iff hinc']
        by_cases hx : x = v
        · subst hx
          obtain rfl := hleaf e hinc'
          simp only [↓reduceIte]
          exact swap_rel_iff (M₀.vertexRel x) hvv a b
        · by_cases he : e = ℓ
          · subst he
            have hxu : x = u := by
              rcases hinc'.eq_or_eq_of_isLink hl with h' | h'
              · exact Subtype.ext h'
              · exact absurd (Subtype.ext h') hx
            subst hxu
            simp only [hx, ↓reduceIte, Equiv.refl_apply]
            exact ⟨fun h' ↦ (M₀.vertexRel x).iseqv.trans h'
              ((M₀.vertexRel x).iseqv.symm (swap_rel_self _ hu b)),
              fun h' ↦ (M₀.vertexRel x).iseqv.trans h' (swap_rel_self _ hu b)⟩
          · simp only [hx, he, ↓reduceIte, Equiv.refl_apply] }
  -- the edge map
  have hE : ∀ (s : E(T₀)) (k : Fin d), ψ.graphEdge ⟨s, Quotient.mk _ k⟩ =
      ⟨s, Quotient.mk _ ((if s = ℓ then Equiv.swap i j else Equiv.refl _) k)⟩ := fun _ _ ↦ rfl
  have hcases : ∀ k : Fin d, Equiv.swap i j k = k ∨ (k = i ∧ Equiv.swap i j k = j) ∨
      (k = j ∧ Equiv.swap i j k = i) := by
    intro k
    rcases eq_or_ne k i with rfl | hki
    · exact .inr (.inl ⟨rfl, Equiv.swap_apply_left _ _⟩)
    rcases eq_or_ne k j with rfl | hkj
    · exact .inr (.inr ⟨rfl, Equiv.swap_apply_right _ _⟩)
    exact .inl (Equiv.swap_apply_of_ne_of_ne hki hkj)
  have hfix : ∀ e, e ≠ ⟨ℓ, Quotient.mk _ i⟩ → e ≠ ⟨ℓ, Quotient.mk _ j⟩ → ψ.graphEdge e = e := by
    rintro ⟨s, c⟩ hi hj
    obtain ⟨k, rfl⟩ := Quotient.exists_rep c
    rw [hE]
    split_ifs with hs
    · subst hs
      rcases hcases k with h' | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · rw [h']
      · exact absurd rfl hi
      · exact absurd rfl hj
    · rfl
  have hEi : ψ.graphEdge ⟨ℓ, Quotient.mk _ i⟩ = ⟨ℓ, Quotient.mk _ j⟩ := by
    rw [hE]
    simp only [↓reduceIte, Equiv.swap_apply_left]
  have hEj : ψ.graphEdge ⟨ℓ, Quotient.mk _ j⟩ = ⟨ℓ, Quotient.mk _ i⟩ := by
    rw [hE]
    simp only [↓reduceIte, Equiv.swap_apply_right]
  refine ⟨ψ, ⟨⟨ψ, rfl⟩, rfl, fun e ↦ ?_⟩, rfl, hEi, hEj, hfix, fun a ↦ ?_⟩
  · obtain ⟨⟨s, c⟩, he⟩ := e
    obtain ⟨k, rfl⟩ := Quotient.exists_rep c
    change chain M₀.graph (ψ.graphEdge ⟨s, Quotient.mk _ k⟩) =
      chain M₀.graph ⟨s, Quotient.mk _ k⟩
    by_cases hi : (⟨s, Quotient.mk _ k⟩ : Σ s : E(T₀), Quotient (M₀.edgeRel s)) =
        ⟨ℓ, Quotient.mk _ i⟩
    · rw [hi, hEi, hch]
    by_cases hj : (⟨s, Quotient.mk _ k⟩ : Σ s : E(T₀), Quotient (M₀.edgeRel s)) =
        ⟨ℓ, Quotient.mk _ j⟩
    · rw [hj, hEj, hch]
    rw [hfix _ hi hj]
  · change (⟨u, Quotient.mk _ ((if u = v then Equiv.swap i j else Equiv.refl _) a)⟩ :
      Σ x : V(T₀), Quotient (M₀.vertexRel x)) = _
    simp only [huv, ↓reduceIte, Equiv.refl_apply]

end SheetSwap

section Splits

variable {α β : Type*} {T : Graph α β} {d m : ℕ} {t : E(T)}
  {M : GluingDatum T d} {L : M.Labelling m m} {M₀ : GluingDatum (T.contract {t.val}) d}
  {A₀ : V(M₀.graph)}

/-- An automorphism `g` of `M₀` fixing the vertex `A₀` permutes the non-dangling edges at `A₀`. -/
noncomputable def Iso.ndEdgesEquiv (g : M₀.Iso M₀) (hA : g.graphVertex A₀.val = A₀.val) :
    M₀.graph.ndEdges A₀.val ≃ M₀.graph.ndEdges A₀.val := by
  classical
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have hv : g.toGraphIso.vertexEquiv A₀ = A₀ := Subtype.ext (by
    rw [Iso.toGraphIso_vertexEquiv_apply, hA])
  refine Equiv.ofBijective (fun x ↦ ⟨g.toGraphIso.edgeEquiv x.val, ?_, ?_⟩)
    (Finite.injective_iff_bijective.mp fun x y hxy ↦ Subtype.ext
      (g.toGraphIso.edgeEquiv.injective (congrArg Subtype.val hxy)))
  · have := (g.toGraphIso.map_inc_iff x.val A₀).mpr x.prop.1
    rwa [hv] at this
  · rw [Iso.toGraphIso_edgeEquiv_apply]
    exact (g.isDanglingEdge_graphEdge_iff _).not.mpr x.prop.2

theorem Iso.coe_ndEdgesEquiv (g : M₀.Iso M₀) (hA : g.graphVertex A₀.val = A₀.val)
    (x : M₀.graph.ndEdges A₀.val) : (g.ndEdgesEquiv hA x).val.val = g.graphEdge x.val.val :=
  Iso.toGraphIso_edgeEquiv_apply g x.val

/-- An edge at `A₀` arrives, through `g ∘ f`, where its image under `g` arrives through `f`. -/
theorem CompatibleMember.attachesVia_trans_iff (g : M₀.Iso M₀)
    (hA : g.graphVertex A₀.val = A₀.val) (N : CompatibleMember L M₀) (f : M₀.Iso N.limit)
    (x : M₀.graph.ndEdges A₀.val) (B : V(N.datum.graph)) :
    N.AttachesVia (g.trans f) x B ↔ N.AttachesVia f (g.ndEdgesEquiv hA x) B := by
  have hv : (g.trans f).toGraphIso.vertexEquiv A₀ = f.toGraphIso.vertexEquiv A₀ := Subtype.ext (by
    rw [Iso.toGraphIso_vertexEquiv_apply, Iso.toGraphIso_vertexEquiv_apply, Iso.graphVertex_trans,
      hA])
  have he : (g.trans f).graphEdge x.val.val = f.graphEdge (g.ndEdgesEquiv hA x).val.val := by
    rw [Iso.graphEdge_trans, Iso.coe_ndEdgesEquiv]
  unfold CompatibleMember.AttachesVia
  rw [hv, he]

/-- S3b: a split read through `g ∘ f`, for an automorphism `g` of `M₀` fixing `A₀`, is the split
moved by `g`, read through `f`. -/
theorem CompatibleMember.hasSplitVia_trans_iff (g : M₀.Iso M₀)
    (hA : g.graphVertex A₀.val = A₀.val) (N : CompatibleMember L M₀) (f : M₀.Iso N.limit)
    (S : Set (M₀.graph.ndEdges A₀.val)) :
    N.HasSplitVia (g.trans f) A₀ S ↔ N.HasSplitVia f A₀ (g.ndEdgesEquiv hA '' S) := by
  set e := g.ndEdgesEquiv hA
  unfold CompatibleMember.HasSplitVia
  refine exists_congr fun h₁ ↦ and_congr_right fun _ ↦ ⟨fun H x' y' B B' hx hy ↦ ?_,
    fun H x y B B' hx hy ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective x'
    obtain ⟨y, rfl⟩ := e.surjective y'
    rw [e.injective.mem_set_image, e.injective.mem_set_image]
    exact H x y B B' ((N.attachesVia_trans_iff g hA f x B).mpr hx)
      ((N.attachesVia_trans_iff g hA f y B').mpr hy)
  · have := H (e x) (e y) B B' ((N.attachesVia_trans_iff g hA f x B).mp hx)
      ((N.attachesVia_trans_iff g hA f y B').mp hy)
    rwa [e.injective.mem_set_image, e.injective.mem_set_image] at this

end Splits

section TypeOfPicture

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {L : M.Labelling m m}

/-- At a non-trivalent limit, the Type of a member is read off its picture at the 4-valent vertex
`A`: two members with one picture there have one Type (`LocalPicture.exists_split_of_le_three`
and `hasSplitVia_of_hasPictureVia` depend only on the picture; `existsUnique_hasSplitVia`). -/
theorem CompatibleMember.hasSplitVia_of_hasPictureVia_of_hasSplitVia (hM : M.IsFD g)
    (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    {A : V(M₀.graph)} (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val)
    {N₁ N₂ : CompatibleMember L M₀} (hN₁ : N₁.datum.InPStar g M₀) (hN₂ : N₂.datum.InPStar g M₀)
    {f₁ : M₀.Iso N₁.limit} {f₂ : M₀.Iso N₂.limit} {P : LocalPicture M₀ A m}
    (hP₁ : N₁.HasPictureVia f₁ A P) (hP₂ : N₂.HasPictureVia f₂ A P) {s : Fin 3}
    (hs : N₁.HasSplitVia f₁ A {e 0, e s.succ}) : N₂.HasSplitVia f₂ A {e 0, e s.succ} := by
  classical
  have hgN := N₁.genus_limit hM hg hN₁ f₁
  have hg2N : 2 ≤ N₁.datum.graph.genus := by
    have := hN₁.1.2.1
    have := IsFD.two_le_genus hM
    have := hM.2.2
    omega
  have h3 : ∀ k, Multiset.card (P.edgesAt k) + Nat.card {x // P.attach x = k} ≤ 3 := by
    obtain ⟨B, e', hB, he', hBr, her, hl, -, -, -, hatt⟩ := hP₁
    intro k
    rw [← HasPictureVia.ndDegree_eq hgN hB he' hBr her hl hatt k]
    exact ndDegree_le_three_of_card N₁.datum.connected_graph hg2N
      (by rw [hN₁.1.2.1]; exact hN₁.1.2.2.2.2.2.2) _
  obtain ⟨i₀, i₁, hlt, h₀, h₁, hmid, s₀, hs₀⟩ := P.exists_split_of_le_three e h3
  have hsplit : ∀ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit), N.datum.InPStar g M₀ →
      N.HasPictureVia f A P → N.HasSplitVia f A {e 0, e s₀.succ} := fun N f hN hP ↦ by
    have := hasSplitVia_of_hasPictureVia hM hg N hN f P hP i₀ i₁ hlt h₀ h₁ hmid
    rcases hs₀ with hs₀ | hs₀
    · rwa [hs₀] at this
    · rwa [← hasSplitVia_compl_iff, hs₀] at this
  obtain ⟨s₁, -, hu⟩ := existsUnique_hasSplitVia hM h hg hH A hA e N₁ hN₁ f₁
  have : s = s₀ := (hu s hs).trans (hu s₀ (hsplit N₁ f₁ hN₁ hP₁)).symm
  subst this
  exact hsplit N₂ f₂ hN₂ hP₂

end TypeOfPicture

section LoopWall

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d}

/-- The Type of the split `{0, s + 1}` of the four edges at `A` after exchanging `a` and `b`. -/
def typeSwap (a b : Fin 4) (s : Fin 3) : Fin 3 :=
  splitIdx (({0, s.succ} : Finset (Fin 4)).map (Equiv.swap a b).toEmbedding)

/-- The Type that keeps `a` and `b` together is fixed by their exchange. -/
theorem typeSwap_of_splitIdx_eq {a b : Fin 4} (hab : a ≠ b) {s : Fin 3}
    (hs : splitIdx {a, b} = s) : typeSwap a b s = s := by
  revert a b s
  decide

/-- A Type that splits `a` from `b` goes to the other Type that splits them. -/
example : typeSwap 0 1 1 = 2 ∧ typeSwap 0 1 2 = 1 ∧ typeSwap 0 1 0 = 0 := by
  decide

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- A split read through an automorphism `ψ` of `M₀` that fixes `A` and exchanges its edges
`e a` and `e b`: Type `s` becomes Type `typeSwap a b s`. -/
theorem LoopWallInternal.hasSplitVia_trans_typeSwap {L : M.Labelling m m} {A : V(M₀.graph)}
    (e : Fin 4 ≃ M₀.graph.ndEdges A.val) {N' : CompatibleMember L M₀} {f' : M₀.Iso N'.limit}
    {s : Fin 3} (hsp : N'.HasSplitVia f' A {e 0, e s.succ}) (ψ : M₀.Iso M₀)
    (hψA : ψ.graphVertex A.val = A.val) {a b : Fin 4}
    (hψe : ∀ k, ψ.ndEdgesEquiv hψA (e k) = e (Equiv.swap a b k)) :
    N'.HasSplitVia (ψ.trans f') A {e 0, e (typeSwap a b s).succ} := by
  classical
  set π := Equiv.swap a b
  set S : Finset (Fin 4) := {0, s.succ}
  have hcard : (S.map π.toEmbedding).card = 2 := by
    rw [Finset.card_map]
    exact Finset.card_pair (Fin.succ_ne_zero s).symm
  have himg : ψ.ndEdgesEquiv hψA '' (e '' ↑(S.map π.toEmbedding)) = {e 0, e s.succ} := by
    rw [Set.image_image, Finset.coe_map, Set.image_image]
    simp only [hψe, Equiv.coe_toEmbedding, π, Equiv.swap_apply_self]
    rw [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
  change N'.HasSplitVia _ A {e 0, e (splitIdx (S.map π.toEmbedding)).succ}
  rcases image_eq_or_compl_eq_of_card_eq_two e (S.map π.toEmbedding) hcard with hS | hS
  · rw [← hS, CompatibleMember.hasSplitVia_trans_iff ψ hψA, himg]
    exact hsp
  · rw [← hS, CompatibleMember.hasSplitVia_compl_iff,
      CompatibleMember.hasSplitVia_trans_iff ψ hψA, himg]
    exact hsp

/-- The split is carried along a branch: if `(N₁, f₁)` has split Type `s` at `A` and `(N₂, f₂)` is
the same branch, then `(N₂, f₂)` has split Type `s` (same picture, `SameBranchVia.side_picture`). -/
theorem LoopWallInternal.hasSplitVia_of_sameBranchVia {L : M.Labelling m m} {u v : V(T)}
    (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    {A : V(M₀.graph)} (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val)
    {N₁ N₂ : CompatibleMember L M₀} (hN₁ : N₁.datum.InPStar g M₀) (hN₂ : N₂.datum.InPStar g M₀)
    {f₁ : M₀.Iso N₁.limit} {f₂ : M₀.Iso N₂.limit} (hf₁ : CompatibleVia L N₁.labelling f₁)
    (hf₂ : CompatibleVia L N₂.labelling f₂) {s : Fin 3}
    (hsp : N₁.HasSplitVia f₁ A {e 0, e s.succ}) (hb : N₁.SameBranchVia f₁ N₂ f₂) :
    N₂.HasSplitVia f₂ A {e 0, e s.succ} := by
  have hAw : M₀.toDTMorphism.vertexMap A = contractVertex {t.val} u := by
    obtain ⟨A', hA'w, -, -, hB⟩ := h.nontrivalent_vertex huv hM hg hH
    obtain rfl : A = A' := by_contra fun hne ↦ by have := (hB A hne).1; omega
    exact hA'w
  have hndA : ¬ M₀.graph.IsDanglingVertex A.val := fun hd ↦ by
    rw [ndDegree_eq_zero_of_isDanglingVertex hd] at hA
    omega
  obtain ⟨y₀, y₁, hl₀⟩ := N₁.tree.exists_isLink_of_mem_edgeSet N₁.edge.prop
  obtain ⟨P, hPic⟩ := CompatibleMember.exists_hasPictureVia hM hg A hndA N₁ hN₁ f₁
  obtain ⟨-, -, -, hpic⟩ := hb.side_picture hM h huv hg hN₁ hN₂ hf₁ hf₂ ⟨y₀, hl₀.left_mem⟩
    hl₀.inc_left
  exact CompatibleMember.hasSplitVia_of_hasPictureVia_of_hasSplitVia hM h hg hH hA e hN₁ hN₂ hPic
    (hpic A hAw P hPic) hsp

/-- The loop-wall argument for any label-fixing automorphism `ψ` of `M₀` that fixes `A` and
exchanges its edges `e a` and `e b`: each member of Type `s` carries the same labelled datum as a
member of Type `typeSwap a b s`. `DV19.GluingDatum.loopWall_sameBranch` takes `ψ` from
`exists_sheetSwap`; at N-walls it also comes from a member's sheet swap
(PartIII/NWallBranch). -/
theorem LoopWallInternal.sameBranch_typeSwap_of_iso (L : M.Labelling m m) {u v : V(T)}
    (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (A : V(M₀.graph)) (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val)
    {n : ℕ} {N : Fin 3 → Fin n → CompatibleMember L M₀} {f : ∀ s q, M₀.Iso (N s q).limit}
    (hs : IsStarList g L M₀ (fun p : Fin (3 * n) ↦
        N (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
      (fun p ↦ f (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2))
    (hsplit : ∀ s q, (N s q).HasSplitVia (f s q) A {e 0, e s.succ}) (ψ : M₀.Iso M₀)
    (hψl : ψ.xMap ∈ labelAut M₀) (hψA : ψ.graphVertex A.val = A.val) {a b : Fin 4}
    (hψe : ∀ k, ψ.ndEdgesEquiv hψA (e k) = e (Equiv.swap a b k)) :
    ∀ s q, ∃ q', (N s q).SameBranch (N (typeSwap a b s) q') := by
  intro s q
  classical
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have hgM : 2 ≤ M.graph.genus := hM.two_le_genus
  have hAw : M₀.toDTMorphism.vertexMap A = contractVertex {t.val} u := by
    obtain ⟨A', hA'w, -, -, hB⟩ := h.nontrivalent_vertex huv hM hg hH
    obtain rfl : A = A' := by_contra fun hne ↦ by have := (hB A hne).1; omega
    exact hA'w
  have hndA : ¬ M₀.graph.IsDanglingVertex A.val := fun hd ↦ by
    rw [ndDegree_eq_zero_of_isDanglingVertex hd] at hA
    omega
  -- the list, member by member
  have hc : ∀ s q, CompatibleVia L (N s q).labelling (f s q) := fun s q ↦ by
    have := hs.1 (finProdFinEquiv (s, q))
    beta_reduce at this
    rwa [Equiv.symm_apply_apply] at this
  have hfd : ∀ s q, (N s q).datum.IsFD g := fun s q ↦ by
    have key : ∀ x : Fin 3 × Fin n, x = (s, q) → (N x.1 x.2).datum.IsFD g →
        (N s q).datum.IsFD g := by
      rintro _ rfl h'
      exact h'
    exact key _ (Equiv.symm_apply_apply _ _) (hs.2.1 (finProdFinEquiv (s, q)))
  have hP : ∀ s q, (N s q).datum.InPStar g M₀ := fun s q ↦
    InCStar.inPStar ⟨hfd s q, (N s q).edge, (N s q).limit, (N s q).isLimit, ⟨(f s q).symm⟩⟩
  set π := Equiv.swap a b
  -- the member `N s q` read through `ψ ∘ f`
  have hc₁ : CompatibleVia L (N s q).labelling (ψ.trans (f s q)) :=
    CompatibleVia.trans_of_self h hg hgM (compatibleVia_of_xMap_mem_labelAut h hg L hψl) (hc s q)
  have hsp₁ := LoopWallInternal.hasSplitVia_trans_typeSwap e (hsplit s q) ψ hψA hψe
  -- it is a listed branch (completeness), of the Type of its picture
  obtain ⟨p', hb⟩ := hs.2.2.2 (N s q) (ψ.trans (f s q)) hc₁ (hfd s q)
  obtain ⟨⟨s'', q''⟩, rfl⟩ := finProdFinEquiv.surjective p'
  beta_reduce at hb
  rw [Equiv.symm_apply_apply] at hb
  have hsp₂ := LoopWallInternal.hasSplitVia_of_sameBranchVia huv hM h hg hH hA e (hP s'' q'')
    (hP s q) (hc s'' q'') hc₁ (hsplit s'' q'') hb
  obtain ⟨s₁, -, hu⟩ := CompatibleMember.existsUnique_hasSplitVia hM h hg hH A hA e (N s q)
    (hP s q) (ψ.trans (f s q))
  rw [← (hu _ hsp₂).trans (hu _ hsp₁).symm]
  exact ⟨q'', (hb.sameBranch hg ((N s'' q'').genus_limit hM hg (hP s'' q'') (f s'' q''))
    (hc s'' q'') hc₁).symm⟩


/-- S3c (Var26 §5.1): the loop wall. At a non-trivalent limit, with the star list of
`star_nontrivalent` (Types `s`, members `N s q`), suppose two of the four edges at `A`, `e a` and `e
b`, are the sheets `[ℓ, i]`, `[ℓ, j]` of a loop of `H(M₀)` over a leaf edge `ℓ` (the conditions of
`DV19.GluingDatum.exists_sheetSwap`, with `A` over the inner end). Then each member of Type `s`
carries the same labelled datum as a member of Type `typeSwap a b s`: the sheet swap exchanges the
two Types that split the loop, and fixes the Type that keeps it (`typeSwap_of_splitIdx_eq`). The
loop-over-a-leaf-edge data are hypotheses: they follow from
(`DV19.GluingDatum.IsFD.exists_leafEdge_of_isLoopAt`, PartIII/Loops) when the loop of `H(M₀)` is a
loop of `H(M)`; a loop of `H(M₀) = H(M)/h` made from a digon is not treated here. -/
theorem loopWall_sameBranch (L : M.Labelling m m) {u v : V(T)}
    (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (A : V(M₀.graph)) (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val)
    {n : ℕ} {N : Fin 3 → Fin n → CompatibleMember L M₀} {f : ∀ s q, M₀.Iso (N s q).limit}
    (hs : IsStarList g L M₀ (fun p : Fin (3 * n) ↦
        N (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
      (fun p ↦ f (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2))
    (hsplit : ∀ s q, (N s q).HasSplitVia (f s q) A {e 0, e s.succ})
    {ℓ : E(T.contract {t.val})} {c lf : V(T.contract {t.val})}
    (hl : (T.contract {t.val}).IsLink ℓ.val c.val lf.val)
    (hlf : (T.contract {t.val}).degree lf.val = 1) {i j : Fin d}
    (hci : M₀.vertexRel c i j) (hlfi : M₀.vertexRel lf i j)
    (hℓ : ∀ k k', M₀.edgeRel ℓ k k' ↔ M₀.edgeRel ℓ (Equiv.swap i j k) (Equiv.swap i j k'))
    (hch : chain M₀.graph ⟨ℓ, Quotient.mk _ i⟩ = chain M₀.graph ⟨ℓ, Quotient.mk _ j⟩)
    (hAc : A.val = ⟨c, Quotient.mk _ i⟩) {a b : Fin 4}
    (hea : (e a).val.val = ⟨ℓ, Quotient.mk _ i⟩) (heb : (e b).val.val = ⟨ℓ, Quotient.mk _ j⟩) :
    ∀ s q, ∃ q', (N s q).SameBranch (N (typeSwap a b s) q') := by
  -- the sheet swap, and its action on the four edges at `A`
  obtain ⟨ψ, hψl, -, hψi, hψj, hψfix, hψc⟩ := exists_sheetSwap hl hlf hci hlfi hℓ hch
  have hψA : ψ.graphVertex A.val = A.val := by
    rw [hAc]
    exact hψc i
  refine LoopWallInternal.sameBranch_typeSwap_of_iso L huv hM h hg hH A hA e hs hsplit ψ hψl hψA
    (a := a) (b := b) fun k ↦ ?_
  refine Subtype.ext (Subtype.ext ?_)
  rw [Iso.coe_ndEdgesEquiv]
  by_cases hka : k = a
  · subst hka
    rw [Equiv.swap_apply_left, hea, hψi, heb]
  by_cases hkb : k = b
  · subst hkb
    rw [Equiv.swap_apply_right, heb, hψj, hea]
  rw [Equiv.swap_apply_of_ne_of_ne hka hkb]
  refine hψfix _ (fun h' ↦ hka (e.injective (Subtype.ext (Subtype.ext (h'.trans hea.symm)))))
    (fun h' ↦ hkb (e.injective (Subtype.ext (Subtype.ext (h'.trans heb.symm)))))

end LoopWall

section AutXMap

variable {α β : Type*} {T : Graph α β} {d : ℕ}

/-- `Aut X(M)` at the level of edges, for `X = T ∪ G̃`. A pair `(τ, ρ)` of
permutations of `E(T)` and of the edges of the core `G̃` lies in it when it comes from automorphisms
`φ_T` of `T` and `φ_G` of `G̃` that commute with the projection `G̃ → T`, on vertices and on edges,
and keep the indices of vertices and of edges. Equal to `autX M`
(`DV19.GluingDatum.autX_eq_autXMap`). -/
noncomputable def autXMap (M : GluingDatum T d) :
    Subgroup (Equiv.Perm E(T) × Equiv.Perm E(M.graph.deleteDangling)) where
  carrier := {σ | ∃ (φT : T.Iso T) (φG : M.graph.deleteDangling.Iso M.graph.deleteDangling),
    φT.edgeEquiv = σ.1 ∧ φG.edgeEquiv = σ.2 ∧
    (∀ X, (φG.vertexEquiv X).val.1 = φT.vertexEquiv X.val.1) ∧
    (∀ e, (φG.edgeEquiv e).val.1 = φT.edgeEquiv e.val.1) ∧
    (∀ X, M.vertexIndex ⟨(φG.vertexEquiv X).val, M.mem_vertexSet_graph _⟩ =
      M.vertexIndex ⟨X.val, M.mem_vertexSet_graph _⟩) ∧
    ∀ e, M.edgeIndex ⟨(φG.edgeEquiv e).val, M.mem_edgeSet_graph' _⟩ =
      M.edgeIndex ⟨e.val, M.mem_edgeSet_graph' _⟩}
  one_mem' := ⟨Graph.Iso.refl T, Graph.Iso.refl _, Graph.Iso.refl_edgeEquiv T,
    Graph.Iso.refl_edgeEquiv _, fun _ ↦ by simp [Graph.Iso.refl_vertexEquiv],
    fun _ ↦ by simp [Graph.Iso.refl_edgeEquiv], fun _ ↦ by simp [Graph.Iso.refl_vertexEquiv],
    fun _ ↦ by simp [Graph.Iso.refl_edgeEquiv]⟩
  mul_mem' := by
    rintro σ τ ⟨φT, φG, h1, h2, hv, he, hiv, hie⟩ ⟨ψT, ψG, k1, k2, kv, ke, kiv, kie⟩
    refine ⟨ψT.trans φT, ψG.trans φG, ?_, ?_, fun X ↦ ?_, fun e ↦ ?_, fun X ↦ ?_, fun e ↦ ?_⟩
    · rw [Graph.Iso.trans_edgeEquiv, k1, h1]
      rfl
    · rw [Graph.Iso.trans_edgeEquiv, k2, h2]
      rfl
    · rw [Graph.Iso.trans_vertexEquiv, Equiv.trans_apply, hv, kv, Graph.Iso.trans_vertexEquiv,
        Equiv.trans_apply]
    · rw [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply, he, ke, Graph.Iso.trans_edgeEquiv,
        Equiv.trans_apply]
    · rw [Graph.Iso.trans_vertexEquiv, Equiv.trans_apply, hiv, kiv]
    · rw [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply, hie, kie]
  inv_mem' := by
    rintro σ ⟨φT, φG, h1, h2, hv, he, hiv, hie⟩
    refine ⟨φT.symm, φG.symm, ?_, ?_, fun X ↦ ?_, fun e ↦ ?_, fun X ↦ ?_, fun e ↦ ?_⟩
    · rw [Graph.Iso.symm_edgeEquiv, h1]
      rfl
    · rw [Graph.Iso.symm_edgeEquiv, h2]
      rfl
    · have := hv (φG.symm.vertexEquiv X)
      rw [Graph.Iso.symm_vertexEquiv, Equiv.apply_symm_apply] at this
      rw [Graph.Iso.symm_vertexEquiv, Graph.Iso.symm_vertexEquiv, this, Equiv.symm_apply_apply]
    · have := he (φG.symm.edgeEquiv e)
      rw [Graph.Iso.symm_edgeEquiv, Equiv.apply_symm_apply] at this
      rw [Graph.Iso.symm_edgeEquiv, Graph.Iso.symm_edgeEquiv, this, Equiv.symm_apply_apply]
    · have := hiv (φG.symm.vertexEquiv X)
      rw [Graph.Iso.symm_vertexEquiv, Equiv.apply_symm_apply] at this
      rw [Graph.Iso.symm_vertexEquiv, ← this]
    · have := hie (φG.symm.edgeEquiv e)
      rw [Graph.Iso.symm_edgeEquiv, Equiv.apply_symm_apply] at this
      rw [Graph.Iso.symm_edgeEquiv, ← this]

theorem mem_autXMap {M : GluingDatum T d}
    {σ : Equiv.Perm E(T) × Equiv.Perm E(M.graph.deleteDangling)} :
    σ ∈ autXMap M ↔ ∃ (φT : T.Iso T) (φG : M.graph.deleteDangling.Iso M.graph.deleteDangling),
      φT.edgeEquiv = σ.1 ∧ φG.edgeEquiv = σ.2 ∧
      (∀ X, (φG.vertexEquiv X).val.1 = φT.vertexEquiv X.val.1) ∧
      (∀ e, (φG.edgeEquiv e).val.1 = φT.edgeEquiv e.val.1) ∧
      (∀ X, M.vertexIndex ⟨(φG.vertexEquiv X).val, M.mem_vertexSet_graph _⟩ =
        M.vertexIndex ⟨X.val, M.mem_vertexSet_graph _⟩) ∧
      ∀ e, M.edgeIndex ⟨(φG.edgeEquiv e).val, M.mem_edgeSet_graph' _⟩ =
        M.edgeIndex ⟨e.val, M.mem_edgeSet_graph' _⟩ :=
  Iff.rfl

/-- S4a, `⊆`: the X-map of a self-isomorphism comes from automorphisms of `T` and of `G̃` that
commute with the projection and keep the indices (`vertexIndex_toGraphIso`,
`edgeIndex_toGraphIso`). -/
theorem autX_le_autXMap (M : GluingDatum T d) : autX M ≤ autXMap M := by
  rintro _ ⟨f, rfl⟩
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have : Finite V(M.graph) := by rw [vertexSet_graph]; infer_instance
  set φG := f.toGraphIso.deleteDangling M.connected_graph
  refine mem_autXMap.mpr ⟨f.tree, φG, rfl, Equiv.ext fun e ↦ Subtype.ext ?_, fun X ↦ rfl,
    fun e ↦ rfl,
    fun X ↦ ?_, fun e ↦ ?_⟩
  · rw [Graph.Iso.deleteDangling_edgeEquiv, Iso.toGraphIso_edgeEquiv_apply]
    rfl
  · exact f.vertexIndex_toGraphIso ⟨X.val, M.mem_vertexSet_graph _⟩
  · exact f.edgeIndex_toGraphIso ⟨e.val, M.mem_edgeSet_graph' _⟩

/-- A permutation of `Fin n` that carries one labelling `a` of the sheets to another `b`, when
every label `some c` is used equally often (the label `none` then is too). Built fibre by fibre
(`Equiv.ofFiberEquiv`). -/
theorem exists_perm_of_fiber_card {γ : Type*} [Finite γ] {n : ℕ} (a b : Fin n → Option γ)
    (h : ∀ c : γ, Nat.card {j // a j = some c} = Nat.card {k // b k = some c}) :
    ∃ ρ : Equiv.Perm (Fin n), ∀ j, b (ρ j) = a j := by
  classical
  have : Fintype γ := Fintype.ofFinite γ
  have htot : ∀ f : Fin n → Option γ, n = Fintype.card {j // f j = none} +
      ∑ c : γ, Fintype.card {j // f j = some c} := fun f ↦ by
    rw [← Fintype.sum_option (fun c ↦ Fintype.card {j // f j = c}), ← Fintype.card_sigma,
      Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_fin]
  have hsome : ∀ c : γ, Fintype.card {j // a j = some c} = Fintype.card {k // b k = some c} :=
    fun c ↦ by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, h c]
  have hnone : Fintype.card {j // a j = none} = Fintype.card {k // b k = none} := by
    have h1 := htot a
    have h2 := htot b
    simp only [hsome] at h1
    omega
  have hall : ∀ c : Option γ, Nonempty ({j // a j = c} ≃ {k // b k = c}) := by
    rintro (_ | c)
    · exact Fintype.card_eq.mp hnone
    · exact Fintype.card_eq.mp (hsome c)
  exact ⟨Equiv.ofFiberEquiv fun c ↦ (hall c).some, fun j ↦ Equiv.ofFiberEquiv_map _ j⟩

/-- S4a, the vertex permutations: an automorphism `φ_G` of the core over `φ_T`, keeping vertex
indices, is matched at each vertex `x` of `T` by a permutation `ρ` of the sheets. A core sheet `j`
goes into the class of the image of `[x, j]`, and dangling sheets go to dangling sheets. The
classes over `x` and over `φ_T(x)` correspond with equal sizes (the indices), so
`exists_perm_of_fiber_card` applies. -/
theorem exists_vertexPerm_of_autXMap {M : GluingDatum T d} (φT : T.Iso T)
    (φG : M.graph.deleteDangling.Iso M.graph.deleteDangling)
    (hv : ∀ X, (φG.vertexEquiv X).val.1 = φT.vertexEquiv X.val.1)
    (hiv : ∀ X, M.vertexIndex ⟨(φG.vertexEquiv X).val, M.mem_vertexSet_graph _⟩ =
      M.vertexIndex ⟨X.val, M.mem_vertexSet_graph _⟩) (x : V(T)) :
    ∃ ρ : Equiv.Perm (Fin d), ∀ j,
      (M.graph.IsDanglingVertex ⟨φT.vertexEquiv x, Quotient.mk _ (ρ j)⟩ ↔
        M.graph.IsDanglingVertex ⟨x, Quotient.mk _ j⟩) ∧
      ∀ hj : (⟨x, Quotient.mk _ j⟩ : Σ v : V(T), Quotient (M.vertexRel v)) ∈
          V(M.graph.deleteDangling),
        (φG.vertexEquiv ⟨_, hj⟩).val = ⟨φT.vertexEquiv x, Quotient.mk _ (ρ j)⟩ := by
  classical
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have hmemD : ∀ Y : Σ v : V(T), Quotient (M.vertexRel v),
      Y ∈ V(M.graph.deleteDangling) ↔ ¬ M.graph.IsDanglingVertex Y := fun Y ↦ by
    rw [vertexSet_deleteDangling]
    simp
  -- the class over `φ_T(x)` of the image of a core vertex over `x`
  have hcls : ∀ X : V(M.graph.deleteDangling), X.val.1 = x →
      ∃ c : Quotient (M.vertexRel (φT.vertexEquiv x)),
        (φG.vertexEquiv X).val = ⟨φT.vertexEquiv x, c⟩ := by
    intro X hX
    have h1 := hv X
    rw [hX] at h1
    generalize φG.vertexEquiv X = Y at h1 ⊢
    obtain ⟨⟨y, c⟩, hY⟩ := Y
    dsimp only at h1
    subst h1
    exact ⟨c, rfl⟩
  choose cls hcls using hcls
  let a : Fin d → Option (Quotient (M.vertexRel (φT.vertexEquiv x))) := fun j ↦
    if hj : (⟨x, Quotient.mk _ j⟩ : Σ v : V(T), Quotient (M.vertexRel v)) ∈
      V(M.graph.deleteDangling) then some (cls ⟨_, hj⟩ rfl) else none
  let b : Fin d → Option (Quotient (M.vertexRel (φT.vertexEquiv x))) := fun k ↦
    if (⟨φT.vertexEquiv x, Quotient.mk _ k⟩ : Σ v : V(T), Quotient (M.vertexRel v)) ∈
      V(M.graph.deleteDangling) then some (Quotient.mk _ k) else none
  -- `a j = some c` exactly when the image of `[x, j]` is `[φ_T(x), c]`
  have ha : ∀ j c, a j = some c ↔ ∃ hj : (⟨x, Quotient.mk _ j⟩ :
      Σ v : V(T), Quotient (M.vertexRel v)) ∈ V(M.graph.deleteDangling),
        (φG.vertexEquiv ⟨_, hj⟩).val = ⟨φT.vertexEquiv x, c⟩ := by
    intro j c
    simp only [a]
    split_ifs with hj
    · rw [Option.some_inj]
      constructor
      · intro h'
        exact ⟨hj, by rw [hcls ⟨_, hj⟩ rfl, h']⟩
      · rintro ⟨hj', h'⟩
        rw [hcls ⟨_, hj'⟩ rfl] at h'
        exact eq_of_heq (Sigma.mk.inj_iff.mp h').2
    · exact ⟨fun h' ↦ absurd h' (by simp), fun ⟨hj', _⟩ ↦ absurd hj' hj⟩
  have hb : ∀ k c, b k = some c ↔
      (⟨φT.vertexEquiv x, c⟩ : Σ v : V(T), Quotient (M.vertexRel v)) ∈
        V(M.graph.deleteDangling) ∧ Quotient.mk _ k = c := by
    intro k c
    simp only [b]
    split_ifs with hk
    · rw [Option.some_inj]
      exact ⟨fun h' ↦ ⟨h' ▸ hk, h'⟩, fun h' ↦ h'.2⟩
    · exact ⟨fun h' ↦ absurd h' (by simp), fun ⟨hc, hkc⟩ ↦ absurd (hkc ▸ hc) hk⟩
  have hfib : ∀ c, Nat.card {j // a j = some c} = Nat.card {k // b k = some c} := by
    intro c
    by_cases hc : (⟨φT.vertexEquiv x, c⟩ : Σ v : V(T), Quotient (M.vertexRel v)) ∈
        V(M.graph.deleteDangling)
    · -- a core class: its preimage is a core class over `x` of the same size
      set Y := φG.vertexEquiv.symm ⟨_, hc⟩ with hYdef
      have hY : φG.vertexEquiv Y = ⟨_, hc⟩ := Equiv.apply_symm_apply _ _
      have hY1 : Y.val.1 = x := φT.vertexEquiv.injective (by rw [← hv Y, hY])
      have key : ∀ Z : Σ v : V(T), Quotient (M.vertexRel v), Z.1 = x → ∃ C, Z = ⟨x, C⟩ := by
        rintro ⟨z, C⟩ rfl
        exact ⟨C, rfl⟩
      obtain ⟨C, hC⟩ := key Y.val hY1
      have hL : ∀ j, a j = some c ↔ Quotient.mk (M.vertexRel x) j = C := by
        intro j
        rw [ha]
        constructor
        · rintro ⟨hj, h'⟩
          have h2 : φG.vertexEquiv ⟨_, hj⟩ = φG.vertexEquiv Y := by
            rw [hY]
            exact Subtype.ext h'
          have h3 := congrArg Subtype.val (φG.vertexEquiv.injective h2)
          rw [hC] at h3
          exact eq_of_heq (Sigma.mk.inj_iff.mp h3).2
        · intro h'
          have hj : (⟨x, Quotient.mk _ j⟩ : Σ v : V(T), Quotient (M.vertexRel v)) ∈
              V(M.graph.deleteDangling) := by
            rw [h', ← hC]
            exact Y.prop
          refine ⟨hj, ?_⟩
          have : (⟨⟨x, Quotient.mk _ j⟩, hj⟩ : V(M.graph.deleteDangling)) = Y :=
            Subtype.ext (show (⟨x, Quotient.mk _ j⟩ : Σ v : V(T), Quotient (M.vertexRel v)) =
              Y.val by rw [hC, h'])
          rw [this, hY]
      have hR : ∀ k, b k = some c ↔ Quotient.mk (M.vertexRel (φT.vertexEquiv x)) k = c :=
        fun k ↦ by
          rw [hb]
          exact ⟨And.right, fun h' ↦ ⟨hc, h'⟩⟩
      have hiY := hiv Y
      rw [hY, hC] at hiY
      rw [Nat.card_congr (Equiv.subtypeEquivRight hL), Nat.card_congr (Equiv.subtypeEquivRight hR)]
      change Nat.card ↥{j | Quotient.mk (M.vertexRel x) j = C} =
        Nat.card ↥{k | Quotient.mk (M.vertexRel (φT.vertexEquiv x)) k = c}
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      exact hiY.symm
    · -- not a core class: both fibres are empty
      have e1 : IsEmpty {j // a j = some c} := ⟨fun ⟨j, hj⟩ ↦ by
        obtain ⟨hj', h'⟩ := (ha j c).mp hj
        exact hc (h' ▸ (φG.vertexEquiv ⟨_, hj'⟩).prop)⟩
      have e2 : IsEmpty {k // b k = some c} := ⟨fun ⟨k, hk⟩ ↦ hc ((hb k c).mp hk).1⟩
      rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]
  obtain ⟨ρ, hρ⟩ := exists_perm_of_fiber_card a b hfib
  · refine ⟨ρ, fun j ↦ ⟨?_, fun hj ↦ ?_⟩⟩
    · rw [← not_iff_not, ← hmemD, ← hmemD]
      constructor
      · intro hk
        by_contra hj
        have h1 : b (ρ j) = some (Quotient.mk _ (ρ j)) := (hb _ _).mpr ⟨hk, rfl⟩
        rw [hρ j] at h1
        simp only [a, hj, ↓reduceDIte] at h1
        exact absurd h1 (by simp)
      · intro hj
        obtain ⟨hc, -⟩ := (hb _ _).mp ((hρ j).trans ((ha j _).mpr ⟨hj, hcls ⟨_, hj⟩ rfl⟩))
        have := (φG.vertexEquiv ⟨_, hj⟩).prop
        rw [hcls ⟨_, hj⟩ rfl] at this
        obtain ⟨-, hkc⟩ := (hb _ _).mp ((hρ j).trans ((ha j _).mpr ⟨hj, hcls ⟨_, hj⟩ rfl⟩))
        rw [← hkc] at this
        exact this
    · obtain ⟨-, hkc⟩ := (hb _ _).mp ((hρ j).trans ((ha j _).mpr ⟨hj, hcls ⟨_, hj⟩ rfl⟩))
      rw [hcls ⟨_, hj⟩ rfl, hkc]

/-- S4a, the edge permutations: an automorphism `φ_G` of the core over `φ_T`, keeping edge
indices, is matched at each edge `x` of `T` by a permutation `ρ` of the sheets. A core sheet `j`
goes into the class of the image of `[x, j]`, and dangling sheets go to dangling sheets. The
classes over `x` and over `φ_T(x)` correspond with equal sizes (the indices), so
`exists_perm_of_fiber_card` applies. -/
theorem exists_edgePerm_of_autXMap {M : GluingDatum T d} (φT : T.Iso T)
    (φG : M.graph.deleteDangling.Iso M.graph.deleteDangling)
    (he : ∀ X, (φG.edgeEquiv X).val.1 = φT.edgeEquiv X.val.1)
    (hie : ∀ X, M.edgeIndex ⟨(φG.edgeEquiv X).val, M.mem_edgeSet_graph' _⟩ =
      M.edgeIndex ⟨X.val, M.mem_edgeSet_graph' _⟩) (x : E(T)) :
    ∃ ρ : Equiv.Perm (Fin d), ∀ j,
      (M.graph.IsDanglingEdge ⟨φT.edgeEquiv x, Quotient.mk _ (ρ j)⟩ ↔
        M.graph.IsDanglingEdge ⟨x, Quotient.mk _ j⟩) ∧
      ∀ hj : (⟨x, Quotient.mk _ j⟩ : Σ v : E(T), Quotient (M.edgeRel v)) ∈
          E(M.graph.deleteDangling),
        (φG.edgeEquiv ⟨_, hj⟩).val = ⟨φT.edgeEquiv x, Quotient.mk _ (ρ j)⟩ := by
  classical
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have hmemD : ∀ Y : Σ v : E(T), Quotient (M.edgeRel v),
      Y ∈ E(M.graph.deleteDangling) ↔ ¬ M.graph.IsDanglingEdge Y := fun Y ↦ by
    rw [edgeSet_deleteDangling]
    simp
  -- the class over `φ_T(x)` of the image of a core vertex over `x`
  have hcls : ∀ X : E(M.graph.deleteDangling), X.val.1 = x →
      ∃ c : Quotient (M.edgeRel (φT.edgeEquiv x)),
        (φG.edgeEquiv X).val = ⟨φT.edgeEquiv x, c⟩ := by
    intro X hX
    have h1 := he X
    rw [hX] at h1
    generalize φG.edgeEquiv X = Y at h1 ⊢
    obtain ⟨⟨y, c⟩, hY⟩ := Y
    dsimp only at h1
    subst h1
    exact ⟨c, rfl⟩
  choose cls hcls using hcls
  let a : Fin d → Option (Quotient (M.edgeRel (φT.edgeEquiv x))) := fun j ↦
    if hj : (⟨x, Quotient.mk _ j⟩ : Σ v : E(T), Quotient (M.edgeRel v)) ∈
      E(M.graph.deleteDangling) then some (cls ⟨_, hj⟩ rfl) else none
  let b : Fin d → Option (Quotient (M.edgeRel (φT.edgeEquiv x))) := fun k ↦
    if (⟨φT.edgeEquiv x, Quotient.mk _ k⟩ : Σ v : E(T), Quotient (M.edgeRel v)) ∈
      E(M.graph.deleteDangling) then some (Quotient.mk _ k) else none
  -- `a j = some c` exactly when the image of `[x, j]` is `[φ_T(x), c]`
  have ha : ∀ j c, a j = some c ↔ ∃ hj : (⟨x, Quotient.mk _ j⟩ :
      Σ v : E(T), Quotient (M.edgeRel v)) ∈ E(M.graph.deleteDangling),
        (φG.edgeEquiv ⟨_, hj⟩).val = ⟨φT.edgeEquiv x, c⟩ := by
    intro j c
    simp only [a]
    split_ifs with hj
    · rw [Option.some_inj]
      constructor
      · intro h'
        exact ⟨hj, by rw [hcls ⟨_, hj⟩ rfl, h']⟩
      · rintro ⟨hj', h'⟩
        rw [hcls ⟨_, hj'⟩ rfl] at h'
        exact eq_of_heq (Sigma.mk.inj_iff.mp h').2
    · exact ⟨fun h' ↦ absurd h' (by simp), fun ⟨hj', _⟩ ↦ absurd hj' hj⟩
  have hb : ∀ k c, b k = some c ↔
      (⟨φT.edgeEquiv x, c⟩ : Σ v : E(T), Quotient (M.edgeRel v)) ∈
        E(M.graph.deleteDangling) ∧ Quotient.mk _ k = c := by
    intro k c
    simp only [b]
    split_ifs with hk
    · rw [Option.some_inj]
      exact ⟨fun h' ↦ ⟨h' ▸ hk, h'⟩, fun h' ↦ h'.2⟩
    · exact ⟨fun h' ↦ absurd h' (by simp), fun ⟨hc, hkc⟩ ↦ absurd (hkc ▸ hc) hk⟩
  have hfib : ∀ c, Nat.card {j // a j = some c} = Nat.card {k // b k = some c} := by
    intro c
    by_cases hc : (⟨φT.edgeEquiv x, c⟩ : Σ v : E(T), Quotient (M.edgeRel v)) ∈
        E(M.graph.deleteDangling)
    · -- a core class: its preimage is a core class over `x` of the same size
      set Y := φG.edgeEquiv.symm ⟨_, hc⟩ with hYdef
      have hY : φG.edgeEquiv Y = ⟨_, hc⟩ := Equiv.apply_symm_apply _ _
      have hY1 : Y.val.1 = x := φT.edgeEquiv.injective (by rw [← he Y, hY])
      have key : ∀ Z : Σ v : E(T), Quotient (M.edgeRel v), Z.1 = x → ∃ C, Z = ⟨x, C⟩ := by
        rintro ⟨z, C⟩ rfl
        exact ⟨C, rfl⟩
      obtain ⟨C, hC⟩ := key Y.val hY1
      have hL : ∀ j, a j = some c ↔ Quotient.mk (M.edgeRel x) j = C := by
        intro j
        rw [ha]
        constructor
        · rintro ⟨hj, h'⟩
          have h2 : φG.edgeEquiv ⟨_, hj⟩ = φG.edgeEquiv Y := by
            rw [hY]
            exact Subtype.ext h'
          have h3 := congrArg Subtype.val (φG.edgeEquiv.injective h2)
          rw [hC] at h3
          exact eq_of_heq (Sigma.mk.inj_iff.mp h3).2
        · intro h'
          have hj : (⟨x, Quotient.mk _ j⟩ : Σ v : E(T), Quotient (M.edgeRel v)) ∈
              E(M.graph.deleteDangling) := by
            rw [h', ← hC]
            exact Y.prop
          refine ⟨hj, ?_⟩
          have : (⟨⟨x, Quotient.mk _ j⟩, hj⟩ : E(M.graph.deleteDangling)) = Y :=
            Subtype.ext (show (⟨x, Quotient.mk _ j⟩ : Σ v : E(T), Quotient (M.edgeRel v)) =
              Y.val by rw [hC, h'])
          rw [this, hY]
      have hR : ∀ k, b k = some c ↔ Quotient.mk (M.edgeRel (φT.edgeEquiv x)) k = c :=
        fun k ↦ by
          rw [hb]
          exact ⟨And.right, fun h' ↦ ⟨hc, h'⟩⟩
      have hiY := hie Y
      rw [hY, hC] at hiY
      rw [Nat.card_congr (Equiv.subtypeEquivRight hL), Nat.card_congr (Equiv.subtypeEquivRight hR)]
      change Nat.card ↥{j | Quotient.mk (M.edgeRel x) j = C} =
        Nat.card ↥{k | Quotient.mk (M.edgeRel (φT.edgeEquiv x)) k = c}
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      exact hiY.symm
    · -- not a core class: both fibres are empty
      have e1 : IsEmpty {j // a j = some c} := ⟨fun ⟨j, hj⟩ ↦ by
        obtain ⟨hj', h'⟩ := (ha j c).mp hj
        exact hc (h' ▸ (φG.edgeEquiv ⟨_, hj'⟩).prop)⟩
      have e2 : IsEmpty {k // b k = some c} := ⟨fun ⟨k, hk⟩ ↦ hc ((hb k c).mp hk).1⟩
      rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]
  obtain ⟨ρ, hρ⟩ := exists_perm_of_fiber_card a b hfib
  · refine ⟨ρ, fun j ↦ ⟨?_, fun hj ↦ ?_⟩⟩
    · rw [← not_iff_not, ← hmemD, ← hmemD]
      constructor
      · intro hk
        by_contra hj
        have h1 : b (ρ j) = some (Quotient.mk _ (ρ j)) := (hb _ _).mpr ⟨hk, rfl⟩
        rw [hρ j] at h1
        simp only [a, hj, ↓reduceDIte] at h1
        exact absurd h1 (by simp)
      · intro hj
        obtain ⟨hc, -⟩ := (hb _ _).mp ((hρ j).trans ((ha j _).mpr ⟨hj, hcls ⟨_, hj⟩ rfl⟩))
        have := (φG.edgeEquiv ⟨_, hj⟩).prop
        rw [hcls ⟨_, hj⟩ rfl] at this
        obtain ⟨-, hkc⟩ := (hb _ _).mp ((hρ j).trans ((ha j _).mpr ⟨hj, hcls ⟨_, hj⟩ rfl⟩))
        rw [← hkc] at this
        exact this
    · obtain ⟨-, hkc⟩ := (hb _ _).mp ((hρ j).trans ((ha j _).mpr ⟨hj, hcls ⟨_, hj⟩ rfl⟩))
      rw [hcls ⟨_, hj⟩ rfl, hkc]

/-- S4a, `⊇`: every X-automorphism `(φ_T, φ_G)` (commuting with the projection, keeping indices)
is the X-map of a self-isomorphism of `M`. Pull `M` back along `φ_T` (`GluingDatum.comap`, with
`comapIso` over `φ_T`). The permutations `ρ` matching `φ_G` cell by cell
(`exists_vertexPerm_of_autXMap`, `exists_edgePerm_of_autXMap`) satisfy the hypotheses of
`exists_iso_of_core` over the identity: classes go to classes, incidences are kept (`φ_G` is a
graph isomorphism), and at a core vertex the numbers of dangling sheets over an edge agree. These
are the class size minus the core sheets over the edge, which `ρ_t` matches; this is a count of
sheets, so no dangling-no-glue is used here, as `exists_iso_of_core` uses it. That isomorphism
is `ρ` on the core sheets, so composed with `comapIso` its X-map is `(φ_T, φ_G)`. -/
theorem autXMap_le_autX [T.Loopless] (M : GluingDatum T d)
    (hdng : M.toDTMorphism.DanglingNoGlue)
    (hc : ∃ (x : V(T)) (i : Fin d), ¬ M.graph.IsDanglingVertex ⟨x, Quotient.mk _ i⟩) :
    autXMap M ≤ autX M := by
  classical
  intro σ hσ
  obtain ⟨φT, φG, h1, h2, hv, he, hiv, hie⟩ := mem_autXMap.mp hσ
  choose ρv hρv using exists_vertexPerm_of_autXMap φT φG hv hiv
  choose ρe hρe using exists_edgePerm_of_autXMap φT φG he hie
  set M' := M.comap φT M.isTree with hM'
  let κ : M'.Iso M := M.comapIso φT M.isTree
  have hdv' : ∀ x k, M'.graph.IsDanglingVertex ⟨x, Quotient.mk _ k⟩ ↔
      M.graph.IsDanglingVertex ⟨φT.vertexEquiv x, Quotient.mk _ k⟩ := fun x k ↦
    (κ.isDanglingVertex_mk_iff x k).symm
  have hde' : ∀ t k, M'.graph.IsDanglingEdge ⟨t, Quotient.mk _ k⟩ ↔
      M.graph.IsDanglingEdge ⟨φT.edgeEquiv t, Quotient.mk _ k⟩ := fun t k ↦
    (κ.isDanglingEdge_mk_iff t k).symm
  have hdng' : M'.toDTMorphism.DanglingNoGlue := κ.symm.danglingNoGlue hdng
  have hVD : ∀ (x : V(T)) (i : Fin d), ¬ M.graph.IsDanglingVertex ⟨x, Quotient.mk _ i⟩ →
      (⟨x, Quotient.mk _ i⟩ : Σ v : V(T), Quotient (M.vertexRel v)) ∈
        V(M.graph.deleteDangling) := fun x i hi ↦ by
    rw [vertexSet_deleteDangling]
    exact ⟨M.mem_vertexSet_graph _, hi⟩
  have hED : ∀ (t : E(T)) (j : Fin d), ¬ M.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩ →
      (⟨t, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
        E(M.graph.deleteDangling) := fun t j hj ↦ by
    rw [edgeSet_deleteDangling]
    exact ⟨M.mem_edgeSet_graph' _, hj⟩
  -- classes go to classes
  have h2v : ∀ x i j, ¬ M.graph.IsDanglingVertex ⟨x, Quotient.mk _ i⟩ →
      (M.vertexRel (φT.vertexEquiv x) (ρv x i) (ρv x j) ↔ M.vertexRel x i j) := by
    intro x i j hi
    constructor
    · intro hr
      have hj : ¬ M.graph.IsDanglingVertex ⟨x, Quotient.mk _ j⟩ := fun hd ↦ hi ((hρv x i).1.mp
        ((isDanglingVertex_mk_iff_of_vertexRel M hr).mpr ((hρv x j).1.mpr hd)))
      have : φG.vertexEquiv ⟨_, hVD x i hi⟩ = φG.vertexEquiv ⟨_, hVD x j hj⟩ := Subtype.ext (by
        rw [(hρv x i).2, (hρv x j).2, Quotient.sound hr])
      have h3 := congrArg Subtype.val (φG.vertexEquiv.injective this)
      exact Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp h3).2)
    · intro hr
      have hj : ¬ M.graph.IsDanglingVertex ⟨x, Quotient.mk _ j⟩ := by
        rwa [← Quotient.sound hr]
      have hXY : (⟨_, hVD x i hi⟩ : V(M.graph.deleteDangling)) = ⟨_, hVD x j hj⟩ :=
        Subtype.ext (show (⟨x, Quotient.mk _ i⟩ : Σ v : V(T), Quotient (M.vertexRel v)) =
          ⟨x, Quotient.mk _ j⟩ by rw [Quotient.sound hr])
      have e := congrArg (fun X ↦ (φG.vertexEquiv X).val) hXY
      rw [(hρv x i).2, (hρv x j).2] at e
      exact Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp e).2)
  have h2e : ∀ t i j, ¬ M.graph.IsDanglingEdge ⟨t, Quotient.mk _ i⟩ →
      (M.edgeRel (φT.edgeEquiv t) (ρe t i) (ρe t j) ↔ M.edgeRel t i j) := by
    intro t i j hi
    constructor
    · intro hr
      have hj : ¬ M.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩ := fun hd ↦ hi ((hρe t i).1.mp
        ((isDanglingEdge_mk_iff_of_edgeRel M hr).mpr ((hρe t j).1.mpr hd)))
      have : φG.edgeEquiv ⟨_, hED t i hi⟩ = φG.edgeEquiv ⟨_, hED t j hj⟩ := Subtype.ext (by
        rw [(hρe t i).2, (hρe t j).2, Quotient.sound hr])
      have h3 := congrArg Subtype.val (φG.edgeEquiv.injective this)
      exact Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp h3).2)
    · intro hr
      have hj : ¬ M.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩ := by
        rwa [← Quotient.sound hr]
      have hXY : (⟨_, hED t i hi⟩ : E(M.graph.deleteDangling)) = ⟨_, hED t j hj⟩ :=
        Subtype.ext (show (⟨t, Quotient.mk _ i⟩ : Σ s : E(T), Quotient (M.edgeRel s)) =
          ⟨t, Quotient.mk _ j⟩ by rw [Quotient.sound hr])
      have e := congrArg (fun X ↦ (φG.edgeEquiv X).val) hXY
      rw [(hρe t i).2, (hρe t j).2] at e
      exact Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp e).2)
  -- incidences are kept
  have h3 : ∀ v t, T.Inc t.val v.val → ∀ j, ¬ M.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩ →
      M.vertexRel (φT.vertexEquiv v) (ρv v j) (ρe t j) := by
    intro v t hvt j hj
    have hvj : ¬ M.graph.IsDanglingVertex ⟨v, Quotient.mk _ j⟩ := fun hd ↦
      hj (M.isDanglingEdge_of_isDanglingVertex hvt hd)
    have hinc : M.graph.deleteDangling.Inc (⟨t, Quotient.mk _ j⟩ :
        Σ s : E(T), Quotient (M.edgeRel s)) ⟨v, Quotient.mk _ j⟩ :=
      deleteDangling_inc_iff.mpr ⟨M.graph_inc.mpr ⟨hvt, j, rfl, rfl⟩, hj⟩
    have hinc' := (φG.map_inc_iff ⟨_, hED t j hj⟩ ⟨_, hVD v j hvj⟩).mpr hinc
    rw [(hρe t j).2, (hρv v j).2] at hinc'
    obtain ⟨hT', k, hk1, hk2⟩ := M.graph_inc.mp (deleteDangling_inc_iff.mp hinc').1
    exact (M.vertexRel _).iseqv.trans (Quotient.exact hk2.symm)
      (M.refinement _ _ hT' (Quotient.exact hk1))
  -- the dangling sheets over an edge at a core vertex: class size minus core sheets
  have h4 : ∀ v t, T.Inc t.val v.val → ∀ i, ¬ M.graph.IsDanglingVertex ⟨v, Quotient.mk _ i⟩ →
      {k | M.vertexRel v i k ∧ M.graph.IsDanglingEdge ⟨t, Quotient.mk _ k⟩}.ncard =
        {k | M'.vertexRel v (ρv v i) k ∧ M'.graph.IsDanglingEdge ⟨t, Quotient.mk _ k⟩}.ncard := by
    intro v t hvt i hi
    have hφT : T.Inc (φT.edgeEquiv t).val (φT.vertexEquiv v).val := (φT.map_inc_iff t v).mpr hvt
    set A := {k | M.vertexRel v i k}
    set B := {k | M.vertexRel v i k ∧ ¬ M.graph.IsDanglingEdge ⟨t, Quotient.mk _ k⟩}
    set A' := {k | M.vertexRel (φT.vertexEquiv v) (ρv v i) k}
    set B' := {k | M.vertexRel (φT.vertexEquiv v) (ρv v i) k ∧
      ¬ M.graph.IsDanglingEdge ⟨φT.edgeEquiv t, Quotient.mk _ k⟩}
    have hL : {k | M.vertexRel v i k ∧ M.graph.IsDanglingEdge ⟨t, Quotient.mk _ k⟩} = A \ B := by
      ext k
      simp only [A, B, Set.mem_sdiff, Set.mem_ofPred_eq]
      tauto
    have hR : {k | M'.vertexRel v (ρv v i) k ∧ M'.graph.IsDanglingEdge ⟨t, Quotient.mk _ k⟩} =
        A' \ B' := by
      ext k
      simp only [A', B', Set.mem_sdiff, Set.mem_ofPred_eq, hde']
      exact ⟨fun ⟨h, h'⟩ ↦ ⟨h, fun ⟨_, h''⟩ ↦ h'' h'⟩, fun ⟨h, h'⟩ ↦ ⟨h, by tauto⟩⟩
    have hA : A.ncard = A'.ncard := by
      have := hiv ⟨_, hVD v i hi⟩
      rw [(hρv v i).2] at this
      have e1 : A = {k | Quotient.mk (M.vertexRel v) k = Quotient.mk _ i} := by
        ext k
        exact ⟨fun h ↦ Quotient.sound ((M.vertexRel v).iseqv.symm h),
          fun h ↦ (M.vertexRel v).iseqv.symm (Quotient.exact h)⟩
      have e2 : A' = {k | Quotient.mk (M.vertexRel (φT.vertexEquiv v)) k =
          Quotient.mk _ (ρv v i)} := by
        ext k
        exact ⟨fun h ↦ Quotient.sound ((M.vertexRel _).iseqv.symm h),
          fun h ↦ (M.vertexRel _).iseqv.symm (Quotient.exact h)⟩
      rw [e1, e2]
      exact this.symm
    have hB : B' = ρe t '' B := by
      ext k'
      constructor
      · rintro ⟨hk', hnd'⟩
        refine ⟨(ρe t).symm k', ?_, Equiv.apply_symm_apply _ _⟩
        have hnd : ¬ M.graph.IsDanglingEdge ⟨t, Quotient.mk _ ((ρe t).symm k')⟩ := by
          rw [← (hρe t _).1, Equiv.apply_symm_apply]
          exact hnd'
        refine ⟨?_, hnd⟩
        have h3' := h3 v t hvt _ hnd
        rw [Equiv.apply_symm_apply] at h3'
        exact (h2v v i _ hi).mp ((M.vertexRel _).iseqv.trans hk'
          ((M.vertexRel _).iseqv.symm h3'))
      · rintro ⟨k, ⟨hk, hnd⟩, rfl⟩
        refine ⟨?_, fun hd ↦ hnd ((hρe t k).1.mp hd)⟩
        exact (M.vertexRel _).iseqv.trans ((h2v v i k hi).mpr hk) (h3 v t hvt k hnd)
    have hBA : B ⊆ A := fun k hk ↦ hk.1
    have hBA' : B' ⊆ A' := fun k hk ↦ hk.1
    rw [hL, hR, Set.ncard_sdiff hBA (Set.toFinite _), Set.ncard_sdiff hBA' (Set.toFinite _), hA,
      hB, Set.ncard_image_of_injective _ (ρe t).injective]
  obtain ⟨ψ₀, hψt, hψv, hψe⟩ := exists_iso_of_core M M' hdng hdng' hc ρv ρe
    (fun x j ↦ (hdv' x _).trans (hρv x j).1) (fun t j ↦ (hde' t _).trans (hρe t j).1)
    h2v h2e h3 h4
  refine ⟨ψ₀.trans κ, Prod.ext ?_ (Equiv.ext fun e ↦ Subtype.ext ?_)⟩
  · change (ψ₀.tree.trans φT).edgeEquiv = σ.1
    rw [hψt, Graph.Iso.trans_edgeEquiv, Graph.Iso.refl_edgeEquiv, ← h1]
    rfl
  · obtain ⟨⟨t, c⟩, het⟩ := e
    obtain ⟨j, rfl⟩ := Quotient.exists_rep c
    have hnd : ¬ M.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩ := by
      rw [edgeSet_deleteDangling] at het
      exact het.2
    have ht : ψ₀.tree.edgeEquiv t = t := by
      rw [hψt, Graph.Iso.refl_edgeEquiv]
      rfl
    change (ψ₀.trans κ).graphEdge ⟨t, Quotient.mk _ j⟩ = (σ.2 _).val
    rw [Iso.graphEdge_trans, ψ₀.graphEdge_mk_of_eq ht, hψe t j hnd, ← h2, (hρe t j).2 het]
    rfl

/-- `autX M`, the X-maps of the self-isomorphisms of a possibly full-dimensional
`M`, is `Aut X(M)`, the automorphisms of `X = T ∪ G̃` that commute with the projection and
keep the indices (`autX_le_autXMap`, `autXMap_le_autX`). -/
theorem autX_eq_autXMap [T.Loopless] [Fintype E(T)] {g : ℤ} (M : GluingDatum T d)
    (hM : M.IsPossiblyFullDim g) : autX M = autXMap M := by
  refine le_antisymm (autX_le_autXMap M) (autXMap_le_autX M hM.2.2.2.1 ?_)
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have : Finite V(M.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(T) := inferInstance
  have : Finite E(M.graph) := by rw [edgeSet_graph]; infer_instance
  have hg2 : 2 ≤ M.graph.genus := by
    obtain ⟨r, hr⟩ := hM.1
    have h1 := hM.2.1
    have h2 := hM.2.2.2.2.2.1
    have h3 : (0 : ℤ) ≤ Fintype.card E(T) := Int.natCast_nonneg _
    omega
  obtain ⟨⟨v, c⟩, hX⟩ := nonempty_essentialVertices M.connected_graph hg2
  obtain ⟨i, rfl⟩ := Quotient.exists_rep c
  have hD : (⟨v, Quotient.mk _ i⟩ : Σ v : V(T), Quotient (M.vertexRel v)) ∈
      V(M.graph.deleteDangling) := hX.1
  rw [vertexSet_deleteDangling] at hD
  exact ⟨v, i, hD.2⟩

end AutXMap

end GluingDatum

end DV19
