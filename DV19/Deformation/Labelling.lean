/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Deformation.Inherited
public import DV19.Gluing.Iso

/-!
# Edge labellings compatible at an edge

DV19, §5.2. An *edge labelling* of a gluing datum `M` is a pair of bijections
`λ_T : E(T) → [|E(T)|]` and `λ_H : E(H(M)) → [|E(H(M))|]`; it turns the edge-length matrix into
a matrix with rows and columns `1, 2, …` (`DV19.GluingDatum.Labelling.matrix`), and the cone of
sources into a cone in `ℝ^{|E(H(M))|}` (`DV19.GluingDatum.Labelling.cone`). We write `Fin m` for
`[m]`.

A labelling of `M` induces labellings of the limit `M₀` at `t` (L2484): the edges of `T₀` are those
of `T` other than `t`, and an edge `h₀` of `H(M₀)` gets the label of the edge of `H(M)` that
contains the edges of `G` corresponding to those of `h₀`. Def. 68 compares the induced labellings of
two limits through an isomorphism of gluing datums. We state it directly on the edges: an edge
`⟨s, [j]⟩` of `G₀¹` corresponds to the edge `⟨s, [j]⟩` of `G¹`, and the isomorphism `(τ, π)` sends
it to `⟨τ(s), [π_s(j)]⟩`, which corresponds to an edge of `G²`; the chains of `G¹` and `G²` that
contain the two must carry the same label.

The cone `C_{M₀}` of the limit at `t_k` is, in the labelling of `M`, the image under `A_M` of the
points with `z_k = 0` and positive other coordinates: "restrict the edge-length map of `M` to the
subspace `{x_k = 0}` to get the edge-length map of `M₀`" (proof of Lemma 69). This is
`DV19.GluingDatum.Labelling.face`.

## Main definitions

* `DV19.GluingDatum.Labelling M m n`, `.matrix`, `.cone`, `.face`.
* `DV19.GluingDatum.CompatibleAt` (Def. 68), `DV19.GluingDatum.CompatibleVia` (its condition on
  the isomorphism of limits).

## Main statements

* `DV19.GluingDatum.CompatibleAt.matrix_apply_of_ne` (Lemma 69).
* `DV19.GluingDatum.Labelling.exists_compatibleAt` (Remark 72).
* `DV19.GluingDatum.Iso.typeEdgeEquiv` (`H(M) ≅ H(M')` for `M ≅ M'`),
  `DV19.GluingDatum.Iso.rank_edgeLengthMatrix_eq` (so that the case files of §6.7 can use them).

Along the way: an isomorphism of gluing datums keeps the edge-length matrix
(`DV19.GluingDatum.Iso.edgeLengthMatrix_entry_eq`), and the edges of `H(M₀)` are the chains of `G`
that meet an edge not above `t` (`DV19.GluingDatum.IsLimit.card_edgeSet_combinatorialType`).
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type*} {T : Graph α β} {d : ℕ}

/-- DV19, §5.2. An *edge labelling* `(λ_T, λ_H)` of `M`, with values in `[n]` and `[m]`. -/
structure Labelling (M : GluingDatum T d) (m n : ℕ) where
  /-- The labelling `λ_T` of the edges of the base tree. -/
  tree : E(T) ≃ Fin n
  /-- The labelling `λ_H` of the edges of `H(M)`. -/
  source : E(combinatorialType M.graph) ≃ Fin m

namespace Labelling

variable [T.Loopless] {M : GluingDatum T d} {m n : ℕ} (L : M.Labelling m n)

/-- DV19, §2.4 and §5.2. The edge-length matrix `A_M` in the labelling `L`. -/
noncomputable def matrix : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.reindex L.source L.tree M.toDTMorphism.edgeLengthMatrix

/-- DV19, §2.4. The cone of sources `C_M = A_M(ℝ_{>0}^{E(T)})` in the labelling `L`. -/
def cone : Set (Fin m → ℝ) :=
  {y | ∃ z : Fin n → ℝ, (∀ j, 0 < z j) ∧ y = L.matrix.mulVec z}

/-- DV19, §5.2–§5.3. The cone `C_{M₀}` of the limit at `t_k`, in the labelling of `M`: the image
under `A_M` of the points with `z_k = 0` and positive other coordinates. -/
def face (k : Fin n) : Set (Fin m → ℝ) :=
  {y | ∃ z : Fin n → ℝ, z k = 0 ∧ (∀ j, j ≠ k → 0 < z j) ∧ y = L.matrix.mulVec z}

end Labelling

/-! ### Isomorphic gluing datums have the same edge-length matrix

An isomorphism `f = (τ, π) : M → M'` induces an isomorphism of graphs `W/∼ → W'/∼'`
(`DV19.GluingDatum.Iso.toGraphIso`); it keeps the indices of edges and carries chains to chains,
so the entry of `A_M` at the chain of `e` and the edge `s` of `T` is the entry of `A_{M'}` at the
chain of `f(e)` and the edge `τ(s)`. -/

namespace Iso

variable {α' β' : Type*} {T' : Graph α' β'} {M : GluingDatum T d} {M' : GluingDatum T' d}

/-- An isomorphism of gluing datums carries the chains of `W/∼` to those of `W'/∼'`. -/
theorem graphEdge_mem_chain_iff (f : M.Iso M') (e e' : Σ t : E(T), Quotient (M.edgeRel t)) :
    f.graphEdge e' ∈ chain M'.graph (f.graphEdge e) ↔ e' ∈ chain M.graph e := by
  have hc := f.toGraphIso.mem_chain_iff M.connected_graph ⟨e, M.mem_edgeSet_graph' e⟩
    ⟨e', M.mem_edgeSet_graph' e'⟩
  simpa only [toGraphIso_edgeEquiv_apply] using hc


variable [T.Loopless] [T'.Loopless]

/-- An isomorphism `f = (τ, π)` of gluing datums carries the entry of `A_M` at the chain of `e` and
the edge `s` to the entry of `A_{M'}` at the chain of `f(e)` and the edge `τ(s)`. -/
theorem edgeLengthMatrix_entry_eq (f : M.Iso M') (e : Σ t : E(T), Quotient (M.edgeRel t))
    (s : E(T)) :
    (∑ᶠ (x : E(M.graph)) (_ : x.val ∈ chain M.graph e ∧ M.toDTMorphism.edgeMap x = s),
        (1 : ℝ) / M.toDTMorphism.edgeIndex x) =
      ∑ᶠ (x : E(M'.graph)) (_ : x.val ∈ chain M'.graph (f.graphEdge e) ∧
        M'.toDTMorphism.edgeMap x = f.tree.edgeEquiv s), (1 : ℝ) / M'.toDTMorphism.edgeIndex x := by
  rw [← finsum_comp_equiv f.toGraphIso.edgeEquiv]
  refine finsum_congr fun x ↦ ?_
  have hm : M'.toDTMorphism.edgeMap (f.toGraphIso.edgeEquiv x) = f.tree.edgeEquiv s ↔
      M.toDTMorphism.edgeMap x = s := by
    change (f.toGraphIso.edgeEquiv x).val.1 = _ ↔ x.val.1 = s
    rw [toGraphIso_edgeEquiv_apply]
    exact f.tree.edgeEquiv.apply_eq_iff_eq
  have hi : M'.toDTMorphism.edgeIndex (f.toGraphIso.edgeEquiv x) = M.toDTMorphism.edgeIndex x :=
    f.edgeIndex_toGraphIso x
  rw [toGraphIso_edgeEquiv_apply, f.graphEdge_mem_chain_iff, hm, hi]

end Iso

section

variable [T.Loopless] {M : GluingDatum T d}

/-- A chain of `G` made of edges above `t` contributes nothing to the columns of `A_M` other than
the column of `t`. -/
theorem edgeLengthMatrix_eq_zero_of_forall_mem_edgesAbove {t t' : E(T)} (ht' : t' ≠ t)
    (hH : E(combinatorialType M.graph)) (hF : ∀ e ∈ hH.val, e ∈ M.edgesAbove t) :
    M.toDTMorphism.edgeLengthMatrix hH t' = 0 := by
  have hne : ∀ e : E(M.graph), ¬ (e.val ∈ hH.val ∧ M.toDTMorphism.edgeMap e = t') := by
    rintro e ⟨he, hes⟩
    exact ht' (hes.symm.trans (hF _ he : e.val.1 = t))
  unfold DTMorphism.edgeLengthMatrix
  simp only [hne, finsum_false, finsum_zero]

end

/-! ### The chains of `G` not above `t`

They correspond to the chains of the limit `G₀` (`DV19.GluingDatum.IsLimit.mem_chain_iff`): a chain
of `G` that meets an edge not above `t` is the chain of `edgeOver e₀` for an edge `e₀` of `G₀`
outside the dangling trees, and `H(M₀)` has as many edges as there are such chains. -/

namespace IsLimit

variable [T.Loopless] {t : E(T)} [(T.contract {t.val}).Loopless]
  {M₀ : GluingDatum (T.contract {t.val}) d} {M : GluingDatum T d}

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- The edge of `G` corresponding to an edge of `G₀` outside the dangling trees is outside the
dangling trees of `G`. -/
theorem edgeOver_mem_deleteDangling (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    {e₀ : Σ e : E(T.contract {t.val}), Quotient (M₀.edgeRel e)}
    (he₀ : ¬ M₀.graph.IsDanglingEdge e₀) : h.edgeOver e₀ ∈ E(M.graph.deleteDangling) := by
  rw [edgeSet_deleteDangling]
  exact ⟨(h.edgeOver_mem e₀).1, (h.isDanglingEdge_edgeOver_iff hg e₀).not.mpr he₀⟩

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- A chain of `G` that meets an edge not above `t` contains `edgeOver e₀` for an edge `e₀` of `G₀`
outside the dangling trees. -/
theorem exists_edgeOver_mem (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : E(combinatorialType M.graph)) (hF : ∃ e ∈ hH.val, e ∉ M.edgesAbove t) :
    ∃ e₀, ¬ M₀.graph.IsDanglingEdge e₀ ∧ h.edgeOver e₀ ∈ hH.val := by
  obtain ⟨e, heh, heF⟩ := hF
  have heG' : e ∈ E(M.graph.contract (M.edgesAbove t)) := ⟨M.mem_edgeSet_graph' e, heF⟩
  obtain ⟨e₀, rfl⟩ := h.exists_edgeOver_eq heG'
  have heK : h.edgeOver e₀ ∈ E(M.graph.deleteDangling) := mem_edgeSet_deleteDangling_of_mem heh
  rw [edgeSet_deleteDangling] at heK
  exact ⟨e₀, (h.isDanglingEdge_edgeOver_iff hg e₀).not.mp heK.2, heh⟩

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- `|E(H(M₀))|` is the number of chains of `G` that meet an edge not above `t`: `h₀ ↦ edgeOver⁻¹ h`
inverts `h ↦ chain of edgeOver e₀`. -/
theorem card_edgeSet_combinatorialType (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus) :
    Nat.card E(combinatorialType M₀.graph) =
      Nat.card {H : E(combinatorialType M.graph) // ∃ e ∈ H.val, e ∉ M.edgesAbove t} := by
  symm
  have key : ∀ (H : E(combinatorialType M.graph)) e₀, ¬ M₀.graph.IsDanglingEdge e₀ →
      h.edgeOver e₀ ∈ H.val → h.edgeOver ⁻¹' H.val = chain M₀.graph e₀ := by
    intro H e₀ he₀ hm
    ext e₀'
    rw [Set.mem_preimage, val_eq_chain_of_mem hm, ← h.mem_chain_iff hg he₀ e₀']
  refine Nat.card_eq_of_bijective (fun H ↦ ⟨h.edgeOver ⁻¹' H.val.val, ?_⟩) ⟨?_, ?_⟩
  · obtain ⟨e₀, hd, hm⟩ := h.exists_edgeOver_mem hg H.val H.prop
    rw [key H.val e₀ hd hm]
    refine chain_mem_edgeSet_combinatorialType M₀.connected_graph
      (by
        rw [hg]
        exact two_le_genus_of_mem_edgeSet_combinatorialType M.connected_graph H.val.prop) ?_
    rw [edgeSet_deleteDangling]
    exact ⟨M₀.mem_edgeSet_graph' e₀, hd⟩
  · intro H H' hHH'
    obtain ⟨e₀, hd, hm⟩ := h.exists_edgeOver_mem hg H.val H.prop
    have hm' : e₀ ∈ h.edgeOver ⁻¹' H'.val.val := by
      have := congrArg Subtype.val hHH'
      simp only at this
      rw [← this]
      exact hm
    exact Subtype.ext (Subtype.ext ((val_eq_chain_of_mem hm).trans (val_eq_chain_of_mem hm').symm))
  · intro h₀
    obtain ⟨e₀, he₀K, hh⟩ := exists_eq_chain_of_mem_edgeSet h₀.prop
    have hd : ¬ M₀.graph.IsDanglingEdge e₀ := by
      rw [edgeSet_deleteDangling] at he₀K
      exact he₀K.2
    have hK := h.edgeOver_mem_deleteDangling hg hd
    let H : E(combinatorialType M.graph) := ⟨_, chain_mem_edgeSet_combinatorialType
      M.connected_graph (by
        rw [← hg]
        exact two_le_genus_of_mem_edgeSet_combinatorialType M₀.connected_graph h₀.prop) hK⟩
    refine ⟨⟨H, h.edgeOver e₀, mem_chain_self hK, (h.edgeOver_mem e₀).2⟩, Subtype.ext ?_⟩
    change h.edgeOver ⁻¹' H.val = h₀.val
    rw [hh, key H e₀ hd (mem_chain_self hK)]

end IsLimit

variable {α₁ β₁ α₂ β₂ : Type*} {T₁ : Graph α₁ β₁} {T₂ : Graph α₂ β₂} [T₁.Loopless] [T₂.Loopless]
  {M₁ : GluingDatum T₁ d} {M₂ : GluingDatum T₂ d} {t₁ : E(T₁)} {t₂ : E(T₂)} {m n : ℕ}

/-- DV19, Def. 68, the condition on the isomorphism: `f = (τ, π) : M₁₀ → M₂₀` carries the
labellings induced by `L₁` on `M₁₀` to those induced by `L₂` on `M₂₀`, on the edges of `T₀` and
on the edges of `H(M₀)`. -/
def CompatibleVia (L₁ : M₁.Labelling m n) (L₂ : M₂.Labelling m n)
    {M₁₀ : GluingDatum (T₁.contract {t₁.val}) d} {M₂₀ : GluingDatum (T₂.contract {t₂.val}) d}
    (f : M₁₀.Iso M₂₀) : Prop :=
  (∀ s : E(T₁.contract {t₁.val}),
      L₂.tree (ofContractEdge (f.tree.edgeEquiv s)) = L₁.tree (ofContractEdge s)) ∧
    ∀ (h₁ : E(combinatorialType M₁.graph)) (h₂ : E(combinatorialType M₂.graph))
      (s : E(T₁.contract {t₁.val})) (j : Fin d),
      (⟨ofContractEdge s, Quotient.mk _ j⟩ : Σ t : E(T₁), Quotient (M₁.edgeRel t)) ∈ h₁.val →
      (⟨ofContractEdge (f.tree.edgeEquiv s), Quotient.mk _ (f.edgePerm s j)⟩ :
        Σ t : E(T₂), Quotient (M₂.edgeRel t)) ∈ h₂.val →
      L₁.source h₁ = L₂.source h₂

/-- DV19, Def. 68. The labellings `L₁` of `M₁` and `L₂` of `M₂` are *compatible at `t_k`*, where
`t₁` and `t₂` both have label `k`: `M₁₀` and `M₂₀` are the limits at `t₁` and `t₂`, at most one
edge of `H(M_q)` is contracted (`|E(H(M_{q,0}))| ≥ |E(H(M_q))| - 1`), and there is an isomorphism
`(τ, π)` from `M₁₀` to `M₂₀` that carries the induced labellings of `M₁₀` to those of `M₂₀`
(`DV19.GluingDatum.CompatibleVia`). -/
def CompatibleAt (L₁ : M₁.Labelling m n) (L₂ : M₂.Labelling m n)
    (M₁₀ : GluingDatum (T₁.contract {t₁.val}) d) (M₂₀ : GluingDatum (T₂.contract {t₂.val}) d) :
    Prop :=
  M₁₀.IsLimit M₁ ∧ M₂₀.IsLimit M₂ ∧ L₁.tree t₁ = L₂.tree t₂ ∧
    m ≤ Nat.card E(combinatorialType M₁₀.graph) + 1 ∧
    m ≤ Nat.card E(combinatorialType M₂₀.graph) + 1 ∧
    ∃ f : M₁₀.Iso M₂₀, CompatibleVia L₁ L₂ f

/-- DV19, Lemma 69 (limit matrix). If the labellings of `M₁` and `M₂` are compatible at `t_k`,
their edge-length matrices agree outside column `k`. The paper's limits keep the genus (they arise
along paths inside `C_H`); the proof restricts the edge-length map to `{x_k = 0}`, which gives that
of the limit when no cycle is contracted, so we assume it. -/
theorem CompatibleAt.matrix_apply_of_ne {L₁ : M₁.Labelling m n} {L₂ : M₂.Labelling m n}
    {M₁₀ : GluingDatum (T₁.contract {t₁.val}) d} {M₂₀ : GluingDatum (T₂.contract {t₂.val}) d}
    (hc : CompatibleAt L₁ L₂ M₁₀ M₂₀) (hg₁ : M₁₀.graph.genus = M₁.graph.genus)
    (hg₂ : M₂₀.graph.genus = M₂.graph.genus) (i : Fin m) {j : Fin n} (hj : j ≠ L₁.tree t₁) :
    L₁.matrix i j = L₂.matrix i j := by
  have : (T₁.contract {t₁.val}).Loopless := M₁₀.isTree.loopless
  have : (T₂.contract {t₂.val}).Loopless := M₂₀.isTree.loopless
  obtain ⟨h₁, h₂, -, -, -, f, hτ, hπ⟩ := hc
  -- the edge of `T₁` with label `j` is not `t₁`: it is an edge `s` of `T₁₀`
  have ha : L₁.tree.symm j ≠ t₁ := fun ha ↦ hj (by rw [← ha, Equiv.apply_symm_apply])
  let s : E(T₁.contract {t₁.val}) :=
    ⟨(L₁.tree.symm j).val, (L₁.tree.symm j).prop, fun h ↦ ha (Subtype.ext h)⟩
  have hs : ofContractEdge s = L₁.tree.symm j := rfl
  have hs₂ : ofContractEdge (f.tree.edgeEquiv s) = L₂.tree.symm j := by
    rw [Equiv.eq_symm_apply, hτ s, hs, Equiv.apply_symm_apply]
  have hπ' : ∀ (e₀ : Σ e : E(T₁.contract {t₁.val}), Quotient (M₁₀.edgeRel e)) H₁ H₂,
      h₁.edgeOver e₀ ∈ H₁.val → h₂.edgeOver (f.graphEdge e₀) ∈ H₂.val →
        L₁.source H₁ = L₂.source H₂ := by
    rintro ⟨s', c⟩ H₁ H₂ hH₁ hH₂
    induction c using Quotient.inductionOn with | h j' => ?_
    exact hπ H₁ H₂ s' j' hH₁ hH₂
  have hdang : ∀ e₀, M₂₀.graph.IsDanglingEdge (f.graphEdge e₀) ↔
      M₁₀.graph.IsDanglingEdge e₀ := fun e₀ ↦ by
    have := f.toGraphIso.isDanglingEdge_edgeEquiv_iff M₁₀.connected_graph
      ⟨e₀, M₁₀.mem_edgeSet_graph' e₀⟩
    rwa [Iso.toGraphIso_edgeEquiv_apply] at this
  unfold Labelling.matrix
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.submatrix_apply,
    ← hs, ← hs₂]
  set H₁ := L₁.source.symm i with hH₁
  set H₂ := L₂.source.symm i with hH₂
  have hL : L₁.source H₁ = L₂.source H₂ := by simp [H₁, H₂]
  have hne₁ : ofContractEdge s ≠ t₁ := fun h ↦ s.prop.2 (congrArg Subtype.val h)
  have hne₂ : ofContractEdge (f.tree.edgeEquiv s) ≠ t₂ := fun h ↦
    (f.tree.edgeEquiv s).prop.2 (congrArg Subtype.val h)
  by_cases hF : ∃ e ∈ H₁.val, e ∉ M₁.edgesAbove t₁
  · -- Case: the chain `H₁` meets an edge not above `t₁`; it is the chain of an edge `e₀` of `G₁₀`
    obtain ⟨e₀, hd, hmem⟩ := h₁.exists_edgeOver_mem hg₁ H₁ hF
    have hd' : ¬ M₂₀.graph.IsDanglingEdge (f.graphEdge e₀) := (hdang e₀).not.mpr hd
    have hK₂ := h₂.edgeOver_mem_deleteDangling hg₂ hd'
    let H₂' : E(combinatorialType M₂.graph) := ⟨_, chain_mem_edgeSet_combinatorialType
      M₂.connected_graph (two_le_genus_of_mem_edgeSet_combinatorialType M₂.connected_graph
        H₂.prop) hK₂⟩
    have hmem₂ : h₂.edgeOver (f.graphEdge e₀) ∈ H₂'.val := mem_chain_self hK₂
    have hH₂' : H₂' = H₂ := L₂.source.injective ((hπ' e₀ H₁ H₂' hmem hmem₂).symm.trans hL)
    rw [← hH₂']
    unfold DTMorphism.edgeLengthMatrix
    rw [val_eq_chain_of_mem hmem, ← h₁.edgeLengthMatrix_entry_eq hg₁ hd s,
      ← h₂.edgeLengthMatrix_entry_eq hg₂ hd' (f.tree.edgeEquiv s)]
    exact f.edgeLengthMatrix_entry_eq e₀ s
  · -- Case: `H₁` lies above `t₁`; then so does `H₂`, and both entries vanish
    push Not at hF
    have hF₂ : ∀ e ∈ H₂.val, e ∈ M₂.edgesAbove t₂ := by
      by_contra hc
      push Not at hc
      obtain ⟨e₀', hd', hmem'⟩ := h₂.exists_edgeOver_mem hg₂ H₂ hc
      obtain ⟨e₀, rfl⟩ := f.graphEdge_bijective.2 e₀'
      have hd : ¬ M₁₀.graph.IsDanglingEdge e₀ := (hdang e₀).not.mp hd'
      have hK₁ := h₁.edgeOver_mem_deleteDangling hg₁ hd
      let H₁' : E(combinatorialType M₁.graph) := ⟨_, chain_mem_edgeSet_combinatorialType
        M₁.connected_graph (two_le_genus_of_mem_edgeSet_combinatorialType M₁.connected_graph
          H₁.prop) hK₁⟩
      have hmem₁ : h₁.edgeOver e₀ ∈ H₁'.val := mem_chain_self hK₁
      have hH₁' : H₁' = H₁ := L₁.source.injective ((hπ' e₀ H₁' H₂ hmem₁ hmem').trans hL.symm)
      rw [hH₁'] at hmem₁
      exact (h₁.edgeOver_mem e₀).2 (hF _ hmem₁)
    rw [edgeLengthMatrix_eq_zero_of_forall_mem_edgesAbove hne₁ H₁ hF,
      edgeLengthMatrix_eq_zero_of_forall_mem_edgesAbove hne₂ H₂ hF₂]

omit [T₁.Loopless] [T₂.Loopless] in
/-- DV19, Remark 72, with the isomorphism of limits: the induced labelling is compatible through
the given `f`. If the limit `M₁₀` of `M₁` at `t₁` and the limit `M₂₀` of `M₂` at `t₂` are
isomorphic, a labelling of `M₁` induces a labelling of `M₂` compatible with it at `t_k`,
`k = λ_T(t₁)`. We assume, as the paper's uses do, that the limits keep the genus, that at most one
edge of `H(M₁)` is contracted, and that `H(M₂)` has as many edges as `H(M₁)`. (The paper's
uniqueness is relative to the chosen isomorphism and is not used later.) -/
theorem Labelling.exists_compatibleAt_via (L₁ : M₁.Labelling m n)
    {M₁₀ : GluingDatum (T₁.contract {t₁.val}) d} {M₂₀ : GluingDatum (T₂.contract {t₂.val}) d}
    (h₁ : M₁₀.IsLimit M₁) (h₂ : M₂₀.IsLimit M₂) (f : M₁₀.Iso M₂₀)
    (hg₁ : M₁₀.graph.genus = M₁.graph.genus) (hg₂ : M₂₀.graph.genus = M₂.graph.genus)
    (hm₁ : m ≤ Nat.card E(combinatorialType M₁₀.graph) + 1)
    (hm₂ : Nat.card E(combinatorialType M₂.graph) = m) :
    ∃ L₂ : M₂.Labelling m n, CompatibleAt L₁ L₂ M₁₀ M₂₀ ∧ CompatibleVia L₁ L₂ f := by
  classical
  -- the edges of `T_q` are `t_q` and the edges of `T_{q0}`; `τ` and `t₁ ↦ t₂` match them
  let σT : E(T₁) ≃ E(T₂) :=
    { toFun e := if he : e = t₁ then t₂ else
        ofContractEdge (f.tree.edgeEquiv ⟨e.val, e.prop, fun h ↦ he (Subtype.ext h)⟩)
      invFun e := if he : e = t₂ then t₁ else
        ofContractEdge (f.tree.edgeEquiv.symm ⟨e.val, e.prop, fun h ↦ he (Subtype.ext h)⟩)
      left_inv e := by
        by_cases he : e = t₁
        · subst he
          simp
        · have h2 : ofContractEdge (f.tree.edgeEquiv ⟨e.val, e.prop, fun h ↦ he (Subtype.ext h)⟩)
              ≠ t₂ := fun h ↦ (f.tree.edgeEquiv _).prop.2 (congrArg Subtype.val h)
          simp only [he, h2, dite_false]
          have := congrArg Subtype.val
            (f.tree.edgeEquiv.symm_apply_apply ⟨e.val, e.prop, fun h ↦ he (Subtype.ext h)⟩)
          exact Subtype.ext this
      right_inv e := by
        by_cases he : e = t₂
        · subst he
          simp
        · have h2 : ofContractEdge (f.tree.edgeEquiv.symm
              ⟨e.val, e.prop, fun h ↦ he (Subtype.ext h)⟩) ≠ t₁ :=
            fun h ↦ (f.tree.edgeEquiv.symm _).prop.2 (congrArg Subtype.val h)
          simp only [he, h2, dite_false]
          have := congrArg Subtype.val
            (f.tree.edgeEquiv.apply_symm_apply ⟨e.val, e.prop, fun h ↦ he (Subtype.ext h)⟩)
          exact Subtype.ext this }
  have hσ₁ : σT t₁ = t₂ := by simp [σT]
  have hσ₂ : ∀ s, σT (ofContractEdge s) = ofContractEdge (f.tree.edgeEquiv s) := fun s ↦ by
    have hs : ofContractEdge s ≠ t₁ := fun h ↦ s.prop.2 (congrArg Subtype.val h)
    simp only [σT, Equiv.coe_fn_mk, hs, dite_false]
    rfl
  -- the chains of `G_q` that meet an edge not above `t_q`
  let P₁ : E(combinatorialType M₁.graph) → Prop := fun H ↦ ∃ e ∈ H.val, e ∉ M₁.edgesAbove t₁
  let P₂ : E(combinatorialType M₂.graph) → Prop := fun H ↦ ∃ e ∈ H.val, e ∉ M₂.edgesAbove t₂
  have hdang : ∀ e₀, M₂₀.graph.IsDanglingEdge (f.graphEdge e₀) ↔
      M₁₀.graph.IsDanglingEdge e₀ := fun e₀ ↦ by
    have := f.toGraphIso.isDanglingEdge_edgeEquiv_iff M₁₀.connected_graph
      ⟨e₀, M₁₀.mem_edgeSet_graph' e₀⟩
    rwa [Iso.toGraphIso_edgeEquiv_apply] at this
  have hgen : ∀ H : E(combinatorialType M₁.graph), 2 ≤ M₂.graph.genus := fun H ↦ by
    rw [← hg₂, f.toGraphIso.genus_eq, hg₁]
    exact two_le_genus_of_mem_edgeSet_combinatorialType M₁.connected_graph H.prop
  have hP₁ : ∀ H : {H // P₁ H}, ∃ e₀, ¬ M₁₀.graph.IsDanglingEdge e₀ ∧
      h₁.edgeOver e₀ ∈ H.val.val := fun H ↦ h₁.exists_edgeOver_mem hg₁ H.val H.prop
  choose e₀ he₀ hm₀ using hP₁
  have hK₂ : ∀ H, h₂.edgeOver (f.graphEdge (e₀ H)) ∈ E(M₂.graph.deleteDangling) := fun H ↦
    h₂.edgeOver_mem_deleteDangling hg₂ ((hdang _).not.mpr (he₀ H))
  -- `H₁ ↦ H₂`: the chain of `G₂` through the image of an edge of `G₁₀` in `H₁`
  let g : {H // P₁ H} → {H // P₂ H} := fun H ↦
    ⟨⟨_, chain_mem_edgeSet_combinatorialType M₂.connected_graph (hgen H.val) (hK₂ H)⟩,
      _, mem_chain_self (hK₂ H), (h₂.edgeOver_mem _).2⟩
  have key : ∀ H e₀', h₁.edgeOver e₀' ∈ H.val.val ↔
      h₂.edgeOver (f.graphEdge e₀') ∈ (g H).val.val := fun H e₀' ↦ by
    rw [val_eq_chain_of_mem (hm₀ H)]
    change _ ↔ _ ∈ chain M₂.graph (h₂.edgeOver (f.graphEdge (e₀ H)))
    rw [← h₁.mem_chain_iff hg₁ (he₀ H), ← h₂.mem_chain_iff hg₂ ((hdang _).not.mpr (he₀ H)),
      f.graphEdge_mem_chain_iff]
  have hgb : Function.Bijective g := by
    constructor
    · intro H H' hHH'
      have h1 := (key H (e₀ H)).mp (hm₀ H)
      rw [hHH', ← key] at h1
      exact Subtype.ext (Subtype.ext ((val_eq_chain_of_mem (hm₀ H)).trans
        (val_eq_chain_of_mem h1).symm))
    · intro H₂
      obtain ⟨e₀'', hd'', hm''⟩ := h₂.exists_edgeOver_mem hg₂ H₂.val H₂.prop
      obtain ⟨e, rfl⟩ := f.graphEdge_bijective.2 e₀''
      have hd : ¬ M₁₀.graph.IsDanglingEdge e := (hdang e).not.mp hd''
      have hK := h₁.edgeOver_mem_deleteDangling hg₁ hd
      let H₁ : {H // P₁ H} := ⟨⟨_, chain_mem_edgeSet_combinatorialType M₁.connected_graph
        (by
          rw [← hg₁, ← f.toGraphIso.genus_eq, hg₂]
          exact two_le_genus_of_mem_edgeSet_combinatorialType M₂.connected_graph H₂.val.prop)
        hK⟩, _, mem_chain_self hK, (h₁.edgeOver_mem _).2⟩
      refine ⟨H₁, Subtype.ext (Subtype.ext ?_)⟩
      have h1 := (key H₁ e).mp (mem_chain_self hK)
      exact (val_eq_chain_of_mem h1).trans (val_eq_chain_of_mem hm'').symm
  -- the chains above `t_q`: as many in `G₁` as in `G₂`
  have c₁ : Nat.card {H // P₁ H} + Nat.card {H // ¬ P₁ H} = m := by
    rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl P₁), Nat.card_congr L₁.source, Nat.card_fin]
  have c₂ : Nat.card {H // P₂ H} + Nat.card {H // ¬ P₂ H} = m := by
    rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl P₂), hm₂]
  have cg : Nat.card {H // P₁ H} = Nat.card {H // P₂ H} := Nat.card_eq_of_bijective g hgb
  have cd : Nat.card {H // ¬ P₁ H} = Nat.card {H // ¬ P₂ H} := by omega
  let dE : {H // ¬ P₁ H} ≃ {H // ¬ P₂ H} :=
    (Finite.equivFin _).trans ((finCongr cd).trans (Finite.equivFin _).symm)
  let σH : E(combinatorialType M₁.graph) ≃ E(combinatorialType M₂.graph) :=
    (Equiv.sumCompl P₁).symm.trans ((Equiv.sumCongr (Equiv.ofBijective g hgb) dE).trans
      (Equiv.sumCompl P₂))
  have hσH : ∀ H (hH : P₁ H), σH H = (g ⟨H, hH⟩).val := fun H hH ↦ by
    simp [σH, Equiv.sumCompl_symm_apply_of_pos hH]
  let L₂ : M₂.Labelling m n := ⟨σT.symm.trans L₁.tree, σH.symm.trans L₁.source⟩
  have hvia : CompatibleVia L₁ L₂ f := by
    refine ⟨fun s ↦ ?_, fun H₁ H₂ s j hH₁ hH₂ ↦ ?_⟩
    · change L₁.tree (σT.symm _) = _
      rw [← hσ₂, Equiv.symm_apply_apply]
    · change L₁.source H₁ = L₁.source (σH.symm H₂)
      have hP : P₁ H₁ :=
        ⟨_, hH₁, fun h ↦ s.prop.2 (congrArg Subtype.val (h : ofContractEdge s = t₁))⟩
      have h1 := (key ⟨H₁, hP⟩ ⟨s, Quotient.mk _ j⟩).mp hH₁
      have : σH H₁ = H₂ := by
        rw [hσH H₁ hP]
        exact Subtype.ext ((val_eq_chain_of_mem h1).trans (val_eq_chain_of_mem hH₂).symm)
      rw [← this, Equiv.symm_apply_apply]
  refine ⟨L₂, ⟨h₁, h₂, ?_, hm₁, ?_, f, hvia⟩, hvia⟩
  · change L₁.tree t₁ = L₁.tree (σT.symm t₂)
    rw [← hσ₁, Equiv.symm_apply_apply]
  · have e₁ : Nat.card E(combinatorialType M₁₀.graph) = Nat.card {H // P₁ H} :=
      h₁.card_edgeSet_combinatorialType hg₁
    have e₂ : Nat.card E(combinatorialType M₂₀.graph) = Nat.card {H // P₂ H} :=
      h₂.card_edgeSet_combinatorialType hg₂
    omega

omit [T₁.Loopless] [T₂.Loopless] in
/-- DV19, Remark 72. If the limit `M₁₀` of `M₁` at `t₁` and the limit `M₂₀` of `M₂` at `t₂` are
isomorphic, a labelling of `M₁` induces a labelling of `M₂` compatible with it at `t_k`,
`k = λ_T(t₁)`. We assume, as the paper's uses do, that the limits keep the genus, that at most one
edge of `H(M₁)` is contracted, and that `H(M₂)` has as many edges as `H(M₁)`. (The paper's
uniqueness is relative to the chosen isomorphism and is not used later.) -/
theorem Labelling.exists_compatibleAt (L₁ : M₁.Labelling m n)
    {M₁₀ : GluingDatum (T₁.contract {t₁.val}) d} {M₂₀ : GluingDatum (T₂.contract {t₂.val}) d}
    (h₁ : M₁₀.IsLimit M₁) (h₂ : M₂₀.IsLimit M₂) (f : M₁₀.Iso M₂₀)
    (hg₁ : M₁₀.graph.genus = M₁.graph.genus) (hg₂ : M₂₀.graph.genus = M₂.graph.genus)
    (hm₁ : m ≤ Nat.card E(combinatorialType M₁₀.graph) + 1)
    (hm₂ : Nat.card E(combinatorialType M₂.graph) = m) :
    ∃ L₂ : M₂.Labelling m n, CompatibleAt L₁ L₂ M₁₀ M₂₀ := by
  obtain ⟨L₂, hL, -⟩ := Labelling.exists_compatibleAt_via L₁ h₁ h₂ f hg₁ hg₂ hm₁ hm₂
  exact ⟨L₂, hL⟩

namespace Iso

variable {α β α' β' : Type*} {T : Graph α β} {T' : Graph α' β'} {d : ℕ} [T.Loopless]
  [T'.Loopless] {M : GluingDatum T d} {M' : GluingDatum T' d}

omit [T.Loopless] [T'.Loopless] in
/-- An isomorphism of gluing datums carries the chain of `e` onto the chain of `f(e)`. -/
theorem image_chain (f : M.Iso M') (e : Σ t : E(T), Quotient (M.edgeRel t)) :
    f.graphEdge '' chain M.graph e = chain M'.graph (f.graphEdge e) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (f.graphEdge_mem_chain_iff e x).mpr hx
  · intro hy
    obtain ⟨x, rfl⟩ := f.graphEdge_bijective.2 y
    exact ⟨x, (f.graphEdge_mem_chain_iff e x).mp hy, rfl⟩

omit [T.Loopless] [T'.Loopless] in
/-- An isomorphism of gluing datums carries the edges of `H(M)` to edges of `H(M')`. -/
theorem image_mem_edgeSet_combinatorialType (f : M.Iso M')
    {h : Set (Σ t : E(T), Quotient (M.edgeRel t))} (hh : h ∈ E(combinatorialType M.graph)) :
    f.graphEdge '' h ∈ E(combinatorialType M'.graph) := by
  obtain ⟨e, he, rfl⟩ := exists_eq_chain_of_mem_edgeSet hh
  rw [f.image_chain]
  have hg := two_le_genus_of_mem_edgeSet_combinatorialType M.connected_graph hh
  have hfe : f.graphEdge e ∈ E(M'.graph.deleteDangling) :=
    ((f.graphEdge_mem_chain_iff e e).mpr (mem_chain_self he)).1
  exact chain_mem_edgeSet_combinatorialType M'.connected_graph
    (by have := f.toGraphIso.genus_eq; omega) hfe

/-- The bijection between the edges of `H(M)` and of `H(M')` induced by an isomorphism of gluing
datums: a chain goes to its image. -/
noncomputable def typeEdgeEquiv (f : M.Iso M') :
    E(combinatorialType M.graph) ≃ E(combinatorialType M'.graph) :=
  Equiv.ofBijective
    (fun h ↦ ⟨f.graphEdge '' h.val, f.image_mem_edgeSet_combinatorialType h.prop⟩)
    ⟨fun h₁ h₂ h ↦ Subtype.ext (Set.image_injective.mpr f.graphEdge_bijective.1
      (congrArg Subtype.val h)), fun h' ↦ by
      obtain ⟨e', he', hh'⟩ := exists_eq_chain_of_mem_edgeSet h'.prop
      obtain ⟨e, rfl⟩ := f.graphEdge_bijective.2 e'
      have he : e ∈ E(M.graph.deleteDangling) :=
        ((f.graphEdge_mem_chain_iff e e).mp (mem_chain_self he')).1
      have hg := two_le_genus_of_mem_edgeSet_combinatorialType M'.connected_graph h'.prop
      refine ⟨⟨chain M.graph e, chain_mem_edgeSet_combinatorialType M.connected_graph
        (by have := f.toGraphIso.genus_eq; omega) he⟩, Subtype.ext ?_⟩
      change f.graphEdge '' chain M.graph e = h'.val
      rw [f.image_chain, hh']⟩

omit [T.Loopless] [T'.Loopless] in
/-- The chain `f(h)` is the image of `h` under `f`. -/
theorem typeEdgeEquiv_apply (f : M.Iso M') (h : E(combinatorialType M.graph)) :
    (f.typeEdgeEquiv h).val = f.graphEdge '' h.val :=
  rfl

/-- An isomorphism of gluing datums carries `A_M` to `A_{M'}`, rows by `DV19.GluingDatum.Iso.
typeEdgeEquiv` and columns by the isomorphism of base trees. -/
theorem edgeLengthMatrix_apply_eq (f : M.Iso M') (h : E(combinatorialType M.graph)) (s : E(T)) :
    M.toDTMorphism.edgeLengthMatrix h s =
      M'.toDTMorphism.edgeLengthMatrix (f.typeEdgeEquiv h) (f.tree.edgeEquiv s) := by
  obtain ⟨e, -, he⟩ := exists_eq_chain_of_mem_edgeSet h.prop
  have h1 : (f.typeEdgeEquiv h).val = chain M'.graph (f.graphEdge e) := by
    rw [typeEdgeEquiv_apply, he, f.image_chain]
  simp only [DTMorphism.edgeLengthMatrix]
  rw [he, h1]
  exact f.edgeLengthMatrix_entry_eq e s

/-- Isomorphic gluing datums have edge-length matrices of the same rank. -/
theorem rank_edgeLengthMatrix_eq [Finite E(T)] [Finite E(T')] (f : M.Iso M') :
    M.toDTMorphism.edgeLengthMatrix.rank = M'.toDTMorphism.edgeLengthMatrix.rank := by
  have h : M.toDTMorphism.edgeLengthMatrix =
      M'.toDTMorphism.edgeLengthMatrix.submatrix f.typeEdgeEquiv f.tree.edgeEquiv := by
    ext h s
    exact f.edgeLengthMatrix_apply_eq h s
  rw [h, Matrix.rank_submatrix]

end Iso

section Refl

variable {α β : Type*} {T : Graph α β} {d m : ℕ} {M : GluingDatum T d} {t : E(T)}
  {M₀ : GluingDatum (T.contract {t.val}) d}

/-- A labelling is compatible with itself through the identity of its limit. -/
theorem CompatibleVia.refl (L : M.Labelling m m) : CompatibleVia L L (Iso.refl M₀) := by
  refine ⟨fun s ↦ rfl, fun h₁ h₂ s j hj₁ hj₂ ↦ ?_⟩
  have hj₂' : (⟨ofContractEdge s, Quotient.mk _ j⟩ : Σ t : E(T), Quotient (M.edgeRel t)) ∈
      h₂.val := hj₂
  rw [show h₁ = h₂ from Subtype.ext ((val_eq_chain_of_mem hj₁).trans
    (val_eq_chain_of_mem hj₂').symm)]

/-- A labelling is compatible with itself at `t`, through the limit `M₀`. -/
theorem CompatibleAt.refl (L : M.Labelling m m) (h : M₀.IsLimit M)
    (hm : m ≤ Nat.card E(combinatorialType M₀.graph) + 1) : CompatibleAt L L M₀ M₀ :=
  ⟨h, h, rfl, hm, hm, Iso.refl M₀, CompatibleVia.refl L⟩

end Refl

end GluingDatum

end DV19
