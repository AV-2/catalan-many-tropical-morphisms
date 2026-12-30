/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.PossiblyFull
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The balancing condition

DV19, §6.2–§6.3 and §6.6. Lemma 83 (balancing condition): the members `M^(q)` of `P*(M₀)`, with
labellings compatible at `t₁` and positive integer weights `K_q`, satisfy
`∑_q K_q det A^(q) = 0`. It implies Lemma 78.

The proof works with the first row `c = (c_1, …, c_{3g-3})` of `adj A^(q)` (the row of `t₁`) and
the sums `σ^(q)(J, j) = ∑_{e ∈ J} c_{h(e)} / |e|` over sets `J` of edges above `t_j`, where `h(e)`
is the edge of `H` containing `e`, and `c_{h(e)} = 0` for dangling `e`
(`DV19.GluingDatum.Labelling.sigma`; a dangling edge lies in no edge of `H`). Lemma 84:
`σ^(q)(j) = c^(q)` for `j = 1` and `0` otherwise, and `σ` above an edge other than `t₁` does not
depend on `q`. The paper compares each `σ^(q)` with `σ₀`, its counterpart on `M₀`; we compare two
members directly, through the isomorphism of their limits that witnesses compatibility, which
gives the same equalities.

A member of `P*(M₀)` together with a labelling compatible with that of `M` at `t₁` is a
`DV19.GluingDatum.CompatibleMember`.

§6.3 and §6.6 (L2803–2807): with `H(M₀) ≅ H(M)`, `val w₀ ∈ {2, 3, 4}`, `r₀(A₀) ≤ 2` above `w₀`,
and `nd(A₀) ∈ {0, 2, 3}`.

## Main definitions

* `DV19.GluingDatum.Labelling.sigma` (`σ(J, j)`, §6.2), `DV19.GluingDatum.CompatibleMember`.

## Main statements

* Lemma 83 itself, `DV19.GluingDatum.balancing`, is in Constructions/Lemma83 (it needs the case
  files, which import this one).
* `DV19.GluingDatum.Labelling.sigma_adjugate`, `DV19.GluingDatum.CompatibleAt.adjugate_eq`,
  `DV19.GluingDatum.CompatibleVia.sigma_eq` (Lemma 84).
* `DV19.GluingDatum.IsLimit.degree_mem`, `.r_le_two`, `.ndDegree_mem` (§6.3, §6.6).
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless]

/-- DV19, §6.2. `σ(J) = ∑_{e ∈ J} c_{h(e)} / |e|`, for a vector `c` indexed by the labels of the
edges of `H(M)`: `h(e)` is the edge of `H(M)` that contains `e`, and a dangling `e`, which lies in
no edge of `H(M)`, contributes `0`. The paper writes `σ(J, j)` for `J` above `t_j`. -/
noncomputable def Labelling.sigma {m n : ℕ} {M : GluingDatum T d} (L : M.Labelling m n)
    (c : Fin m → ℝ) (J : Set E(M.graph)) : ℝ :=
  ∑ᶠ (e : E(M.graph)) (_ : e ∈ J) (h : E(combinatorialType M.graph)) (_ : e.val ∈ h.val),
    c (L.source h) / M.toDTMorphism.edgeIndex e

/-- DV19, Lemma 84, first part: with `c` the row of `adj A` of the tree edge with label `k`,
`σ(φ⁻¹(t_j), j) = det A` if `j = k` and `0` otherwise. -/
theorem Labelling.sigma_adjugate {m : ℕ} {M : GluingDatum T d} (L : M.Labelling m m) (k j : Fin m) :
    L.sigma (L.matrix.adjugate k) {e | M.toDTMorphism.edgeMap e = L.tree.symm j} =
      if j = k then L.matrix.det else 0 := by
  -- `σ(c, φ⁻¹(t_j)) = ∑_h c_h a_{h t_j} = (c A)_j`, and for `c` the row `k` of `adj A` this is
  -- `(adj A · A)_{k j} = det A · δ_{k j}`.
  classical
  have : Finite E(T) := M.finite_edgeSet.to_subtype
  have : Finite E(M.graph) := by rw [edgeSet_graph]; infer_instance
  have := Fintype.ofFinite E(M.graph)
  have := Fintype.ofFinite E(combinatorialType M.graph)
  have key : ∀ c : Fin m → ℝ, L.sigma c {e | M.toDTMorphism.edgeMap e = L.tree.symm j} =
      ∑ i, c i * L.matrix i j := by
    intro c
    simp only [Labelling.sigma, Labelling.matrix, Matrix.reindex_apply, Matrix.submatrix_apply,
      DTMorphism.edgeLengthMatrix, finsum_eq_sum_of_fintype, finsum_eq_if, Set.mem_ofPred_eq]
    rw [← L.source.sum_comp]
    simp only [Equiv.symm_apply_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h1 : M.toDTMorphism.edgeMap e = L.tree.symm j
    · simp only [h1, ↓reduceIte, and_true]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      by_cases h2 : e.val ∈ h.val <;> simp [h2, div_eq_mul_inv]
    · simp [h1]
  rw [key, ← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  by_cases hjk : j = k
  · simp [hjk]
  · simp [hjk, Ne.symm hjk]

variable {α₁ β₁ α₂ β₂ : Type*} {T₁ : Graph α₁ β₁} {T₂ : Graph α₂ β₂} [T₁.Loopless] [T₂.Loopless]
  {M₁ : GluingDatum T₁ d} {M₂ : GluingDatum T₂ d} {t₁ : E(T₁)} {t₂ : E(T₂)} {m : ℕ}
  {L₁ : M₁.Labelling m m} {L₂ : M₂.Labelling m m}
  {M₁₀ : GluingDatum (T₁.contract {t₁.val}) d} {M₂₀ : GluingDatum (T₂.contract {t₂.val}) d}

/-- DV19, §6.2, L2762: "the `c_i` depend only on `M₀`". If `L₁` and `L₂` are compatible at `t_k`
and the limits keep the genus, the rows `k` of `adj A₁` and `adj A₂` agree: they are cofactors of
column `k`, and the other columns agree (Lemma 69). -/
theorem CompatibleAt.adjugate_eq (hc : CompatibleAt L₁ L₂ M₁₀ M₂₀)
    (hg₁ : M₁₀.graph.genus = M₁.graph.genus) (hg₂ : M₂₀.graph.genus = M₂.graph.genus) :
    L₁.matrix.adjugate (L₁.tree t₁) = L₂.matrix.adjugate (L₂.tree t₂) := by
  -- Row `k` of `adj A` consists of the cofactors of column `k`, the minors of `A` without column
  -- `k`; outside column `k` the matrices agree (Lemma 69).
  rw [← hc.2.2.1]
  funext j
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos j).ne'
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.adjugate_fin_succ_eq_det_submatrix]
  congr 2
  ext a b
  exact hc.matrix_apply_of_ne hg₁ hg₂ _ (Fin.succAbove_ne _ _)

omit [T₁.Loopless] [T₂.Loopless] in
/-- A term of `σ`: an edge `e` in an edge `h₀` of `H` contributes `c_{h₀} / |e|` (the edges of `H`
are chains, so `h₀` is the only one containing `e`). -/
private theorem sigma_term_eq {α β : Type*} {T : Graph α β} [T.Loopless] {n : ℕ}
    {M : GluingDatum T d} (L : M.Labelling m n) (c : Fin m → ℝ) (e : E(M.graph))
    {h₀ : E(combinatorialType M.graph)} (he : e.val ∈ h₀.val) :
    ∑ᶠ (h : E(combinatorialType M.graph)) (_ : e.val ∈ h.val),
      c (L.source h) / M.toDTMorphism.edgeIndex e =
        c (L.source h₀) / M.toDTMorphism.edgeIndex e := by
  classical
  have : Finite E(combinatorialType M.graph) := by
    have : Finite E(T) := M.finite_edgeSet.to_subtype
    have : Finite V(T) := M.finite_vertexSet.to_subtype
    have : Finite V(M.graph) := by rw [vertexSet_graph]; infer_instance
    have : Finite E(M.graph) := by rw [edgeSet_graph]; infer_instance
    exact ((Set.toFinite _).image (chain M.graph)).subset edgeSet_combinatorialType_subset
      |>.to_subtype
  rw [finsum_eq_single _ h₀ fun h hh ↦ by
    have : ¬ e.val ∈ h.val := fun hxh ↦
      hh (Subtype.ext ((val_eq_chain_of_mem hxh).trans (val_eq_chain_of_mem he).symm))
    have := isEmpty_Prop.mpr this
    exact finsum_of_isEmpty _, finsum_eq_if]
  simp only [he, ↓reduceIte]

omit [T₁.Loopless] [T₂.Loopless] in
/-- A term of `σ` for an edge in no edge of `H` is `0`. -/
private theorem sigma_term_eq_zero {α β : Type*} {T : Graph α β} [T.Loopless] {n : ℕ}
    {M : GluingDatum T d} (L : M.Labelling m n) (c : Fin m → ℝ) (e : E(M.graph))
    (he : ∀ h : E(combinatorialType M.graph), e.val ∉ h.val) :
    ∑ᶠ (h : E(combinatorialType M.graph)) (_ : e.val ∈ h.val),
      c (L.source h) / M.toDTMorphism.edgeIndex e = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun h ↦ by
    have := isEmpty_Prop.mpr (he h)
    exact finsum_of_isEmpty _

/-- DV19, Lemma 84, second part (`σ₀(J, j) = σ^(q)(J, j)` for `j ≠ 1`), as a comparison of two
members. Let `f : M₁₀ → M₂₀` witness the compatibility of `L₁` and `L₂`, the limits keeping the
genus. For an edge `s ≠ t₁` of `T₁` and the edges `⟨s, [j]⟩`, `j ∈ J`, above it, `σ` in `M₁` equals
`σ` in `M₂` of the edges `⟨τ(s), [π_s(j)]⟩`, for every `c`. -/
theorem CompatibleVia.sigma_eq {f : M₁₀.Iso M₂₀} (hf : CompatibleVia L₁ L₂ f) (h₁ : M₁₀.IsLimit M₁)
    (h₂ : M₂₀.IsLimit M₂) (hg₁ : M₁₀.graph.genus = M₁.graph.genus)
    (hg₂ : M₂₀.graph.genus = M₂.graph.genus) (c : Fin m → ℝ) (s : E(T₁.contract {t₁.val}))
    (J : Set (Fin d)) :
    L₁.sigma c {e | ∃ j ∈ J, e.val = ⟨ofContractEdge s, Quotient.mk _ j⟩} =
      L₂.sigma c {e | ∃ j ∈ J,
        e.val = ⟨ofContractEdge (f.tree.edgeEquiv s), Quotient.mk _ (f.edgePerm s j)⟩} := by
  -- Both sides are sums over the edges `e₀ = ⟨s, [j]⟩` of `M₁₀`, through `edgeOver` and `f`; term
  -- by term the sizes agree, danglingness agrees, and so do the labels of the chains (`hf`).
  classical
  have : (T₁.contract {t₁.val}).Loopless := M₁₀.isTree.loopless
  have : (T₂.contract {t₂.val}).Loopless := M₂₀.isTree.loopless
  set S₀ : Set E(M₁₀.graph) := {e₀ | ∃ j ∈ J, e₀.val = ⟨s, Quotient.mk _ j⟩}
  set g₁ : E(M₁₀.graph) → E(M₁.graph) := fun e₀ ↦ ⟨h₁.edgeOver e₀.val, M₁.mem_edgeSet_graph' _⟩
  set g₂ : E(M₂₀.graph) → E(M₂.graph) := fun e₀ ↦ ⟨h₂.edgeOver e₀.val, M₂.mem_edgeSet_graph' _⟩
  have hJ₁ : {e : E(M₁.graph) | ∃ j ∈ J, e.val = ⟨ofContractEdge s, Quotient.mk _ j⟩} =
      g₁ '' S₀ := by
    ext e
    constructor
    · rintro ⟨j, hj, he⟩
      exact ⟨⟨⟨s, Quotient.mk _ j⟩, M₁₀.mem_edgeSet_graph' _⟩, ⟨j, hj, rfl⟩, Subtype.ext he.symm⟩
    · rintro ⟨e₀, ⟨j, hj, he₀⟩, rfl⟩
      refine ⟨j, hj, ?_⟩
      change h₁.edgeOver e₀.val = _
      rw [he₀]
      rfl
  have hJ₂ : {e : E(M₂.graph) | ∃ j ∈ J, e.val =
      ⟨ofContractEdge (f.tree.edgeEquiv s), Quotient.mk _ (f.edgePerm s j)⟩} =
      (g₂ ∘ f.toGraphIso.edgeEquiv) '' S₀ := by
    ext e
    constructor
    · rintro ⟨j, hj, he⟩
      exact ⟨⟨⟨s, Quotient.mk _ j⟩, M₁₀.mem_edgeSet_graph' _⟩, ⟨j, hj, rfl⟩, Subtype.ext he.symm⟩
    · rintro ⟨e₀, ⟨j, hj, he₀⟩, rfl⟩
      refine ⟨j, hj, ?_⟩
      change h₂.edgeOver (f.graphEdge e₀.val) = _
      rw [he₀]
      rfl
  have hg₁inj : Set.InjOn g₁ S₀ := fun a _ b _ hab ↦
    Subtype.ext (h₁.edgeOver_injective (congrArg Subtype.val hab))
  have hg₂inj : Set.InjOn (g₂ ∘ f.toGraphIso.edgeEquiv) S₀ := fun a _ b _ hab ↦
    f.toGraphIso.edgeEquiv.injective
      (Subtype.ext (h₂.edgeOver_injective (congrArg Subtype.val hab)))
  unfold Labelling.sigma
  rw [hJ₁, hJ₂, finsum_mem_image hg₁inj, finsum_mem_image hg₂inj]
  refine finsum_mem_congr rfl fun e₀ he₀ ↦ ?_
  obtain ⟨j, -, he₀j⟩ := he₀
  -- the sizes
  have hidx : M₁.toDTMorphism.edgeIndex (g₁ e₀) =
      M₂.toDTMorphism.edgeIndex ((g₂ ∘ f.toGraphIso.edgeEquiv) e₀) := by
    change M₁.edgeIndex (g₁ e₀) = M₂.edgeIndex (g₂ (f.toGraphIso.edgeEquiv e₀))
    rw [h₁.edgeIndex_edgeOver, h₂.edgeIndex_edgeOver, f.edgeIndex_toGraphIso]
  have : Finite V(T₁.contract {t₁.val}) := M₁₀.finite_vertexSet.to_subtype
  have : Finite V(M₁₀.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite V(T₁) := M₁.finite_vertexSet.to_subtype
  have : Finite E(T₁) := M₁.finite_edgeSet.to_subtype
  have : Finite V(M₁.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(M₁.graph) := by rw [edgeSet_graph]; infer_instance
  have : Finite V(T₂) := M₂.finite_vertexSet.to_subtype
  have : Finite E(T₂) := M₂.finite_edgeSet.to_subtype
  have : Finite V(M₂.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(M₂.graph) := by rw [edgeSet_graph]; infer_instance
  -- danglingness
  have hd₁ : M₁.graph.IsDanglingEdge (g₁ e₀).val ↔ M₁₀.graph.IsDanglingEdge e₀.val :=
    h₁.isDanglingEdge_edgeOver_iff hg₁ e₀.val
  have hd₂ : M₂.graph.IsDanglingEdge ((g₂ ∘ f.toGraphIso.edgeEquiv) e₀).val ↔
      M₁₀.graph.IsDanglingEdge e₀.val :=
    (h₂.isDanglingEdge_edgeOver_iff hg₂ _).trans
      (f.toGraphIso.isDanglingEdge_edgeEquiv_iff M₁₀.connected_graph e₀)
  have hgen : M₁.graph.genus = M₂.graph.genus := by
    rw [← hg₁, ← hg₂, f.toGraphIso.genus_eq]
  by_cases hd : M₁₀.graph.IsDanglingEdge e₀.val
  · rw [sigma_term_eq_zero L₁ c _ fun h hh ↦
        not_isDanglingEdge_of_mem (mem_edgeSet_deleteDangling_of_mem hh) (hd₁.mpr hd),
      sigma_term_eq_zero L₂ c _ fun h hh ↦
        not_isDanglingEdge_of_mem (mem_edgeSet_deleteDangling_of_mem hh) (hd₂.mpr hd)]
  have hnd₁ : (g₁ e₀).val ∈ E(M₁.graph.deleteDangling) := by
    rw [edgeSet_deleteDangling]; exact ⟨(g₁ e₀).prop, fun h' ↦ hd (hd₁.mp h')⟩
  have hnd₂ : ((g₂ ∘ f.toGraphIso.edgeEquiv) e₀).val ∈ E(M₂.graph.deleteDangling) := by
    rw [edgeSet_deleteDangling]
    exact ⟨(g₂ (f.toGraphIso.edgeEquiv e₀)).prop, fun h' ↦ hd (hd₂.mp h')⟩
  by_cases hge : 2 ≤ M₁.graph.genus
  · -- the chains, with equal labels
    let k₁ : E(combinatorialType M₁.graph) := ⟨chain M₁.graph (g₁ e₀).val,
      chain_mem_edgeSet_combinatorialType M₁.connected_graph hge hnd₁⟩
    let k₂ : E(combinatorialType M₂.graph) :=
      ⟨chain M₂.graph ((g₂ ∘ f.toGraphIso.edgeEquiv) e₀).val,
      chain_mem_edgeSet_combinatorialType M₂.connected_graph (hgen ▸ hge) hnd₂⟩
    rw [sigma_term_eq L₁ c _ (h₀ := k₁) (mem_chain_self hnd₁),
      sigma_term_eq L₂ c _ (h₀ := k₂) (mem_chain_self hnd₂), hidx]
    congr 2
    refine hf.2 k₁ k₂ s j ?_ ?_
    · have := mem_chain_self hnd₁
      change h₁.edgeOver e₀.val ∈ _ at this
      rwa [he₀j] at this
    · have := mem_chain_self hnd₂
      change h₂.edgeOver (f.graphEdge e₀.val) ∈ _ at this
      rwa [he₀j] at this
  · -- genus at most 1: no edges of `H` on either side
    rw [sigma_term_eq_zero L₁ c _ fun h _ ↦ hge (two_le_genus_of_mem_edgeSet_combinatorialType
        M₁.connected_graph h.prop),
      sigma_term_eq_zero L₂ c _ fun h _ ↦ hge (hgen ▸ two_le_genus_of_mem_edgeSet_combinatorialType
        M₂.connected_graph h.prop)]

variable [Fintype E(T)] {t : E(T)} [(T.contract {t.val}).Loopless]

/-- A member of `P*(M₀)`-to-be: a gluing datum `M'` of degree `d` on a tree `T'`, with a labelling
`L'` compatible at an edge `t'` with the labelling `L` of `M`, through the limit `M'₀` of `M'` at
`t'` and the limit `M₀` of `M` at `t`. -/
structure CompatibleMember {M : GluingDatum T d} (L : M.Labelling m m)
    (M₀ : GluingDatum (T.contract {t.val}) d) where
  /-- The vertex type of the base tree. -/
  V : Type
  /-- The edge type of the base tree. -/
  E : Type
  /-- The base tree `T'`. -/
  tree : Graph V E
  [loopless : tree.Loopless]
  [fintype : Fintype E(tree)]
  /-- The gluing datum `M'`. -/
  datum : GluingDatum tree d
  /-- Its labelling. -/
  labelling : datum.Labelling m m
  /-- The edge `t'` that is contracted. -/
  edge : E(tree)
  [loopless_contract : (tree.contract {edge.val}).Loopless]
  /-- The limit `M'₀` of `M'` at `t'`. -/
  limit : GluingDatum (tree.contract {edge.val}) d
  compatibleAt : CompatibleAt L labelling M₀ limit

attribute [instance] CompatibleMember.loopless CompatibleMember.fintype
  CompatibleMember.loopless_contract

variable {g : ℤ} {M : GluingDatum T d} {M₀ : GluingDatum (T.contract {t.val}) d}

namespace IsLimit

variable {u v : V(T)}

/-- DV19, §6.3, L2803–2805. Let `M ∈ 𝔽𝔻_g` have the limit `M₀` at `t = uv`, keeping the genus, with
`H(M₀) ≅ H(M)`. Then `val w₀ ∈ {2, 3, 4}` (with `ch w₀ + val w₀ = 4`, Eq. (C)); `val w₀ = 1` would
put a loop of `H(M)` above `t` (Lemma 59), whose contraction lowers the genus of `H`. -/
theorem degree_mem (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph)) :
    (T.contract {t.val}).degree (contractVertex {t.val} u).val ∈ ({2, 3, 4} : Set ℕ) := by
  -- `ch w₀ + val w₀ = 4` (Eq. (C)) and `ch w₀ ≥ 0` give `val w₀ ≤ 4`. `val w₀ = 0` makes `T = {t}`
  -- and `G` a forest (as in Lemma 74); `val w₀ = 1` makes `t` the edge at a leaf next to a divalent
  -- vertex, and the loop of `H(M)` over `t` (Lemma 59) lies above `t`, so `H(M₀)` loses an edge.
  classical
  have hG := M.connected_graph
  have hTt : T.IsTree := M.isTree
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have := Fintype.ofFinite V(T)
  have hcmM : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  obtain ⟨hφ, hFD, hgen⟩ := hM
  have hg2 := IsFD.two_le_genus ⟨hφ, hFD, hgen⟩
  have hgH := genus_combinatorialType hG (by omega)
  obtain ⟨d', hd, -, -⟩ := id hFD
  obtain ⟨-, -, hET, hrk⟩ :=
    (DTMorphism.isFullDimensional_iff M.toDTMorphism hd hφ hG hg2 hTt).mp hFD
  have hfr : M.toDTMorphism.HasFullRank := by
    unfold DTMorphism.HasFullRank
    omega
  have hC := h.change_add_degree huv hg hcmM
  have hch : 0 ≤ M₀.toDTMorphism.change (contractVertex {t.val} u) :=
    finsum_nonneg fun A ↦ finsum_nonneg fun _ ↦ M₀.toDTMorphism.r_nonneg A
  -- Case {val w₀ = 0}
  have h0 : (T.contract {t.val}).degree (contractVertex {t.val} u).val ≠ 0 := by
    intro h0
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
  -- Case {val w₀ = 1}: one of `u, v` is a leaf and the other is divalent.
  have key : ∀ a b : V(T), T.IsLink t.val a.val b.val → T.degree a.val = 2 →
      T.degree b.val = 1 → False := by
    intro a b hab ha hb
    obtain ⟨s₁, s₂, hs12, hs⟩ := exists_inc_iff_of_degree_eq_two ha
    obtain ⟨t', ht'a, htt'⟩ : ∃ t' : E(T), T.Inc t'.val a.val ∧ t ≠ t' := by
      rcases (hs t).mp hab.inc_left with h' | h'
      · exact ⟨s₂, (hs s₂).mpr (.inr rfl), h' ▸ hs12⟩
      · exact ⟨s₁, (hs s₁).mpr (.inl rfl), h' ▸ hs12.symm⟩
    obtain ⟨h₀, hh₀⟩ := DTMorphism.HasFullRank.exists_passesOver _ hfr t
    have hlt := Finite.card_subtype_lt
      (p := fun H : E(combinatorialType M.graph) ↦ ∃ e ∈ H.val, e ∉ M.edgesAbove t) (x := h₀) (by
        rintro ⟨e, he, hne⟩
        obtain ⟨e', -, he'⟩ := exists_eq_chain_of_mem_edgeSet h₀.prop
        have heE : e ∈ E(M.graph) := chain_subset_edgeSet e' (he' ▸ he)
        exact hne (M.toDTMorphism.edgeMap_eq_of_passesOver_of_leaf hG hTt hcmM hfr htt' ha hb
          hab.inc_left ht'a hab.inc_right hh₀ (e := ⟨e, heE⟩) he))
    rw [← h.card_edgeSet_combinatorialType hg] at hlt
    omega
  have hdeg := degree_contract_singleton huv huv.ne
  rw [← contractVertex_val] at hdeg
  have hu1 : 1 ≤ T.degree u.val := by
    simpa using card_le_degree (G := T) (x := u.val) {t} (by simpa using huv.inc_left)
  have hv1 : 1 ≤ T.degree v.val := by
    simpa using card_le_degree (G := T) (x := v.val) {t} (by simpa using huv.inc_right)
  have h1 : (T.contract {t.val}).degree (contractVertex {t.val} u).val ≠ 1 := by
    intro h1
    rw [h1] at hdeg
    by_cases hu2 : T.degree u.val = 2
    · exact key u v huv hu2 (by omega)
    · exact key v u huv.symm (by omega) (by omega)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- DV19, §6.3, L2807: in the setting of `degree_mem`, `r₀(A₀) ≤ 2` for every `A₀` above `w₀`,
since `ch w₀ ≤ 2`. -/
theorem r_le_two (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u) :
    M₀.toDTMorphism.r A₀ ≤ 2 := by
  -- `r₀(A₀) ≤ ch w₀ = 4 - val w₀ ≤ 2` (Eq. (C), `val w₀ ≥ 2`)
  have hcm := (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  have hC := h.change_add_degree huv hg hcm
  have hval := degree_mem h huv hM hg hH
  have hle := M₀.toDTMorphism.r_le_change A₀
  rw [hA₀] at hle
  rcases hval with h2 | h3 | h4
  · rw [h2] at hC; push_cast at hC; omega
  · rw [h3] at hC; push_cast at hC; omega
  · rw [Set.mem_singleton_iff] at h4; rw [h4] at hC; push_cast at hC; omega

omit [(T.contract {t.val}).Loopless] in
/-- DV19, §6.3 and §6.6, L2807 and L2919: if `H(M₀) ≅ H(M)` with `M ∈ 𝔽𝔻_g`, then `H(M₀)` is
trivalent, so every vertex `A₀` of `G₀` has `nd(A₀) ∈ {0, 2, 3}`. -/
theorem ndDegree_mem (h : M₀.IsLimit M) (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (A₀ : V(M₀.graph)) : M₀.graph.ndDegree A₀.val ∈ ({0, 2, 3} : Set ℕ) := by
  -- `H(M₀)` has `3g - 3` edges and genus `g`, hence `2g - 2` vertices; by the handshake lemma and
  -- minimum valency 3 it is trivalent. An essential vertex has `nd` equal to its valency in `H`.
  classical
  have : Finite E(T.contract {t.val}) := Set.finite_coe_iff.mpr M₀.finite_edgeSet
  have : Finite V(T.contract {t.val}) := Set.finite_coe_iff.mpr M₀.finite_vertexSet
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have hG₀ : M₀.graph.Connected := M₀.connected_graph
  have hg2 : 2 ≤ M₀.graph.genus := hg ▸ IsFD.two_le_genus hM
  have hpf := (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1
  have hEH : (Nat.card E(combinatorialType M₀.graph) : ℤ) = 3 * M₀.graph.genus - 3 := by
    rw [hH, hg, hpf.2.1]; exact hpf.2.2.2.2.2.2
  have hgH := genus_combinatorialType hG₀ (by omega)
  have hV : (V(combinatorialType M₀.graph).ncard : ℤ) = 2 * M₀.graph.genus - 2 := by
    have := genus_def (combinatorialType M₀.graph)
    rw [Nat.card_coe_set_eq] at hEH
    omega
  -- Trivalence.
  have hs := (combinatorialType M₀.graph).sum_toFinset_degree
  set VH := (Set.toFinite V(combinatorialType M₀.graph)).toFinset with hVH
  have h3 : ∀ x ∈ VH, 3 ≤ (combinatorialType M₀.graph).degree x := fun x hx ↦
    three_le_degree_combinatorialType hG₀ hg2 ((Set.Finite.mem_toFinset _).mp hx)
  have htri : ∀ x ∈ V(combinatorialType M₀.graph), (combinatorialType M₀.graph).degree x = 3 := by
    have hsum : ∑ _x ∈ VH, 3 = ∑ x ∈ VH, (combinatorialType M₀.graph).degree x := by
      rw [hs, Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      rw [Nat.card_coe_set_eq] at hEH
      omega
    intro x hx
    exact ((Finset.sum_eq_sum_iff_of_le h3).mp hsum x
      ((Set.Finite.mem_toFinset _).mpr hx)).symm
  -- The three kinds of vertex.
  by_cases hd : M₀.graph.IsDanglingVertex A₀.val
  · have hinc : M₀.graph.deleteDangling.incidenceSet A₀.val = ∅ :=
      Set.eq_empty_of_forall_notMem fun e he ↦ by
        have hmem := he.vertex_mem
        rw [vertexSet_deleteDangling] at hmem
        exact hmem.2 hd
    left
    rw [ndDegree, incidenceCount_def, hinc, Set.ncard_empty]
  have hmem : A₀.val ∈ V(M₀.graph.deleteDangling) := by
    rw [vertexSet_deleteDangling]; exact ⟨A₀.prop, hd⟩
  rw [ndDegree, ← degree_eq_incidenceCount]
  by_cases h2 : M₀.graph.deleteDangling.degree A₀.val = 2
  · right; left; exact h2
  · right; right
    have hx : A₀.val ∈ essentialVertices M₀.graph := ⟨hmem, h2⟩
    rw [← degree_combinatorialType hG₀ hg2 hx]
    exact htri _ hx

end IsLimit

end GluingDatum

end DV19
