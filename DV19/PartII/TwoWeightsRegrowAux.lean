/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.TwoWeights
public import DV19.Constructions.W2Members
public import DV19.Constructions.W2Self
public import DV19.Constructions.W3

/-!
# The column relation of the two members of Cases {w3-r1-nd2} and {w2-r1-nd2}

For Var26, Prop. 2.25, Case 2: the columns of the contracted and of the regrown edge add up to the
sum of two columns that `M` and the other member have in common. The argument is the one of the
determinant formulas of DV19, §6.7, run for an arbitrary vector instead of the cofactor row: at each
vertex above `w₀` the pictures of the two members together carry the non-dangling edges at that
vertex above the two target edges.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type} {T : Graph α β} {d m : ℕ} [T.Loopless] [Fintype E(T)] {g : ℤ}
  {t : E(T)} [(T.contract {t.val}).Loopless] {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u v : V(T)}

omit [Fintype E(T)] in
/-- `σ(c, φ⁻¹(t_j)) = (c A)_j`, for any vector `c` indexed by the labels of the edges of `H`. -/
theorem Labelling.sigma_edgesAbove_eq {M' : GluingDatum T d} (L : M'.Labelling m m) (c : Fin m → ℝ)
    (j : Fin m) :
    L.sigma c {e | M'.toDTMorphism.edgeMap e = L.tree.symm j} = ∑ i, c i * L.matrix i j := by
  classical
  have : Finite E(T) := M'.finite_edgeSet.to_subtype
  have : Finite E(M'.graph) := by rw [edgeSet_graph]; infer_instance
  have := Fintype.ofFinite E(M'.graph)
  have := Fintype.ofFinite E(combinatorialType M'.graph)
  simp only [Labelling.sigma, Labelling.matrix, Matrix.reindex_apply, Matrix.submatrix_apply,
    DTMorphism.edgeLengthMatrix, finsum_eq_sum_of_fintype, finsum_eq_if, Set.mem_ofPred_eq]
  rw [← L.source.sum_comp]
  simp only [Equiv.symm_apply_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases h1 : M'.toDTMorphism.edgeMap e = L.tree.symm j
  · simp only [h1, ↓reduceIte, and_true]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    by_cases h2 : e.val ∈ h.val <;> simp [h2, div_eq_mul_inv]
  · simp [h1]

/-- A walk of a forest given by its vertices and edges, with distinct edges, has distinct
vertices. -/
theorem _root_.Graph.IsForest.injective_of_isLink {α' β' : Type*} {F : Graph α' β'}
    (hF : F.IsForest) {n : ℕ} (x : Fin (n + 1) → α') (s : Fin n → β')
    (hs : ∀ i, F.IsLink (s i) (x i.castSucc) (x i.succ)) (hinj : Function.Injective s) :
    Function.Injective x := by
  have key : ∀ (n : ℕ) (x : Fin (n + 1) → α') (s : Fin n → β'),
      (∀ i, F.IsLink (s i) (x i.castSucc) (x i.succ)) →
      ∃ p : F.Walk (x 0) (x (Fin.last n)), p.edges = List.ofFn s ∧ p.support = List.ofFn x := by
    intro n
    induction n with
    | zero => exact fun x s _ ↦ ⟨Walk.nil, by simp, by simp [List.ofFn_succ]⟩
    | succ n ih =>
      intro x s hs
      obtain ⟨p, hpe, hps⟩ := ih (fun i ↦ x i.succ) (fun i ↦ s i.succ) fun i ↦ by
        have := hs i.succ
        rwa [← Fin.succ_castSucc] at this
      refine ⟨Walk.cons (s 0) (hs 0) p, ?_, ?_⟩
      · refine (Walk.edges_cons ..).trans ?_
        rw [hpe, List.ofFn_succ (f := s)]
      · refine (Walk.support_cons ..).trans ?_
        rw [hps, List.ofFn_succ (f := x)]
  obtain ⟨p, hpe, hps⟩ := key n x s hs
  have htr : p.IsTrail := by
    rw [Walk.isTrail_def, hpe]
    exact List.nodup_ofFn.mpr hinj
  have := ((hF.isPath_iff_isTrail p).mpr htr).support_nodup
  rw [hps] at this
  exact List.nodup_ofFn.mp this

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- An edge of the limit meets a vertex exactly when the edge of `G` over it meets a vertex that
contracts to it. -/
theorem IsLimit.inc_iff (h : M₀.IsLimit M) (x : E(M₀.graph)) (Y : V(M₀.graph)) :
    M₀.graph.Inc x.val Y.val ↔
      ∃ B : V(M.graph), ContractsTo M₀ M B Y ∧ M.graph.Inc (h.edgeOver x.val) B.val := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨X, hX⟩ := h.contractVertexEquiv.surjective Y
    obtain ⟨Z, hZ⟩ := h.contractVertexEquiv.surjective ⟨z, hz.right_mem⟩
    have hX' : h.contractBelow X.val = Y.val := congrArg Subtype.val hX
    have hZ' : h.contractBelow Z.val = z := congrArg Subtype.val hZ
    rw [← hX', ← hZ', h.isLink_contractBelow_iff, contract_isLink] at hz
    obtain ⟨⟨p, q, hpq, hp, -⟩, -⟩ := hz
    refine ⟨⟨p, hpq.left_mem⟩, ?_, hpq.inc_left⟩
    rw [h.contractsTo_iff_below_eq, ← hX', ← hp, h.contractBelow_mk]
  · rintro ⟨B, hB, z, hz⟩
    have hl : (M.graph.contract (M.edgesAbove t)).IsLink (h.edgeOver x.val)
        (Quot.mk _ B.val) (Quot.mk _ z) :=
      contract_isLink.mpr ⟨⟨B.val, z, hz, rfl, rfl⟩, (h.edgeOver_mem x.val).2⟩
    rw [← h.isLink_contractBelow_iff, h.contractBelow_mk,
      (h.contractsTo_iff_below_eq B Y).mp hB] at hl
    exact hl.inc_left

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- A vertex of `G` over a vertex of `T` that is not an end of `t` is the only vertex of `G` that
contracts to its image. -/
theorem IsLimit.eq_of_below_eq (h : M₀.IsLimit M) {A B : Σ y : V(T), Quotient (M.vertexRel y)}
    (hA : ∀ y : V(T), T.Inc t.val y.val → A.1 ≠ y) (hAB : h.below B = h.below A) : B = A := by
  have h1 : Quot.mk (M.graph.ContractLink (M.edgesAbove t)) B = Quot.mk _ A :=
    h.contractBelow_injective (by rw [h.contractBelow_mk, h.contractBelow_mk, hAB])
  have key : ∀ X Y : Σ y : V(T), Quotient (M.vertexRel y),
      Relation.EqvGen (M.graph.ContractLink (M.edgesAbove t)) X Y → (X = A ↔ Y = A) := by
    intro X Y hXY
    induction hXY with
    | rel X Y hl =>
      obtain ⟨e, he, hl⟩ := hl
      obtain ⟨hT, -⟩ := M.graph_isLink.mp hl
      change e.1 = t at he
      rw [he] at hT
      constructor
      · rintro rfl
        exact absurd rfl (hA _ hT.inc_left)
      · rintro rfl
        exact absurd rfl (hA _ hT.inc_right)
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (key _ _ (Quot.eqvGen_exact h1)).mpr rfl

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- At a vertex of `G` that is not above an end of `t`, the limit keeps the non-dangling edges. -/
theorem IsLimit.ndEdge_iff (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    {A : V(M.graph)} {C : V(M₀.graph)} (hA : ∀ y : V(T), T.Inc t.val y.val → A.val.1 ≠ y)
    (hC : ContractsTo M₀ M A C) (f : E(M.graph)) :
    f ∈ M.graph.ndEdges A.val ↔
      ∃ x : E(M₀.graph), h.edgeOver x.val = f.val ∧ x ∈ M₀.graph.ndEdges C.val := by
  have key : ∀ x : E(M₀.graph), M₀.graph.Inc x.val C.val ↔
      M.graph.Inc (h.edgeOver x.val) A.val := by
    intro x
    rw [h.inc_iff]
    refine ⟨fun ⟨B, hB, hi⟩ ↦ ?_, fun hi ↦ ⟨A, hC, hi⟩⟩
    have : B.val = A.val := h.eq_of_below_eq hA (by
      rw [(h.contractsTo_iff_below_eq B C).mp hB, (h.contractsTo_iff_below_eq A C).mp hC])
    rwa [← this]
  constructor
  · rintro ⟨hi, hd⟩
    have hf : f.val.1 ≠ t := by
      intro hf
      obtain ⟨hT, -⟩ := M.graph_inc.mp hi
      rw [hf] at hT
      exact hA A.val.1 hT rfl
    obtain ⟨x, hx⟩ := h.exists_edgeOver_eq (e := f.val)
      ⟨M.mem_edgeSet_graph' _, fun h' ↦ hf h'⟩
    refine ⟨⟨x, M₀.mem_edgeSet_graph' x⟩, hx, ?_, ?_⟩
    · rw [key, hx]
      exact hi
    · intro hdx
      exact hd (hx ▸ (h.isDanglingEdge_edgeOver_iff hg x).mpr hdx)
  · rintro ⟨x, hx, hi, hd⟩
    refine ⟨?_, fun hdf ↦ hd ?_⟩
    · rw [← hx, ← key]
      exact hi
    · rw [← hx] at hdf
      exact (h.isDanglingEdge_edgeOver_iff hg x.val).mp hdf

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- At a vertex of `G` that is not above an end of `t`, the limit keeps the non-dangling
valency. -/
theorem IsLimit.ndDegree_eq (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    {A : V(M.graph)} {C : V(M₀.graph)} (hA : ∀ y : V(T), T.Inc t.val y.val → A.val.1 ≠ y)
    (hC : ContractsTo M₀ M A C) [M.graph.Loopless] [M₀.graph.Loopless] :
    M.graph.ndDegree A.val = M₀.graph.ndDegree C.val := by
  rw [ndDegree_eq_ncard_ndEdges, ndDegree_eq_ncard_ndEdges]
  set ι : E(M₀.graph) → E(M.graph) := fun x ↦ ⟨h.edgeOver x.val, M.mem_edgeSet_graph' _⟩ with hι
  have hinj : Function.Injective ι := fun p q hpq ↦
    Subtype.ext (h.edgeOver_injective (congrArg Subtype.val hpq))
  have himg : M.graph.ndEdges A.val = ι '' M₀.graph.ndEdges C.val := by
    ext f
    rw [h.ndEdge_iff hg hA hC]
    constructor
    · rintro ⟨x, hx, hm⟩
      exact ⟨x, hm, Subtype.ext hx⟩
    · rintro ⟨x, hm, rfl⟩
      exact ⟨x, rfl, hm⟩
  rw [himg, Set.ncard_image_of_injective _ hinj]

/-- **The path in the other member.** Let `h` be the path `B 0 –e 0– ⋯ –e (ν-1)– B ν` in `M`,
with `e (i+1)` the edge above `t`, and let `N` be a member whose picture at `A₀` (the vertex of `G₀`
below `B (i+1)` and `B (i+2)`) is one edge. Then in `N` the edge of `H` through that picture is
again a path of `ν` edges, with the picture's edge in place `i+1` and the other indices those of
`M`. -/
theorem exists_path_of_picture (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus) {L : M.Labelling m m}
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    (hh : E(combinatorialType M.graph)) {ν : ℕ} (B : Fin (ν + 1) → V(M.graph))
    (e : Fin ν → E(M.graph)) (he : Function.Injective e)
    (hlink : ∀ j, M.graph.IsLink (e j).val (B j.castSucc).val (B j.succ).val)
    (hmem : ∀ x, x ∈ hh.val ↔ ∃ j, (e j).val = x) {i : ℕ} (hi : i + 2 < ν)
    (ht : M.toDTMorphism.edgeMap (e ⟨i + 1, by omega⟩) = t)
    (hinje : ∀ j k, M.toDTMorphism.edgeMap (e j) = M.toDTMorphism.edgeMap (e k) → j = k)
    (hinjB : Function.Injective fun j ↦ M.toDTMorphism.vertexMap (B j))
    (hu : M.toDTMorphism.vertexMap (B ⟨i + 1, by omega⟩) = u)
    (hv : M.toDTMorphism.vertexMap (B ⟨i + 2, by omega⟩) = v)
    (hinner : ∀ j (hj : j + 1 < ν), M.graph.ndDegree (B ⟨j + 1, by omega⟩).val = 2)
    (hfirst : M.graph.ndDegree (B 0).val ≠ 2)
    (hlast : M.graph.ndDegree (B (Fin.last ν)).val ≠ 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (a c : E(M₀.graph)) (ha : h.edgeOver a.val = (e ⟨i, by omega⟩).val)
    (hc : h.edgeOver c.val = (e ⟨i + 2, hi⟩).val)
    (hA₀nd : M₀.graph.ndEdges A₀.val = {a, c})
    (PN : LocalPicture M₀ A₀ m) (hPN : N.HasPictureVia f A₀ PN) (hlen : PN.length = 1) :
    ∃ (h' : E(combinatorialType N.datum.graph)) (B' : Fin (ν + 1) → V(N.datum.graph))
      (e' : Fin ν → E(N.datum.graph)) (k₀ : Fin PN.length),
      N.labelling.source h' = PN.edgeLabel k₀ ∧ Function.Injective e' ∧
      (∀ j, N.datum.graph.IsLink (e' j).val (B' j.castSucc).val (B' j.succ).val) ∧
      (∀ x, x ∈ h'.val ↔ ∃ j, (e' j).val = x) ∧
      N.datum.toDTMorphism.edgeMap (e' ⟨i + 1, by omega⟩) = N.edge ∧
      ∀ j : Fin ν, N.datum.toDTMorphism.edgeIndex (e' j) =
        if j.val = i + 1 then PN.edgeSize k₀ else M.toDTMorphism.edgeIndex (e j) := by
  classical
  obtain ⟨BN, eN, hBNi, heN, hBr, her, hPl, -, hsize, hlabel, hatt⟩ := hPN
  set k₀ : Fin PN.length := ⟨0, by omega⟩ with hk₀
  have hk : ∀ k : Fin PN.length, k = k₀ := fun k ↦ Fin.ext (by
    have := k.isLt
    simp [hk₀]
    omega)
  have hNg : 2 ≤ N.datum.graph.genus := by
    rw [hN.1.2.1, ← hM.2.2]
    exact IsFD.two_le_genus hM
  have hNG := N.datum.connected_graph
  have hgN : N.limit.graph.genus = N.datum.graph.genus := N.genus_limit hM hg hN f
  -- the ends of the new edge
  obtain ⟨x₁, y₁, hxy⟩ : ∃ x y : V(N.tree), N.tree.IsLink N.edge.val x.val y.val := by
    obtain ⟨p, q, hpq⟩ := exists_isLink_of_mem_edgeSet N.edge.prop
    exact ⟨⟨p, hpq.left_mem⟩, ⟨q, hpq.right_mem⟩, hpq⟩
  have : (N.tree.contract {N.edge.val}).Loopless := N.limit.isTree.loopless
  have hfw := N.vertexEquiv_eq_contractVertex h huv hg hM.isChangeMinimal hN.1.2.2.1 f hxy
  have hyx : contractVertex {N.edge.val} y₁ = contractVertex {N.edge.val} x₁ :=
    Subtype.ext ((mk_eq_mk_iff_of_isLink hxy).mpr (.inr rfl))
  -- the vertices of `G₀` below the vertices of the path
  set C : Fin (ν + 1) → V(M₀.graph) := fun j ↦
    ⟨h.below (B j).val, M₀.mem_vertexSet_graph _⟩ with hC
  have hBC : ∀ j, ContractsTo M₀ M (B j) (C j) := fun j ↦
    (h.contractsTo_iff_below_eq _ _).mpr rfl
  have hCmap : ∀ j, M₀.toDTMorphism.vertexMap (C j) =
      contractVertex {t.val} (M.toDTMorphism.vertexMap (B j)) := fun j ↦ rfl
  -- away from `i+1` and `i+2` they are not above `w₀`
  have hfar : ∀ j : Fin (ν + 1), j.val ≠ i + 1 → j.val ≠ i + 2 →
      M₀.toDTMorphism.vertexMap (C j) ≠ contractVertex {t.val} u := by
    intro j h1 h2 hcon
    have hcases : M.toDTMorphism.vertexMap (B j) = u ∨ M.toDTMorphism.vertexMap (B j) = v :=
      ((mk_eq_mk_iff_of_isLink huv).mp (congrArg Subtype.val hcon)).imp Subtype.ext Subtype.ext
    rcases hcases with h3 | h3
    · have := hinjB (h3.trans hu.symm)
      exact h1 (by rw [this])
    · have := hinjB (h3.trans hv.symm)
      exact h2 (by rw [this])
  -- the two ends of `a`, `c` at `A₀`
  have haA : a ∈ M₀.graph.ndEdges A₀.val := by rw [hA₀nd]; exact Set.mem_insert _ _
  have hcA : c ∈ M₀.graph.ndEdges A₀.val := by rw [hA₀nd]; exact Set.mem_insert_of_mem _ rfl
  set A' := f.toGraphIso.vertexEquiv A₀ with hA'
  have hA'map : N.limit.toDTMorphism.vertexMap A' = contractVertex {N.edge.val} x₁ := by
    rw [hA', N.vertexMap_vertexEquiv, hA₀, hfw]
  -- incidence through `f`
  have hfinc : ∀ (z : E(M₀.graph)) (Y : V(M₀.graph)),
      N.limit.graph.Inc (f.toGraphIso.edgeEquiv z).val (f.toGraphIso.vertexEquiv Y).val ↔
        M₀.graph.Inc z.val Y.val := by
    intro z Y
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨W, hW⟩ := f.toGraphIso.vertexEquiv.surjective ⟨w, hw.right_mem⟩
      have hW' : (f.toGraphIso.vertexEquiv W).val = w := congrArg Subtype.val hW
      rw [← hW'] at hw
      exact ((f.toGraphIso.map_isLink_iff z Y W).mp hw).inc_left
    · rintro ⟨w, hw⟩
      exact ((f.toGraphIso.map_isLink_iff z Y ⟨w, hw.right_mem⟩).mpr hw).inc_left
  have hfdang : ∀ z : E(M₀.graph), N.limit.graph.IsDanglingEdge (f.toGraphIso.edgeEquiv z).val ↔
      M₀.graph.IsDanglingEdge z.val := fun z ↦
    f.toGraphIso.isDanglingEdge_edgeEquiv_iff M₀.connected_graph z
  -- the edges of `N` over the edges of `M₀`
  set ι : E(M₀.graph) → E(N.datum.graph) := fun z ↦
    ⟨N.isLimit.edgeOver (f.toGraphIso.edgeEquiv z).val, N.datum.mem_edgeSet_graph' _⟩ with hι
  have hιinj : Function.Injective ι := fun p q hpq ↦ f.toGraphIso.edgeEquiv.injective
    (Subtype.ext (N.isLimit.edgeOver_injective (congrArg Subtype.val hpq)))
  have hιt : ∀ z, (ι z).val.1 ≠ N.edge := fun z hz ↦
    (N.isLimit.edgeOver_mem (f.toGraphIso.edgeEquiv z).val).2 hz
  have hιinc : ∀ (z : E(M₀.graph)) (Y : V(M₀.graph)), M₀.graph.Inc z.val Y.val →
      ∃ β : V(N.datum.graph), ContractsTo N.limit N.datum β (f.toGraphIso.vertexEquiv Y) ∧
        N.datum.graph.Inc (ι z).val β.val := by
    intro z Y hz
    exact (N.isLimit.inc_iff _ _).mp ((hfinc z Y).mpr hz)
  have hιdang : ∀ z, N.datum.graph.IsDanglingEdge (ι z).val ↔ M₀.graph.IsDanglingEdge z.val :=
    fun z ↦ (N.isLimit.isDanglingEdge_edgeOver_iff hgN _).trans (hfdang z)
  have hιidx : ∀ z, N.datum.toDTMorphism.edgeIndex (ι z) = M₀.edgeIndex z := fun z ↦
    (N.isLimit.edgeIndex_edgeOver _).trans (f.edgeIndex_toGraphIso z)
  -- away from `w₀` there is one vertex of `N` over each vertex of `G₀`
  have huniq : ∀ (Y : V(M₀.graph)), M₀.toDTMorphism.vertexMap Y ≠ contractVertex {t.val} u →
      ∀ β : V(N.datum.graph), ContractsTo N.limit N.datum β (f.toGraphIso.vertexEquiv Y) →
      (∀ y : V(N.tree), N.tree.Inc N.edge.val y.val → β.val.1 ≠ y) ∧
      ∀ γ : V(N.datum.graph), ContractsTo N.limit N.datum γ (f.toGraphIso.vertexEquiv Y) →
        γ = β := by
    intro Y hY β hβ
    have hend : ∀ y : V(N.tree), N.tree.Inc N.edge.val y.val → β.val.1 ≠ y := by
      intro y hy h1
      refine hY (f.tree.vertexEquiv.injective ?_)
      rw [hfw, ← N.vertexMap_vertexEquiv]
      have h2 : f.toGraphIso.vertexEquiv Y = ⟨N.isLimit.below β.val, N.limit.mem_vertexSet_graph
          _⟩ :=
        Subtype.ext ((N.isLimit.contractsTo_iff_below_eq _ _).mp hβ).symm
      have h3 : N.limit.toDTMorphism.vertexMap (f.toGraphIso.vertexEquiv Y) =
          contractVertex {N.edge.val} (N.datum.toDTMorphism.vertexMap β) := by
        rw [h2]
        rfl
      have h4 : N.datum.toDTMorphism.vertexMap β = y := Subtype.ext (congrArg Subtype.val h1)
      rw [h3, h4]
      rcases hy.eq_or_eq_of_isLink hxy with h5 | h5
      · rw [show y = x₁ from Subtype.ext h5]
      · rw [show y = y₁ from Subtype.ext h5, hyx]
    refine ⟨hend, fun γ hγ ↦ Subtype.ext (N.isLimit.eq_of_below_eq hend ?_)⟩
    rw [(N.isLimit.contractsTo_iff_below_eq _ _).mp hβ,
      (N.isLimit.contractsTo_iff_below_eq _ _).mp hγ]
  have hex : ∀ Y : V(M₀.graph), ∃ β : V(N.datum.graph),
      ContractsTo N.limit N.datum β (f.toGraphIso.vertexEquiv Y) := by
    intro Y
    obtain ⟨X, hX⟩ := N.isLimit.contractVertexEquiv.surjective (f.toGraphIso.vertexEquiv Y)
    obtain ⟨β, hβ, hβz⟩ := X.prop
    refine ⟨⟨β, hβ⟩, (N.isLimit.contractsTo_iff_below_eq _ _).mpr ?_⟩
    have h1 : N.isLimit.contractBelow X.val = (f.toGraphIso.vertexEquiv Y).val :=
      congrArg Subtype.val hX
    rwa [← hβz] at h1
  choose β₀ hβ₀ using hex
  -- the picture: one edge `eN k₀`, from `BN k₀.castSucc` to `BN k₀.succ`
  have heN0 : N.datum.toDTMorphism.edgeMap (eN k₀) = N.edge ∧
      ¬ N.datum.graph.IsDanglingEdge (eN k₀).val := by
    have := (her (eN k₀)).mp ⟨k₀, rfl⟩
    exact ⟨Subtype.ext (congrArg Subtype.val this.1.1), this.2⟩
  have heN0' : (eN k₀).val.1 = N.edge := ((her (eN k₀)).mp ⟨k₀, rfl⟩).1.1
  have hBN : ∀ q : Fin (PN.length + 1), ContractsTo N.limit N.datum (BN q) A' ∧
      ¬ N.datum.graph.IsDanglingVertex (BN q).val := fun q ↦ (hBr _).mp ⟨q, rfl⟩
  have htwo : ∀ q : Fin (PN.length + 1), q = k₀.castSucc ∨ q = k₀.succ := by
    intro q
    have h1 := q.isLt
    rcases Nat.eq_zero_or_pos q.val with h0 | h0
    · exact .inl (Fin.ext (by simp [hk₀, h0]))
    · exact .inr (Fin.ext (by simp [hk₀]; omega))
  have hBN' := hBN
  -- an edge of `N` over an edge of the limit has not both ends over one vertex
  have hnoloop : ∀ (z : E(M₀.graph)) (β γ : V(N.datum.graph)),
      ContractsTo N.limit N.datum β A' → ContractsTo N.limit N.datum γ A' →
      ¬ N.datum.graph.IsLink (N.isLimit.edgeOver (f.toGraphIso.edgeEquiv z).val) β.val γ.val := by
    intro z β γ hβ hγ hl
    have h1 : (N.datum.graph.contract (N.datum.edgesAbove N.edge)).IsLink
        (N.isLimit.edgeOver (f.toGraphIso.edgeEquiv z).val) (Quot.mk _ β.val) (Quot.mk _ γ.val) :=
      contract_isLink.mpr ⟨⟨_, _, hl, rfl, rfl⟩, (N.isLimit.edgeOver_mem _).2⟩
    rw [← N.isLimit.isLink_contractBelow_iff, N.isLimit.contractBelow_mk,
      N.isLimit.contractBelow_mk, (N.isLimit.contractsTo_iff_below_eq _ _).mp hβ,
      (N.isLimit.contractsTo_iff_below_eq _ _).mp hγ] at h1
    exact h1.ne rfl
  -- the picture attaches `x` at `A₀` to an end of the edge of `N` over `x`
  have hattι : ∀ x : M₀.graph.ndEdges A₀.val,
      N.datum.graph.Inc (ι x.val) (BN (PN.attach x)).val := by
    intro x
    obtain ⟨⟨s, cl⟩, hsc⟩ : ∃ p, p = f.graphEdge x.val.val := ⟨_, rfl⟩
    obtain ⟨j, hj⟩ := Quotient.exists_rep cl
    have hatt' := hatt x s j (by rw [hj, hsc])
    have hedge : (⟨ofContractEdge s, Quotient.mk _ j⟩ :
        Σ s' : E(N.tree), Quotient (N.datum.edgeRel s')) = (ι x.val).val := by
      change _ = N.isLimit.edgeOver (f.graphEdge x.val.val)
      rw [← hsc, ← hj]
      rfl
    rwa [hedge] at hatt'
  -- the non-dangling edges of `N` at a vertex of the picture
  have hatBN : ∀ (q : Fin (PN.length + 1)) (g : E(N.datum.graph)),
      g ∈ N.datum.graph.ndEdges (BN q).val →
      g = eN k₀ ∨ ∃ x : M₀.graph.ndEdges A₀.val, g = ι x.val ∧ PN.attach x = q := by
    intro q g hg'
    obtain ⟨hgi, hgd⟩ := hg'
    by_cases hgt : g.val.1 = N.edge
    · left
      have : g ∈ Set.range eN := (her g).mpr ⟨⟨hgt, BN q, hgi, (hBN q).1⟩, hgd⟩
      obtain ⟨k, rfl⟩ := this
      rw [hk k]
    · right
      obtain ⟨z, hz⟩ := N.isLimit.exists_edgeOver_eq (e := g.val)
        ⟨N.datum.mem_edgeSet_graph' _, fun h' ↦ hgt h'⟩
      obtain ⟨x, hx⟩ := f.toGraphIso.edgeEquiv.surjective ⟨z, N.limit.mem_edgeSet_graph' z⟩
      have hιx : ι x = g := by
        apply Subtype.ext
        simp only [hι, hx]
        exact hz
      have hxd : ¬ M₀.graph.IsDanglingEdge x.val := by
        rw [← hιdang, hιx]
        exact hgd
      have hxi : M₀.graph.Inc x.val A₀.val := by
        rw [← hfinc, N.isLimit.inc_iff]
        refine ⟨BN q, (hBN q).1, ?_⟩
        rw [show N.isLimit.edgeOver (f.toGraphIso.edgeEquiv x).val = g.val from
          congrArg Subtype.val hιx]
        exact hgi
      refine ⟨⟨x, hxi, hxd⟩, hιx.symm, ?_⟩
      have hatt' := hattι ⟨x, hxi, hxd⟩
      rw [hιx] at hatt'
      -- otherwise both ends of `g` contract to `A'`, and `f x` would be a loop of the limit
      by_contra hne
      have hBne : (BN (PN.attach ⟨x, hxi, hxd⟩)).val ≠ (BN q).val := fun h1 ↦
        hne (hBNi (Subtype.ext h1))
      have hl2 : N.datum.graph.IsLink g.val (BN (PN.attach ⟨x, hxi, hxd⟩)).val (BN q).val := by
        obtain ⟨w, hw⟩ := hatt'
        rcases hgi.eq_or_eq_of_isLink hw with h1 | h1
        · exact absurd h1.symm hBne
        · exact h1 ▸ hw
      exact hnoloop x _ _ (hBN' _).1 (hBN' q).1 (by
        rw [show N.isLimit.edgeOver (f.toGraphIso.edgeEquiv x).val = g.val from
          congrArg Subtype.val hιx]
        exact hl2)
  -- the two attachment points are the two ends of the edge of the picture
  set qa := PN.attach ⟨a, haA⟩ with hqa
  set qc := PN.attach ⟨c, hcA⟩ with hqc
  have hac : a ≠ c := by
    intro h1
    have h2 : (e ⟨i, by omega⟩).val = (e ⟨i + 2, hi⟩).val := by rw [← ha, ← hc, h1]
    have := congrArg Fin.val (he (Subtype.ext h2))
    simp at this
  have hx2 : ∀ x : M₀.graph.ndEdges A₀.val, x = ⟨a, haA⟩ ∨ x = ⟨c, hcA⟩ := by
    intro x
    have h1 : x.val ∈ ({a, c} : Set E(M₀.graph)) := hA₀nd ▸ x.prop
    rcases h1 with h2 | h2
    · exact .inl (Subtype.ext h2)
    · exact .inr (Subtype.ext h2)
  have hPl0 := hPl k₀
  have htwoBN : ∀ q : Fin (PN.length + 1), 2 ≤ (N.datum.graph.ndEdges (BN q).val).ncard := by
    intro q
    have h1 : N.datum.graph.Inc (eN k₀).val (BN q).val := by
      rcases htwo q with rfl | rfl
      exacts [hPl0.inc_left, hPl0.inc_right]
    have h2 := two_le_degree_deleteDangling hNG (h1.deleteDangling heN0.2).vertex_mem
    rwa [← ndDegree_eq_ncard_ndEdges, ndDegree, ← degree_eq_incidenceCount]
  have hqne : qa ≠ qc := by
    intro h1
    obtain ⟨q, hq⟩ : ∃ q : Fin (PN.length + 1), q ≠ qa := by
      rcases htwo qa with h2 | h2
      · exact ⟨k₀.succ, by rw [h2]; exact (Fin.castSucc_lt_succ (i := k₀)).ne'⟩
      · exact ⟨k₀.castSucc, by rw [h2]; exact (Fin.castSucc_lt_succ (i := k₀)).ne⟩
    have h3 : N.datum.graph.ndEdges (BN q).val ⊆ {eN k₀} := by
      intro g' hg'
      rcases hatBN q g' hg' with h4 | ⟨x, -, hx⟩
      · exact h4
      rcases hx2 x with rfl | rfl
      · exact absurd hx.symm hq
      · exact absurd (hx.symm.trans h1.symm) hq
    have h5 := (Set.ncard_le_ncard h3 (Set.finite_singleton _)).trans
      (Set.ncard_singleton _).le
    have h6 := htwoBN q
    omega
  have hBNne : BN qa ≠ BN qc := fun h1 ↦ hqne (hBNi h1)
  -- the edges of `G₀` over the edges of the path other than `e (i+1)`
  have hzex : ∀ j : Fin ν, ∃ z : E(M₀.graph), j.val ≠ i + 1 → h.edgeOver z.val = (e j).val := by
    intro j
    by_cases hj : j.val = i + 1
    · exact ⟨a, fun h ↦ absurd hj h⟩
    have h1 : (e j).val.1 ≠ t := by
      intro h1
      have h2 : M.toDTMorphism.edgeMap (e j) = M.toDTMorphism.edgeMap (e ⟨i + 1, by omega⟩) :=
        (Subtype.ext (congrArg Subtype.val h1) : _ = t).trans ht.symm
      exact hj (congrArg Fin.val (hinje _ _ h2))
    obtain ⟨z, hz⟩ := h.exists_edgeOver_eq (e := (e j).val)
      ⟨M.mem_edgeSet_graph' _, fun h' ↦ h1 h'⟩
    exact ⟨⟨z, M₀.mem_edgeSet_graph' z⟩, fun _ ↦ hz⟩
  choose z hz using hzex
  have hza : ∀ j : Fin ν, j.val = i → z j = a := by
    intro j hj
    have h1 : j = ⟨i, by omega⟩ := Fin.ext hj
    exact Subtype.ext (h.edgeOver_injective ((hz j (by omega)).trans (by rw [ha, h1])))
  have hzc : ∀ j : Fin ν, j.val = i + 2 → z j = c := by
    intro j hj
    have h1 : j = ⟨i + 2, hi⟩ := Fin.ext hj
    exact Subtype.ext (h.edgeOver_injective ((hz j (by omega)).trans (by rw [hc, h1])))
  -- the path of `N`
  set B' : Fin (ν + 1) → V(N.datum.graph) := fun p ↦
    if p.val = i + 1 then BN qa else if p.val = i + 2 then BN qc else β₀ (C p) with hB'
  set e' : Fin ν → E(N.datum.graph) := fun j ↦
    if j.val = i + 1 then eN k₀ else ι (z j) with he'
  have hB'far : ∀ p : Fin (ν + 1), p.val ≠ i + 1 → p.val ≠ i + 2 → B' p = β₀ (C p) := by
    intro p h1 h2
    rw [hB']
    dsimp only
    rw [ite_eq_right h1, ite_eq_right h2]
  have hB'a : ∀ p : Fin (ν + 1), p.val = i + 1 → B' p = BN qa := fun p h1 ↦ by
    rw [hB']
    dsimp only
    rw [ite_eq_left h1]
  have hB'c : ∀ p : Fin (ν + 1), p.val = i + 2 → B' p = BN qc := fun p h1 ↦ by
    rw [hB']
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_left h1]
  have he'n : ∀ j : Fin ν, j.val = i + 1 → e' j = eN k₀ := fun j h1 ↦ by simp [he', h1]
  have he'o : ∀ j : Fin ν, j.val ≠ i + 1 → e' j = ι (z j) := fun j h1 ↦ by simp [he', h1]
  -- the limit vertex below each vertex of the path
  have hbelow : ∀ p : Fin (ν + 1), p.val ≠ i + 1 → p.val ≠ i + 2 →
      ContractsTo N.limit N.datum (B' p) (f.toGraphIso.vertexEquiv (C p)) := by
    intro p h1 h2
    rw [hB'far p h1 h2]
    exact hβ₀ (C p)
  have hbelowA : ∀ p : Fin (ν + 1), p.val = i + 1 ∨ p.val = i + 2 →
      ContractsTo N.limit N.datum (B' p) A' := by
    rintro p (h1 | h1)
    · rw [hB'a p h1]
      exact (hBN qa).1
    · rw [hB'c p h1]
      exact (hBN qc).1
  have hB'inj : Function.Injective B' := by
    intro p q hpq
    have huniqv : ∀ (β : V(N.datum.graph)) (Y Z : V(N.limit.graph)),
        ContractsTo N.limit N.datum β Y → ContractsTo N.limit N.datum β Z → Y = Z := by
      intro β Y Z hY hZ
      exact Subtype.ext (((N.isLimit.contractsTo_iff_below_eq _ _).mp hY).symm.trans
        ((N.isLimit.contractsTo_iff_below_eq _ _).mp hZ))
    have hmix : ∀ p q : Fin (ν + 1), (p.val = i + 1 ∨ p.val = i + 2) → q.val ≠ i + 1 →
        q.val ≠ i + 2 → B' p ≠ B' q := by
      intro p q hp h1 h2 hpq
      have := huniqv _ _ _ (hbelowA p hp) (hpq ▸ hbelow q h1 h2)
      have h3 := f.toGraphIso.vertexEquiv.injective this
      exact hfar q h1 h2 (h3 ▸ hA₀)
    by_cases hp : p.val = i + 1 ∨ p.val = i + 2
    · by_cases hq : q.val = i + 1 ∨ q.val = i + 2
      · rcases hp with hp | hp <;> rcases hq with hq | hq
        · exact Fin.ext (by omega)
        · rw [hB'a p hp, hB'c q hq] at hpq
          exact absurd hpq hBNne
        · rw [hB'c p hp, hB'a q hq] at hpq
          exact absurd hpq.symm hBNne
        · exact Fin.ext (by omega)
      · rw [not_or] at hq
        exact absurd hpq (hmix p q hp hq.1 hq.2)
    · rw [not_or] at hp
      by_cases hq : q.val = i + 1 ∨ q.val = i + 2
      · exact absurd hpq.symm (hmix q p hq hp.1 hp.2)
      rw [not_or] at hq
      have h1 := huniqv _ _ _ (hbelow p hp.1 hp.2) (hpq ▸ hbelow q hq.1 hq.2)
      have h2 := f.toGraphIso.vertexEquiv.injective h1
      have h3 := congrArg M₀.toDTMorphism.vertexMap h2
      rw [hCmap, hCmap] at h3
      rcases (mk_eq_mk_iff_of_isLink' huv).mp (congrArg Subtype.val h3) with h4 | ⟨h4, -⟩
      · exact hinjB (Subtype.ext h4)
      · exact absurd (by
          rw [hCmap]
          exact Subtype.ext ((mk_eq_mk_iff_of_isLink huv).mpr h4)) (hfar p hp.1 hp.2)
  have heinc : ∀ (j : Fin ν), j.val ≠ i + 1 → ∀ p : Fin (ν + 1),
      p = j.castSucc ∨ p = j.succ → N.datum.graph.Inc (e' j).val (B' p).val := by
    intro j hj p hp
    have hpv : p.val = j.val ∨ p.val = j.val + 1 := by
      rcases hp with rfl | rfl
      exacts [.inl rfl, .inr rfl]
    rw [he'o j hj]
    have hM₀ : M₀.graph.Inc (z j).val (C p).val := by
      rw [h.inc_iff]
      refine ⟨B p, hBC p, ?_⟩
      rw [hz j hj]
      rcases hp with rfl | rfl
      exacts [(hlink j).inc_left, (hlink j).inc_right]
    by_cases h1 : p.val = i + 1
    · rw [hB'a p h1, hza j (by omega)]
      exact hattι ⟨a, haA⟩
    by_cases h2 : p.val = i + 2
    · rw [hB'c p h2, hzc j (by omega)]
      exact hattι ⟨c, hcA⟩
    obtain ⟨β, hβ, hi'⟩ := hιinc (z j) (C p) hM₀
    rw [hB'far p h1 h2, ← (huniq (C p) (hfar p h1 h2) (β₀ (C p)) (hβ₀ _)).2 β hβ]
    exact hi'
  have hlinkN : ∀ j : Fin ν,
      N.datum.graph.IsLink (e' j).val (B' j.castSucc).val (B' j.succ).val := by
    intro j
    have hne : (B' j.castSucc).val ≠ (B' j.succ).val := fun h1 ↦
      (Fin.castSucc_lt_succ (i := j)).ne (hB'inj (Subtype.ext h1))
    by_cases hj : j.val = i + 1
    · rw [he'n j hj, hB'a j.castSucc (by simpa using hj),
        hB'c j.succ (by simp; omega)]
      have h1 : (BN qa).val ≠ (BN qc).val := fun h ↦ hBNne (Subtype.ext h)
      rcases htwo qa with h2 | h2 <;> rcases htwo qc with h3 | h3
      · exact absurd (h2.trans h3.symm) hqne
      · rw [h2, h3]
        exact hPl0
      · rw [h2, h3]
        exact hPl0.symm
      · exact absurd (h2.trans h3.symm) hqne
    have h1 := heinc j hj j.castSucc (.inl rfl)
    have h2 := heinc j hj j.succ (.inr rfl)
    obtain ⟨w, hw⟩ := h1
    rcases h2.eq_or_eq_of_isLink hw with h3 | h3
    · exact absurd h3.symm hne
    · exact h3 ▸ hw
  have he'inj : Function.Injective e' := by
    intro j k hjk
    by_cases hj : j.val = i + 1 <;> by_cases hk' : k.val = i + 1
    · exact Fin.ext (by omega)
    · rw [he'n j hj, he'o k hk'] at hjk
      exact absurd (show (ι (z k)).val.1 = N.edge from hjk ▸ heN0') (hιt (z k))
    · rw [he'o j hj, he'n k hk'] at hjk
      exact absurd (show (ι (z j)).val.1 = N.edge from hjk.symm ▸ heN0') (hιt (z j))
    · rw [he'o j hj, he'o k hk'] at hjk
      have h1 : (e j).val = (e k).val := by rw [← hz j hj, ← hz k hk', hιinj hjk]
      exact he (Subtype.ext h1)
  have hed : ∀ j : Fin ν, ¬ N.datum.graph.IsDanglingEdge (e' j).val := by
    intro j
    by_cases hj : j.val = i + 1
    · rw [he'n j hj]
      exact heN0.2
    rw [he'o j hj, hιdang, ← h.isDanglingEdge_edgeOver_iff hg, hz j hj]
    exact not_isDanglingEdge_of_mem (mem_edgeSet_deleteDangling_of_mem
      ((hmem _).mpr ⟨j, rfl⟩))
  -- the non-dangling valencies along the path
  have hndfar : ∀ p : Fin (ν + 1), p.val ≠ i + 1 → p.val ≠ i + 2 →
      N.datum.graph.ndDegree (B' p).val = M.graph.ndDegree (B p).val := by
    intro p h1 h2
    have hend : ∀ y : V(T), T.Inc t.val y.val → (B p).val.1 ≠ y := by
      intro y hy h3
      refine hfar p h1 h2 ?_
      rw [hCmap]
      have h4 : M.toDTMorphism.vertexMap (B p) = y := Subtype.ext (congrArg Subtype.val h3)
      rw [h4]
      exact Subtype.ext ((mk_eq_mk_iff_of_isLink huv).mpr
        ((hy.eq_or_eq_of_isLink huv).imp id id))
    have hendN := (huniq (C p) (hfar p h1 h2) (B' p) (hbelow p h1 h2)).1
    rw [N.isLimit.ndDegree_eq hgN hendN (hbelow p h1 h2), N.ndDegree_vertexEquiv f,
      h.ndDegree_eq hg hend (hBC p)]
  have hnd2 : ∀ p : Fin (ν + 1), 0 < p.val → p.val < ν →
      N.datum.graph.ndDegree (B' p).val = 2 := by
    intro p h0 hν
    by_cases hp : p.val = i + 1 ∨ p.val = i + 2
    swap
    · rw [not_or] at hp
      rw [hndfar p hp.1 hp.2]
      have h1 : p = ⟨p.val - 1 + 1, by omega⟩ := Fin.ext (by
        change p.val = p.val - 1 + 1
        omega)
      rw [h1]
      exact hinner (p.val - 1) (by omega)
    obtain ⟨q, o, hq, hqB, hxq⟩ : ∃ (q : Fin (PN.length + 1)) (j : Fin ν),
        j.val ≠ i + 1 ∧ B' p = BN q ∧
        ∀ x : M₀.graph.ndEdges A₀.val, PN.attach x = q → ι x.val = e' j := by
      rcases hp with hp | hp
      · refine ⟨qa, ⟨i, by omega⟩, by simp, hB'a p hp, fun x hx ↦ ?_⟩
        rcases hx2 x with rfl | rfl
        · rw [he'o _ (by simp), hza ⟨i, by omega⟩ rfl]
        · exact absurd hx.symm hqne
      · refine ⟨qc, ⟨i + 2, hi⟩, by simp, hB'c p hp, fun x hx ↦ ?_⟩
        rcases hx2 x with rfl | rfl
        · exact absurd hx hqne
        · rw [he'o _ (by simp), hzc ⟨i + 2, hi⟩ rfl]
    have hsub : N.datum.graph.ndEdges (B' p).val ⊆ {eN k₀, e' o} := by
      intro g' hg'
      rw [hqB] at hg'
      rcases hatBN q g' hg' with h4 | ⟨x, h4, hx⟩
      · exact .inl h4
      · exact .inr (h4.trans (hxq x hx))
    have h5 := (Set.ncard_le_ncard hsub ((Set.finite_singleton _).insert _)).trans
      ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
    have h6 := htwoBN q
    rw [← hqB] at h6
    rw [ndDegree_eq_ncard_ndEdges]
    omega
  have hend0 : N.datum.graph.ndDegree (B' 0).val ≠ 2 := by
    rw [hndfar 0 (by simp) (by simp)]
    exact hfirst
  have hendν : N.datum.graph.ndDegree (B' (Fin.last ν)).val ≠ 2 := by
    rw [hndfar (Fin.last ν) (by simp; omega) (by simp; omega)]
    exact hlast
  have hdeg : ∀ x, N.datum.graph.deleteDangling.degree x = N.datum.graph.ndDegree x := by
    intro x
    rw [ndDegree, ← degree_eq_incidenceCount]
  have hincD : ∀ (j : Fin ν) (p : Fin (ν + 1)), p = j.castSucc ∨ p = j.succ →
      N.datum.graph.deleteDangling.Inc (e' j).val (B' p).val := by
    intro j p hp
    refine Inc.deleteDangling ?_ (hed j)
    rcases hp with rfl | rfl
    exacts [(hlinkN j).inc_left, (hlinkN j).inc_right]
  have hmemD : ∀ j : Fin ν, (e' j).val ∈ E(N.datum.graph.deleteDangling) := fun j ↦
    (hincD j j.castSucc (.inl rfl)).edge_mem
  -- the edge of `H(N)`
  have hstep : ∀ (j : ℕ) (hj : j + 1 < ν),
      chain N.datum.graph (e' ⟨j, by omega⟩).val = chain N.datum.graph (e' ⟨j + 1, hj⟩).val := by
    intro j hj
    have h1 : (e' ⟨j + 1, hj⟩).val ∈ chain N.datum.graph (e' ⟨j, by omega⟩).val := by
      refine mem_chain_of_inc (x := (B' ⟨j + 1, by omega⟩).val) ?_
        (hincD ⟨j, by omega⟩ _ (.inr rfl)) (hincD ⟨j + 1, hj⟩ _ (.inl rfl))
      rw [hdeg]
      exact hnd2 _ (by simp) (by simpa using hj)
    exact (chain_eq_of_mem h1).symm
  have hall : ∀ (j : ℕ) (hj : j < ν),
      chain N.datum.graph (e' ⟨j, hj⟩).val = chain N.datum.graph (e' ⟨0, by omega⟩).val := by
    intro j
    induction j with
    | zero => exact fun _ ↦ rfl
    | succ j ih => exact fun hj ↦ (hstep j hj).symm.trans (ih (by omega))
  refine ⟨⟨chain N.datum.graph (e' ⟨i + 1, by omega⟩).val,
    chain_mem_edgeSet_combinatorialType hNG hNg (hmemD _)⟩, B', e', k₀, ?_, he'inj, hlinkN, ?_, ?_,
    ?_⟩
  · obtain ⟨h'', h1, h2⟩ := hlabel k₀
    rw [← h2]
    congr 1
    refine Subtype.ext ?_
    change chain N.datum.graph (e' ⟨i + 1, by omega⟩).val = h''.val
    rw [he'n _ rfl]
    exact (val_eq_chain_of_mem h1).symm
  · intro x
    change x ∈ chain N.datum.graph (e' ⟨i + 1, by omega⟩).val ↔ ∃ j, (e' j).val = x
    constructor
    · intro hx
      have hclosed : chain N.datum.graph (e' ⟨i + 1, by omega⟩).val ⊆
          Set.range fun j ↦ (e' j).val := by
        refine chain_subset_of_forall_chainStep ?_ ⟨⟨i + 1, by omega⟩, rfl⟩
        rintro x₁' x₂ ⟨w, hw2, h1, h2⟩ ⟨j, rfl⟩
        obtain ⟨p, hpj, rfl⟩ : ∃ p : Fin (ν + 1), (p = j.castSucc ∨ p = j.succ) ∧
            w = (B' p).val := by
          have h3 := Inc.mono deleteDangling_le h1
          obtain ⟨y, hy⟩ := h3
          rcases hy.left_eq_or_eq (hlinkN j) with h4 | h4
          exacts [⟨_, .inl rfl, h4⟩, ⟨_, .inr rfl, h4⟩]
        rw [hdeg] at hw2
        have hp0 : 0 < p.val := by
          by_contra h0
          have : p = 0 := Fin.ext (by
            change p.val = 0
            omega)
          rw [this] at hw2
          exact hend0 hw2
        have hpν : p.val < ν := by
          by_contra h0
          have : p = Fin.last ν := Fin.ext (by
            change p.val = ν
            have := p.isLt
            omega)
          rw [this] at hw2
          exact hendν hw2
        have hj1 : p.val - 1 < ν := by omega
        have hne : (e' ⟨p.val - 1, hj1⟩).val ≠ (e' ⟨p.val, hpν⟩).val := by
          intro h3
          have := congrArg Fin.val (he'inj (Subtype.ext h3))
          simp at this
          omega
        have hi1 := hincD ⟨p.val - 1, hj1⟩ p (.inr (Fin.ext (by
          change p.val = p.val - 1 + 1
          omega)))
        have hi2 := hincD ⟨p.val, hpν⟩ p (.inl rfl)
        have h2' : x₂ ∈ E(N.datum.graph) := edgeSet_deleteDangling_subset h2.edge_mem
        have hset : N.datum.graph.ndEdges (B' p).val =
            {⟨(e' ⟨p.val - 1, hj1⟩).val, (e' _).prop⟩, e' ⟨p.val, hpν⟩} := by
          refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)).symm
          · rintro y (rfl | rfl)
            · exact ⟨Inc.mono deleteDangling_le hi1, hed _⟩
            · exact ⟨Inc.mono deleteDangling_le hi2, hed _⟩
          · rw [← ndDegree_eq_ncard_ndEdges, hw2, Set.ncard_pair]
            exact fun h ↦ hne (congrArg Subtype.val h)
        have h3 : (⟨x₂, h2'⟩ : E(N.datum.graph)) ∈ N.datum.graph.ndEdges (B' p).val := by
          refine ⟨Inc.mono deleteDangling_le h2, ?_⟩
          have := h2.edge_mem
          rw [edgeSet_deleteDangling] at this
          exact this.2
        rw [hset] at h3
        rcases h3 with h3 | h3
        exacts [⟨_, (congrArg Subtype.val h3).symm⟩, ⟨_, (congrArg Subtype.val h3).symm⟩]
      exact hclosed hx
    · rintro ⟨j, rfl⟩
      have h1 := (hall j.val j.isLt).trans (hall (i + 1) (by omega)).symm
      rw [← h1]
      exact mem_chain_self (hmemD _)
  · rw [he'n _ rfl]
    exact heN0.1
  · intro j
    by_cases hj : j.val = i + 1
    · rw [ite_eq_left hj, he'n j hj]
      exact hsize k₀
    · rw [ite_eq_right hj, he'o j hj]
      refine (hιidx (z j)).trans ?_
      rw [← h.edgeIndex_edgeOver (z j)]
      exact congrArg M.edgeIndex (Subtype.ext (hz j hj))


/-- **The column relation.** Let `N` be a member compatible with `M`, and suppose that at every
non-dangling vertex `C₀` above `w₀` the pictures of `M` and of `N` together carry the non-dangling
edges at `C₀` above the edges `a`, `b` of `T₀`. Then the columns of the contracted edge of `M` and
of `N` add up to the columns of `a` and `b` in `A_M`. -/
theorem column_add_of_pictures (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus) {L : M.Labelling m m}
    (hm : m ≤ Nat.card E(combinatorialType M₀.graph) + 1)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    (hf : CompatibleVia L N.labelling f) (a b : E(T.contract {t.val}))
    (ha : (T.contract {t.val}).Inc a.val (contractVertex {t.val} u).val)
    (hb : (T.contract {t.val}).Inc b.val (contractVertex {t.val} u).val)
    (ℓ' : E(M₀.graph) → Fin m)
    (hℓ' : ∀ e : E(M₀.graph), ¬ M₀.graph.IsDanglingEdge e.val →
      ∃ hh : E(combinatorialType M.graph), h.edgeOver e.val ∈ hh.val ∧ L.source hh = ℓ' e)
    (hvert : ∀ C₀ : V(M₀.graph), M₀.toDTMorphism.vertexMap C₀ = contractVertex {t.val} u →
      ¬ M₀.graph.IsDanglingVertex C₀.val →
      ∃ (PM PN : LocalPicture M₀ C₀ m),
        (CompatibleMember.self L h hm).HasPictureVia (Iso.refl M₀) C₀ PM ∧
        N.HasPictureVia f C₀ PN ∧ ∀ c : Fin m → ℝ,
          PM.contribution c + PN.contribution c =
            (∑ᶠ e ∈ {e ∈ M₀.graph.ndEdges C₀.val | M₀.toDTMorphism.edgeMap e = a},
              c (ℓ' e) / M₀.edgeIndex e) +
            ∑ᶠ e ∈ {e ∈ M₀.graph.ndEdges C₀.val | M₀.toDTMorphism.edgeMap e = b},
              c (ℓ' e) / M₀.edgeIndex e)
    (r : Fin m) :
    L.matrix r (L.tree t) + N.labelling.matrix r (L.tree t) =
      L.matrix r (L.tree (ofContractEdge a)) + L.matrix r (L.tree (ofContractEdge b)) := by
  classical
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have : Finite E(T) := M.finite_edgeSet.to_subtype
  have : Finite E(M.graph) := by rw [edgeSet_graph]; infer_instance
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have := Fintype.ofFinite V(M₀.graph)
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  set c : Fin m → ℝ := Pi.single r 1 with hc
  have hsingle : ∀ (A : Matrix (Fin m) (Fin m) ℝ) (j : Fin m), ∑ i, c i * A i j = A r j := by
    intro A j
    simp [hc, Pi.single_apply]
  -- the self member and `N`
  set N₀ := CompatibleMember.self L h hm with hN₀def
  have hN₀ : N₀.datum.InPStar g M₀ := InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩
  have hf₀ : CompatibleVia L N₀.labelling (Iso.refl M₀) := CompatibleVia.refl L
  -- for a member, `σ` over the edges above its contracted edge is the sum over the vertices of `G₀`
  -- above `w₀` of the contributions of its pictures
  have hsum : ∀ (K : CompatibleMember L M₀), K.datum.InPStar g M₀ → ∀ fK : M₀.Iso K.limit,
      CompatibleVia L K.labelling fK → ∀ (P : ∀ C₀ : V(M₀.graph), ℝ),
      (∀ C₀ : V(M₀.graph), M₀.toDTMorphism.vertexMap C₀ = contractVertex {t.val} u →
        ¬ M₀.graph.IsDanglingVertex C₀.val →
        K.labelling.sigma c (K.edgesAboveInto (fK.toGraphIso.vertexEquiv C₀)) = P C₀) →
      K.labelling.matrix r (K.labelling.tree K.edge) =
        ∑ C₀ : V(M₀.graph), if M₀.toDTMorphism.vertexMap C₀ = contractVertex {t.val} u ∧
          ¬ M₀.graph.IsDanglingVertex C₀.val then P C₀ else 0 := by
    intro K hK fK hfK P hP
    have : Finite E(K.tree) := K.datum.finite_edgeSet.to_subtype
    have hgK : K.limit.graph.genus = K.datum.graph.genus := K.genus_limit hM hg hK fK
    have h1 := K.labelling.sigma_edgesAbove_eq c (K.labelling.tree K.edge)
    rw [Equiv.symm_apply_apply, hsingle] at h1
    rw [← h1, K.sigma_eq_finsum_edgesAboveInto c,
      ← finsum_comp_equiv fK.toGraphIso.vertexEquiv, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun C₀ _ ↦ ?_
    split_ifs with hC
    · exact hP C₀ hC.1 hC.2
    obtain ⟨x, y, hxy⟩ : ∃ x y : V(K.tree), K.tree.IsLink K.edge.val x.val y.val := by
      obtain ⟨p, q, hpq⟩ := exists_isLink_of_mem_edgeSet K.edge.prop
      exact ⟨⟨p, hpq.left_mem⟩, ⟨q, hpq.right_mem⟩, hpq⟩
    have := K.sigma_edgesAboveInto_eq (fK.toGraphIso.vertexEquiv C₀) (n := 0) Fin.elim0
      (fun i ↦ i.elim0) (fun z ↦ ?_) Fin.elim0 (fun i ↦ i.elim0) Fin.elim0 (fun i ↦ i.elim0) c
    · simpa using this
    · constructor
      · rintro ⟨i, -⟩
        exact i.elim0
      · rintro ⟨hz, hnd⟩
        exfalso
        obtain ⟨hA'nd, hA'map⟩ := K.of_mem_edgesAboveInto hgK hz hnd hxy.inc_left
        refine hC ⟨?_, fun hd ↦ hA'nd ((K.isDanglingVertex_vertexEquiv_iff fK C₀).mpr hd)⟩
        rw [K.vertexMap_vertexEquiv, ← K.vertexEquiv_eq_contractVertex h huv hg hcmM
          hK.1.2.2.1 fK hxy] at hA'map
        exact fK.tree.vertexEquiv.injective hA'map
  choose PM PN hPM hPN hadd using hvert
  set W : V(M₀.graph) → Prop := fun C₀ ↦
    M₀.toDTMorphism.vertexMap C₀ = contractVertex {t.val} u ∧ ¬ M₀.graph.IsDanglingVertex C₀.val
    with hW
  set X : E(T.contract {t.val}) → V(M₀.graph) → ℝ := fun s C₀ ↦
    ∑ᶠ e ∈ {e ∈ M₀.graph.ndEdges C₀.val | M₀.toDTMorphism.edgeMap e = s},
      c (ℓ' e) / M₀.edgeIndex e with hX
  have hMr := hsum N₀ hN₀ (Iso.refl M₀) hf₀
    (fun C₀ ↦ if hC : W C₀ then (PM C₀ hC.1 hC.2).contribution c else 0)
    fun C₀ h1 h2 ↦ by
      rw [dite_eq_left ⟨h1, h2⟩]
      exact (hPM C₀ h1 h2).sigma_eq c
  have hNr := hsum N hN f hf
    (fun C₀ ↦ if hC : W C₀ then (PN C₀ hC.1 hC.2).contribution c else 0)
    fun C₀ h1 h2 ↦ by
      rw [dite_eq_left ⟨h1, h2⟩]
      exact (hPN C₀ h1 h2).sigma_eq c
  have hMt : N₀.labelling.tree N₀.edge = L.tree t := rfl
  have hNt : N.labelling.tree N.edge = L.tree t := N.compatibleAt.2.2.1.symm
  rw [hMt] at hMr
  rw [hNt] at hNr
  change L.matrix r (L.tree t) = _ at hMr
  -- the column of an edge `s` of `T₀` at `w₀`
  set F : E(M.graph) → ℝ := fun e ↦ ∑ᶠ (hh : E(combinatorialType M.graph)) (_ : e.val ∈ hh.val),
    c (L.source hh) / M.toDTMorphism.edgeIndex e with hF
  have hσ : ∀ J, L.sigma c J = ∑ᶠ e ∈ J, F e := fun J ↦ rfl
  set ι : E(M₀.graph) → E(M.graph) := fun e₀ ↦ ⟨h.edgeOver e₀.val, M.mem_edgeSet_graph' _⟩
    with hιdef
  have hι : Function.Injective ι := fun p q hpq ↦
    Subtype.ext (h.edgeOver_injective (congrArg Subtype.val hpq))
  have hfalse : ∀ {p : Prop} (f : p → ℝ), ¬ p → ∑ᶠ hp : p, f hp = 0 := fun f hp ↦ by
    have := isEmpty_Prop.mpr hp
    exact finsum_of_isEmpty f
  have hA : ∀ e : E(M₀.graph), ¬ M₀.graph.IsDanglingEdge e.val →
      c (ℓ' e) / M₀.edgeIndex e = F (ι e) := fun e he ↦ by
    obtain ⟨h₀, h₀e, h₀l⟩ := hℓ' e he
    rw [hF]
    dsimp only
    rw [finsum_eq_single _ h₀ fun hh hne ↦ hfalse _ fun hxh ↦
      hne (Subtype.ext ((val_eq_chain_of_mem hxh).trans (val_eq_chain_of_mem h₀e).symm)),
      finsum_eq_if]
    simp only [hιdef, h₀e, ↓reduceIte, h₀l]
    rw [show M.toDTMorphism.edgeIndex (ι e) = M₀.edgeIndex e from h.edgeIndex_edgeOver e]
  have hB : ∀ e : E(M₀.graph), M₀.graph.IsDanglingEdge e.val → F (ι e) = 0 := fun e he ↦ by
    have hd : M.graph.IsDanglingEdge (ι e).val := (h.isDanglingEdge_edgeOver_iff hg _).mpr he
    exact finsum_eq_zero_of_forall_eq_zero fun hh ↦ hfalse _ fun hxh ↦
      not_isDanglingEdge_of_mem (mem_edgeSet_deleteDangling_of_mem hxh) hd
  have hcol : ∀ s : E(T.contract {t.val}),
      (T.contract {t.val}).Inc s.val (contractVertex {t.val} u).val →
      L.matrix r (L.tree (ofContractEdge s)) =
        ∑ C₀ : V(M₀.graph), if W C₀ then X s C₀ else 0 := by
    intro s hs
    set V₀ := {C₀ : V(M₀.graph) | M₀.toDTMorphism.vertexMap C₀ = contractVertex {t.val} u}
      with hV₀
    set I : V(M₀.graph) → Set E(M₀.graph) := fun C₀ ↦ {e | M₀.graph.Inc e.val C₀.val}
    set P : Set E(M₀.graph) := {e | M₀.toDTMorphism.edgeMap e = s} with hP
    have h1 : ∀ C₀ : V(M₀.graph), X s C₀ = ∑ᶠ e ∈ I C₀ ∩ P, F (ι e) := fun C₀ ↦ by
      refine finsum_congr fun e ↦ ?_
      rw [finsum_eq_if, finsum_eq_if]
      by_cases hd : M₀.graph.IsDanglingEdge e.val
      · have : e ∉ {e ∈ M₀.graph.ndEdges C₀.val | M₀.toDTMorphism.edgeMap e = s} :=
          fun he ↦ he.1.2 hd
        simp only [this, ↓reduceIte, hB e hd]
        split_ifs <;> rfl
      · by_cases hi : M₀.graph.Inc e.val C₀.val ∧ M₀.toDTMorphism.edgeMap e = s
        · have : e ∈ {e ∈ M₀.graph.ndEdges C₀.val | M₀.toDTMorphism.edgeMap e = s} :=
            ⟨⟨hi.1, hd⟩, hi.2⟩
          simp only [this, show e ∈ I C₀ ∩ P from hi, ↓reduceIte, hA e hd]
        · have : e ∉ {e ∈ M₀.graph.ndEdges C₀.val | M₀.toDTMorphism.edgeMap e = s} :=
            fun he ↦ hi ⟨he.1.1, he.2⟩
          simp only [this, show e ∉ I C₀ ∩ P from hi, ↓reduceIte]
    -- a dangling vertex has no non-dangling edge
    have hWX : ∀ C₀ : V(M₀.graph), (if W C₀ then X s C₀ else 0) =
        if C₀ ∈ V₀ then X s C₀ else 0 := fun C₀ ↦ by
      by_cases hv : C₀ ∈ V₀
      swap
      · rw [ite_eq_right hv, ite_eq_right fun hC ↦ hv hC.1]
      rw [ite_eq_left hv]
      split_ifs with hC
      · rfl
      have hd : M₀.graph.IsDanglingVertex C₀.val := by
        by_contra hd
        exact hC ⟨hv, hd⟩
      symm
      refine finsum_eq_zero_of_forall_eq_zero fun e ↦ ?_
      rw [finsum_eq_if]
      split_ifs with he
      · exact absurd (hd.2 _ he.1.1) he.1.2
      · rfl
    have hdisj : V₀.PairwiseDisjoint fun C₀ ↦ I C₀ ∩ P := by
      intro C₁ hC₁ C₂ hC₂ hne
      refine Set.disjoint_left.mpr fun e he1 he2 ↦ hne ?_
      obtain ⟨w, hw⟩ := he1.1
      rcases he2.1.eq_or_eq_of_isLink hw with h2 | h2
      · exact Subtype.ext h2.symm
      · exfalso
        have hl := M₀.toDTMorphism.map_isLink (e := e) (x := C₁) (y := ⟨w, hw.right_mem⟩) hw
        have hw₂ : M₀.toDTMorphism.vertexMap ⟨w, hw.right_mem⟩ = M₀.toDTMorphism.vertexMap C₂ :=
          congrArg _ (Subtype.ext h2.symm)
        have h₁ : M₀.toDTMorphism.vertexMap C₁ = contractVertex {t.val} u := hC₁
        have h₂ : M₀.toDTMorphism.vertexMap C₂ = contractVertex {t.val} u := hC₂
        rw [h₁, hw₂, h₂] at hl
        exact hl.ne rfl
    have hU : ⋃ C₀ ∈ V₀, (I C₀ ∩ P) = P := by
      ext e
      simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
      constructor
      · rintro ⟨C₀, -, -, he⟩
        exact he
      · intro hes
        have hes' : M₀.toDTMorphism.edgeMap e = s := hes
        obtain ⟨p, q, hpq⟩ := exists_isLink_of_mem_edgeSet e.prop
        have hl := M₀.toDTMorphism.map_isLink (e := e) (x := ⟨p, hpq.left_mem⟩)
          (y := ⟨q, hpq.right_mem⟩) hpq
        rw [hes'] at hl
        rcases hs.eq_or_eq_of_isLink hl with h' | h'
        · exact ⟨⟨p, hpq.left_mem⟩, Subtype.ext h'.symm, hpq.inc_left, hes⟩
        · exact ⟨⟨q, hpq.right_mem⟩, Subtype.ext h'.symm, hpq.inc_right, hes⟩
    have himg : ι '' P =
        {e | M.toDTMorphism.edgeMap e = L.tree.symm (L.tree (ofContractEdge s))} := by
      rw [Equiv.symm_apply_apply]
      ext e
      constructor
      · rintro ⟨e₀, he₀, rfl⟩
        exact congrArg ofContractEdge (show M₀.toDTMorphism.edgeMap e₀ = s from he₀)
      · intro he
        have he' : e.val.1 = ofContractEdge s := he
        have hmem : e.val ∈ E(M.graph.contract (M.edgesAbove t)) := by
          refine ⟨by simp [edgeSet_graph], fun hF' ↦ s.prop.2 ?_⟩
          have hF'' : e.val.1 = t := hF'
          rw [he'] at hF''
          exact congrArg Subtype.val hF''
        obtain ⟨e₀, he₀⟩ := h.exists_edgeOver_eq hmem
        refine ⟨⟨e₀, M₀.mem_edgeSet_graph' e₀⟩, ?_, Subtype.ext he₀⟩
        change e₀.1 = s
        have h1 : ofContractEdge e₀.1 = ofContractEdge s := (congrArg Sigma.fst he₀).trans he'
        have h2 := congrArg Subtype.val h1
        rw [ofContractEdge_val, ofContractEdge_val] at h2
        exact Subtype.ext h2
    calc L.matrix r (L.tree (ofContractEdge s))
        = ∑ i, c i * L.matrix i (L.tree (ofContractEdge s)) := (hsingle _ _).symm
      _ = ∑ᶠ e ∈ ι '' P, F e := by rw [← L.sigma_edgesAbove_eq c, hσ, himg]
      _ = ∑ᶠ e ∈ P, F (ι e) := finsum_mem_image hι.injOn
      _ = ∑ᶠ C₀ ∈ V₀, ∑ᶠ e ∈ I C₀ ∩ P, F (ι e) := by
          conv_lhs => rw [← hU]
          exact finsum_mem_biUnion hdisj (Set.toFinite _) fun _ _ ↦ Set.toFinite _
      _ = ∑ C₀ : V(M₀.graph), if W C₀ then X s C₀ else 0 := by
          rw [finsum_eq_sum_of_fintype]
          refine Finset.sum_congr rfl fun C₀ _ ↦ ?_
          rw [hWX, finsum_eq_if, h1]
  rw [hMr, hNr, hcol a ha, hcol b hb, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun C₀ _ ↦ ?_
  by_cases hC : W C₀
  · simp only [hC, ↓reduceIte, hC.1, hC.2, ↓reduceDIte]
    exact hadd C₀ hC.1 hC.2 c
  · simp [hC]

end GluingDatum

end DV19
