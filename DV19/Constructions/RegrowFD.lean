/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.RegrowDatum
public import DV19.Constructions.GraphGqA0

/-!
# Regrown members are possibly full-dimensional

DV19, §6.4–§6.7. For the existence rows of §6.7: the conditions on the setoids `∼u`, `∼v`, `∼t₁`
(`DV19.GluingDatum.RegrowSetoids`) under which the regrown member `DV19.GluingDatum.regrowDatum`
lies in `P*(M₀)`. These feed `DV19.GluingDatum.isPossiblyFullDim_regrowDatum`.

## Main results

* `DV19.GluingDatum.genus_regrowDatum`: the regrown member has the genus of `M₀` exactly when
  `#(Fin d/∼t₁) + #(Fin d/∼w₀) = #(Fin d/∼u) + #(Fin d/∼v)`: contracting the `#(Fin d/∼t₁)` edges
  above `t₁` identifies the `#∼u + #∼v` vertices above `u`, `v` to the `#∼w₀` above `w₀`, and the
  genus is kept exactly when no cycle is contracted.
* `DV19.GluingDatum.IsLimit.isChangeMinimalAt_of_ne`: a limit of a change-minimal `M` is
  change-minimal away from `w₀`.
* `DV19.GluingDatum.isChangeMinimal_regrowDatum`: the regrown member is change-minimal once it is
  at `u` and `v` (away from them it inherits `M₀`'s values).

* `DV19.GluingDatum.danglingNoGlue_regrowDatum`, `DV19.GluingDatum.noReturn_regrowDatum`:
  dangling-no-glue and no-return, from those of `M₀` and at the new cells.
* `DV19.GluingDatum.card_edgeSet_combinatorialType_regrowDatum`: `|E(H)|` is that of the limit when
  no edge of `H` lies wholly above `t₁`.

Along the way: `Iso.danglingNoGlue`, `Iso.noReturn` (invariance under isomorphism) and, for a limit,
`IsLimit.eq_of_below_eq_of_ne`, `IsLimit.vertexIndex_below_of_ne`, `IsLimit.noReturnAt_of_below`
(away from the ends of `t` a vertex is alone over its image, with its index and no-return).
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type*} {T₀ : Graph α β} {d : ℕ} {M₀ : GluingDatum T₀ d} {w : α} {S : Set β}
  {hw : w ∈ V(T₀)}

/-- DV19, §6.4: the regrown member keeps the genus of `M₀` when the class counts balance,
`#∼t₁ + #∼w₀ = #∼u + #∼v`. -/
theorem genus_regrowDatum (R : RegrowSetoids M₀ w S hw)
    (hcls : Nat.card (Quotient R.rt) + Nat.card (Quotient (M₀.vertexRel ⟨w, hw⟩)) =
      Nat.card (Quotient R.ru) + Nat.card (Quotient R.rv)) :
    (regrowDatum R).graph.genus = M₀.graph.genus := by
  -- `G' / F ≅ G₀` with `F` the `#∼t₁` edges above `t₁`, so the genus is kept iff
  -- `#∼t₁ + |V(G₀)| = |V(G')|`, and `|V(G')| = |V(G₀)| - #∼w₀ + #∼u + #∼v`.
  classical
  set D := regrowDatum R
  set t₁ := regrowNewEdge S hw
  have h₁ := isLimit_regrowLimit R
  have : Fintype V(T₀) := M₀.finite_vertexSet.fintype
  have : Fintype V(T₀.regrow w S) := (finite_vertexSet_regrow (S := S) M₀).fintype
  have : Finite E(T₀) := M₀.finite_edgeSet.to_subtype
  have : Finite E(T₀.regrow w S) := (finite_edgeSet_regrow (S := S) M₀ hw).to_subtype
  have : Finite E(D.graph) := by rw [edgeSet_graph]; infer_instance
  have : Finite V(D.graph) := by rw [vertexSet_graph]; infer_instance
  -- the genus of `G' / F` is that of `G₀`
  have hgF : (D.graph.contract (D.edgesAbove t₁)).genus = M₀.graph.genus :=
    h₁.contractIso.genus_eq.symm.trans
      (regrowLimitIso (M₀ := M₀) (S := S) hw).toGraphIso.genus_eq.symm
  -- vertices of `G' / F`
  have hVF : V(D.graph.contract (D.edgesAbove t₁)).ncard = V(M₀.graph).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      Nat.card_congr (h₁.contractIso.vertexEquiv.trans
        (regrowLimitIso (M₀ := M₀) (S := S) hw).toGraphIso.vertexEquiv)]
  -- edges above `t₁`
  have hF : (E(D.graph) ∩ D.edgesAbove t₁).ncard = Nat.card (Quotient R.rt) := by
    have : E(D.graph) ∩ D.edgesAbove t₁ = Set.range (Sigma.mk t₁) := by
      ext e
      simp only [edgeSet_graph, Set.univ_inter, Set.mem_range]
      constructor
      · intro he
        obtain ⟨t, q⟩ := e
        have he' : t = t₁ := he
        subst he'
        exact ⟨q, rfl⟩
      · rintro ⟨q, rfl⟩
        rfl
    rw [this, Set.ncard_range_of_injective sigma_mk_injective]
    rfl
  -- vertices of `G'` and of `G₀`, by the cells of the trees
  let e : Option V(T₀) → V(T₀.regrow w S) := fun o ↦ match o with
    | none => ⟨none, by rw [vertexSet_regrow]; exact Set.mem_insert _ _⟩
    | some y => ⟨some y.val, by
        rw [vertexSet_regrow]; exact Set.mem_insert_of_mem _ ⟨y.val, y.prop, rfl⟩⟩
  have he : Function.Bijective e := by
    refine ⟨fun o₁ o₂ h ↦ ?_, fun x ↦ ?_⟩
    · cases o₁ <;> cases o₂ <;> simp only [e, Subtype.mk.injEq, reduceCtorEq,
        Option.some.injEq] at h ⊢
      exact Subtype.ext h
    · obtain ⟨x, hx⟩ := x
      rw [vertexSet_regrow] at hx
      rcases hx with rfl | ⟨a, ha, rfl⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some ⟨a, ha⟩, rfl⟩
  have hVD : (V(D.graph).ncard : ℤ) + Nat.card (Quotient (M₀.vertexRel ⟨w, hw⟩)) =
      V(M₀.graph).ncard + Nat.card (Quotient R.ru) + Nat.card (Quotient R.rv) := by
    rw [vertexSet_graph, vertexSet_graph, Set.ncard_univ, Set.ncard_univ, Nat.card_sigma,
      Nat.card_sigma, ← (Equiv.ofBijective e he).sum_comp, Fintype.sum_option]
    have hsome : ∀ y : V(T₀), Nat.card (Quotient (D.vertexRel (e (some y)))) =
        if y = ⟨w, hw⟩ then Nat.card (Quotient R.ru) else Nat.card (Quotient (M₀.vertexRel y)) := by
      intro y
      split_ifs with hy
      · subst hy
        change Nat.card (Quotient (regrowVertexRel M₀ w S R.ru R.rv (e (some ⟨w, hw⟩)))) = _
        simp only [e, regrowVertexRel_self]
      · have hne : y.val ≠ w := fun h' ↦ hy (Subtype.ext h')
        change Nat.card (Quotient (regrowVertexRel M₀ w S R.ru R.rv (e (some y)))) = _
        simp only [e]
        rw [regrowVertexRel_of_ne _ _ y.prop hne]
    simp only [Equiv.ofBijective_apply]
    have hrest : ∑ y ∈ Finset.univ.erase (⟨w, hw⟩ : V(T₀)), (if y = ⟨w, hw⟩ then
        Nat.card (Quotient R.ru) else Nat.card (Quotient (M₀.vertexRel y))) =
        ∑ y ∈ Finset.univ.erase (⟨w, hw⟩ : V(T₀)), Nat.card (Quotient (M₀.vertexRel y)) :=
      Finset.sum_congr rfl fun y hy ↦ by simp [Finset.ne_of_mem_erase hy]
    rw [Finset.sum_congr rfl fun y _ ↦ hsome y,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨w, hw⟩ : V(T₀))),
      ← Finset.add_sum_erase _ (fun y ↦ Nat.card (Quotient (M₀.vertexRel y)))
        (Finset.mem_univ (⟨w, hw⟩ : V(T₀))), hrest]
    simp only [↓reduceIte]
    change ((Nat.card (Quotient R.rv) + _ : ℕ) : ℤ) + _ = _
    push_cast
    ring
  rw [← hgF, genus_def, genus_def, edgeSet_contract]
  have := Set.ncard_inter_add_ncard_sdiff_eq_ncard E(D.graph) (D.edgesAbove t₁) (Set.toFinite _)
  rw [hVF]
  omega

/-- Dangling-no-glue is invariant under isomorphism of gluing datums: `f` carries dangling
vertices and edges to dangling ones (Lemma 6 for `W/∼`) and keeps their indices. -/
theorem Iso.danglingNoGlue {α' β' α'' β'' : Type*} {T : Graph α' β'} {T' : Graph α'' β''}
    [T.Loopless] [T'.Loopless] {M : GluingDatum T d} {M' : GluingDatum T' d} (f : M.Iso M')
    (hM : M.toDTMorphism.DanglingNoGlue) : M'.toDTMorphism.DanglingNoGlue := by
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have : Finite V(M.graph) := by rw [vertexSet_graph]; infer_instance
  have hG := M.connected_graph
  refine ⟨fun A' hA' ↦ ?_, fun e' he' ↦ ?_⟩
  · obtain ⟨A, rfl⟩ := f.toGraphIso.vertexEquiv.surjective A'
    have hA := (f.toGraphIso.isDanglingVertex_vertexEquiv_iff hG A).mp hA'
    exact (f.vertexIndex_toGraphIso A).trans (hM.1 A hA)
  · obtain ⟨e, rfl⟩ := f.toGraphIso.edgeEquiv.surjective e'
    have he := (f.toGraphIso.isDanglingEdge_edgeEquiv_iff hG e).mp he'
    exact (f.edgeIndex_toGraphIso e).trans (hM.2 e he)

/-- No-return is invariant under isomorphism of gluing datums: `f` carries the non-dangling edges
at `A` to those at `f(A)`, over the edges `τ(φ(e))`, and keeps the valency of `φ(A)`. -/
theorem Iso.noReturn {α' β' α'' β'' : Type*} {T : Graph α' β'} {T' : Graph α'' β''}
    [T.Loopless] [T'.Loopless] {M : GluingDatum T d} {M' : GluingDatum T' d} (f : M.Iso M')
    (hM : M.toDTMorphism.NoReturn) : M'.toDTMorphism.NoReturn := by
  classical
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have : Finite V(M.graph) := by rw [vertexSet_graph]; infer_instance
  have hG := M.connected_graph
  intro A' hA' hdeg
  obtain ⟨A, rfl⟩ := f.toGraphIso.vertexEquiv.surjective A'
  have hA := (f.toGraphIso.isDanglingVertex_vertexEquiv_iff hG A).not.mp hA'
  have hdeg' : T.degree (M.toDTMorphism.vertexMap A).val ≠ 1 := by
    rwa [show M'.toDTMorphism.vertexMap (f.toGraphIso.vertexEquiv A) =
      f.tree.vertexEquiv (M.toDTMorphism.vertexMap A) from rfl, f.tree.degree_vertexEquiv] at hdeg
  have h2 := hM A hA hdeg'
  unfold DTMorphism.NoReturnAt at h2 ⊢
  have himg : M'.toDTMorphism.edgeMap '' M'.graph.ndEdges (f.toGraphIso.vertexEquiv A).val =
      f.tree.edgeEquiv '' (M.toDTMorphism.edgeMap '' M.graph.ndEdges A.val) := by
    ext s
    constructor
    · rintro ⟨e', ⟨he'i, he'd⟩, rfl⟩
      obtain ⟨e, rfl⟩ := f.toGraphIso.edgeEquiv.surjective e'
      refine ⟨M.toDTMorphism.edgeMap e, ⟨e, ⟨(f.toGraphIso.map_inc_iff e A).mp he'i, fun hd ↦ he'd
        ((f.toGraphIso.isDanglingEdge_edgeEquiv_iff hG e).mpr hd)⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨e, ⟨hei, hed⟩, rfl⟩, rfl⟩
      exact ⟨f.toGraphIso.edgeEquiv e, ⟨(f.toGraphIso.map_inc_iff e A).mpr hei, fun hd ↦ hed
        ((f.toGraphIso.isDanglingEdge_edgeEquiv_iff hG e).mp hd)⟩, rfl⟩
  rw [himg, Set.ncard_image_of_injective _ f.tree.edgeEquiv.injective]
  exact h2

/-- DV19, Prop. 64 away from `w₀`: a limit of a change-minimal `M` is change-minimal at every
vertex other than `w₀`, where nothing changes. -/
theorem IsLimit.isChangeMinimalAt_of_ne {α' β' : Type*} {T : Graph α' β'} [T.Loopless]
    {t : E(T)} {M : GluingDatum T d} {M₀' : GluingDatum (T.contract {t.val}) d}
    [(T.contract {t.val}).Loopless]
    (h : M₀'.IsLimit M) {u v : V(T)} (huv : T.IsLink t.val u.val v.val)
    (hcm : M.toDTMorphism.IsChangeMinimal) {y₀ : V(T.contract {t.val})}
    (hy : y₀ ≠ contractVertex {t.val} u) : M₀'.toDTMorphism.IsChangeMinimalAt y₀ := by
  have : Finite E(T) := M.finite_edgeSet.to_subtype
  obtain ⟨y, hyV, hyq⟩ := y₀.prop
  have hy₀ : y₀ = contractVertex {t.val} ⟨y, hyV⟩ := Subtype.ext hyq.symm
  have hvu : contractVertex {t.val} v = contractVertex {t.val} u :=
    Subtype.ext (mk_eq_mk_of_isLink (Set.mem_singleton _) huv).symm
  have hyu : (⟨y, hyV⟩ : V(T)) ≠ u := fun h' ↦ hy (by rw [hy₀, h'])
  have hyv : (⟨y, hyV⟩ : V(T)) ≠ v := fun h' ↦ hy (by rw [hy₀, h', hvu])
  unfold DTMorphism.IsChangeMinimalAt
  rw [hy₀, h.change_contractVertex_of_ne huv hyu hyv, contractVertex_val,
    degree_contract_singleton_of_ne huv (fun h' ↦ hyu (Subtype.ext h'))
      (fun h' ↦ hyv (Subtype.ext h'))]
  exact hcm ⟨y, hyV⟩

/-- DV19, §6.4: the regrown member is change-minimal at a vertex `y ≠ w₀` of `T₀` (as a vertex
of `T_S`) where `M₀` is: its limit at `t₁` is `M₀`, and `y` keeps its valency. -/
theorem isChangeMinimalAt_regrowDatum_some [T₀.Loopless] (R : RegrowSetoids M₀ w S hw)
    {y : V(T₀)} (hy : y.val ≠ w) (hcm : M₀.toDTMorphism.IsChangeMinimalAt y)
    (hyS : some y.val ∈ V(T₀.regrow w S)) :
    (regrowDatum R).toDTMorphism.IsChangeMinimalAt ⟨some y.val, hyS⟩ := by
  have : (T₀.regrow w S).Loopless := (regrowDatum R).isTree.loopless
  have : ((T₀.regrow w S).contract {(regrowNewEdge S hw).val}).Loopless :=
    (M₀.regrowLimit S hw).isTree.loopless
  have h₁ := isLimit_regrowLimit R
  have hu : some w ∈ V(T₀.regrow w S) := some_mem_vertexSet_regrow.mpr hw
  have hv : none ∈ V(T₀.regrow w S) := by rw [vertexSet_regrow]; exact Set.mem_insert _ _
  have hlink : (T₀.regrow w S).IsLink (regrowNewEdge S hw).val
      (⟨some w, hu⟩ : V(T₀.regrow w S)).val (⟨none, hv⟩ : V(T₀.regrow w S)).val :=
    regrow_isLink_none_some_none hw
  have hne₁ : (⟨some y.val, hyS⟩ : V(T₀.regrow w S)) ≠ ⟨some w, hu⟩ := fun h' ↦
    hy (Option.some_injective _ (congrArg Subtype.val h'))
  have hne₂ : (⟨some y.val, hyS⟩ : V(T₀.regrow w S)) ≠ ⟨none, hv⟩ := fun h' ↦
    Option.some_ne_none _ (congrArg Subtype.val h')
  unfold DTMorphism.IsChangeMinimalAt
  rw [← h₁.change_contractVertex_of_ne hlink hne₁ hne₂,
    ← (regrowLimitIso (M₀ := M₀) (S := S) hw).change_vertexEquiv, degree_regrow_some_of_ne hy]
  exact hcm

/-- DV19, §6.4: the regrown member is change-minimal if `M₀` is away from `w₀` and the member is
at the two new vertices `u = some w₀` and `v = none`. -/
theorem isChangeMinimal_regrowDatum [T₀.Loopless] (R : RegrowSetoids M₀ w S hw)
    (hcm : ∀ y : V(T₀), y.val ≠ w → M₀.toDTMorphism.IsChangeMinimalAt y)
    (hu : (regrowDatum R).toDTMorphism.IsChangeMinimalAt
      ⟨some w, some_mem_vertexSet_regrow.mpr hw⟩)
    (hv : (regrowDatum R).toDTMorphism.IsChangeMinimalAt
      ⟨none, by rw [vertexSet_regrow]; exact Set.mem_insert _ _⟩) :
    (regrowDatum R).toDTMorphism.IsChangeMinimal := by
  rintro ⟨x, hx⟩
  rcases x with _ | a
  · exact hv
  · by_cases ha : a = w
    · subst ha
      exact hu
    · have haV : a ∈ V(T₀) := some_mem_vertexSet_regrow.mp hx
      exact isChangeMinimalAt_regrowDatum_some R (y := ⟨a, haV⟩) ha (hcm ⟨a, haV⟩ ha) hx

section Fibre

variable {α' β' : Type*} {T : Graph α' β'} {t : E(T)} {M : GluingDatum T d}
  {M₀' : GluingDatum (T.contract {t.val}) d}

/-- Away from the ends of `t`, contracting the edges above `t` is injective on the vertices of
`G`: a vertex there is the only one below its image. -/
theorem IsLimit.eq_of_below_eq_of_ne (h : M₀'.IsLimit M) {u v : V(T)}
    (huv : T.IsLink t.val u.val v.val) {B B' : V(M.graph)} (hu : B.val.1 ≠ u)
    (hv : B.val.1 ≠ v) (hb : h.below B'.val = h.below B.val) : B' = B := by
  obtain ⟨⟨y, a⟩, hB⟩ := B
  obtain ⟨⟨y', a'⟩, hB'⟩ := B'
  induction a using Quotient.inductionOn with | h i => ?_
  induction a' using Quotient.inductionOn with | h i' => ?_
  rw [h.below_mk, h.below_mk] at hb
  have h1 : (contractVertex {t.val} y').val = (contractVertex {t.val} y).val :=
    congrArg Subtype.val (congrArg Sigma.fst hb)
  rw [contractVertex_val, contractVertex_val] at h1
  have hy' : y' = y := by
    rcases (mk_eq_mk_iff_of_isLink' huv).mp h1 with h' | ⟨-, h' | h'⟩
    · exact Subtype.ext h'
    · exact absurd (Subtype.ext h') hu
    · exact absurd (Subtype.ext h') hv
  subst hy'
  have h2 := eq_of_heq (Sigma.mk.inj_iff.mp hb).2
  have hrel : M₀'.vertexRel (contractVertex {t.val} y') = M.vertexRel y' := by
    rw [h.vertexRel_eq, M.iSup_contractVertex_of_ne huv hu hv]
  have h3 : (M₀'.vertexRel (contractVertex {t.val} y')) i' i := Quotient.exact h2
  rw [hrel] at h3
  exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Quotient.sound h3)))

/-- Away from the ends of `t`, a vertex of `G` and the vertex of `G₀` below it have the same
index. -/
theorem IsLimit.vertexIndex_below_of_ne (h : M₀'.IsLimit M) {u v : V(T)}
    (huv : T.IsLink t.val u.val v.val) (B : V(M.graph)) (hu : B.val.1 ≠ u) (hv : B.val.1 ≠ v) :
    M₀'.vertexIndex ⟨h.below B.val, M₀'.mem_vertexSet_graph _⟩ = M.vertexIndex B := by
  obtain ⟨⟨y, a⟩, hB⟩ := B
  induction a using Quotient.inductionOn with | h i => ?_
  have hrel : M₀'.vertexRel (contractVertex {t.val} y) = M.vertexRel y := by
    rw [h.vertexRel_eq, M.iSup_contractVertex_of_ne huv hu hv]
  change M₀'.vertexIndex ⟨⟨contractVertex {t.val} y, Quotient.mk _ i⟩, _⟩ = _
  erw [vertexIndex_mk M₀' (contractVertex {t.val} y) i, vertexIndex_mk M y i]
  rw [hrel]

/-- Lemma 73's step read upwards: away from the ends of `t`, no-return at the vertex of `G₀` below
`B` gives no-return at `B`. The non-dangling edges at `B` are the edges over those at `below B`
(Lemma 66), over the same edges of `T`. -/
theorem IsLimit.noReturnAt_of_below [T.Loopless] [(T.contract {t.val}).Loopless]
    (h : M₀'.IsLimit M) {u v : V(T)} (huv : T.IsLink t.val u.val v.val)
    (hg : M₀'.graph.genus = M.graph.genus) (B : V(M.graph)) (hu : B.val.1 ≠ u)
    (hv : B.val.1 ≠ v)
    (hnr : M₀'.toDTMorphism.NoReturnAt ⟨h.below B.val, M₀'.mem_vertexSet_graph _⟩) :
    M.toDTMorphism.NoReturnAt B := by
  unfold DTMorphism.NoReturnAt at hnr ⊢
  set A₀ : V(M₀'.graph) := ⟨h.below B.val, M₀'.mem_vertexSet_graph _⟩
  have hsub : ofContractEdge '' (M₀'.toDTMorphism.edgeMap '' M₀'.graph.ndEdges A₀.val) ⊆
      M.toDTMorphism.edgeMap '' M.graph.ndEdges B.val := by
    rintro _ ⟨_, ⟨e₀, ⟨he₀i, he₀d⟩, rfl⟩, rfl⟩
    obtain ⟨B', hB', hinc⟩ := h.exists_inc_edgeOver he₀i
    have hBB : B' = B := h.eq_of_below_eq_of_ne huv hu hv
      ((h.contractsTo_iff_below_eq B' A₀).mp hB')
    rw [hBB] at hinc
    exact ⟨⟨h.edgeOver e₀.val, M.mem_edgeSet_graph' _⟩, ⟨hinc, fun hd ↦ he₀d
      ((h.isDanglingEdge_edgeOver_iff hg _).mp hd)⟩, rfl⟩
  have : Finite E(M.graph) := by
    have : Finite E(T) := M.finite_edgeSet.to_subtype
    rw [edgeSet_graph]; infer_instance
  calc 2 ≤ (M₀'.toDTMorphism.edgeMap '' M₀'.graph.ndEdges A₀.val).ncard := hnr
    _ = (ofContractEdge '' (M₀'.toDTMorphism.edgeMap '' M₀'.graph.ndEdges A₀.val)).ncard :=
        (Set.ncard_image_of_injective _ fun a b hab ↦ Subtype.ext (by
          simpa using congrArg Subtype.val hab)).symm
    _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)

end Fibre

/-- DV19, §6.4 (Def. 48 for the members of §6.7): the regrown member satisfies dangling-no-glue
if `M₀` does and the new cells do, the genus being kept. A dangling vertex away from `u`, `v` is
the only vertex over a dangling vertex of `G₀` (Lemma 65), with the same index; a dangling edge
not above `t₁` lies over a dangling edge of `G₀`, with the same index (Lemma 66's argument, read
upwards). -/
theorem danglingNoGlue_regrowDatum [T₀.Loopless] (R : RegrowSetoids M₀ w S hw)
    (hdng₀ : M₀.toDTMorphism.DanglingNoGlue)
    (hgen : (regrowDatum R).graph.genus = M₀.graph.genus)
    (hV : ∀ B : V((regrowDatum R).graph), (B.val.1.val = some w ∨ B.val.1.val = none) →
      (regrowDatum R).graph.IsDanglingVertex B.val → (regrowDatum R).vertexIndex B = 1)
    (hE : ∀ e : E((regrowDatum R).graph), e.val.1 = regrowNewEdge S hw →
      (regrowDatum R).graph.IsDanglingEdge e.val → (regrowDatum R).edgeIndex e = 1) :
    (regrowDatum R).toDTMorphism.DanglingNoGlue := by
  classical
  have : (T₀.regrow w S).Loopless := (regrowDatum R).isTree.loopless
  have : ((T₀.regrow w S).contract {(regrowNewEdge S hw).val}).Loopless :=
    (M₀.regrowLimit S hw).isTree.loopless
  have h₁ := isLimit_regrowLimit R
  have hgL : (M₀.regrowLimit S hw).graph.genus = (regrowDatum R).graph.genus :=
    ((regrowLimitIso (M₀ := M₀) (S := S) hw).toGraphIso.genus_eq).symm.trans hgen.symm
  have hdngL := Iso.danglingNoGlue (isoRegrowLimit (M₀ := M₀) (S := S) hw) hdng₀
  have hu : some w ∈ V(T₀.regrow w S) := some_mem_vertexSet_regrow.mpr hw
  have hv : none ∈ V(T₀.regrow w S) := by rw [vertexSet_regrow]; exact Set.mem_insert _ _
  have hlink : (T₀.regrow w S).IsLink (regrowNewEdge S hw).val
      (⟨some w, hu⟩ : V(T₀.regrow w S)).val (⟨none, hv⟩ : V(T₀.regrow w S)).val :=
    regrow_isLink_none_some_none hw
  refine ⟨fun B hB ↦ ?_, fun e he ↦ ?_⟩
  · by_cases hnew : B.val.1.val = some w ∨ B.val.1.val = none
    · exact hV B hnew hB
    · push Not at hnew
      have hBu : B.val.1 ≠ ⟨some w, hu⟩ := fun h' ↦ hnew.1 (congrArg Subtype.val h')
      have hBv : B.val.1 ≠ ⟨none, hv⟩ := fun h' ↦ hnew.2 (congrArg Subtype.val h')
      set A₀ : V((M₀.regrowLimit S hw).graph) := ⟨h₁.below B.val, by rw [vertexSet_graph]; trivial⟩
      have hA₀ : (M₀.regrowLimit S hw).graph.IsDanglingVertex A₀.val := by
        refine (h₁.isDanglingVertex_iff hgL A₀).mpr fun B' hB' ↦ ?_
        have := h₁.eq_of_below_eq_of_ne hlink hBu hBv ((h₁.contractsTo_iff_below_eq B' A₀).mp hB')
        rw [this]
        exact hB
      have := h₁.vertexIndex_below_of_ne hlink B hBu hBv
      exact this.symm.trans (hdngL.1 A₀ hA₀)
  · by_cases ht : e.val.1 = regrowNewEdge S hw
    · exact hE e ht he
    · have hmem : e.val ∈ E((regrowDatum R).graph.contract ((regrowDatum R).edgesAbove
          (regrowNewEdge S hw))) := ⟨e.prop, ht⟩
      obtain ⟨e₀, he₀⟩ := h₁.exists_edgeOver_eq hmem
      have he₀d : (M₀.regrowLimit S hw).graph.IsDanglingEdge e₀ :=
        (h₁.isDanglingEdge_edgeOver_iff hgL e₀).mp (he₀ ▸ he)
      have := h₁.edgeIndex_edgeOver ⟨e₀, (M₀.regrowLimit S hw).mem_edgeSet_graph' e₀⟩
      rw [show (⟨h₁.edgeOver e₀, _⟩ : E((regrowDatum R).graph)) = e from Subtype.ext he₀] at this
      exact this.trans (hdngL.2 ⟨e₀, _⟩ he₀d)

/-- DV19, §6.4 (Def. 48 for the members of §6.7): the regrown member satisfies no-return if `M₀`
does and the new vertices above `u` and `v` do, the genus being kept. A non-dangling vertex away
from `u`, `v` lies over a non-dangling vertex of `G₀` (Lemma 65) with the same valency below. -/
theorem noReturn_regrowDatum [T₀.Loopless] (R : RegrowSetoids M₀ w S hw)
    (hnr₀ : M₀.toDTMorphism.NoReturn)
    (hgen : (regrowDatum R).graph.genus = M₀.graph.genus)
    (hV : ∀ B : V((regrowDatum R).graph), (B.val.1.val = some w ∨ B.val.1.val = none) →
      ¬ (regrowDatum R).graph.IsDanglingVertex B.val →
      (T₀.regrow w S).degree ((regrowDatum R).toDTMorphism.vertexMap B).val ≠ 1 →
      (regrowDatum R).toDTMorphism.NoReturnAt B) :
    (regrowDatum R).toDTMorphism.NoReturn := by
  classical
  have : (T₀.regrow w S).Loopless := (regrowDatum R).isTree.loopless
  have : ((T₀.regrow w S).contract {(regrowNewEdge S hw).val}).Loopless :=
    (M₀.regrowLimit S hw).isTree.loopless
  have : Finite E(T₀.regrow w S) := (finite_edgeSet_regrow (S := S) M₀ hw).to_subtype
  have h₁ := isLimit_regrowLimit R
  have hgL : (M₀.regrowLimit S hw).graph.genus = (regrowDatum R).graph.genus :=
    ((regrowLimitIso (M₀ := M₀) (S := S) hw).toGraphIso.genus_eq).symm.trans hgen.symm
  have hnrL := Iso.noReturn (isoRegrowLimit (M₀ := M₀) (S := S) hw) hnr₀
  have hu : some w ∈ V(T₀.regrow w S) := some_mem_vertexSet_regrow.mpr hw
  have hv : none ∈ V(T₀.regrow w S) := by rw [vertexSet_regrow]; exact Set.mem_insert _ _
  have hlink : (T₀.regrow w S).IsLink (regrowNewEdge S hw).val
      (⟨some w, hu⟩ : V(T₀.regrow w S)).val (⟨none, hv⟩ : V(T₀.regrow w S)).val :=
    regrow_isLink_none_some_none hw
  intro B hB hdeg
  by_cases hnew : B.val.1.val = some w ∨ B.val.1.val = none
  · exact hV B hnew hB hdeg
  · push Not at hnew
    have hBu : B.val.1 ≠ ⟨some w, hu⟩ := fun h' ↦ hnew.1 (congrArg Subtype.val h')
    have hBv : B.val.1 ≠ ⟨none, hv⟩ := fun h' ↦ hnew.2 (congrArg Subtype.val h')
    set A₀ : V((M₀.regrowLimit S hw).graph) := ⟨h₁.below B.val, by rw [vertexSet_graph]; trivial⟩
    have hA₀ : ¬ (M₀.regrowLimit S hw).graph.IsDanglingVertex A₀.val := fun hd ↦
      hB ((h₁.isDanglingVertex_iff hgL A₀).mp hd B ((h₁.contractsTo_iff_below_eq B A₀).mpr rfl))
    have hdeg₀ : ((T₀.regrow w S).contract {(regrowNewEdge S hw).val}).degree
        ((M₀.regrowLimit S hw).toDTMorphism.vertexMap A₀).val ≠ 1 := by
      change ((T₀.regrow w S).contract {(regrowNewEdge S hw).val}).degree
        (contractVertex {(regrowNewEdge S hw).val} B.val.1).val ≠ 1
      rw [contractVertex_val, degree_contract_singleton_of_ne hlink
        (fun h' ↦ hBu (Subtype.ext h')) (fun h' ↦ hBv (Subtype.ext h'))]
      exact hdeg
    exact h₁.noReturnAt_of_below hlink hgL B hBu hBv (hnrL A₀ hA₀ hdeg₀)

/-- DV19, §6.4: the regrown member and its limit at `t₁` have equally many edges of `H` when no
edge of `H(G')` lies wholly above `t₁` (none is contracted), the genus being kept: the edges of
`H(G₀)` are the chains of `G'` that meet an edge not above `t₁`
(`IsLimit.card_edgeSet_combinatorialType`). -/
theorem card_edgeSet_combinatorialType_regrowDatum [T₀.Loopless] (R : RegrowSetoids M₀ w S hw)
    (hgen : (regrowDatum R).graph.genus = M₀.graph.genus)
    (hnoc : ∀ H : E(combinatorialType (regrowDatum R).graph),
      ∃ e ∈ H.val, e ∉ (regrowDatum R).edgesAbove (regrowNewEdge S hw)) :
    Nat.card E(combinatorialType (regrowDatum R).graph) =
      Nat.card E(combinatorialType (M₀.regrowLimit S hw).graph) := by
  have : (T₀.regrow w S).Loopless := (regrowDatum R).isTree.loopless
  have : ((T₀.regrow w S).contract {(regrowNewEdge S hw).val}).Loopless :=
    (M₀.regrowLimit S hw).isTree.loopless
  have hgL : (M₀.regrowLimit S hw).graph.genus = (regrowDatum R).graph.genus :=
    ((regrowLimitIso (M₀ := M₀) (S := S) hw).toGraphIso.genus_eq).symm.trans hgen.symm
  rw [(isLimit_regrowLimit R).card_edgeSet_combinatorialType hgL]
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv hnoc)).symm

/-- DV19, §6.4: when no edge of `H(G')` lies wholly above `t₁` and the genus is kept, the regrown
member has as many edges of `H` as `M₀`. -/
theorem card_edgeSet_combinatorialType_regrowDatum_eq [T₀.Loopless] (R : RegrowSetoids M₀ w S hw)
    (hgen : (regrowDatum R).graph.genus = M₀.graph.genus)
    (hnoc : ∀ H : E(combinatorialType (regrowDatum R).graph),
      ∃ e ∈ H.val, e ∉ (regrowDatum R).edgesAbove (regrowNewEdge S hw)) :
    Nat.card E(combinatorialType (regrowDatum R).graph) =
      Nat.card E(combinatorialType M₀.graph) :=
  (card_edgeSet_combinatorialType_regrowDatum R hgen hnoc).trans
    (Nat.card_congr (regrowLimitIso (M₀ := M₀) (S := S) hw).typeEdgeEquiv)

/-! ### Danglingness in the regrown member

Away from the new cells, a cell of the regrown member is dangling exactly when the cell of `M₀`
with the same tree cell and the same class is, the genus being kept: it lies over that cell of
the limit `M₀` (`regrowLimitIso`, identity permutations), and Lemmas 65 and 66 apply. -/

/-- An edge `⟨some e, [j]⟩` of the regrown member (`e` an edge of `T₀`) is dangling iff
`⟨e, [j]⟩` is dangling in `M₀`. -/
theorem isDanglingEdge_regrowDatum_some_iff [T₀.Loopless] (R : RegrowSetoids M₀ w S hw)
    (hgen : (regrowDatum R).graph.genus = M₀.graph.genus) {e : β} (he : e ∈ E(T₀))
    (hs : some e ∈ E(T₀.regrow w S)) (j : Fin d) :
    (regrowDatum R).graph.IsDanglingEdge ⟨⟨some e, hs⟩, Quotient.mk _ j⟩ ↔
      M₀.graph.IsDanglingEdge ⟨⟨e, he⟩, Quotient.mk _ j⟩ := by
  have : (T₀.regrow w S).Loopless := (regrowDatum R).isTree.loopless
  have : ((T₀.regrow w S).contract {(regrowNewEdge S hw).val}).Loopless :=
    (M₀.regrowLimit S hw).isTree.loopless
  have : Finite V(T₀.regrow w S) := (finite_vertexSet_regrow (S := S) M₀).to_subtype
  have : Finite V((T₀.regrow w S).contract {(regrowNewEdge S hw).val}) :=
    (M₀.regrowLimit S hw).finite_vertexSet.to_subtype
  have : Finite V((M₀.regrowLimit S hw).graph) := by rw [vertexSet_graph]; infer_instance
  have h₁ := isLimit_regrowLimit R
  have hgL : (M₀.regrowLimit S hw).graph.genus = (regrowDatum R).graph.genus :=
    ((regrowLimitIso (M₀ := M₀) (S := S) hw).toGraphIso.genus_eq).symm.trans hgen.symm
  set s : E((T₀.regrow w S).contract {(regrowNewEdge S hw).val}) :=
    ⟨some e, hs, fun h' ↦ Option.some_ne_none _ (Set.mem_singleton_iff.mp h')⟩
  have h1 : h₁.edgeOver ⟨s, Quotient.mk _ j⟩ = ⟨⟨some e, hs⟩, Quotient.mk _ j⟩ := rfl
  rw [← h1, h₁.isDanglingEdge_edgeOver_iff hgL]
  set f := (regrowLimitIso (M₀ := M₀) (S := S) hw).toGraphIso
  have hf : f.edgeEquiv ⟨⟨s, Quotient.mk _ j⟩, (M₀.regrowLimit S hw).mem_edgeSet_graph' _⟩ =
      ⟨⟨⟨e, he⟩, Quotient.mk _ j⟩, M₀.mem_edgeSet_graph' _⟩ :=
    Subtype.ext (Iso.toGraphIso_edgeEquiv_apply _ _)
  have key := f.isDanglingEdge_edgeEquiv_iff (M₀.regrowLimit S hw).connected_graph
    ⟨⟨s, Quotient.mk _ j⟩, (M₀.regrowLimit S hw).mem_edgeSet_graph' _⟩
  rw [hf] at key
  exact key.symm

/-- A vertex `⟨some x, [i]⟩` of the regrown member (`x ≠ w₀` a vertex of `T₀`) is dangling iff
`⟨x, [i]⟩` is dangling in `M₀`. -/
theorem isDanglingVertex_regrowDatum_some_iff [T₀.Loopless] (R : RegrowSetoids M₀ w S hw)
    (hgen : (regrowDatum R).graph.genus = M₀.graph.genus) {x : α} (hx : x ∈ V(T₀))
    (hxw : x ≠ w) (hs : some x ∈ V(T₀.regrow w S)) (i : Fin d) :
    (regrowDatum R).graph.IsDanglingVertex ⟨⟨some x, hs⟩, Quotient.mk _ i⟩ ↔
      M₀.graph.IsDanglingVertex ⟨⟨x, hx⟩, Quotient.mk _ i⟩ := by
  have : (T₀.regrow w S).Loopless := (regrowDatum R).isTree.loopless
  have : ((T₀.regrow w S).contract {(regrowNewEdge S hw).val}).Loopless :=
    (M₀.regrowLimit S hw).isTree.loopless
  have : Finite V((T₀.regrow w S).contract {(regrowNewEdge S hw).val}) :=
    (M₀.regrowLimit S hw).finite_vertexSet.to_subtype
  have : Finite V((M₀.regrowLimit S hw).graph) := by rw [vertexSet_graph]; infer_instance
  have h₁ := isLimit_regrowLimit R
  have hgL : (M₀.regrowLimit S hw).graph.genus = (regrowDatum R).graph.genus :=
    ((regrowLimitIso (M₀ := M₀) (S := S) hw).toGraphIso.genus_eq).symm.trans hgen.symm
  have hu : some w ∈ V(T₀.regrow w S) := some_mem_vertexSet_regrow.mpr hw
  have hv : none ∈ V(T₀.regrow w S) := by rw [vertexSet_regrow]; exact Set.mem_insert _ _
  have hlink : (T₀.regrow w S).IsLink (regrowNewEdge S hw).val
      (⟨some w, hu⟩ : V(T₀.regrow w S)).val (⟨none, hv⟩ : V(T₀.regrow w S)).val :=
    regrow_isLink_none_some_none hw
  set B : V((regrowDatum R).graph) :=
    ⟨⟨⟨some x, hs⟩, Quotient.mk _ i⟩, (regrowDatum R).mem_vertexSet_graph _⟩
  have hBu : B.val.1 ≠ ⟨some w, hu⟩ := fun h' ↦
    hxw (Option.some_injective _ (congrArg Subtype.val h'))
  have hBv : B.val.1 ≠ ⟨none, hv⟩ := fun h' ↦ Option.some_ne_none _ (congrArg Subtype.val h')
  set A : V((M₀.regrowLimit S hw).graph) := ⟨h₁.below B.val, by rw [vertexSet_graph]; trivial⟩
  have hBA : (regrowDatum R).graph.IsDanglingVertex B.val ↔
      (M₀.regrowLimit S hw).graph.IsDanglingVertex A.val := by
    rw [h₁.isDanglingVertex_iff hgL A]
    constructor
    · intro hB B' hB'
      rw [h₁.eq_of_below_eq_of_ne hlink hBu hBv ((h₁.contractsTo_iff_below_eq B' A).mp hB')]
      exact hB
    · exact fun hall ↦ hall B ((h₁.contractsTo_iff_below_eq B A).mpr rfl)
  change (regrowDatum R).graph.IsDanglingVertex B.val ↔ _
  rw [hBA]
  set f := (regrowLimitIso (M₀ := M₀) (S := S) hw).toGraphIso
  have hf : f.vertexEquiv A = ⟨⟨⟨x, hx⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ :=
    Subtype.ext (Iso.toGraphIso_vertexEquiv_apply _ _)
  have key := f.isDanglingVertex_vertexEquiv_iff (M₀.regrowLimit S hw).connected_graph A
  rw [hf] at key
  exact key.symm

/-- A vertex of the regrown member met by an edge `⟨some e, [j]⟩` that is not dangling in `M₀`
(as `⟨e, [j]⟩`) is not dangling. -/
theorem not_isDanglingVertex_regrowDatum_of_inc [T₀.Loopless] (R : RegrowSetoids M₀ w S hw)
    (hgen : (regrowDatum R).graph.genus = M₀.graph.genus) (B : V((regrowDatum R).graph))
    {e : β} (he : e ∈ E(T₀)) (hs : some e ∈ E(T₀.regrow w S)) (j : Fin d)
    (hinc : (regrowDatum R).graph.Inc ⟨⟨some e, hs⟩, Quotient.mk _ j⟩ B.val)
    (hnd : ¬ M₀.graph.IsDanglingEdge ⟨⟨e, he⟩, Quotient.mk _ j⟩) :
    ¬ (regrowDatum R).graph.IsDanglingVertex B.val := by
  refine not_isDanglingVertex_of_inc ?_ hinc
  rw [edgeSet_deleteDangling]
  exact ⟨(regrowDatum R).mem_edgeSet_graph' _,
    (isDanglingEdge_regrowDatum_some_iff R hgen he hs j).not.mpr hnd⟩

end GluingDatum

end DV19
