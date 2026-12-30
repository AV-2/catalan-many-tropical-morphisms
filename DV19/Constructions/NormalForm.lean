/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.RegrowDatum
public import DV19.Gluing.Relabel
public import DV19.Constructions.LocalPicture
public import DV19.Background.ChainIso

/-!
# The normal form of a member of `P*(M₀)`

DV19, §6.4–§6.7 ("`T^(q)` and the position determine `M^(q)`"). Every member is isomorphic to a
regrown datum `regrowDatum R` for setoids `R` read off the member. This file builds the pieces;
the uniqueness rows are in Constructions/MembersUnique.

* `Graph.Iso.regrow`, `Graph.regrow_congr` (ForMathlib/Graph/Regrow): an isomorphism regrows, and
  `regrow` sees `S` only at `w`.
* `CompatibleMember.exists_regrowIso`: the tree of a member is `T₀.regrow w₀ S` for its side `S`,
  through an isomorphism `σ` that agrees with the isomorphism `f` of limits off `w₀`;
  `vertexRel_regrowIso_some`, `edgeRel_regrowIso_some`, `vertexRel_limit_eq_sup`: the member's
  relations through `σ` are the limit's off `w₀`, and `∼_x ⊔ ∼_y` over `w₀`.
-/

@[expose] public section

open Graph


namespace DV19

namespace GluingDatum

namespace CompatibleMember

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {M : GluingDatum T d} {M₀ : GluingDatum (T.contract {t.val}) d}
  {m : ℕ} {L : M.Labelling m m}

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- DV19, §6.4: the tree of a member `N` is `T₀` regrown at `w₀ = [u]` with the side `S` of `N`
at the end `x` of its contracted edge `xy`, through the isomorphism `f` of limits: an isomorphism
`σ : T₀.regrow w₀ S ≅ N.tree` sends the new edge to the contracted edge, `some w₀` to `x`, `none`
to `y`, and agrees with `f` on the other cells: `some z` contracts to `f(z)`, and `some s` is the
edge `f(s)`. -/
theorem exists_regrowIso (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) {u : V(T)}
    {x y : V(N.tree)} (hxy : N.tree.IsLink N.edge.val x.val y.val)
    (hfw : f.tree.vertexEquiv (contractVertex {t.val} u) = contractVertex {N.edge.val} x) :
    ∃ σ : ((T.contract {t.val}).regrow (contractVertex {t.val} u).val
        (Subtype.val '' N.side f x)).Iso N.tree,
      σ.edgeEquiv ⟨none, none_mem_edgeSet_regrow (contractVertex {t.val} u).prop⟩ = N.edge ∧
      σ.vertexEquiv ⟨some (contractVertex {t.val} u).val,
        some_mem_vertexSet_regrow.mpr (contractVertex {t.val} u).prop⟩ = x ∧
      σ.vertexEquiv ⟨none, none_mem_vertexSet_regrow⟩ = y ∧
      (∀ z : V(T.contract {t.val}),
        contractVertex {N.edge.val} (σ.vertexEquiv ⟨some z.val, some_mem_vertexSet_regrow.mpr
          z.prop⟩) = f.tree.vertexEquiv z) ∧
      ∀ s : E(T.contract {t.val}),
        σ.edgeEquiv ⟨some s.val, (some_mem_edgeSet_regrow (contractVertex {t.val} u).prop).mpr
          s.prop⟩ = ofContractEdge (f.tree.edgeEquiv s) := by
  set w := contractVertex {t.val} u
  set S := Subtype.val '' N.side f x
  have hpar : ∀ e, N.tree.IsLink e x.val y.val → e = N.edge.val := fun e he ↦
    N.datum.isTree.isForest.eq_of_isLink hxy he
  obtain ⟨φ₁, h₁, h₂, h₃, h₄, h₅⟩ := exists_iso_regrow_contract_spec hxy hxy.ne hpar
  let φ₂ := f.tree.regrow w.prop S
  have hS : ∀ e, (N.tree.contract {N.edge.val}).Inc e (Quot.mk _ x.val) →
      (e ∈ f.tree.mapEdgeSet S ↔ e ∈ {e | N.tree.Inc e x.val}) := by
    intro e he
    have heE : e ∈ E(N.tree.contract {N.edge.val}) := he.edge_mem
    obtain ⟨s, hs⟩ := f.tree.edgeEquiv.surjective ⟨e, heE⟩
    have hs' : e = (f.tree.edgeEquiv s).val := by rw [hs]
    rw [hs', Graph.Iso.mem_mapEdgeSet_iff, Equiv.symm_apply_apply]
    have : s.val ∈ S ↔ s ∈ N.side f x :=
      ⟨fun ⟨s', hs', he'⟩ ↦ Subtype.ext he' ▸ hs', fun h ↦ ⟨s, h, rfl⟩⟩
    rw [this]
    exact Iff.rfl
  have heq : (N.tree.contract {N.edge.val}).regrow (f.tree.vertexEquiv ⟨w.val, w.prop⟩).val
      (f.tree.mapEdgeSet S) =
      (N.tree.contract {N.edge.val}).regrow (Quot.mk _ x.val) {e | N.tree.Inc e x.val} := by
    have hv : (f.tree.vertexEquiv ⟨w.val, w.prop⟩).val = Quot.mk _ x.val := by
      change (f.tree.vertexEquiv w).val = _
      rw [hfw, contractVertex_val]
    rw [hv]
    exact regrow_congr hS
  let σ := φ₂.trans ((Graph.Iso.ofEq heq).trans φ₁.symm)
  -- `φ₁ ∘ σ` is `φ₂` on values.
  have hV : ∀ c, (φ₁.vertexEquiv (σ.vertexEquiv c)).val = (φ₂.vertexEquiv c).val := fun c ↦ by
    have : σ.vertexEquiv c =
        φ₁.symm.vertexEquiv ((Graph.Iso.ofEq heq).vertexEquiv (φ₂.vertexEquiv c)) := by
      simp only [σ, Graph.Iso.trans_vertexEquiv, Equiv.trans_apply]
    rw [this, Graph.Iso.vertexEquiv_apply_symm_vertexEquiv]
    rfl
  have hE : ∀ c, (φ₁.edgeEquiv (σ.edgeEquiv c)).val = (φ₂.edgeEquiv c).val := fun c ↦ by
    have : σ.edgeEquiv c =
        φ₁.symm.edgeEquiv ((Graph.Iso.ofEq heq).edgeEquiv (φ₂.edgeEquiv c)) := by
      simp only [σ, Graph.Iso.trans_edgeEquiv, Equiv.trans_apply]
    rw [this, Graph.Iso.edgeEquiv_apply_symm_edgeEquiv]
    rfl
  refine ⟨σ, ?_, ?_, ?_, fun z ↦ ?_, fun s ↦ ?_⟩
  · apply φ₁.edgeEquiv.injective
    apply Subtype.ext
    rw [hE, h₁]
    rfl
  · apply φ₁.vertexEquiv.injective
    apply Subtype.ext
    rw [hV, h₂]
    change some (f.tree.vertexEquiv w).val = _
    rw [hfw, contractVertex_val]
  · apply φ₁.vertexEquiv.injective
    apply Subtype.ext
    rw [hV, h₃]
    rfl
  · set x' := σ.vertexEquiv ⟨some z.val, some_mem_vertexSet_regrow.mpr z.prop⟩
    have hx' : (φ₁.vertexEquiv x').val = some (f.tree.vertexEquiv z).val :=
      hV ⟨some z.val, some_mem_vertexSet_regrow.mpr z.prop⟩
    by_cases hy : x'.val = y.val
    · rw [show x' = y from Subtype.ext hy, h₃] at hx'
      exact absurd hx' (by simp)
    · rw [h₄ x' hy, Option.some_inj] at hx'
      exact Subtype.ext hx'
  · set e' := σ.edgeEquiv ⟨some s.val, (some_mem_edgeSet_regrow w.prop).mpr s.prop⟩
    have he' : (φ₁.edgeEquiv e').val = some (f.tree.edgeEquiv s).val :=
      hE ⟨some s.val, (some_mem_edgeSet_regrow w.prop).mpr s.prop⟩
    by_cases ht : e'.val = N.edge.val
    · rw [show e' = N.edge from Subtype.ext ht, h₁] at he'
      exact absurd he' (by simp)
    · rw [h₅ e' ht, Option.some_inj] at he'
      exact Subtype.ext he'

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- Through a tree isomorphism `σ` as in `exists_regrowIso`, the relation of the member over the
image of an old vertex `some z`, `z ≠ w₀`, is the relation of its limit over `f(z)`. -/
theorem vertexRel_regrowIso_some (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) {u : V(T)}
    {x y : V(N.tree)} (hxy : N.tree.IsLink N.edge.val x.val y.val)
    (σ : ((T.contract {t.val}).regrow (contractVertex {t.val} u).val
        (Subtype.val '' N.side f x)).Iso N.tree)
    (hσw : σ.vertexEquiv ⟨some (contractVertex {t.val} u).val,
        some_mem_vertexSet_regrow.mpr (contractVertex {t.val} u).prop⟩ = x)
    (hσn : σ.vertexEquiv ⟨none, none_mem_vertexSet_regrow⟩ = y)
    (hσz : ∀ z : V(T.contract {t.val}),
        contractVertex {N.edge.val} (σ.vertexEquiv ⟨some z.val, some_mem_vertexSet_regrow.mpr
          z.prop⟩) = f.tree.vertexEquiv z)
    {z : V(T.contract {t.val})} (hz : z ≠ contractVertex {t.val} u) :
    N.datum.vertexRel (σ.vertexEquiv ⟨some z.val, some_mem_vertexSet_regrow.mpr z.prop⟩) =
      N.limit.vertexRel (f.tree.vertexEquiv z) := by
  have hx : σ.vertexEquiv ⟨some z.val, some_mem_vertexSet_regrow.mpr z.prop⟩ ≠ x := by
    intro h'
    have h'' := σ.vertexEquiv.injective (h'.trans hσw.symm)
    exact hz (Subtype.ext (Option.some_inj.mp (congrArg Subtype.val h'')))
  have hy : σ.vertexEquiv ⟨some z.val, some_mem_vertexSet_regrow.mpr z.prop⟩ ≠ y := by
    intro h'
    have h'' := congrArg Subtype.val (σ.vertexEquiv.injective (h'.trans hσn.symm))
    exact absurd h'' (by simp)
  rw [← hσz z, N.isLimit.vertexRel_eq, iSup_contractVertex_of_ne _ hxy hx hy]

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- Over `w₀` the limit's relation is `∼_x ⊔ ∼_y`. -/
theorem vertexRel_limit_eq_sup (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) {u : V(T)}
    {x y : V(N.tree)} (hxy : N.tree.IsLink N.edge.val x.val y.val)
    (hfw : f.tree.vertexEquiv (contractVertex {t.val} u) = contractVertex {N.edge.val} x) :
    N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u)) =
      N.datum.vertexRel x ⊔ N.datum.vertexRel y := by
  rw [hfw, N.isLimit.vertexRel_eq, iSup_contractVertex_eq_sup _ hxy]

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- Over the image of an old edge `some s` the relation of the member is that of its limit over
`f(s)`. -/
theorem edgeRel_regrowIso_some (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) {u : V(T)}
    {x : V(N.tree)}
    (σ : ((T.contract {t.val}).regrow (contractVertex {t.val} u).val
        (Subtype.val '' N.side f x)).Iso N.tree)
    (hσs : ∀ s : E(T.contract {t.val}),
        σ.edgeEquiv ⟨some s.val, (some_mem_edgeSet_regrow (contractVertex {t.val} u).prop).mpr
          s.prop⟩ = ofContractEdge (f.tree.edgeEquiv s))
    (s : E(T.contract {t.val})) :
    N.datum.edgeRel (σ.edgeEquiv ⟨some s.val,
        (some_mem_edgeSet_regrow (contractVertex {t.val} u).prop).mpr s.prop⟩) =
      N.limit.edgeRel (f.tree.edgeEquiv s) := by
  rw [hσs s, N.isLimit.edgeRel_eq]

end CompatibleMember

end GluingDatum

end DV19
