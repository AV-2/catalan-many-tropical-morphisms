/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.W4Force
public import DV19.Constructions.BranchIso

/-!
# The uniqueness isomorphisms follow the identifications (Part 2)

The isomorphisms of the uniqueness rows of Lemma 83 are composites `N ≅ D₁ ≅ D₂ ≅ N'` through
normal forms on the regrown tree (`DV19.GluingDatum.W4.exists_normalForm_raw`) and an
isomorphism over its identity (`DV19.GluingDatum.exists_iso_of_regrow`). Such a composite gives
`DV19.GluingDatum.CompatibleMember.SameBranchVia` (Constructions/Branch) as soon as the middle
isomorphism is `f'_s ∘ f_s⁻¹` on the non-dangling sheets.

## Main statements

* `DV19.GluingDatum.CompatibleMember.genus_limit_eq`: a member of `P*(M₀)` keeps its genus in its
  limit.
* `DV19.GluingDatum.CompatibleMember.sameBranchVia_of_normalForm`.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {m : ℕ}

namespace CompatibleMember

omit [(T.contract {t.val}).Loopless] in
/-- A member of `P*(M₀)` keeps its genus in its limit: `g(N₀) = g(M₀) = g(M) = g = g(N)`. -/
theorem genus_limit_eq {L : M.Labelling m m} (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus) (N : CompatibleMember L M₀)
    (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit) :
    N.limit.graph.genus = N.datum.graph.genus := by
  rw [f.toGraphIso.genus_eq, hg, hM.2.2, hN.1.2.1]

omit [(T.contract {t.val}).Loopless] in
/-- The isomorphism `N ≅ D₁ ≅ D₂ ≅ N'` of the uniqueness rows makes `(N, f)`, `(N', f')` the same
branch (`SameBranchVia`): the normal forms
`i₁`, `i₂` send the contracted edge to the new edge and the edge over `f s` (resp. `f' s`) to
`some s`, keeping the sheets, and the middle isomorphism, over the identity of the regrown tree,
is `ψ = f'_s ∘ f_s⁻¹` on the non-dangling sheets. -/
theorem sameBranchVia_of_normalForm {L : M.Labelling m m} (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus) {N N' : CompatibleMember L M₀}
    (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit) (f' : M₀.Iso N'.limit)
    {w : V(T.contract {t.val})} {Sr : Set β}
    {D₁ D₂ : GluingDatum ((T.contract {t.val}).regrow w.val Sr) d}
    (i₁ : N.datum.Iso D₁) (hi₁t : i₁.tree.edgeEquiv N.edge = regrowT w.prop)
    (hi₁s : ∀ s : E(T.contract {t.val}), i₁.tree.edgeEquiv (ofContractEdge (f.tree.edgeEquiv s)) =
      ⟨some s.val, (some_mem_edgeSet_regrow w.prop).mpr s.prop⟩)
    (hi₁p : ∀ e k, i₁.edgePerm e k = k)
    (i₂ : N'.datum.Iso D₂) (hi₂t : i₂.tree.edgeEquiv N'.edge = regrowT w.prop)
    (hi₂s : ∀ s : E(T.contract {t.val}),
      i₂.tree.edgeEquiv (ofContractEdge (f'.tree.edgeEquiv s)) =
        ⟨some s.val, (some_mem_edgeSet_regrow w.prop).mpr s.prop⟩)
    (hi₂p : ∀ e k, i₂.edgePerm e k = k)
    (iD : D₁.Iso D₂) (hiDt : ∀ e, iD.tree.edgeEquiv e = e)
    (hiDe : ∀ (s : E(T.contract {t.val}))
      (hs : some s.val ∈ E((T.contract {t.val}).regrow w.val Sr)) (k : Fin d),
      ¬ (N'.limit.comap f'.tree M₀.isTree).graph.IsDanglingEdge
        ⟨s, Quotient.mk _ ((f.toComap.symm.trans f'.toComap).edgePerm s k)⟩ →
      iD.edgePerm ⟨some s.val, hs⟩ k = (f.toComap.symm.trans f'.toComap).edgePerm s k) :
    N.SameBranchVia f N' f' := by
  set ψ := f.toComap.symm.trans f'.toComap
  have hgN := N.genus_limit_eq hM hg hN f
  have hNl : N.limit.IsLimit N.datum := N.compatibleAt.2.1
  have hψp : ∀ s k, ψ.edgePerm s (f.edgePerm s k) = f'.edgePerm s k := fun s k ↦ by
    have h1 : f.toComap.tree.edgeEquiv.symm s = s :=
      f.toComap.tree.edgeEquiv.symm_apply_eq.mpr (f.toComap_tree_edgeEquiv s).symm
    change f'.toComap.edgePerm (f.toComap.symm.tree.edgeEquiv s)
      ((f.toComap.edgePerm (f.toComap.tree.edgeEquiv.symm s)).symm (f.edgePerm s k)) = _
    rw [Iso.symm_tree, Graph.Iso.symm_edgeEquiv, h1, Iso.toComap_edgePerm, Iso.toComap_edgePerm,
      Equiv.symm_apply_apply]
  have hi₂t' : i₂.tree.edgeEquiv.symm (regrowT w.prop) = N'.edge :=
    i₂.tree.edgeEquiv.symm_apply_eq.mpr hi₂t.symm
  have hi₂s' : ∀ s : E(T.contract {t.val}), i₂.tree.edgeEquiv.symm
      ⟨some s.val, (some_mem_edgeSet_regrow w.prop).mpr s.prop⟩ =
        ofContractEdge (f'.tree.edgeEquiv s) := fun s ↦
    i₂.tree.edgeEquiv.symm_apply_eq.mpr (hi₂s s).symm
  refine ⟨i₁.trans (iD.trans i₂.symm), ?_, fun s ↦ ?_, fun s j hnd ↦ ?_⟩
  · change (i₁.tree.trans (iD.tree.trans i₂.symm.tree)).edgeEquiv N.edge = _
    rw [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply, Graph.Iso.trans_edgeEquiv, Equiv.trans_apply,
      Iso.symm_tree, Graph.Iso.symm_edgeEquiv, hi₁t, hiDt, hi₂t']
  · change (i₁.tree.trans (iD.tree.trans i₂.symm.tree)).edgeEquiv _ = _
    rw [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply, Graph.Iso.trans_edgeEquiv, Equiv.trans_apply,
      Iso.symm_tree, Graph.Iso.symm_edgeEquiv, hi₁s, hiDt, hi₂s']
  · -- the edge is non-dangling in the pulled-back limit of `N'`
    have hnd₀ : ¬ M₀.graph.IsDanglingEdge ⟨s, Quotient.mk _ j⟩ := fun hd ↦
      hnd ((hNl.isDanglingEdge_edgeOver_iff hgN _).mpr ((f.isDanglingEdge_graphEdge_iff _).mpr hd))
    have hnd₂ : ¬ (N'.limit.comap f'.tree M₀.isTree).graph.IsDanglingEdge
        ⟨s, Quotient.mk _ (ψ.edgePerm s (f.edgePerm s j))⟩ := fun hd ↦ by
      rw [hψp] at hd
      have h' := (f'.toComap.isDanglingEdge_graphEdge_iff ⟨s, Quotient.mk _ j⟩).mp
      rw [Iso.graphEdge_mk, W4.sigma_mk_congr (f'.toComap_tree_edgeEquiv s)] at h'
      exact hnd₀ (h' hd)
    rw [Iso.graphEdge_trans, Iso.graphEdge_trans, Iso.graphEdge_mk, hi₁p,
      W4.sigma_mk_congr (hi₁s s), Iso.graphEdge_mk, hiDe s _ _ hnd₂, hψp,
      W4.sigma_mk_congr (hiDt _)]
    have h2 : i₂.graphEdge
        ⟨ofContractEdge (f'.tree.edgeEquiv s), Quotient.mk _ (f'.edgePerm s j)⟩ =
          ⟨⟨some s.val, (some_mem_edgeSet_regrow w.prop).mpr s.prop⟩,
            Quotient.mk _ (f'.edgePerm s j)⟩ := by
      rw [Iso.graphEdge_mk, hi₂p, W4.sigma_mk_congr (hi₂s s)]
    rw [← h2, Iso.graphEdge_symm_graphEdge]

end CompatibleMember

end GluingDatum

end DV19
