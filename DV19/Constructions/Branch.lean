/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.Balancing
public import DV19.Gluing.Relabel

/-!
# Branches at a limit (Var26, Rem. 4.6)

Var26 (Part II), Rem. 4.6 and Ex. 4.7 (L983–1053), and DV19 L2714: the full-dimensional morphisms
that specialise to a limit `M₀` form a *multiset* `Star(M₀)`. Two of them can be isomorphic as
gluing datums and still be different branches. What tells them apart is the compatible labelling
(DV19 Def. 68): a member `N` of `P*(M₀)` comes with a labelling of its base tree and of `H(N)`
compatible with the labelling of `M`. So a *branch* is a compatible member up to an isomorphism
of gluing datums that carries one labelling to the other
(`DV19.GluingDatum.CompatibleMember.SameBranch`). A list of members is the star when it lists
every full-dimensional branch exactly once (`DV19.GluingDatum.IsStarList`).

The Lemma 83 (`DV19.GluingDatum.balancing`) lists `P*(M₀)` up to isomorphism of gluing datums,
without labellings; explains why Var26's count needs the labelled notion (two branches can even
have the same labelled edge-length matrix).

The labels on `H` are carried along an isomorphism by `DV19.GluingDatum.Iso.typeEdgeEquiv`; this
file adds its behaviour under the identity, composition and inversion.

## Main definitions

* `DV19.GluingDatum.CompatibleMember.SameBranch`, `DV19.GluingDatum.CompatibleMember.branchSetoid`:
  the same labelled datum.
* `DV19.GluingDatum.CompatibleMember.SameBranchVia`: the same branch, with the identifications.
* `DV19.GluingDatum.IsStarList`.

## Main statements

* `DV19.GluingDatum.CompatibleMember.SameBranch.refl`, `.symm`, `.trans`.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

namespace Iso

variable {α β α' β' α'' β'' : Type*} {T : Graph α β} {T' : Graph α' β'} {T'' : Graph α'' β''}
  {d : ℕ} {M : GluingDatum T d} {M' : GluingDatum T' d} {M'' : GluingDatum T'' d}

/-- The edge map of a composite isomorphism of gluing datums. -/
theorem graphEdge_trans (f : M.Iso M') (f' : M'.Iso M'')
    (e : Σ t : E(T), Quotient (M.edgeRel t)) :
    (f.trans f').graphEdge e = f'.graphEdge (f.graphEdge e) := by
  obtain ⟨t, a⟩ := e
  obtain ⟨j, rfl⟩ := Quotient.exists_rep a
  have key : ∀ (X Y : E(T'')), X = Y → ∀ a : Fin d,
      (⟨X, Quotient.mk (M''.edgeRel X) a⟩ : Σ t : E(T''), Quotient (M''.edgeRel t)) =
        ⟨Y, Quotient.mk _ a⟩ := by
    rintro X _ rfl a
    rfl
  exact key _ _ (by
    change (f.tree.trans f'.tree).edgeEquiv t = f'.tree.edgeEquiv (f.tree.edgeEquiv t)
    rw [Graph.Iso.trans_edgeEquiv]
    rfl) _

/-- The edge map of the inverse undoes the edge map. -/
theorem graphEdge_symm_graphEdge (f : M.Iso M') (e : Σ t : E(T), Quotient (M.edgeRel t)) :
    f.symm.graphEdge (f.graphEdge e) = e := by
  obtain ⟨t, a⟩ := e
  obtain ⟨j, rfl⟩ := Quotient.exists_rep a
  rw [graphEdge_mk, graphEdge_mk, symm_tree, Graph.Iso.symm_edgeEquiv]
  change (⟨f.tree.edgeEquiv.symm (f.tree.edgeEquiv t), Quotient.mk _
    ((f.edgePerm (f.tree.edgeEquiv.symm (f.tree.edgeEquiv t))).symm (f.edgePerm t j))⟩ :
      Σ t : E(T), Quotient (M.edgeRel t)) = ⟨t, Quotient.mk _ j⟩
  generalize hs : f.tree.edgeEquiv.symm (f.tree.edgeEquiv t) = s
  rw [Equiv.symm_apply_apply] at hs
  subst hs
  rw [Equiv.symm_apply_apply]

section TypeEdge

/-- The identity carries each edge of `H(M)` to itself. -/
@[simp] theorem typeEdgeEquiv_refl (M : GluingDatum T d) (h : E(combinatorialType M.graph)) :
    (refl M).typeEdgeEquiv h = h :=
  Subtype.ext (by simp only [typeEdgeEquiv_apply, refl_graphEdge, Set.image_id'])

/-- A composite isomorphism carries the edges of `H` along each factor in turn. -/
theorem typeEdgeEquiv_trans (f : M.Iso M') (f' : M'.Iso M'')
    (h : E(combinatorialType M.graph)) :
    (f.trans f').typeEdgeEquiv h = f'.typeEdgeEquiv (f.typeEdgeEquiv h) :=
  Subtype.ext (by simp only [typeEdgeEquiv_apply, graphEdge_trans, Set.image_image])

/-- The inverse isomorphism undoes the map on the edges of `H`. -/
@[simp] theorem typeEdgeEquiv_symm_apply (f : M.Iso M') (h : E(combinatorialType M.graph)) :
    f.symm.typeEdgeEquiv (f.typeEdgeEquiv h) = h :=
  Subtype.ext (by simp only [typeEdgeEquiv_apply, Set.image_image, graphEdge_symm_graphEdge,
    Set.image_id'])

/-- The isomorphism undoes the inverse on the edges of `H`. -/
@[simp] theorem typeEdgeEquiv_apply_symm (f : M.Iso M') (h : E(combinatorialType M'.graph)) :
    f.typeEdgeEquiv (f.symm.typeEdgeEquiv h) = h := by
  obtain ⟨h₀, rfl⟩ := f.typeEdgeEquiv.surjective h
  rw [typeEdgeEquiv_symm_apply]

end TypeEdge

end Iso

variable {α β : Type*} {T : Graph α β} {d m : ℕ} {t : E(T)} {M : GluingDatum T d}
  {L : M.Labelling m m} {M₀ : GluingDatum (T.contract {t.val}) d}

namespace CompatibleMember

/-- Var26, Rem. 4.6 (L983–985) and Ex. 4.7 (L1052); DV19 L2714. Two compatible members of
`P*(M₀)` *carry the same labelled datum*: an isomorphism of gluing datums carries the labelling of
one to that of the other, on the edges of the base tree and on the edges of `H`. (The contracted
edges correspond, both carrying the label of `t`.) Weaker than equality, stronger than an
isomorphism of the datums (`DV19.GluingDatum.balancing` lists `P*(M₀)` up to the latter).

A branch is finer, `DV19.GluingDatum.CompatibleMember.SameBranchVia`: it also fixes the
identification of the limit with `M₀`. The two differ when `M₀` has an automorphism that fixes every
label, such as the sheet swap of a loop of `H(M₀)` over a leaf edge. -/
def SameBranch (N N' : CompatibleMember L M₀) : Prop :=
  ∃ ψ : N.datum.Iso N'.datum,
    (∀ s, N'.labelling.tree (ψ.tree.edgeEquiv s) = N.labelling.tree s) ∧
      ∀ h, N'.labelling.source (ψ.typeEdgeEquiv h) = N.labelling.source h

namespace SameBranch

/-- Every member is its own branch. -/
theorem refl (N : CompatibleMember L M₀) : N.SameBranch N :=
  ⟨Iso.refl N.datum, fun _ ↦ rfl, fun h ↦ by rw [Iso.typeEdgeEquiv_refl]⟩

/-- Being the same branch is symmetric. -/
theorem symm {N N' : CompatibleMember L M₀} (h : N.SameBranch N') : N'.SameBranch N := by
  obtain ⟨ψ, hT, hH⟩ := h
  refine ⟨ψ.symm, fun s ↦ ?_, fun h ↦ ?_⟩
  · rw [← hT, Iso.symm_tree, Graph.Iso.symm_edgeEquiv, Equiv.apply_symm_apply]
  · rw [← hH, Iso.typeEdgeEquiv_apply_symm]

/-- Being the same branch is transitive. -/
theorem trans {N N' N'' : CompatibleMember L M₀} (h : N.SameBranch N')
    (h' : N'.SameBranch N'') : N.SameBranch N'' := by
  obtain ⟨ψ, hT, hH⟩ := h
  obtain ⟨ψ', hT', hH'⟩ := h'
  refine ⟨ψ.trans ψ', fun s ↦ ?_, fun h ↦ ?_⟩
  · change N''.labelling.tree ((ψ.tree.trans ψ'.tree).edgeEquiv s) = _
    rw [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply, hT', hT]
  · rw [Iso.typeEdgeEquiv_trans, hH', hH]

/-- The same branch has isomorphic datums. -/
theorem nonempty_iso {N N' : CompatibleMember L M₀} (h : N.SameBranch N') :
    Nonempty (N.datum.Iso N'.datum) :=
  h.elim fun ψ _ ↦ ⟨ψ⟩

end SameBranch

/-- Var26, Rem. 4.6 (L983–985) and Ex. 4.7 (L1052), with the identifications: the member `N`, its
limit identified with `M₀` by `f`, and `N'` with `f'` are the same *branch*. An isomorphism `ψ : N →
N'` of gluing datums takes the contracted edge to the contracted edge, and follows `f' ∘ f⁻¹` on the
other edges of the base tree and on the non-dangling edges above them. These are the `Aut(φ)`-orbits
of the pairs `(t, ι)` of an edge `t` of the base tree and an isomorphism `ι : lim_t φ ≅ φ₀` (Var26,
Def. 3.1 and Lemma 3.3), with the dangling trees left free as balancing fixes them (DV19, Lemma 54).
Var26's Types read the edges at the 4-valent vertex through `f`, so two members that differ only by
an automorphism of `M₀` fixing every label are different branches. With compatible `f` and `f'` and
at most one edge of `H(N)` over the contracted edge, a branch carries the labelling along
(`DV19.GluingDatum.CompatibleMember.sameBranch_of_iso`, whose hypotheses are this relation). -/
def SameBranchVia (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (N' : CompatibleMember L M₀)
    (f' : M₀.Iso N'.limit) : Prop :=
  ∃ ψ : N.datum.Iso N'.datum, ψ.tree.edgeEquiv N.edge = N'.edge ∧
    (∀ s : E(T.contract {t.val}),
      ψ.tree.edgeEquiv (ofContractEdge (f.tree.edgeEquiv s)) =
        ofContractEdge (f'.tree.edgeEquiv s)) ∧
    ∀ (s : E(T.contract {t.val})) (j : Fin d),
      ¬ N.datum.graph.IsDanglingEdge
          ⟨ofContractEdge (f.tree.edgeEquiv s), Quotient.mk _ (f.edgePerm s j)⟩ →
        ψ.graphEdge ⟨ofContractEdge (f.tree.edgeEquiv s), Quotient.mk _ (f.edgePerm s j)⟩ =
          ⟨ofContractEdge (f'.tree.edgeEquiv s), Quotient.mk _ (f'.edgePerm s j)⟩

/-- Every member, with its identification, is its own branch. -/
theorem SameBranchVia.refl (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) :
    N.SameBranchVia f N f :=
  ⟨Iso.refl N.datum, rfl, fun _ ↦ rfl, fun _ _ _ ↦ by rw [Iso.refl_graphEdge]⟩

/-- The branches at `M₀`: compatible members up to `DV19.GluingDatum.CompatibleMember.SameBranch`.
Concrete members, and pairs that are or are not the same branch, come with the case files of
Part II (the members of a non-trivalent limit are pairwise different branches). -/
def branchSetoid (L : M.Labelling m m) (M₀ : GluingDatum (T.contract {t.val}) d) :
    Setoid (CompatibleMember L M₀) where
  r := SameBranch
  iseqv := ⟨SameBranch.refl, SameBranch.symm, SameBranch.trans⟩

end CompatibleMember

/-- Var26, Prop. 4.8 (L1058) and Rem. 4.6: the list `N`, with the identifications `f`, is
`Star(M₀)`, the multiset of full-dimensional morphisms that specialise to `M₀`, each branch
(`DV19.GluingDatum.CompatibleMember.SameBranchVia`) once: the identifications are compatible with
the labelling, every member is full-dimensional, distinct indices are distinct branches, and every
full-dimensional compatible member, with any compatible identification, is one of them. -/
def IsStarList (g : ℤ) (L : M.Labelling m m) (M₀ : GluingDatum (T.contract {t.val}) d) {r : ℕ}
    (N : Fin r → CompatibleMember L M₀) (f : ∀ q, M₀.Iso (N q).limit) : Prop :=
  (∀ q, CompatibleVia L (N q).labelling (f q)) ∧ (∀ q, (N q).datum.IsFD g) ∧
    (∀ q q', (N q).SameBranchVia (f q) (N q') (f q') → q = q') ∧
    ∀ (N' : CompatibleMember L M₀) (f' : M₀.Iso N'.limit), CompatibleVia L N'.labelling f' →
      N'.datum.IsFD g → ∃ q, (N q).SameBranchVia (f q) N' f'


end GluingDatum

end DV19
