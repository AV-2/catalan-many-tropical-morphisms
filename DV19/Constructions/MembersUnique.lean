/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.W3Force
public import DV19.Constructions.W3Unique
public import DV19.Constructions.RegrowBranch

/-!
# The uniqueness rows (U) of Lemma 83

DV19, §6.7: in each case of `val w₀`, a member of `P*(M₀)` is determined up to isomorphism by its
side at the contracted edge and its pictures ("`T^(q)` and the position determine `M^(q)`"). These
rows give the paper's full Lemma 83 (`DV19.GluingDatum.balancing`, Constructions/Lemma83); Thm 2
uses `balancing_self`, which needs none of them.

* `DV19.GluingDatum.W3.members_unique`: Case {w3} (moved here from Constructions/W3, header
  unchanged). Proof: per leaf (`W3.T2.members_unique`, `W3.T3.members_unique`,
  `W3.Nd2.members_unique`), the shapes of the two members at `A₀` (Constructions/W3Force) are
  matched (`match_*`, Constructions/W3Unique) and compared by `W3.members_unique_of_match`.
* `DV19.GluingDatum.W4.members_unique`, `.members_unique_sameBranchVia` (with the
  identifications): Case {w4} (moved here from Constructions/W4, header unchanged). Proof: both
  members are isomorphic to datums on `T₀.regrow w₀ S₀` with the {w4} relations of their
  pulled-back limits (`W4.exists_normalForm`, Constructions/W4Force), and those are isomorphic
  (`W4.nonempty_iso`, Constructions/W4Unique).
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u v : V(T)} {m : ℕ}

namespace W3

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- An isomorphism over the identity of the tree keeps dangling vertices. -/
theorem isDanglingVertex_iff_of_iso {α' β' : Type*} {T' : Graph α' β'} [T'.Loopless]
    {M₁ M₂ : GluingDatum T' d} (ψ : M₁.Iso M₂) (hψv : ∀ v, ψ.tree.vertexEquiv v = v)
    (v : V(T')) (j : Fin d) :
    M₁.graph.IsDanglingVertex (⟨v, Quotient.mk _ j⟩ : Σ v : V(T'), Quotient (M₁.vertexRel v)) ↔
      M₂.graph.IsDanglingVertex
        (⟨v, Quotient.mk _ (ψ.vertexPerm v j)⟩ : Σ v : V(T'), Quotient (M₂.vertexRel v)) := by
  have : Finite V(T') := M₁.finite_vertexSet.to_subtype
  have : Finite V(M₁.graph) := by rw [vertexSet_graph]; infer_instance
  have h := ψ.toGraphIso.isDanglingVertex_vertexEquiv_iff M₁.connected_graph
    ⟨⟨v, Quotient.mk _ j⟩, M₁.mem_vertexSet_graph _⟩
  rw [ψ.toGraphIso_vertexEquiv_apply, ψ.graphVertex_mk, sigma_vertex_congr (hψv v)] at h
  exact h.symm

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- A unique non-dangling direction above `s` at `[w, i₀]` stays unique along an isomorphism over
the identity of the tree. -/
theorem edgeRel_of_not_isDanglingEdge {α' β' : Type*} {T' : Graph α' β'} [T'.Loopless]
    {M₁ M₂ : GluingDatum T' d} (ψ : M₁.Iso M₂) (hψv : ∀ v, ψ.tree.vertexEquiv v = v)
    (hψe : ∀ e, ψ.tree.edgeEquiv e = e) {w : α'} (hw : w ∈ V(T')) (i₀ : Fin d) {s : E(T')}
    (hs : T'.Inc s.val w) {js : Fin d}
    (huniq : ∀ m, M₁.vertexRel ⟨w, hw⟩ i₀ m →
      ¬ M₁.graph.IsDanglingEdge ⟨s, Quotient.mk _ m⟩ → M₁.edgeRel s js m)
    (k : Fin d) (hk : M₂.vertexRel ⟨w, hw⟩ (ψ.vertexPerm ⟨w, hw⟩ i₀) k)
    (hnd : ¬ M₂.graph.IsDanglingEdge ⟨s, Quotient.mk _ k⟩) :
    M₂.edgeRel s (ψ.edgePerm s js) k := by
  set m := (ψ.edgePerm s).symm k
  have hkm : ψ.edgePerm s m = k := Equiv.apply_symm_apply _ _
  have hψw : M₁.vertexRel ⟨w, hw⟩ i₀ m ↔
      M₂.vertexRel ⟨w, hw⟩ (ψ.vertexPerm ⟨w, hw⟩ i₀) (ψ.vertexPerm ⟨w, hw⟩ m) := by
    have := ψ.vertexRel_iff ⟨w, hw⟩ i₀ m
    rwa [hψv] at this
  have hinc := ψ.vertexRel_vertexPerm_edgePerm hψv hψe ⟨w, hw⟩ s hs m
  rw [hkm] at hinc
  have hm : M₁.vertexRel ⟨w, hw⟩ i₀ m :=
    hψw.mpr ((M₂.vertexRel _).iseqv.trans hk ((M₂.vertexRel _).iseqv.symm hinc))
  have hnd' : ¬ M₁.graph.IsDanglingEdge ⟨s, Quotient.mk _ m⟩ := fun hd ↦ by
    have := (W4.isDanglingEdge_iff_of_iso ψ hψe s m).mp hd
    rw [hkm] at this
    exact hnd this
  have := ψ.edgeRel_iff s js m
  rw [hψe, hkm] at this
  exact this.mp (huniq m hm hnd')

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- The isomorphism `ψ = f'⁻¹ ∘ f` of the limits pulled back to `T₀`, over the identity of `T₀`,
and its permutations. -/
theorem psi_facts {L : M.Labelling m m} {N N' : CompatibleMember L M₀} (f : M₀.Iso N.limit)
    (f' : M₀.Iso N'.limit) :
    (∀ v, (f.toComap.symm.trans f'.toComap).tree.vertexEquiv v = v) ∧
      (∀ e, (f.toComap.symm.trans f'.toComap).tree.edgeEquiv e = e) ∧
      (∀ v j, (f.toComap.symm.trans f'.toComap).vertexPerm v (f.vertexPerm v j) =
        f'.vertexPerm v j) ∧
      ∀ e j, (f.toComap.symm.trans f'.toComap).edgePerm e (f.edgePerm e j) = f'.edgePerm e j := by
  set ψ := f.toComap.symm.trans f'.toComap
  refine ⟨fun v ↦ ?_, fun e ↦ ?_, fun v j ↦ ?_, fun e j ↦ ?_⟩
  · have : ψ.tree = f.toComap.tree.symm.trans f'.toComap.tree := rfl
    rw [this, Graph.Iso.trans_vertexEquiv, Equiv.trans_apply, Graph.Iso.symm_vertexEquiv,
      Iso.toComap_tree_vertexEquiv,
      f.toComap.tree.vertexEquiv.symm_apply_eq.mpr (f.toComap_tree_vertexEquiv v).symm]
  · have : ψ.tree = f.toComap.tree.symm.trans f'.toComap.tree := rfl
    rw [this, Graph.Iso.trans_edgeEquiv, Equiv.trans_apply, Graph.Iso.symm_edgeEquiv,
      Iso.toComap_tree_edgeEquiv,
      f.toComap.tree.edgeEquiv.symm_apply_eq.mpr (f.toComap_tree_edgeEquiv e).symm]
  · have h1 : f.toComap.tree.vertexEquiv.symm v = v :=
      f.toComap.tree.vertexEquiv.symm_apply_eq.mpr (f.toComap_tree_vertexEquiv v).symm
    have h2 : f.toComap.symm.tree.vertexEquiv v = v := by
      rw [Iso.symm_tree, Graph.Iso.symm_vertexEquiv]; exact h1
    change f'.toComap.vertexPerm (f.toComap.symm.tree.vertexEquiv v)
      ((f.toComap.vertexPerm (f.toComap.tree.vertexEquiv.symm v)).symm (f.vertexPerm v j)) = _
    rw [h2, h1, Iso.toComap_vertexPerm, Iso.toComap_vertexPerm, Equiv.symm_apply_apply]
  · have h1 : f.toComap.tree.edgeEquiv.symm e = e :=
      f.toComap.tree.edgeEquiv.symm_apply_eq.mpr (f.toComap_tree_edgeEquiv e).symm
    have h2 : f.toComap.symm.tree.edgeEquiv e = e := by
      rw [Iso.symm_tree, Graph.Iso.symm_edgeEquiv]; exact h1
    change f'.toComap.edgePerm (f.toComap.symm.tree.edgeEquiv e)
      ((f.toComap.edgePerm (f.toComap.tree.edgeEquiv.symm e)).symm (f.edgePerm e j)) = _
    rw [h2, h1, Iso.toComap_edgePerm, Iso.toComap_edgePerm, Equiv.symm_apply_apply]

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- If every edge above `s` at the class `[w, i₀]` is dangling, so is every edge above `s` at the
corresponding class, along an isomorphism over the identity of the tree. -/
theorem isDanglingEdge_of_iso_class {α' β' : Type*} {T' : Graph α' β'} [T'.Loopless]
    {M₁ M₂ : GluingDatum T' d} (ψ : M₁.Iso M₂) (hψv : ∀ v, ψ.tree.vertexEquiv v = v)
    (hψe : ∀ e, ψ.tree.edgeEquiv e = e) {w : α'} (hw : w ∈ V(T')) (i₀ : Fin d) {s : E(T')}
    (hs : T'.Inc s.val w)
    (hall : ∀ m, M₁.vertexRel ⟨w, hw⟩ i₀ m → M₁.graph.IsDanglingEdge ⟨s, Quotient.mk _ m⟩)
    (k : Fin d) (hk : M₂.vertexRel ⟨w, hw⟩ (ψ.vertexPerm ⟨w, hw⟩ i₀) k) :
    M₂.graph.IsDanglingEdge ⟨s, Quotient.mk _ k⟩ := by
  set m := (ψ.edgePerm s).symm k
  have hkm : ψ.edgePerm s m = k := Equiv.apply_symm_apply _ _
  have hψw : M₁.vertexRel ⟨w, hw⟩ i₀ m ↔
      M₂.vertexRel ⟨w, hw⟩ (ψ.vertexPerm ⟨w, hw⟩ i₀) (ψ.vertexPerm ⟨w, hw⟩ m) := by
    have := ψ.vertexRel_iff ⟨w, hw⟩ i₀ m
    rwa [hψv] at this
  have hinc := ψ.vertexRel_vertexPerm_edgePerm hψv hψe ⟨w, hw⟩ s hs m
  rw [hkm] at hinc
  have hm : M₁.vertexRel ⟨w, hw⟩ i₀ m :=
    hψw.mpr ((M₂.vertexRel _).iseqv.trans hk ((M₂.vertexRel _).iseqv.symm hinc))
  have := (W4.isDanglingEdge_iff_of_iso ψ hψe s m).mp (hall m hm)
  rwa [hkm] at this

/-- DV19, §6.7, Case {w3}, the comparison of two members with side `{a}` at the `r₀ = 1` vertex
`A₀ = [w₀, i₀]`: their normal forms (`W4.exists_normalForm_raw`) carry the slot relations off `A₀`
(`vertexRel_x_iff_of_ne`, `vertexRel_y_iff_of_ne`), so a matching permutation `π` on `A₀` with
moves `τ` (in the coordinates of the limits pulled back to `T₀`, `ψ = f'⁻¹ ∘ f`) gives an
isomorphism (`W3.nonempty_iso`). -/
theorem members_unique_of_match (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3) (i₀ : Fin d)
    (hr : M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩ = 1) {L : M.Labelling m m}
    (N N' : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (hN' : N'.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (f' : M₀.Iso N'.limit)
    (hf' : CompatibleVia L N'.labelling f') {x y : V(N.tree)}
    (hxy : N.tree.IsLink N.edge.val x.val y.val) {x' y' : V(N'.tree)}
    (hxy' : N'.tree.IsLink N'.edge.val x'.val y'.val) {a : E(T.contract {t.val})}
    (haW : (T.contract {t.val}).Inc a.val (contractVertex {t.val} u).val)
    (hα : N.side f x ∩ W4.edgesAt t u = {a}) (hα' : N'.side f' x' ∩ W4.edgesAt t u = {a}) :
    ∀ (π : Equiv.Perm (Fin d)) (τ : E(T.contract {t.val}) → Equiv.Perm (Fin d)),
    (∀ j, (N.limit.comap f.tree M₀.isTree).vertexRel ⟨(contractVertex {t.val} u).val,
        (contractVertex {t.val} u).prop⟩ (f.vertexPerm (contractVertex {t.val} u) i₀) j →
      (N'.limit.comap f'.tree M₀.isTree).vertexRel ⟨(contractVertex {t.val} u).val,
        (contractVertex {t.val} u).prop⟩ ((f.toComap.symm.trans f'.toComap).vertexPerm
          ⟨(contractVertex {t.val} u).val, (contractVertex {t.val} u).prop⟩
          (f.vertexPerm (contractVertex {t.val} u) i₀))
        (π j)) →
    (∀ j k, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u)
        (f.vertexPerm (contractVertex {t.val} u) i₀) j →
      (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u)
        (f.vertexPerm (contractVertex {t.val} u) i₀) k →
      (N.datum.vertexRel x j k ↔ N'.datum.vertexRel x' (π j) (π k))) →
    (∀ j k, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u)
        (f.vertexPerm (contractVertex {t.val} u) i₀) j →
      (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u)
        (f.vertexPerm (contractVertex {t.val} u) i₀) k →
      (N.datum.vertexRel y j k ↔ N'.datum.vertexRel y' (π j) (π k))) →
    (∀ (e : E(T.contract {t.val})) z, (T.contract {t.val}).IsLink e.val
        (contractVertex {t.val} u).val z → ∀ z' : V(T.contract {t.val}),
      Beyond (T.contract {t.val}) e.val z z'.val →
      ((N'.limit.comap f'.tree M₀.isTree).vertexRel z').comap (τ e) =
        (N'.limit.comap f'.tree M₀.isTree).vertexRel z') →
    (∀ (e : E(T.contract {t.val})) z, (T.contract {t.val}).IsLink e.val
        (contractVertex {t.val} u).val z → ∀ (s : E(T.contract {t.val}))
        (z' : V(T.contract {t.val})), (T.contract {t.val}).Inc s.val z'.val →
      Beyond (T.contract {t.val}) e.val z z'.val →
      ((N'.limit.comap f'.tree M₀.isTree).edgeRel s).comap (τ e) =
        (N'.limit.comap f'.tree M₀.isTree).edgeRel s) →
    (∀ e j, ¬ (N'.limit.comap f'.tree M₀.isTree).vertexRel ⟨(contractVertex {t.val} u).val,
        (contractVertex {t.val} u).prop⟩ ((f.toComap.symm.trans f'.toComap).vertexPerm
          ⟨(contractVertex {t.val} u).val, (contractVertex {t.val} u).prop⟩
          (f.vertexPerm (contractVertex {t.val} u) i₀)) j →
      τ e j = j) →
    (∀ j, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u)
        (f.vertexPerm (contractVertex {t.val} u) i₀) j →
      N'.datum.vertexRel x' (π j) (τ a ((f.toComap.symm.trans f'.toComap).edgePerm a j))) →
    (∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val
        (contractVertex {t.val} u).val → e ≠ a → ∀ j,
      (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u)
        (f.vertexPerm (contractVertex {t.val} u) i₀) j →
      N'.datum.vertexRel y' (π j) (τ e ((f.toComap.symm.trans f'.toComap).edgePerm e j))) →
    (∀ (e : E(T.contract {t.val})) k, τ e k ≠ k →
      (N'.limit.comap f'.tree M₀.isTree).graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ ∧
        ¬ (N'.limit.comap f'.tree M₀.isTree).graph.IsDanglingVertex
          ⟨contractVertex {t.val} u, Quotient.mk _ k⟩) →
    N.SameBranchVia f N' f' := by
  classical
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  have hT : (T.contract {t.val}).IsForest := M₀.isTree.isForest
  -- the normal forms
  have hSr : ∀ (N₁ : CompatibleMember L M₀) (f₁ : M₀.Iso N₁.limit) (x₁ : V(N₁.tree)),
      N₁.side f₁ x₁ ∩ W4.edgesAt t u = {a} → ∀ s : E(T.contract {t.val}),
      (T.contract {t.val}).Inc s.val (contractVertex {t.val} u).val →
        (s.val ∈ ({a.val} : Set β) ↔ s ∈ N₁.side f₁ x₁) := by
    intro N₁ f₁ x₁ hα₁ s hs
    rw [Set.mem_singleton_iff]
    constructor
    · intro h'
      obtain rfl : s = a := Subtype.ext h'
      have : s ∈ N₁.side f₁ x₁ ∩ W4.edgesAt t u := by rw [hα₁]; exact Set.mem_singleton s
      exact this.1
    · intro h'
      have : s ∈ N₁.side f₁ x₁ ∩ W4.edgesAt t u := ⟨h', hs⟩
      rw [hα₁] at this
      rw [Set.mem_singleton_iff.mp this]
  obtain ⟨D₁, i₁, hi₁t, hi₁s, hi₁p, hD₁v, hD₁e, hD₁u, hD₁n, hD₁t⟩ :=
    W4.exists_normalForm_raw h huv hM hg N hN f hxy {a.val} (hSr N f x hα)
  obtain ⟨D₂, i₂, hi₂t, hi₂s, hi₂p, hD₂v, hD₂e, hD₂u, hD₂n, hD₂t⟩ :=
    W4.exists_normalForm_raw h huv hM hg N' hN' f' hxy' {a.val} (hSr N' f' x' hα')
  have hS : ∀ e : E(T.contract {t.val}),
      (T.contract {t.val}).Inc e.val (contractVertex {t.val} u).val →
        (e.val ∈ ({a.val} : Set β) ↔ e = a) := fun e _ ↦
    ⟨fun h' ↦ Subtype.ext h', fun h' ↦ h' ▸ rfl⟩
  -- the isomorphism of the pulled-back limits, over the identity of `T₀`
  obtain ⟨hψv, hψe, hψvp, -⟩ := psi_facts f f'
  set ψ := f.toComap.symm.trans f'.toComap
  -- the relations of the members lie below `∼w₀` of their limits
  have hsup : ∀ (N₁ : CompatibleMember L M₀) (hN₁ : N₁.datum.InPStar g M₀)
      (f₁ : M₀.Iso N₁.limit) {x₁ y₁ : V(N₁.tree)},
      N₁.tree.IsLink N₁.edge.val x₁.val y₁.val →
      N₁.limit.vertexRel (f₁.tree.vertexEquiv (contractVertex {t.val} u)) =
        N₁.datum.vertexRel x₁ ⊔ N₁.datum.vertexRel y₁ := fun N₁ hN₁ f₁ x₁ y₁ hl ↦ by
    rw [N₁.vertexEquiv_eq_contractVertex h huv hg hcmM hN₁.1.2.2.1 f₁ hl, N₁.isLimit.vertexRel_eq,
      iSup_contractVertex_eq_sup _ hl]
  have hle : ∀ (N₁ : CompatibleMember L M₀) (hN₁ : N₁.datum.InPStar g M₀)
      (f₁ : M₀.Iso N₁.limit) {x₁ y₁ : V(N₁.tree)},
      N₁.tree.IsLink N₁.edge.val x₁.val y₁.val →
      N₁.datum.vertexRel x₁ ≤ (N₁.limit.comap f₁.tree M₀.isTree).vertexRel
        (contractVertex {t.val} u) ∧
      N₁.datum.vertexRel y₁ ≤ (N₁.limit.comap f₁.tree M₀.isTree).vertexRel
        (contractVertex {t.val} u) := fun N₁ hN₁ f₁ x₁ y₁ hl ↦ by
    refine ⟨fun j k h' ↦ ?_, fun j k h' ↦ ?_⟩ <;>
    · change N₁.limit.vertexRel (f₁.tree.vertexEquiv (contractVertex {t.val} u)) j k
      rw [hsup N₁ hN₁ f₁ hl]
      first
        | exact le_sup_left (a := N₁.datum.vertexRel x₁) h'
        | exact le_sup_right (b := N₁.datum.vertexRel y₁) h'
  -- off `A₀`
  have hoff : ∀ (N₁ : CompatibleMember L M₀) (f₁ : M₀.Iso N₁.limit) (j : Fin d),
      ¬ (N₁.limit.comap f₁.tree M₀.isTree).vertexRel (contractVertex {t.val} u)
        (f₁.vertexPerm (contractVertex {t.val} u) i₀) j →
      (⟨⟨contractVertex {t.val} u,
        Quotient.mk _ ((f₁.vertexPerm (contractVertex {t.val} u)).symm j)⟩,
        M₀.mem_vertexSet_graph _⟩ : V(M₀.graph)) ≠
        ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ :=
    fun N₁ f₁ j hj heq ↦ hj (by
      have h' := congrArg Subtype.val heq
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h'
      have h0 := (f₁.vertexRel_iff _ _ _).mp (Quotient.exact h')
      rw [Equiv.apply_symm_apply] at h0
      exact (N₁.limit.vertexRel _).iseqv.symm h0)
  -- the pictures above `w₀`
  have hpic : ∀ (N₁ : CompatibleMember L M₀) (hN₁ : N₁.datum.InPStar g M₀)
      (f₁ : M₀.Iso N₁.limit) (i : Fin d), ¬ M₀.graph.IsDanglingVertex
        (⟨contractVertex {t.val} u, Quotient.mk _ i⟩ :
          Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) →
      ∃ P : LocalPicture M₀ ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩,
        M₀.mem_vertexSet_graph _⟩ m, N₁.HasPictureVia f₁ _ P := fun N₁ hN₁ f₁ i hndi ↦ by
    have hr1 : M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩,
        M₀.mem_vertexSet_graph _⟩ ≤ 1 := by
      by_cases hi : (⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ :
          V(M₀.graph)) = ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩
      · rw [hi, hr]
      · rw [r_eq_zero_of_ne h huv hcmM hg hw rfl hr rfl hi]; norm_num
    have hnd3 : M₀.graph.ndDegree (⟨contractVertex {t.val} u, Quotient.mk _ i⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) ≤ 3 := by
      have := h.ndDegree_mem hM hg hH ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩,
        M₀.mem_vertexSet_graph _⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      omega
    exact exists_hasPictureVia_of_r_le_one h huv hM hg _ rfl hr1 hndi hnd3 N₁ hN₁ f₁
  have hD₁t' : D₁.edgeRel (regrowT (contractVertex {t.val} u).prop) =
      D₁.vertexRel (regrowU (contractVertex {t.val} u).prop) ⊓ D₁.vertexRel regrowV := by
    rw [hD₁t, hD₁u, hD₁n]
    exact W4.edgeRel_edge_eq_inf h huv hM hg N hN f (hpic N hN f) hxy
  have hD₂t' : D₂.edgeRel (regrowT (contractVertex {t.val} u).prop) =
      D₂.vertexRel (regrowU (contractVertex {t.val} u).prop) ⊓ D₂.vertexRel regrowV := by
    rw [hD₂t, hD₂u, hD₂n]
    exact W4.edgeRel_edge_eq_inf h huv hM hg N' hN' f' (hpic N' hN' f') hxy'
  have hc₂ := hψvp (contractVertex {t.val} u) i₀
  intro π τ h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hc₂' : ∀ j, (N'.limit.comap f'.tree M₀.isTree).vertexRel (contractVertex {t.val} u)
      (ψ.vertexPerm (contractVertex {t.val} u) (f.vertexPerm (contractVertex {t.val} u) i₀))
      j ↔ (N'.limit.comap f'.tree M₀.isTree).vertexRel (contractVertex {t.val} u)
        (f'.vertexPerm (contractVertex {t.val} u) i₀) j := fun j ↦ by rw [hc₂]
  obtain ⟨iD, hiDt, hiDe⟩ := exists_iso (contractVertex {t.val} u).prop hT ψ hψv hψe hD₁v hD₂v
    hD₁e hD₂e
    a haW hS (f.vertexPerm (contractVertex {t.val} u) i₀)
    (by rw [hD₁u]; exact (hle N hN f hxy).1) (by rw [hD₂u]; exact (hle N' hN' f' hxy').1)
    (by rw [hD₁n]; exact (hle N hN f hxy).2) (by rw [hD₂n]; exact (hle N' hN' f' hxy').2)
    (fun j k hj ↦ by
      rw [hD₁u]
      exact vertexRel_x_iff_of_ne h huv hM hg hH hw rfl hr N hN f hf hxy hα j k (hoff N f j hj))
    (fun j k hj ↦ by
      rw [hD₂u]
      exact vertexRel_x_iff_of_ne h huv hM hg hH hw rfl hr N' hN' f' hf' hxy' hα' j k
        (hoff N' f' j fun h' ↦ hj ((hc₂' j).mpr h')))
    (fun j k hj ↦ by
      rw [hD₁n]
      exact vertexRel_y_iff_of_ne h huv hM hg hH hw rfl hr N hN f hf hxy hα j k (hoff N f j hj))
    (fun j k hj ↦ by
      rw [hD₂n]
      exact vertexRel_y_iff_of_ne h huv hM hg hH hw rfl hr N' hN' f' hf' hxy' hα' j k
        (hoff N' f' j fun h' ↦ hj ((hc₂' j).mpr h')))
    hD₁t' hD₂t' π h1 (fun j k hj hk ↦ by rw [hD₁u, hD₂u]; exact h2 j k hj hk)
    (fun j k hj hk ↦ by rw [hD₁n, hD₂n]; exact h3 j k hj hk) τ h4 h5 h6 h9
    (fun j hj ↦ by rw [hD₂u]; exact h7 j hj)
    (fun e he hea j hj ↦ by rw [hD₂n]; exact h8 e he hea j hj)
  exact CompatibleMember.sameBranchVia_of_normalForm hM hg hN f f' i₁ hi₁t hi₁s hi₁p i₂ hi₂t hi₂s
    hi₂p iD hiDt hiDe

/-- DV19, §6.7, Case {w3-r1-nd3-t2} (U, L3181–3313: "`T^(q)` and the position determine `M^(q)`").
Two members with side `{a}` whose pictures at the `r₀ = 1` vertex `A₀ = [w₀, i₀]` (three
directions above the three edges `a`, `b`, `c` at `w₀`) have the same `edgeData` are isomorphic:
the edge data fix the position (I, II.a or II.b, `T2.shape`), and two members in one position
match (`match_I`, `match_IIa`, `match_IIb`, `W3.nonempty_iso`). -/
theorem T2.members_unique (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3) (i₀ : Fin d)
    (hr : M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩ = 1)
    (hnd : M₀.graph.ndDegree (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
      Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) = 3)
    {a b c : E(T.contract {t.val})} {ja jb jc : Fin d}
    (hea : (⟨⟨a, Quotient.mk _ ja⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)))
    (heb : (⟨⟨b, Quotient.mk _ jb⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)))
    (hec : (⟨⟨c, Quotient.mk _ jc⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {L : M.Labelling m m}
    (N N' : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (hN' : N'.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (f' : M₀.Iso N'.limit)
    (hf' : CompatibleVia L N'.labelling f') {x y : V(N.tree)}
    (hxy : N.tree.IsLink N.edge.val x.val y.val) {x' y' : V(N'.tree)}
    (hxy' : N'.tree.IsLink N'.edge.val x'.val y'.val)
    (hα : N.side f x ∩ W4.edgesAt t u = {a}) (hα' : N'.side f' x' ∩ W4.edgesAt t u = {a})
    {P P' : LocalPicture M₀ ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩ m}
    (hP : N.HasPictureVia f _ P) (hP' : N'.HasPictureVia f' _ P')
    (hD : P.edgeData = P'.edgeData) :
    N.SameBranchVia f N' f' := by
  classical
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  have hdng₀ : M₀.toDTMorphism.DanglingNoGlue :=
    h.danglingNoGlue hg (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.2.1
  have hT : (T.contract {t.val}).IsForest := M₀.isTree.isForest
  -- the three edges at `w₀`
  have haW : (T.contract {t.val}).Inc a.val (contractVertex {t.val} u).val :=
    (M₀.graph_inc.mp hea.1).1
  have hbW : (T.contract {t.val}).Inc b.val (contractVertex {t.val} u).val :=
    (M₀.graph_inc.mp heb.1).1
  have hcW : (T.contract {t.val}).Inc c.val (contractVertex {t.val} u).val :=
    (M₀.graph_inc.mp hec.1).1
  have hedges : ∀ e : E(T.contract {t.val}),
      (T.contract {t.val}).Inc e.val (contractVertex {t.val} u).val → e = a ∨ e = b ∨ e = c := by
    have hsub : ({a, b, c} : Set E(T.contract {t.val})) ⊆ W4.edgesAt t u := by
      rintro e (rfl | rfl | rfl)
      exacts [haW, hbW, hcW]
    have heq := Set.eq_of_subset_of_ncard_le hsub (by
      rw [ncard_edgesAt.trans hw, Set.ncard_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩])
      (Set.toFinite _)
    intro e he
    have : e ∈ ({a, b, c} : Set E(T.contract {t.val})) := heq ▸ he
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  obtain ⟨hψv, hψe, hψvp, hψep⟩ := psi_facts f f'
  set ψ := f.toComap.symm.trans f'.toComap
  have hfin := members_unique_of_match h huv hM hg hH hw i₀ hr N N' hN hN' f hf f' hf' hxy hxy'
    haW hα hα'
  have hc₂ := hψvp (contractVertex {t.val} u) i₀
  -- the facts of `M₂` for the moves
  have hdng₂ : (N'.limit.comap f'.tree M₀.isTree).toDTMorphism.DanglingNoGlue :=
    Iso.danglingNoGlue f'.toComap hdng₀
  have hndA₂ : ¬ (N'.limit.comap f'.tree M₀.isTree).graph.IsDanglingVertex
      ⟨⟨(contractVertex {t.val} u).val, (contractVertex {t.val} u).prop⟩,
        Quotient.mk _ (ψ.vertexPerm (contractVertex {t.val} u)
          (f.vertexPerm (contractVertex {t.val} u) i₀))⟩ := by
    rw [hc₂, ← Iso.toComap_vertexPerm,
      ← isDanglingVertex_iff_of_iso f'.toComap f'.toComap_tree_vertexEquiv]
    intro hd
    have h0 : M₀.graph.ndDegree (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) = 0 :=
      ndDegree_eq_zero_of_isDanglingVertex hd
    omega
  -- the directions at `A₀` are the only non-dangling edges above `a`, `b`, `c`
  have hA3 : M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
      Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) =
      {⟨⟨a, Quotient.mk _ ja⟩, M₀.mem_edgeSet_graph' _⟩,
        ⟨⟨b, Quotient.mk _ jb⟩, M₀.mem_edgeSet_graph' _⟩,
        ⟨⟨c, Quotient.mk _ jc⟩, M₀.mem_edgeSet_graph' _⟩} := by
    have hne : ∀ {s s' : E(T.contract {t.val})} {js js' : Fin d}, s ≠ s' →
        (⟨⟨s, Quotient.mk _ js⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ≠
          ⟨⟨s', Quotient.mk _ js'⟩, M₀.mem_edgeSet_graph' _⟩ := fun hss h' ↦
      hss (congrArg (fun e : E(M₀.graph) ↦ e.val.1) h')
    symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro e (rfl | rfl | rfl)
      exacts [hea, heb, hec]
    · rw [← ndDegree_eq_ncard_ndEdges, hnd,
        Set.ncard_eq_three.mpr ⟨_, _, _, hne hab, hne hac, hne hbc, rfl⟩]
  have huniq : ∀ (s : E(T.contract {t.val})) (js : Fin d), (s = a ∧ js = ja) ∨
      (s = b ∧ js = jb) ∨ (s = c ∧ js = jc) → ∀ k,
      M₀.vertexRel (contractVertex {t.val} u) i₀ k →
      ¬ M₀.graph.IsDanglingEdge ⟨s, Quotient.mk _ k⟩ → M₀.edgeRel s js k := by
    intro s js hs k hk hnd'
    have hsW : (T.contract {t.val}).Inc s.val (contractVertex {t.val} u).val := by
      rcases hs with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [haW, hbW, hcW]
    have hmem : (⟨⟨s, Quotient.mk _ k⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
        M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
          Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) :=
      ⟨M₀.graph_inc.mpr ⟨hsW, k, rfl, Quotient.sound ((M₀.vertexRel _).iseqv.symm hk)⟩, hnd'⟩
    rw [hA3] at hmem
    have key : ∀ {s' : E(T.contract {t.val})} {js' : Fin d},
        (⟨⟨s, Quotient.mk _ k⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) =
          ⟨⟨s', Quotient.mk _ js'⟩, M₀.mem_edgeSet_graph' _⟩ → s = s' ∧ M₀.edgeRel s' js' k :=
      fun h' ↦ by
        have h'' := congrArg Subtype.val h'
        simp only [Sigma.mk.injEq] at h''
        obtain ⟨rfl, h3⟩ := h''
        exact ⟨rfl, (M₀.edgeRel _).iseqv.symm (Quotient.exact (eq_of_heq h3))⟩
    rcases hmem with h' | h' | h' <;> obtain ⟨hss, hrel⟩ := key h' <;>
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first
        | exact hrel
        | exact absurd hss ‹_› | exact absurd hss.symm ‹_›
  have hdir₂ : ∀ (s : E(T.contract {t.val})) (js : Fin d), (s = a ∧ js = ja) ∨
      (s = b ∧ js = jb) ∨ (s = c ∧ js = jc) → ∀ k,
      (N'.limit.comap f'.tree M₀.isTree).vertexRel ⟨(contractVertex {t.val} u).val,
        (contractVertex {t.val} u).prop⟩ (f'.vertexPerm (contractVertex {t.val} u) i₀) k →
      ¬ (N'.limit.comap f'.tree M₀.isTree).graph.IsDanglingEdge ⟨s, Quotient.mk _ k⟩ →
      (N'.limit.comap f'.tree M₀.isTree).edgeRel s (f'.edgePerm s js) k := by
    intro s js hs k hk hnd'
    have hsW : (T.contract {t.val}).Inc s.val (contractVertex {t.val} u).val := by
      rcases hs with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [haW, hbW, hcW]
    have := edgeRel_of_not_isDanglingEdge f'.toComap f'.toComap_tree_vertexEquiv
      f'.toComap_tree_edgeEquiv (contractVertex {t.val} u).prop i₀ hsW (huniq s js hs) k
      (by rw [Iso.toComap_vertexPerm]; exact hk) hnd'
    rwa [Iso.toComap_edgePerm] at this
  -- the shapes of the two members at `A₀`
  have hsh := T2.shape h huv hM hg hw i₀ hr hnd hea heb hec hab hac hbc N hN f hxy hα hP rfl rfl
    rfl rfl rfl rfl rfl rfl
  have hsh' := T2.shape h huv hM hg hw i₀ hr hnd hea heb hec hab hac hbc N' hN' f' hxy' hα' hP'
    rfl rfl rfl rfl rfl rfl rfl rfl
  -- equal edge data: equal lengths and equal edge sizes
  have hlen : P.length = P'.length := by
    have := congrArg Multiset.card hD
    simpa [LocalPicture.edgeData] using this
  have hsz : ∀ n, (∃ i, P.edgeSize i = n) → ∃ i, P'.edgeSize i = n := by
    intro n ⟨i, hi⟩
    have hmem : n ∈ P.edgeData.map Prod.fst :=
      Multiset.mem_map.mpr ⟨(P.edgeSize i, P.edgeLabel i),
        Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩, hi⟩
    rw [hD] at hmem
    obtain ⟨p, hp, hpn⟩ := Multiset.mem_map.mp hmem
    obtain ⟨i', -, rfl⟩ := Multiset.mem_map.mp hp
    exact ⟨i', hpn⟩
  rcases hsh with ⟨hl, hes, hv, j₁, hj₁, hj₁a, hu⟩ | ⟨hl, hes, hu, j₁, hj₁, hj₁a, hj₁b, hj₁c, hv⟩ |
      ⟨hl, hu, hpart, hv⟩ <;>
    rcases hsh' with ⟨hl', hes', hv', j₂, hj₂, hj₂a, hu'⟩ |
      ⟨hl', hes', hu', j₂, hj₂, hj₂a, hj₂b, hj₂c, hv'⟩ | ⟨hl', hu', hpart', hv'⟩
  · -- II.a and II.a
    obtain ⟨π, τ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := match_IIa (contractVertex {t.val} u).prop ψ
      hψv hψe hdng₂ a haW _ hndA₂ hc₂.symm (hψep a ja).symm
      (hdir₂ a ja (.inl ⟨rfl, rfl⟩)) hj₁ hj₁a hj₂ hj₂a hv hv' hu hu'
    exact hfin π τ h1 h2 h3 h4 h5 h6 h7 h8 h9
  · exfalso
    obtain ⟨i', hi'⟩ := hsz _ ⟨⟨0, by omega⟩, hes _⟩
    have := hes' i'
    omega
  · exfalso
    omega
  · exfalso
    obtain ⟨i', hi'⟩ := hsz _ ⟨⟨0, by omega⟩, rfl⟩
    have h1 := hes ⟨0, by omega⟩
    have h2 := hes' i'
    omega
  · -- II.b and II.b
    obtain ⟨π, τ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := match_IIb (contractVertex {t.val} u).prop ψ
      hψv hψe hdng₂ a haW _ hndA₂ hbW hcW hab hac hbc hedges hc₂.symm (hψep a ja).symm
      (hψep b jb).symm (hψep c jc).symm (hdir₂ b jb (.inr (.inl ⟨rfl, rfl⟩)))
      (hdir₂ c jc (.inr (.inr ⟨rfl, rfl⟩))) hj₁ hj₁a hj₁b hj₁c hj₂ hj₂a hj₂b hj₂c hu hu' hv hv'
    exact hfin π τ h1 h2 h3 h4 h5 h6 h7 h8 h9
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · -- I and I
    have hpb : (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u)
        (f.vertexPerm (contractVertex {t.val} u) i₀) (f.edgePerm b jb) := by
      obtain ⟨-, l, hl1, hl2⟩ := M₀.graph_inc.mp heb.1
      have h0 : M₀.vertexRel (contractVertex {t.val} u) i₀ jb :=
        (M₀.vertexRel _).iseqv.trans ((M₀.vertexRel _).iseqv.symm (Quotient.exact hl2))
          (M₀.refinement _ b hbW (Quotient.exact hl1))
      have h1 := (f.toComap.vertexRel_iff _ _ _).mp h0
      have h2 := f.toComap.vertexRel_vertexPerm_edgePerm f.toComap_tree_vertexEquiv
        f.toComap_tree_edgeEquiv _ b hbW jb
      rw [f.toComap_tree_vertexEquiv, Iso.toComap_vertexPerm] at h1
      simp only [Iso.toComap_vertexPerm, Iso.toComap_edgePerm] at h2
      exact (N.limit.comap f.tree M₀.isTree |>.vertexRel _).iseqv.trans h1 h2
    obtain ⟨π, τ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := match_I (contractVertex {t.val} u).prop ψ
      hψv hψe a haW _ hbW hcW hab hac hbc hedges hc₂.symm (hψep b jb).symm (hψep c jc).symm
      hpb hpart hpart' hu hu' hv hv'
    exact hfin π τ h1 h2 h3 h4 h5 h6 h7 h8 h9

/-- DV19, §6.7, Case {w3-r1-nd3-t3} (U, L3417–3499: "`T^(q)` determines `ndG^(q)_{A₀}`"). Two
members with the same side `{a}`, at the `r₀ = 1` vertex `A₀` with directions `e₂`, `e₃` above `s`
and `e₄` above `p`, are isomorphic: the side `{s}` makes both relations whole on `A`
(`match_whole`), the side `{p}` makes `∼y = ∼s` there (`match_s`). -/
theorem T3.members_unique (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3) (i₀ : Fin d)
    (hr : M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩ = 1)
    (hnd : M₀.graph.ndDegree (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
      Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) = 3)
    {s p : E(T.contract {t.val})} {j₂ j₃ j₄ : Fin d}
    (he₂ : (⟨⟨s, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)))
    (he₃ : (⟨⟨s, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)))
    (he₄ : (⟨⟨p, Quotient.mk _ j₄⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)))
    (h23 : (Quotient.mk (M₀.edgeRel s) j₂) ≠ Quotient.mk _ j₃) (hsp : s ≠ p)
    {L : M.Labelling m m}
    (N N' : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (hN' : N'.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (f' : M₀.Iso N'.limit)
    (hf' : CompatibleVia L N'.labelling f') {x y : V(N.tree)}
    (hxy : N.tree.IsLink N.edge.val x.val y.val) {x' y' : V(N'.tree)}
    (hxy' : N'.tree.IsLink N'.edge.val x'.val y'.val) {a : E(T.contract {t.val})}
    (hα : N.side f x ∩ W4.edgesAt t u = {a}) (hα' : N'.side f' x' ∩ W4.edgesAt t u = {a})
    {P P' : LocalPicture M₀ ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩ m}
    (hP : N.HasPictureVia f _ P) (hP' : N'.HasPictureVia f' _ P') :
    N.SameBranchVia f N' f' := by
  classical
  have hdng₀ : M₀.toDTMorphism.DanglingNoGlue :=
    h.danglingNoGlue hg (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.2.1
  have hx1 : (N.side f x ∩ W4.edgesAt t u).ncard = 1 := by rw [hα, Set.ncard_singleton]
  have hx1' : (N'.side f' x' ∩ W4.edgesAt t u).ncard = 1 := by rw [hα', Set.ncard_singleton]
  have haW : (T.contract {t.val}).Inc a.val (contractVertex {t.val} u).val := by
    have : a ∈ N.side f x ∩ W4.edgesAt t u := by rw [hα]; exact Set.mem_singleton a
    exact this.2
  have hsW : (T.contract {t.val}).Inc s.val (contractVertex {t.val} u).val :=
    (M₀.graph_inc.mp he₂.1).1
  have hpW : (T.contract {t.val}).Inc p.val (contractVertex {t.val} u).val :=
    (M₀.graph_inc.mp he₄.1).1
  obtain ⟨q, hqW, hqs, hqp, hedges⟩ := W3.exists_third_edge hw hsW hpW hsp
  obtain ⟨hψv, hψe, hψvp, -⟩ := psi_facts f f'
  have hfin := members_unique_of_match h huv hM hg hH hw i₀ hr N N' hN hN' f hf f' hf' hxy hxy'
    haW hα hα'
  have hsh := T3.shape h huv hM hg hw i₀ hr hnd he₂ he₃ he₄ h23 hsp N hN f hxy hx1 hP rfl rfl rfl
  have hsh' := T3.shape h huv hM hg hw i₀ hr hnd he₂ he₃ he₄ h23 hsp N' hN' f' hxy' hx1' hP' rfl
    rfl rfl
  have hc₂ := (hψvp (contractVertex {t.val} u) i₀).symm
  rcases hsh with ⟨hs1, hx₁, hy₁⟩ | ⟨hs1, hx₁, hy₁⟩ <;>
    rcases hsh' with ⟨hs2, hx₂, hy₂⟩ | ⟨hs2, hx₂, hy₂⟩
  · obtain ⟨π, τ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := match_whole (contractVertex {t.val} u).prop
      (f.toComap.symm.trans f'.toComap) hψv hψe a haW _ hc₂ hx₁ hx₂ hy₁ hy₂
    exact hfin π τ h1 h2 h3 h4 h5 h6 h7 h8 h9
  · exact absurd (Set.singleton_eq_singleton_iff.mp ((hs1.symm.trans hα).trans
      (hα'.symm.trans hs2))) hsp
  · exact absurd (Set.singleton_eq_singleton_iff.mp ((hs2.symm.trans hα').trans
      (hα.symm.trans hs1))) hsp
  · obtain rfl : a = p := (Set.singleton_eq_singleton_iff.mp (hα.symm.trans hs1))
    -- no direction of `A₀` lies above `q`
    have hA3 : M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) ⊆
        {⟨⟨s, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩,
          ⟨⟨s, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩,
          ⟨⟨a, Quotient.mk _ j₄⟩, M₀.mem_edgeSet_graph' _⟩} := by
      have hv23 : (⟨⟨s, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ≠
          ⟨⟨s, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ := fun h' ↦ h23 (by
        have h'' := congrArg Subtype.val h'
        simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h''
        exact h'')
      have hne : ∀ {s₁ s₂ : E(T.contract {t.val})} {k₁ k₂ : Fin d}, s₁ ≠ s₂ →
          (⟨⟨s₁, Quotient.mk _ k₁⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ≠
            ⟨⟨s₂, Quotient.mk _ k₂⟩, M₀.mem_edgeSet_graph' _⟩ := fun hss h' ↦
        hss (congrArg (fun e : E(M₀.graph) ↦ e.val.1) h')
      refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)).symm.subset
      · rintro e (rfl | rfl | rfl)
        exacts [he₂, he₃, he₄]
      · rw [← ndDegree_eq_ncard_ndEdges, hnd,
          Set.ncard_eq_three.mpr ⟨_, _, _, hv23, hne hsp, hne hsp, rfl⟩]
    have hall : ∀ k, M₀.vertexRel (contractVertex {t.val} u) i₀ k →
        M₀.graph.IsDanglingEdge ⟨q, Quotient.mk _ k⟩ := fun k hk ↦ by
      by_contra hnd'
      have hmem := hA3 (show (⟨⟨q, Quotient.mk _ k⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
          M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
            Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) from
        ⟨M₀.graph_inc.mpr ⟨hqW, k, rfl, Quotient.sound ((M₀.vertexRel _).iseqv.symm hk)⟩, hnd'⟩)
      rcases hmem with h' | h' | h' <;>
      · have := congrArg (fun e : E(M₀.graph) ↦ e.val.1) h'
        simp only at this
        first | exact hqs this | exact hqp this
    have hnoq₂ := isDanglingEdge_of_iso_class f'.toComap f'.toComap_tree_vertexEquiv
      f'.toComap_tree_edgeEquiv (contractVertex {t.val} u).prop i₀ hqW hall
    rw [Iso.toComap_vertexPerm] at hnoq₂
    have hndA₂ : ¬ (N'.limit.comap f'.tree M₀.isTree).graph.IsDanglingVertex
        ⟨⟨(contractVertex {t.val} u).val, (contractVertex {t.val} u).prop⟩,
          Quotient.mk _ ((f.toComap.symm.trans f'.toComap).vertexPerm (contractVertex {t.val} u)
            (f.vertexPerm (contractVertex {t.val} u) i₀))⟩ := by
      rw [← hc₂, ← Iso.toComap_vertexPerm,
        ← isDanglingVertex_iff_of_iso f'.toComap f'.toComap_tree_vertexEquiv]
      intro hd
      have h0 : M₀.graph.ndDegree (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
          Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) = 0 :=
        ndDegree_eq_zero_of_isDanglingVertex hd
      omega
    obtain ⟨π, τ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := match_s (contractVertex {t.val} u).prop
      (f.toComap.symm.trans f'.toComap) hψv hψe (Iso.danglingNoGlue f'.toComap hdng₀) a haW _
      hndA₂ hsW hqW hsp.symm hqp.symm hqs.symm
      (fun e he ↦ by
        rcases (hedges e).mp he with h' | h' | h'
        exacts [.inr (.inl h'), .inl h', .inr (.inr h')])
      hc₂ hnoq₂ hx₁ hx₂ hy₁ hy₂
    exact hfin π τ h1 h2 h3 h4 h5 h6 h7 h8 h9

/-- DV19, §6.7, Case {w3-r1-nd2} (U, L3504–3568: "`T^(q)` determines `M^(q)`"). Two members with
the same side `{a}`, at the `r₀ = 1` vertex `A₀` with directions `e` above `s` and `e'` above `p`,
`|e| ≤ |e'|`, are isomorphic: the side `{s}` makes both relations whole on `A` (`match_whole`), the
side `{p}` makes `∼y = ∼s` there (`match_s`). -/
theorem Nd2.members_unique (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3) (i₀ : Fin d)
    (hr : M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩ = 1)
    (hnd : M₀.graph.ndDegree (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
      Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) = 2)
    {s p : E(T.contract {t.val})} {j j' : Fin d}
    (he : (⟨⟨s, Quotient.mk _ j⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)))
    (he' : (⟨⟨p, Quotient.mk _ j'⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)))
    (hsp : s ≠ p)
    (hle : M₀.edgeIndex ⟨⟨s, Quotient.mk _ j⟩, M₀.mem_edgeSet_graph' _⟩ ≤
      M₀.edgeIndex ⟨⟨p, Quotient.mk _ j'⟩, M₀.mem_edgeSet_graph' _⟩)
    {L : M.Labelling m m}
    (N N' : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (hN' : N'.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (f' : M₀.Iso N'.limit)
    (hf' : CompatibleVia L N'.labelling f') {x y : V(N.tree)}
    (hxy : N.tree.IsLink N.edge.val x.val y.val) {x' y' : V(N'.tree)}
    (hxy' : N'.tree.IsLink N'.edge.val x'.val y'.val) {a : E(T.contract {t.val})}
    (hα : N.side f x ∩ W4.edgesAt t u = {a}) (hα' : N'.side f' x' ∩ W4.edgesAt t u = {a})
    {P P' : LocalPicture M₀ ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩ m}
    (hP : N.HasPictureVia f _ P) (hP' : N'.HasPictureVia f' _ P') :
    N.SameBranchVia f N' f' := by
  classical
  have hdng₀ : M₀.toDTMorphism.DanglingNoGlue :=
    h.danglingNoGlue hg (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.2.1
  have hx1 : (N.side f x ∩ W4.edgesAt t u).ncard = 1 := by rw [hα, Set.ncard_singleton]
  have hx1' : (N'.side f' x' ∩ W4.edgesAt t u).ncard = 1 := by rw [hα', Set.ncard_singleton]
  have haW : (T.contract {t.val}).Inc a.val (contractVertex {t.val} u).val := by
    have : a ∈ N.side f x ∩ W4.edgesAt t u := by rw [hα]; exact Set.mem_singleton a
    exact this.2
  have hsW : (T.contract {t.val}).Inc s.val (contractVertex {t.val} u).val :=
    (M₀.graph_inc.mp he.1).1
  have hpW : (T.contract {t.val}).Inc p.val (contractVertex {t.val} u).val :=
    (M₀.graph_inc.mp he'.1).1
  obtain ⟨q, hqW, hqs, hqp, hedges⟩ := W3.exists_third_edge hw hsW hpW hsp
  obtain ⟨hψv, hψe, hψvp, -⟩ := psi_facts f f'
  have hfin := members_unique_of_match h huv hM hg hH hw i₀ hr N N' hN hN' f hf f' hf' hxy hxy'
    haW hα hα'
  have hsh := Nd2.shape h huv hM hg hw i₀ hr hnd he he' hsp hle N hN f hxy hx1 hP rfl rfl rfl
  have hsh' := Nd2.shape h huv hM hg hw i₀ hr hnd he he' hsp hle N' hN' f' hxy' hx1' hP' rfl
    rfl rfl
  have hc₂ := (hψvp (contractVertex {t.val} u) i₀).symm
  rcases hsh with ⟨hs1, hx₁, hy₁⟩ | ⟨hs1, hx₁, hy₁⟩ <;>
    rcases hsh' with ⟨hs2, hx₂, hy₂⟩ | ⟨hs2, hx₂, hy₂⟩
  · obtain ⟨π, τ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := match_whole (contractVertex {t.val} u).prop
      (f.toComap.symm.trans f'.toComap) hψv hψe a haW _ hc₂ hx₁ hx₂ hy₁ hy₂
    exact hfin π τ h1 h2 h3 h4 h5 h6 h7 h8 h9
  · exact absurd (Set.singleton_eq_singleton_iff.mp ((hs1.symm.trans hα).trans
      (hα'.symm.trans hs2))) hsp
  · exact absurd (Set.singleton_eq_singleton_iff.mp ((hs2.symm.trans hα').trans
      (hα.symm.trans hs1))) hsp
  · obtain rfl : a = p := (Set.singleton_eq_singleton_iff.mp (hα.symm.trans hs1))
    -- no direction of `A₀` lies above `q`
    have hA3 : M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) ⊆
        {⟨⟨s, Quotient.mk _ j⟩, M₀.mem_edgeSet_graph' _⟩,
          ⟨⟨a, Quotient.mk _ j'⟩, M₀.mem_edgeSet_graph' _⟩} := by
      have hne : (⟨⟨s, Quotient.mk _ j⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ≠
          ⟨⟨a, Quotient.mk _ j'⟩, M₀.mem_edgeSet_graph' _⟩ := fun h' ↦
        hsp (congrArg (fun e : E(M₀.graph) ↦ e.val.1) h')
      refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)).symm.subset
      · rintro e (rfl | rfl)
        exacts [he, he']
      · rw [← ndDegree_eq_ncard_ndEdges, hnd, Set.ncard_pair hne]
    have hall : ∀ k, M₀.vertexRel (contractVertex {t.val} u) i₀ k →
        M₀.graph.IsDanglingEdge ⟨q, Quotient.mk _ k⟩ := fun k hk ↦ by
      by_contra hnd'
      have hmem := hA3 (show (⟨⟨q, Quotient.mk _ k⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
          M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
            Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) from
        ⟨M₀.graph_inc.mpr ⟨hqW, k, rfl, Quotient.sound ((M₀.vertexRel _).iseqv.symm hk)⟩, hnd'⟩)
      rcases hmem with h' | h' <;>
      · have := congrArg (fun e : E(M₀.graph) ↦ e.val.1) h'
        simp only at this
        first | exact hqs this | exact hqp this
    have hnoq₂ := isDanglingEdge_of_iso_class f'.toComap f'.toComap_tree_vertexEquiv
      f'.toComap_tree_edgeEquiv (contractVertex {t.val} u).prop i₀ hqW hall
    rw [Iso.toComap_vertexPerm] at hnoq₂
    have hndA₂ : ¬ (N'.limit.comap f'.tree M₀.isTree).graph.IsDanglingVertex
        ⟨⟨(contractVertex {t.val} u).val, (contractVertex {t.val} u).prop⟩,
          Quotient.mk _ ((f.toComap.symm.trans f'.toComap).vertexPerm (contractVertex {t.val} u)
            (f.vertexPerm (contractVertex {t.val} u) i₀))⟩ := by
      rw [← hc₂, ← Iso.toComap_vertexPerm,
        ← isDanglingVertex_iff_of_iso f'.toComap f'.toComap_tree_vertexEquiv]
      intro hd
      have h0 : M₀.graph.ndDegree (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
          Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) = 0 :=
        ndDegree_eq_zero_of_isDanglingVertex hd
      omega
    obtain ⟨π, τ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := match_s (contractVertex {t.val} u).prop
      (f.toComap.symm.trans f'.toComap) hψv hψe (Iso.danglingNoGlue f'.toComap hdng₀) a haW _
      hndA₂ hsW hqW hsp.symm hqp.symm hqs.symm
      (fun e he ↦ by
        rcases (hedges e).mp he with h' | h' | h'
        exacts [.inr (.inl h'), .inl h', .inr (.inr h')])
      hc₂ hnoq₂ hx₁ hx₂ hy₁ hy₂
    exact hfin π τ h1 h2 h3 h4 h5 h6 h7 h8 h9

/-- DV19, §6.7, Case {w3}, with the identifications (Var26 Rem. 4.6): the members are the same
branch through `f` and `f'` (`SameBranchVia`). -/
theorem members_unique_sameBranchVia (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) {L : M.Labelling m m}
    (N N' : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (hN' : N'.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (f' : M₀.Iso N'.limit)
    (hf' : CompatibleVia L N'.labelling f') (x : V(N.tree)) (hx : N.tree.Inc N.edge.val x.val)
    (x' : V(N'.tree)) (hx' : N'.tree.Inc N'.edge.val x'.val)
    (hx1 : (N.side f x ∩ W4.edgesAt t u).ncard = 1)
    (hS : N.side f x ∩ W4.edgesAt t u = N'.side f' x' ∩ W4.edgesAt t u)
    {P : LocalPicture M₀ A₀ m} {P' : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P)
    (hP' : N'.HasPictureVia f' A₀ P') (hD : P.edgeData = P'.edgeData) :
    N.SameBranchVia f N' f' := by
  classical
  obtain ⟨⟨W', c₀⟩, hA₀m⟩ := A₀
  change W' = contractVertex {t.val} u at hA₀
  subst hA₀
  obtain ⟨i₀, rfl⟩ := Quotient.exists_rep c₀
  obtain ⟨y, hl⟩ := hx
  obtain ⟨y', hl'⟩ := hx'
  have hxy : N.tree.IsLink N.edge.val x.val (⟨y, hl.right_mem⟩ : V(N.tree)).val := hl
  have hxy' : N'.tree.IsLink N'.edge.val x'.val (⟨y', hl'.right_mem⟩ : V(N'.tree)).val := hl'
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hx1
  have ha' : N'.side f' x' ∩ W4.edgesAt t u = {a} := hS ▸ ha
  have haW : a ∈ W4.edgesAt t u := by
    have : a ∈ N.side f x ∩ W4.edgesAt t u := by rw [ha]; exact Set.mem_singleton a
    exact this.2
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  -- `A₀` is the vertex with `r₀ = 1`, with `nd(A₀) ∈ {2, 3}`
  obtain ⟨A₁, hA₁, hr₁, hnd₁⟩ := exists_r_eq_one h huv hM hg hH hw
  have hA : A₁ = ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, hA₀m⟩ := by
    by_contra hne
    have := r_eq_zero_of_ne h huv hcmM hg hw hA₁ hr₁ rfl (fun h' ↦ hne h'.symm)
    omega
  subst hA
  rcases hnd₁ with h2 | h3
  · -- Case {w3-r1-nd2}
    obtain ⟨e₁, e₂, hne, hE⟩ := Set.ncard_eq_two.mp
      (show (M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x))).ncard = 2 by
        rw [← ndDegree_eq_ncard_ndEdges]; exact h2)
    have he₁ : e₁ ∈ M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) := by
      rw [hE]; exact Set.mem_insert _ _
    have he₂ : e₂ ∈ M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) := by
      rw [hE]; exact Set.mem_insert_of_mem _ rfl
    have hne' : (⟨e₁, he₁⟩ : M₀.graph.ndEdges _) ≠ ⟨e₂, he₂⟩ := fun h' ↦
      hne (congrArg Subtype.val h')
    rcases le_total (M₀.edgeIndex e₁) (M₀.edgeIndex e₂) with hle | hle
    · obtain ⟨hφ, -, -⟩ := Nd2.sizes h hM hg _ hr₁ h2 ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hne' hle
      obtain ⟨⟨s₁, c₁⟩, hm₁⟩ := e₁
      obtain ⟨⟨s₂, c₂⟩, hm₂⟩ := e₂
      obtain ⟨k₁, rfl⟩ := Quotient.exists_rep c₁
      obtain ⟨k₂, rfl⟩ := Quotient.exists_rep c₂
      exact Nd2.members_unique h huv hM hg hH hw i₀ hr₁ h2 he₁ he₂ hφ hle N N' hN hN' f hf f'
        hf' hxy hxy' ha ha' hP hP'
    · obtain ⟨hφ, -, -⟩ := Nd2.sizes h hM hg _ hr₁ h2 ⟨e₂, he₂⟩ ⟨e₁, he₁⟩ hne'.symm hle
      obtain ⟨⟨s₁, c₁⟩, hm₁⟩ := e₁
      obtain ⟨⟨s₂, c₂⟩, hm₂⟩ := e₂
      obtain ⟨k₁, rfl⟩ := Quotient.exists_rep c₁
      obtain ⟨k₂, rfl⟩ := Quotient.exists_rep c₂
      exact Nd2.members_unique h huv hM hg hH hw i₀ hr₁ h2 he₂ he₁ hφ hle N N' hN hN' f hf f'
        hf' hxy hxy' ha ha' hP hP'
  · obtain ⟨e₂, e₃, e₄, h23, h24, h34, -, -, hm34, -, hcase⟩ := nd3_dichotomy h hM hg _ hr₁ h3
    rcases hcase with ⟨hm23, hm24⟩ | hm23
    · -- Case {w3-r1-nd3-t2}: the side edge is one of the three directions' edges
      obtain ⟨⟨⟨s₂, c₂⟩, hm₂⟩, he₂⟩ := e₂
      obtain ⟨⟨⟨s₃, c₃⟩, hm₃⟩, he₃⟩ := e₃
      obtain ⟨⟨⟨s₄, c₄⟩, hm₄⟩, he₄⟩ := e₄
      obtain ⟨j₂, rfl⟩ := Quotient.exists_rep c₂
      obtain ⟨j₃, rfl⟩ := Quotient.exists_rep c₃
      obtain ⟨j₄, rfl⟩ := Quotient.exists_rep c₄
      change s₂ ≠ s₃ at hm23
      change s₂ ≠ s₄ at hm24
      change s₃ ≠ s₄ at hm34
      have hsub : ({s₂, s₃, s₄} : Set E(T.contract {t.val})) ⊆ W4.edgesAt t u := by
        rintro e (rfl | rfl | rfl)
        exacts [(M₀.graph_inc.mp he₂.1).1, (M₀.graph_inc.mp he₃.1).1,
          (M₀.graph_inc.mp he₄.1).1]
      have heq := Set.eq_of_subset_of_ncard_le hsub (by
        rw [ncard_edgesAt.trans hw, Set.ncard_eq_three.mpr ⟨s₂, s₃, s₄, hm23, hm24, hm34, rfl⟩])
        (Set.toFinite _)
      have hmem : a ∈ ({s₂, s₃, s₄} : Set E(T.contract {t.val})) := heq ▸ haW
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact T2.members_unique h huv hM hg hH hw i₀ hr₁ h3 he₂ he₃ he₄ hm23 hm24 hm34 N N' hN hN'
          f hf f' hf' hxy hxy' ha ha' hP hP' hD
      · exact T2.members_unique h huv hM hg hH hw i₀ hr₁ h3 he₃ he₂ he₄ hm23.symm hm34 hm24 N N'
          hN hN' f hf f' hf' hxy hxy' ha ha' hP hP' hD
      · exact T2.members_unique h huv hM hg hH hw i₀ hr₁ h3 he₄ he₂ he₃ hm24.symm hm34.symm hm23 N
          N' hN hN' f hf f' hf' hxy hxy' ha ha' hP hP' hD
    · -- Case {w3-r1-nd3-t3}: `e₂`, `e₃` above one edge `s`, `e₄` above `p`
      obtain ⟨⟨⟨s₂, c₂⟩, hm₂⟩, he₂⟩ := e₂
      obtain ⟨⟨⟨s₃, c₃⟩, hm₃⟩, he₃⟩ := e₃
      obtain ⟨⟨⟨s₄, c₄⟩, hm₄⟩, he₄⟩ := e₄
      obtain ⟨j₂, rfl⟩ := Quotient.exists_rep c₂
      obtain ⟨j₃, rfl⟩ := Quotient.exists_rep c₃
      obtain ⟨j₄, rfl⟩ := Quotient.exists_rep c₄
      change s₂ = s₃ at hm23
      change s₃ ≠ s₄ at hm34
      subst hm23
      have h23' : (Quotient.mk (M₀.edgeRel s₂) j₂) ≠ Quotient.mk _ j₃ := fun h' ↦
        h23 (Subtype.ext (Subtype.ext (congrArg (Sigma.mk s₂) h')))
      exact T3.members_unique h huv hM hg hH hw i₀ hr₁ h3 he₂ he₃ he₄ h23' hm34 N N' hN hN' f hf
        f' hf' hxy hxy' ha ha' hP hP'

/-- DV19, §6.7, Case {w3} (L3159, L3415, L3504: "`T^(q)` and the position determine `M^(q)`").
Two members of `P*(M₀)` with the same side `S^(q) = {α}` and the same `edgeData` of the picture at
the `r₀ = 1` vertex `A₀` are isomorphic. -/
theorem members_unique (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) {L : M.Labelling m m}
    (N N' : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (hN' : N'.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (f' : M₀.Iso N'.limit)
    (hf' : CompatibleVia L N'.labelling f') (x : V(N.tree)) (hx : N.tree.Inc N.edge.val x.val)
    (x' : V(N'.tree)) (hx' : N'.tree.Inc N'.edge.val x'.val)
    (hx1 : (N.side f x ∩ W4.edgesAt t u).ncard = 1)
    (hS : N.side f x ∩ W4.edgesAt t u = N'.side f' x' ∩ W4.edgesAt t u)
    {P : LocalPicture M₀ A₀ m} {P' : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P)
    (hP' : N'.HasPictureVia f' A₀ P') (hD : P.edgeData = P'.edgeData) :
    Nonempty (N.datum.Iso N'.datum) :=
  let ⟨ψ, _⟩ := members_unique_sameBranchVia h huv hM hg hH hw A₀ hA₀ hr N N' hN hN' f hf f' hf'
    x hx x' hx' hx1 hS hP hP' hD
  ⟨ψ⟩

end W3

namespace W4

/-- DV19, §6.7, Case {w4}, with the identifications (Var26 Rem. 4.6): the members are the same
branch through `f` and `f'` (`SameBranchVia`). -/
theorem members_unique_sameBranchVia (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 4)
    {L : M.Labelling m m} (N N' : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (hN' : N'.datum.InPStar g M₀) (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f)
    (f' : M₀.Iso N'.limit) (hf' : CompatibleVia L N'.labelling f') (x : V(N.tree))
    (hx : N.tree.Inc N.edge.val x.val) (x' : V(N'.tree)) (hx' : N'.tree.Inc N'.edge.val x'.val)
    (hS : N.side f x ∩ edgesAt t u = N'.side f' x' ∩ edgesAt t u) :
    N.SameBranchVia f N' f' := by
  classical
  set W := contractVertex {t.val} u
  have hPM := (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1
  have hdng₀ : M₀.toDTMorphism.DanglingNoGlue := h.danglingNoGlue hg hPM.2.2.2.1
  have hF := class_facts h huv hM hg hH hw
  -- the split `S₀ = {a, b}` of the four edges at `w₀`, the same for both members
  set S₀ := N.side f x ∩ edgesAt t u
  have hS2 : S₀.ncard = 2 := members_complete hw N hN f x hx
  have hS0 : S₀ ⊆ edgesAt t u := Set.inter_subset_right
  have hinc : (T.contract {t.val}).incidenceSet W.val = Subtype.val '' edgesAt t u := by
    ext e
    exact ⟨fun he ↦ ⟨⟨e, he.edge_mem⟩, he, rfl⟩, by rintro ⟨s, hs, rfl⟩; exact hs⟩
  have hE4 : (edgesAt t u).ncard = 4 := by
    rw [← hw, degree_eq_incidenceCount, incidenceCount_def, hinc,
      Set.ncard_image_of_injective _ Subtype.val_injective]
  obtain ⟨a, b, hab, hSab⟩ := Set.ncard_eq_two.mp hS2
  obtain ⟨p, q, hpq, hCpq⟩ := Set.ncard_eq_two.mp (show (edgesAt t u \ S₀).ncard = 2 by
    rw [Set.ncard_sdiff hS0 (Set.toFinite _), hS2, hE4])
  have haS : a ∈ S₀ := by rw [hSab]; exact Set.mem_insert _ _
  have hbS : b ∈ S₀ := by rw [hSab]; exact Set.mem_insert_of_mem _ rfl
  have hpC : p ∈ edgesAt t u \ S₀ := by rw [hCpq]; exact Set.mem_insert _ _
  have hqC : q ∈ edgesAt t u \ S₀ := by rw [hCpq]; exact Set.mem_insert_of_mem _ rfl
  have ha : (T.contract {t.val}).Inc a.val W.val := hS0 haS
  have hb : (T.contract {t.val}).Inc b.val W.val := hS0 hbS
  have hp : (T.contract {t.val}).Inc p.val W.val := hpC.1
  have hq : (T.contract {t.val}).Inc q.val W.val := hqC.1
  have hap : a ≠ p := fun h' ↦ hpC.2 (h' ▸ haS)
  have haq : a ≠ q := fun h' ↦ hqC.2 (h' ▸ haS)
  have hbp : b ≠ p := fun h' ↦ hpC.2 (h' ▸ hbS)
  have hbq : b ≠ q := fun h' ↦ hqC.2 (h' ▸ hbS)
  set Sr : Set β := Subtype.val '' S₀
  have hmemSr : ∀ s : E(T.contract {t.val}), s.val ∈ Sr ↔ s ∈ S₀ := fun s ↦
    Subtype.val_injective.mem_set_image
  have hSr : ∀ s : E(T.contract {t.val}), (T.contract {t.val}).Inc s.val W.val →
      (s.val ∈ Sr ↔ s = a ∨ s = b) := fun s _ ↦ by
    rw [hmemSr, hSab]; rfl
  have hSc : ∀ s : E(T.contract {t.val}), (T.contract {t.val}).Inc s.val W.val →
      (s.val ∈ Srᶜ ↔ s = p ∨ s = q) := fun s hs ↦ by
    rw [Set.mem_compl_iff, hmemSr]
    constructor
    · intro hsS
      have : s ∈ edgesAt t u \ S₀ := ⟨hs, hsS⟩
      rwa [hCpq] at this
    · intro hpq'
      have : s ∈ edgesAt t u \ S₀ := by rw [hCpq]; exact hpq'
      exact this.2
  have hSrN : ∀ s : E(T.contract {t.val}), (T.contract {t.val}).Inc s.val W.val →
      (s.val ∈ Sr ↔ s ∈ N.side f x) := fun s hs ↦ by
    rw [hmemSr]
    exact ⟨fun h' ↦ h'.1, fun h' ↦ ⟨h', hs⟩⟩
  have hSrN' : ∀ s : E(T.contract {t.val}), (T.contract {t.val}).Inc s.val W.val →
      (s.val ∈ Sr ↔ s ∈ N'.side f' x') := fun s hs ↦ by
    rw [hmemSr, show S₀ = N'.side f' x' ∩ edgesAt t u from hS]
    exact ⟨fun h' ↦ h'.1, fun h' ↦ ⟨h', hs⟩⟩
  -- the normal forms
  obtain ⟨D₁, i₁, hi₁t, hi₁s, hi₁p, hD₁v, hD₁e, hD₁u, hD₁n, hD₁t⟩ :=
    exists_normalForm h huv hM hg hH hw N hN f hf x hx Sr hSrN
  obtain ⟨D₂, i₂, hi₂t, hi₂s, hi₂p, hD₂v, hD₂e, hD₂u, hD₂n, hD₂t⟩ :=
    exists_normalForm h huv hM hg hH hw N' hN' f' hf' x' hx' Sr hSrN'
  -- the class facts carry over to the pulled-back limits
  have hfacts : ∀ (N₁ : CompatibleMember L M₀) (f₁ : M₀.Iso N₁.limit),
      (N₁.limit.comap f₁.tree M₀.isTree).toDTMorphism.DanglingNoGlue ∧
      (∀ i : Fin d, (N₁.limit.comap f₁.tree M₀.isTree).toDTMorphism.r
        ⟨⟨⟨W.val, W.prop⟩, Quotient.mk _ i⟩, mem_vertexSet_graph _ _⟩ = 0) ∧
      ∀ i : Fin d, Set.InjOn (N₁.limit.comap f₁.tree M₀.isTree).toDTMorphism.edgeMap
        ((N₁.limit.comap f₁.tree M₀.isTree).graph.ndEdges
          (⟨⟨W.val, W.prop⟩, Quotient.mk _ i⟩ : Σ x : V(T.contract {t.val}),
            Quotient ((N₁.limit.comap f₁.tree M₀.isTree).vertexRel x))) := by
    intro N₁ f₁
    have he : ∀ i, f₁.toComap.toGraphIso.vertexEquiv
        ⟨⟨W, Quotient.mk _ ((f₁.toComap.vertexPerm W).symm i)⟩, M₀.mem_vertexSet_graph _⟩ =
        ⟨⟨W, Quotient.mk _ i⟩, mem_vertexSet_graph _ _⟩ := fun i ↦ by
      rw [Iso.toGraphIso_vertexEquiv_symm_mk]
      exact Subtype.ext (sigma_vertex_congr (f₁.toComap_tree_vertexEquiv W) i)
    refine ⟨Iso.danglingNoGlue f₁.toComap hdng₀, fun i ↦ ?_, fun i ↦ ?_⟩
    · have := f₁.toComap.r_toGraphIso
        ⟨⟨W, Quotient.mk _ ((f₁.toComap.vertexPerm W).symm i)⟩, M₀.mem_vertexSet_graph _⟩
      rw [he] at this
      rw [this]
      exact (hF _).1
    · have := f₁.toComap.injOn_ndEdges
        ⟨⟨W, Quotient.mk _ ((f₁.toComap.vertexPerm W).symm i)⟩, M₀.mem_vertexSet_graph _⟩
        (hF _).2.1
      rwa [he] at this
  obtain ⟨hdng₁, hr0₁, hinj₁⟩ := hfacts N f
  obtain ⟨hdng₂, hr0₂, hinj₂⟩ := hfacts N' f'
  -- the isomorphism of the pulled-back limits, over the identity of `T₀`
  set ψ := f.toComap.symm.trans f'.toComap
  have hψv : ∀ v, ψ.tree.vertexEquiv v = v := fun v ↦ by
    have : ψ.tree = f.toComap.tree.symm.trans f'.toComap.tree := rfl
    rw [this, Graph.Iso.trans_vertexEquiv, Equiv.trans_apply, Graph.Iso.symm_vertexEquiv,
      Iso.toComap_tree_vertexEquiv,
      f.toComap.tree.vertexEquiv.symm_apply_eq.mpr (f.toComap_tree_vertexEquiv v).symm]
  have hψe : ∀ e, ψ.tree.edgeEquiv e = e := fun e ↦ by
    have : ψ.tree = f.toComap.tree.symm.trans f'.toComap.tree := rfl
    rw [this, Graph.Iso.trans_edgeEquiv, Equiv.trans_apply, Graph.Iso.symm_edgeEquiv,
      Iso.toComap_tree_edgeEquiv,
      f.toComap.tree.edgeEquiv.symm_apply_eq.mpr (f.toComap_tree_edgeEquiv e).symm]
  obtain ⟨iD, hiDt, hiDe⟩ := W4.exists_iso W.prop ψ hψv hψe hab hpq hap haq hbp hbq ha hb hp hq
    hSr hSc hdng₁ hdng₂ hr0₁ hr0₂ hinj₁ hinj₂ hD₁v hD₂v hD₁e hD₂e hD₁u hD₂u hD₁n hD₂n hD₁t hD₂t
  exact CompatibleMember.sameBranchVia_of_normalForm hM hg hN f f' i₁ hi₁t hi₁s hi₁p i₂ hi₂t hi₂s
    hi₂p iD hiDt hiDe

/-- DV19, §6.7, Case {w4} (C, L2955: "determined by `T_{2,3}`, `T_{2,4}`, `T_{2,5}`"). Two members
of `P*(M₀)` that split the edges at `w₀` in the same way are isomorphic. -/
theorem members_unique (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 4)
    {L : M.Labelling m m} (N N' : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (hN' : N'.datum.InPStar g M₀) (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f)
    (f' : M₀.Iso N'.limit) (hf' : CompatibleVia L N'.labelling f') (x : V(N.tree))
    (hx : N.tree.Inc N.edge.val x.val) (x' : V(N'.tree)) (hx' : N'.tree.Inc N'.edge.val x'.val)
    (hS : N.side f x ∩ edgesAt t u = N'.side f' x' ∩ edgesAt t u) :
    Nonempty (N.datum.Iso N'.datum) :=
  let ⟨ψ, _⟩ := members_unique_sameBranchVia h huv hM hg hH hw N N' hN hN' f hf f' hf' x hx x' hx'
    hS
  ⟨ψ⟩

end W4

end GluingDatum

end DV19
