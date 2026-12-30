/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Deformation.Limit
public import DV19.Gluing.SingletonBranch
public import DV19.ForMathlib.Graph.ContractIso

/-!
# The isomorphism of limits induced by an isomorphism of gluing datums

An isomorphism `ψ : N₁ ≅ N₂` of gluing datums that sends the edge `t₁` to `t₂` induces an
isomorphism `ψ₀` of their limits at `t₁` and `t₂` (DV19, §5.1, Def. 63): on the base trees it is
`ψ.tree.contract`, on edges the permutations of `ψ`, and at a vertex `x` of the contracted tree
the permutation of `ψ` at a chosen preimage `y` of `x`. This is a good choice at the contracted
vertex `w₀ = [u] = [v]` because the sheets `π_u(k)`, `π_t(k)`, `π_v(k)` lie in one class of
`∼'_{u'} ⊔ ∼'_{v'}` (incidence at `u` and at `v`). Used for Var26 Rem. 4.6 (S1: a branch of the
labelled datum gives an automorphism of `M₀` fixing the labels).

## Main statements

* `DV19.GluingDatum.Iso.vertexRel_vertexPerm_edgePerm_of_inc`: incidence carried by `ψ`.
* `DV19.GluingDatum.IsLimit.exists_iso`: the induced isomorphism of limits, on tree edges and on
  the edges over them.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β α' β' : Type*} {T₁ : Graph α β} {T₂ : Graph α' β'} {d : ℕ}
  {N₁ : GluingDatum T₁ d} {N₂ : GluingDatum T₂ d}

namespace Iso

/-- An isomorphism of gluing datums keeps the sheets together at each incidence: `π_v(j)` and
`π_t(j)` lie in one class of `∼'_{τ(v)}`. (`Iso.vertexRel_vertexPerm_edgePerm` without the
identity of the tree.) -/
theorem vertexRel_vertexPerm_edgePerm_of_inc (ψ : N₁.Iso N₂) (v : V(T₁)) (t : E(T₁))
    (h : T₁.Inc t.val v.val) (j : Fin d) :
    N₂.vertexRel (ψ.tree.vertexEquiv v) (ψ.vertexPerm v j) (ψ.edgePerm t j) := by
  have := (ψ.subset_iff v t h j j).mp ((N₁.setOf_edgeRel_subset_iff h j j).mpr
    ((N₁.vertexRel v).iseqv.refl j))
  exact (N₂.setOf_edgeRel_subset_iff ((ψ.tree.map_inc_iff t v).mpr h) _ _).mp this

/-- An isomorphism sending `t₁` to `t₂` matches `{t₁}` with `{t₂}`. -/
theorem mem_singleton_iff_of_edgeEquiv (ψ : N₁.Iso N₂) {t₁ : E(T₁)} {t₂ : E(T₂)}
    (ht : ψ.tree.edgeEquiv t₁ = t₂) (e : E(T₁)) :
    e.val ∈ ({t₁.val} : Set β) ↔ (ψ.tree.edgeEquiv e).val ∈ ({t₂.val} : Set β') := by
  simp only [Set.mem_singleton_iff]
  constructor
  · intro he
    rw [show e = t₁ from Subtype.ext he, ht]
  · intro he
    have : ψ.tree.edgeEquiv e = ψ.tree.edgeEquiv t₁ := by rw [ht]; exact Subtype.ext he
    exact congrArg Subtype.val (ψ.tree.edgeEquiv.injective this)

end Iso

variable {t₁ : E(T₁)} {t₂ : E(T₂)} {L₁ : GluingDatum (T₁.contract {t₁.val}) d}
  {L₂ : GluingDatum (T₂.contract {t₂.val}) d}

/-- The contracted tree isomorphism. -/
noncomputable abbrev treeLimitIso (ψ : N₁.Iso N₂) (ht : ψ.tree.edgeEquiv t₁ = t₂) :
    (T₁.contract {t₁.val}).Iso (T₂.contract {t₂.val}) :=
  ψ.tree.contract (ψ.mem_singleton_iff_of_edgeEquiv ht)

theorem treeLimitIso_contractVertex (ψ : N₁.Iso N₂) (ht : ψ.tree.edgeEquiv t₁ = t₂)
    (y : V(T₁)) :
    (treeLimitIso ψ ht).vertexEquiv (contractVertex {t₁.val} y) =
      contractVertex {t₂.val} (ψ.tree.vertexEquiv y) :=
  Graph.Iso.contract_vertexEquiv_contractVertex _ _ y

/-- The relation of the limit `L₂` at `τ₀(x)` contains that of `N₂` at the image of any preimage
of `x`. -/
theorem IsLimit.vertexRel_le_of_iso (h₂ : L₂.IsLimit N₂) (ψ : N₁.Iso N₂)
    (ht : ψ.tree.edgeEquiv t₁ = t₂) {x : V(T₁.contract {t₁.val})} {z : V(T₁)}
    (hz : contractVertex {t₁.val} z = x) :
    N₂.vertexRel (ψ.tree.vertexEquiv z) ≤ L₂.vertexRel ((treeLimitIso ψ ht).vertexEquiv x) := by
  rw [h₂.vertexRel_eq]
  exact le_iSup₂ (f := fun (y : V(T₂)) (_ : contractVertex {t₂.val} y = _) ↦ N₂.vertexRel y)
    (ψ.tree.vertexEquiv z) (by rw [← hz, treeLimitIso_contractVertex])

/-- The key fact at the contracted vertex: for two preimages `y`, `y'` of `x`, the sheets
`π_y(j)` and `π_{y'}(j)` lie in one class of the limit relation at `τ₀(x)`. If `y ≠ y'` they are
the two ends of `t₁`, and both meet `π_{t₁}(j)`. -/
theorem IsLimit.vertexRel_vertexPerm_of_iso (h₂ : L₂.IsLimit N₂) (ψ : N₁.Iso N₂)
    (ht : ψ.tree.edgeEquiv t₁ = t₂) {x : V(T₁.contract {t₁.val})} {y y' : V(T₁)}
    (hy : contractVertex {t₁.val} y = x) (hy' : contractVertex {t₁.val} y' = x) (j : Fin d) :
    L₂.vertexRel ((treeLimitIso ψ ht).vertexEquiv x) (ψ.vertexPerm y j) (ψ.vertexPerm y' j) := by
  by_cases hyy : y = y'
  · subst hyy
    exact (L₂.vertexRel _).iseqv.refl _
  obtain ⟨a, b, hab⟩ := T₁.exists_isLink_of_mem_edgeSet t₁.prop
  have hval : Quot.mk (T₁.ContractLink {t₁.val}) y.val = Quot.mk _ y'.val :=
    congrArg Subtype.val (hy.trans hy'.symm)
  rcases (mk_eq_mk_iff_of_isLink' hab).mp hval with h' | ⟨hya, hy'a⟩
  · exact absurd (Subtype.ext h') hyy
  have hinc : ∀ z : V(T₁), (z.val = a ∨ z.val = b) → T₁.Inc t₁.val z.val := by
    rintro z (h' | h') <;> rw [h']
    exacts [hab.inc_left, hab.inc_right]
  have r₁ := IsLimit.vertexRel_le_of_iso h₂ ψ ht hy
    (ψ.vertexRel_vertexPerm_edgePerm_of_inc y t₁ (hinc y hya) j)
  have r₂ := IsLimit.vertexRel_le_of_iso h₂ ψ ht hy'
    (ψ.vertexRel_vertexPerm_edgePerm_of_inc y' t₁ (hinc y' hy'a) j)
  exact (L₂.vertexRel _).iseqv.trans r₁ ((L₂.vertexRel _).iseqv.symm r₂)

/-- The vertex relations of the limits correspond, forwards: through the permutation of `ψ` at
any preimage `y` of `x`. -/
theorem IsLimit.vertexRel_of_iso (h₁ : L₁.IsLimit N₁) (h₂ : L₂.IsLimit N₂) (ψ : N₁.Iso N₂)
    (ht : ψ.tree.edgeEquiv t₁ = t₂) {x : V(T₁.contract {t₁.val})} {y : V(T₁)}
    (hy : contractVertex {t₁.val} y = x) {i j : Fin d} (hij : L₁.vertexRel x i j) :
    L₂.vertexRel ((treeLimitIso ψ ht).vertexEquiv x) (ψ.vertexPerm y i) (ψ.vertexPerm y j) := by
  have hle : L₁.vertexRel x ≤
      Setoid.comap (ψ.vertexPerm y) (L₂.vertexRel ((treeLimitIso ψ ht).vertexEquiv x)) := by
    rw [h₁.vertexRel_eq x]
    refine iSup₂_le fun y' hy' a b hab ↦ ?_
    have r := IsLimit.vertexRel_le_of_iso h₂ ψ ht hy' ((ψ.vertexRel_iff y' a b).mp hab)
    have ka := IsLimit.vertexRel_vertexPerm_of_iso h₂ ψ ht hy hy' a
    have kb := IsLimit.vertexRel_vertexPerm_of_iso h₂ ψ ht hy' hy b
    exact (L₂.vertexRel _).iseqv.trans ka ((L₂.vertexRel _).iseqv.trans r kb)
  exact hle hij

/-- DV19, §5.1: an isomorphism `ψ : N₁ ≅ N₂` of gluing datums sending `t₁` to `t₂` induces an
isomorphism `ψ₀` of their limits: `ψ.tree.contract` on the trees, the permutations of `ψ` on
edges and at a chosen preimage of each vertex. On the edges of `T₀` and on the edges of `G₀` it is
`ψ` read through `ofContractEdge` and `edgeOver`. -/
theorem IsLimit.exists_iso (h₁ : L₁.IsLimit N₁) (h₂ : L₂.IsLimit N₂) (ψ : N₁.Iso N₂)
    (ht : ψ.tree.edgeEquiv t₁ = t₂) :
    ∃ ψ₀ : L₁.Iso L₂,
      (∀ s, ofContractEdge (ψ₀.tree.edgeEquiv s) = ψ.tree.edgeEquiv (ofContractEdge s)) ∧
      ∀ e₀, h₂.edgeOver (ψ₀.graphEdge e₀) = ψ.graphEdge (h₁.edgeOver e₀) := by
  classical
  have hpre : ∀ x : V(T₁.contract {t₁.val}), ∃ y : V(T₁), contractVertex {t₁.val} y = x := by
    rintro ⟨_, y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩
  choose pre hpre using hpre
  set τ₀ := treeLimitIso ψ ht with hτ₀
  -- the converse direction, by `ψ.symm`
  have ht' : ψ.symm.tree.edgeEquiv t₂ = t₁ := by
    rw [Iso.symm_tree, Graph.Iso.symm_edgeEquiv, ← ht, Equiv.symm_apply_apply]
  have hback : ∀ x i j, L₂.vertexRel (τ₀.vertexEquiv x) (ψ.vertexPerm (pre x) i)
      (ψ.vertexPerm (pre x) j) → L₁.vertexRel x i j := by
    intro x i j h'
    have hy₂ : contractVertex {t₂.val} (ψ.tree.vertexEquiv (pre x)) = τ₀.vertexEquiv x := by
      rw [hτ₀, ← treeLimitIso_contractVertex, hpre x]
    have := IsLimit.vertexRel_of_iso h₂ h₁ ψ.symm ht' hy₂ h'
    have hp : ∀ k, ψ.symm.vertexPerm (ψ.tree.vertexEquiv (pre x)) (ψ.vertexPerm (pre x) k) = k := by
      intro k
      change (ψ.vertexPerm (ψ.tree.vertexEquiv.symm (ψ.tree.vertexEquiv (pre x)))).symm _ = k
      simp only [Equiv.symm_apply_apply]
    have hx : (treeLimitIso ψ.symm ht').vertexEquiv (τ₀.vertexEquiv x) = x := by
      conv_lhs => rw [← hpre x]
      rw [hτ₀, treeLimitIso_contractVertex, treeLimitIso_contractVertex]
      change contractVertex _ (ψ.tree.symm.vertexEquiv (ψ.tree.vertexEquiv (pre x))) = _
      rw [Graph.Iso.symm_vertexEquiv_apply_vertexEquiv]
      exact hpre x
    rwa [hp, hp, hx] at this
  let ψ₀ : L₁.Iso L₂ :=
    { tree := τ₀
      vertexPerm := fun x ↦ ψ.vertexPerm (pre x)
      edgePerm := fun s ↦ ψ.edgePerm (ofContractEdge s)
      vertexRel_iff := fun x i j ↦ ⟨IsLimit.vertexRel_of_iso h₁ h₂ ψ ht (hpre x), hback x i j⟩
      edgeRel_iff := fun s i j ↦ by
        rw [h₁.edgeRel_eq, h₂.edgeRel_eq]
        exact ψ.edgeRel_iff (ofContractEdge s) i j
      subset_iff := fun x s hinc i j ↦ by
        rw [L₁.setOf_edgeRel_subset_iff hinc,
          L₂.setOf_edgeRel_subset_iff ((τ₀.map_inc_iff s x).mpr hinc)]
        obtain ⟨y, hl⟩ := hinc
        obtain ⟨⟨u, v, hl', hu, -⟩, -⟩ := contract_isLink.mp hl
        have hz : contractVertex {t₁.val} ⟨u, hl'.left_mem⟩ = x := Subtype.ext hu
        have r := IsLimit.vertexRel_le_of_iso h₂ ψ ht hz
          (ψ.vertexRel_vertexPerm_edgePerm_of_inc ⟨u, hl'.left_mem⟩ (ofContractEdge s)
            hl'.inc_left j)
        have k := IsLimit.vertexRel_vertexPerm_of_iso h₂ ψ ht (hpre x) hz j
        have hzj := (L₂.vertexRel _).iseqv.trans k r
        constructor
        · intro h'
          exact (L₂.vertexRel _).iseqv.trans (IsLimit.vertexRel_of_iso h₁ h₂ ψ ht (hpre x) h')
            hzj
        · intro h'
          exact hback x i j ((L₂.vertexRel _).iseqv.trans h' ((L₂.vertexRel _).iseqv.symm hzj)) }
  refine ⟨ψ₀, fun s ↦ rfl, fun e₀ ↦ ?_⟩
  obtain ⟨s, a⟩ := e₀
  obtain ⟨j, rfl⟩ := Quotient.exists_rep a
  rfl

end GluingDatum

end DV19
