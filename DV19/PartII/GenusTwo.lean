/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.GenusTwoNormal
public import DV19.PartIII.Loops
public import DV19.PartII.MarkedCount
public import DV19.Morphism.Local
public import DV19.Background.DanglingBridge
public import Mathlib.Data.Fintype.Pi

/-!
# The full-dimensional gluing datums of genus two (Var26, Ex. 3.4)

Var26, Ex. 3.4 (`ex-genus2`, L638–706) asserts that `𝔽𝔻₂` has two members: `φ₁` over the star
`T₁` with `H = θ` and `φ₂` over the path `T₂` with `H` the dumbbell. We prove it at the level of
gluing datums (`DV19.GluingDatum.IsFD.nonempty_iso_theta_or_dumbbell`): a full-dimensional `M` of
genus 2 (degree 2, three tree edges) is isomorphic to `DV19.CoreSanity.thetaDatum` or to
`DV19.GenusTwo.dumbbellDatum`.

The paper's sketch is that change-minimality forces the fibres over the leaves; we count instead.
Above each vertex and each edge of `T` the two sheets are glued or not; an edge glued has both
ends glued (refinement); `W/∼` has genus 2, so it has one edge more than it has vertices. The
tree is the star or the path (`Graph.IsTree.nonempty_iso_star_or_path`), and among the patterns
left by the count only the two normal forms have every non-dangling valency at most 3
(`DV19.GluingDatum.IsFD.ndDegree_le_three`). In each other pattern a glued vertex `A` of `W/∼`
meets two split edges of `T`, and each of the four edges of `W/∼` above them lies on a cycle (a
digon, or a square through a neighbouring split edge), so its ends are joined without it and it
is not dangling (`Graph.not_isDanglingEdge_of_reachable_deleteEdges`): `nd(A) ≥ 4`.

## Main statements

* `DV19.GluingDatum.IsFD.nonempty_iso_theta_or_dumbbell`.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

/-! Proof devices: patterns of gluing on two sheets. -/
namespace GenusTwoInternal

variable {α β : Type} {T : Graph α β}

/-- A relation on two sheets glues them or is equality. -/
theorem setoid_fin_two (s : Setoid (Fin 2)) : ∀ i j, s i j ↔ s 0 1 ∨ i = j := by
  have h10 : s 1 0 ↔ s 0 1 := ⟨s.iseqv.symm, s.iseqv.symm⟩
  simp only [Fin.forall_fin_two, h10]
  simp

open scoped Classical in
/-- The number of classes of a relation on two sheets. -/
theorem natCard_quotient (s : Setoid (Fin 2)) :
    Nat.card (Quotient s) = if s 0 1 then 1 else 2 := by
  split_ifs with h
  · have : Subsingleton (Quotient s) := ⟨fun a b ↦ Quotient.inductionOn₂ a b fun i j ↦
      Quotient.sound ((setoid_fin_two s i j).mpr (.inl h))⟩
    have : Nonempty (Quotient s) := ⟨Quotient.mk _ 0⟩
    exact Nat.card_unique
  · rw [← Nat.card_eq_of_bijective (Quotient.mk s) ⟨fun i j hij ↦
      ((setoid_fin_two s i j).mp (Quotient.exact hij)).resolve_left h,
      Quotient.mk_surjective⟩, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem mk_eq_zero {s : Setoid (Fin 2)} (h : s 0 1) (j : Fin 2) :
    (Quotient.mk s j) = Quotient.mk s 0 :=
  Quotient.sound ((setoid_fin_two s j 0).mpr (.inl h))

theorem mk_injective {s : Setoid (Fin 2)} (h : ¬ s 0 1) : Function.Injective (Quotient.mk s) :=
  fun i j hij ↦ ((setoid_fin_two s i j).mp (Quotient.exact hij)).resolve_left h

/-- An isomorphism of gluing datums on two sheets from an isomorphism of trees that matches the
glued vertices and edges (all permutations the identity). -/
def isoOfFinTwo {α' β' : Type} {T' : Graph α' β'} {M : GluingDatum T 2} {M' : GluingDatum T' 2}
    (τ : T.Iso T') (hv : ∀ v, M.vertexRel v 0 1 ↔ M'.vertexRel (τ.vertexEquiv v) 0 1)
    (he : ∀ t, M.edgeRel t 0 1 ↔ M'.edgeRel (τ.edgeEquiv t) 0 1) : M.Iso M' where
  tree := τ
  vertexPerm _ := 1
  edgePerm _ := 1
  vertexRel_iff v i j := by
    rw [setoid_fin_two, setoid_fin_two (M'.vertexRel _), hv]
    rfl
  edgeRel_iff t i j := by
    rw [setoid_fin_two, setoid_fin_two (M'.edgeRel _), he]
    rfl
  subset_iff v t _ i j := by
    have hs : ∀ j, {k | M.edgeRel t j k} = {k | M'.edgeRel (τ.edgeEquiv t) j k} := fun j ↦ by
      ext k
      simp only [Set.mem_ofPred_eq]
      rw [setoid_fin_two, setoid_fin_two (M'.edgeRel _), he]
    have hs' : ∀ i, {k | M.vertexRel v i k} = {k | M'.vertexRel (τ.vertexEquiv v) i k} :=
      fun i ↦ by
        ext k
        simp only [Set.mem_ofPred_eq]
        rw [setoid_fin_two, setoid_fin_two (M'.vertexRel _), hv]
    rw [hs, hs']
    rfl

variable [T.Loopless] {M : GluingDatum T 2}

omit [T.Loopless] in
/-- The edge `⟨t, ⟦j⟧⟩` of `W/∼` between two glued vertices: its twin `⟨t, ⟦k⟧⟩` (`k ≠ j`, the
edge split) joins the same vertices, so it is not dangling. -/
theorem not_isDanglingEdge_digon {t : E(T)} {u w : V(T)} (h : T.IsLink t.val u.val w.val)
    (hu : M.vertexRel u 0 1) (hw : M.vertexRel w 0 1) (ht : ¬ M.edgeRel t 0 1) (j : Fin 2) :
    ¬ M.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩ := by
  obtain ⟨k, hkj⟩ : ∃ k : Fin 2, k ≠ j := ⟨if j = 0 then 1 else 0, by split_ifs <;> omega⟩
  have hl : ∀ i, M.graph.IsLink ⟨t, Quotient.mk _ i⟩ ⟨u, Quotient.mk _ 0⟩
      ⟨w, Quotient.mk _ 0⟩ := fun i ↦ by
    have := M.isLink_mk h i
    rwa [mk_eq_zero hu i, mk_eq_zero hw i] at this
  refine not_isDanglingEdge_of_reachable_deleteEdges M.connected_graph (hl j)
    (IsLink.reachable (e := ⟨t, Quotient.mk _ k⟩) ⟨hl k, fun heq ↦ hkj ?_⟩)
  exact mk_injective ht (eq_of_heq (Sigma.mk.inj_iff.mp (Set.mem_singleton_iff.mp heq)).2)

omit [T.Loopless] in
/-- The edge `⟨t, ⟦j⟧⟩` of `W/∼` from a glued vertex over `u`, where `t = uy` is split and
`f = yz` is another edge with `z` glued: the square through `⟨t, ⟦k⟧⟩` and the two edges above
`f` avoids it, so it is not dangling. -/
theorem not_isDanglingEdge_square {t f : E(T)} {u y z : V(T)} (ht : T.IsLink t.val u.val y.val)
    (hf : T.IsLink f.val y.val z.val) (hft : f ≠ t) (hu : M.vertexRel u 0 1)
    (hz : M.vertexRel z 0 1) (hts : ¬ M.edgeRel t 0 1) (j : Fin 2) :
    ¬ M.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩ := by
  obtain ⟨k, hkj⟩ : ∃ k : Fin 2, k ≠ j := ⟨if j = 0 then 1 else 0, by split_ifs <;> omega⟩
  refine not_isDanglingEdge_of_reachable_deleteEdges M.connected_graph (M.isLink_mk ht j) ?_
  have hne : ∀ (s : E(T)) (i : Fin 2), (s ≠ t ∨ i ≠ j) →
      (⟨s, Quotient.mk _ i⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∉
        ({⟨t, Quotient.mk _ j⟩} : Set (Σ s : E(T), Quotient (M.edgeRel s))) := by
    rintro s i hsi heq
    rw [Set.mem_singleton_iff] at heq
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp heq
    exact hsi.elim (fun h ↦ h rfl) fun h ↦ h (mk_injective hts (eq_of_heq h2))
  have h1 := M.isLink_mk ht k
  rw [mk_eq_zero hu k] at h1
  have h2 := M.isLink_mk hf k
  rw [mk_eq_zero hz k] at h2
  have h3 := M.isLink_mk hf j
  rw [mk_eq_zero hz j] at h3
  rw [mk_eq_zero hu j]
  have r1 : (M.graph.deleteEdges {⟨t, Quotient.mk _ j⟩}).Reachable ⟨u, Quotient.mk _ 0⟩
      ⟨y, Quotient.mk _ k⟩ := IsLink.reachable (e := ⟨t, Quotient.mk _ k⟩)
    ⟨h1, hne t k (.inr hkj)⟩
  have r2 : (M.graph.deleteEdges {⟨t, Quotient.mk _ j⟩}).Reachable ⟨y, Quotient.mk _ k⟩
      ⟨z, Quotient.mk _ 0⟩ := IsLink.reachable (e := ⟨f, Quotient.mk _ k⟩)
    ⟨h2, hne f k (.inl hft)⟩
  have r3 : (M.graph.deleteEdges {⟨t, Quotient.mk _ j⟩}).Reachable ⟨z, Quotient.mk _ 0⟩
      ⟨y, Quotient.mk _ j⟩ := IsLink.reachable (e := ⟨f, Quotient.mk _ j⟩)
    ⟨h3.symm, hne f j (.inl hft)⟩
  exact (r1.trans r2).trans r3

omit [T.Loopless] in
/-- A glued vertex `⟨u, ⟦0⟧⟩` of `W/∼` meeting two split edges `e ≠ e'` of `T` whose four
edges above are not dangling has non-dangling valency at least 4. -/
theorem four_le_ndDegree {u : V(T)} (hu : M.vertexRel u 0 1) {e e' : E(T)} (hee : e ≠ e')
    (he : T.Inc e.val u.val) (he' : T.Inc e'.val u.val) (hes : ¬ M.edgeRel e 0 1)
    (hes' : ¬ M.edgeRel e' 0 1) (hnd : ∀ j, ¬ M.graph.IsDanglingEdge ⟨e, Quotient.mk _ j⟩)
    (hnd' : ∀ j, ¬ M.graph.IsDanglingEdge ⟨e', Quotient.mk _ j⟩) :
    4 ≤ M.graph.ndDegree ⟨u, Quotient.mk _ 0⟩ := by
  classical
  rw [ndDegree_eq_ncard_ndEdges]
  let g : Fin 4 → E(M.graph) := ![⟨⟨e, Quotient.mk _ 0⟩, by simp⟩, ⟨⟨e, Quotient.mk _ 1⟩, by simp⟩,
    ⟨⟨e', Quotient.mk _ 0⟩, by simp⟩, ⟨⟨e', Quotient.mk _ 1⟩, by simp⟩]
  have hinj : g.Injective := by
    have i1 : ∀ a b, Quotient.mk (M.edgeRel e) a = Quotient.mk _ b ↔ a = b :=
      fun _ _ ↦ (mk_injective hes).eq_iff
    have i2 : ∀ a b, Quotient.mk (M.edgeRel e') a = Quotient.mk _ b ↔ a = b :=
      fun _ _ ↦ (mk_injective hes').eq_iff
    intro a b hab
    have hab' := congrArg Subtype.val hab
    fin_cases a <;> fin_cases b <;>
      simp_all [g, Ne.symm hee]
  have hsub : Set.range g ⊆ M.graph.ndEdges ⟨u, Quotient.mk _ 0⟩ := by
    have hinc : ∀ (s : E(T)) (j : Fin 2), T.Inc s.val u.val →
        M.graph.Inc ⟨s, Quotient.mk _ j⟩ ⟨u, Quotient.mk _ 0⟩ := fun s j hs ↦
      M.graph_inc.mpr ⟨hs, j, rfl, mk_eq_zero hu j⟩
    rintro _ ⟨a, rfl⟩
    fin_cases a
    exacts [⟨hinc e 0 he, hnd 0⟩, ⟨hinc e 1 he, hnd 1⟩, ⟨hinc e' 0 he', hnd' 0⟩,
      ⟨hinc e' 1 he', hnd' 1⟩]
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rwa [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin] at this

omit [T.Loopless] in
open scoped Classical in
/-- The count: `W/∼` of genus 2 has one edge more than it has vertices. -/
theorem genus_count (eV : Fin 4 ≃ V(T)) (eE : Fin 3 ≃ E(T)) (hg : M.graph.genus = 2) :
    (∑ e, if M.edgeRel (eE e) 0 1 then 1 else 2) =
      (∑ x, if M.vertexRel (eV x) 0 1 then 1 else 2) + 1 := by
  rw [genus_def, edgeSet_graph, vertexSet_graph, Set.ncard_univ, Set.ncard_univ,
    ← Nat.card_congr (Equiv.sigmaCongrLeft (β := fun t ↦ Quotient (M.edgeRel t)) eE),
    ← Nat.card_congr (Equiv.sigmaCongrLeft (β := fun v ↦ Quotient (M.vertexRel v)) eV),
    Nat.card_sigma, Nat.card_sigma] at hg
  simp only [natCard_quotient] at hg
  omega

set_option synthInstance.maxSize 1000 in
-- `decide` needs the `Decidable` instance of nested implications over all 128 patterns
/-- The patterns of gluing over the star left by refinement, the count and the valency bound:
only the centre is split. -/
theorem star_pattern : ∀ (bv : Fin 4 → Bool) (be : Fin 3 → Bool),
    (∀ e, be e = true → bv 0 = true ∧ bv e.succ = true) →
    ((if be 0 then 1 else 2) + (if be 1 then 1 else 2) + (if be 2 then 1 else 2) : ℕ) =
      (if bv 0 then 1 else 2) + (if bv 1 then 1 else 2) + (if bv 2 then 1 else 2) +
        (if bv 3 then 1 else 2) + 1 →
    (∀ e e' : Fin 3, e ≠ e' → bv 0 = true → be e = false → be e' = false → bv e.succ = true →
      bv e'.succ = true → False) →
    bv = ![false, true, true, true] ∧ be = ![false, false, false] := by
  decide

set_option synthInstance.maxSize 1000 in
-- `decide` needs the `Decidable` instance of nested implications over all 128 patterns
/-- The patterns of gluing over the path left by refinement, the count and the valency bound: all
vertices and the middle edge glued. -/
theorem path_pattern : ∀ (bv : Fin 4 → Bool) (be : Fin 3 → Bool),
    (∀ e, be e = true → bv e.castSucc = true ∧ bv e.succ = true) →
    ((if be 0 then 1 else 2) + (if be 1 then 1 else 2) + (if be 2 then 1 else 2) : ℕ) =
      (if bv 0 then 1 else 2) + (if bv 1 then 1 else 2) + (if bv 2 then 1 else 2) +
        (if bv 3 then 1 else 2) + 1 →
    (bv 1 = true → bv 0 = true → bv 2 = true → be 0 = false → be 1 = false → False) →
    (bv 2 = true → bv 1 = true → bv 3 = true → be 1 = false → be 2 = false → False) →
    (bv 2 = true → bv 3 = true → bv 0 = true → be 0 = false → be 1 = false → be 2 = false →
      False) →
    (bv 1 = true → bv 0 = true → bv 3 = true → be 0 = false → be 1 = false → be 2 = false →
      False) →
    bv = ![true, true, true, true] ∧ be = ![false, true, false] := by
  decide

end GenusTwoInternal

open GenusTwoInternal

variable {α β : Type} {T : Graph α β} [T.Loopless] [Fintype E(T)] {M : GluingDatum T 2}

/-- Var26, Ex. 3.4: a full-dimensional gluing datum of genus 2 (degree 2, three tree edges) is
isomorphic to the theta datum over the star (`H = θ`) or to the dumbbell datum over the path. -/
theorem IsFD.nonempty_iso_theta_or_dumbbell (hM : M.IsFD 2) :
    Nonempty (M.Iso CoreSanity.thetaDatum) ∨ Nonempty (M.Iso GenusTwo.dumbbellDatum) := by
  classical
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have hE3 : E(T).ncard = 3 := by
    have := hM.isPossiblyFullDim.2.2.2.2.2.1
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    omega
  have hg : M.graph.genus = 2 := hM.2.2
  have hnd := hM.ndDegree_le_three
  -- names for the vertices and edges of `T`, read off an isomorphism from an `ofEnds` tree
  have key : ∀ {ends : Fin 3 → Fin 4 × Fin 4} (φ : (ofEnds ends).Iso T),
      let eV : Fin 4 ≃ V(T) := (Equiv.subtypeUnivEquiv fun x ↦ Set.mem_univ x).symm.trans
        φ.vertexEquiv
      let eE : Fin 3 ≃ E(T) := (Equiv.subtypeUnivEquiv fun e ↦ by simp).symm.trans φ.edgeEquiv
      (∀ e, T.IsLink (eE e).val (eV (ends e).1).val (eV (ends e).2).val) ∧
      (∀ e, M.edgeRel (eE e) 0 1 → M.vertexRel (eV (ends e).1) 0 1 ∧
        M.vertexRel (eV (ends e).2) 0 1) := by
    intro ends φ eV eE
    have hl : ∀ e, T.IsLink (eE e).val (eV (ends e).1).val (eV (ends e).2).val := fun e ↦
      (φ.map_isLink_iff ⟨e, by simp⟩ ⟨_, Set.mem_univ _⟩ ⟨_, Set.mem_univ _⟩).mpr
        (ofEnds_isLink.mpr (.inl ⟨rfl, rfl⟩))
    refine ⟨hl, fun e he ↦ ⟨M.refinement _ _ (hl e).inc_left he,
      M.refinement _ _ (hl e).inc_right he⟩⟩
  rcases M.isTree.nonempty_iso_star_or_path hE3 with hφ | hφ
  · -- the star
    left
    obtain ⟨φ⟩ := hφ
    obtain ⟨hl, href⟩ := key φ
    set eV : Fin 4 ≃ V(T) := (Equiv.subtypeUnivEquiv fun x ↦ Set.mem_univ x).symm.trans
      φ.vertexEquiv with heV
    set eE : Fin 3 ≃ E(T) := (Equiv.subtypeUnivEquiv fun e ↦ by simp).symm.trans φ.edgeEquiv
      with heE
    have hc := genus_count eV eE hg
    simp only [Fin.sum_univ_three, Fin.sum_univ_four] at hc
    set bv : Fin 4 → Bool := fun x ↦ decide (M.vertexRel (eV x) 0 1) with hbv
    set be : Fin 3 → Bool := fun e ↦ decide (M.edgeRel (eE e) 0 1) with hbe
    obtain ⟨hpv, hpe⟩ := star_pattern bv be
      (fun e h ↦ by simpa [hbv, hbe] using href e (by simpa [hbe] using h))
      (by simpa [hbv, hbe] using hc)
      (by
        intro e e' hee h0 he he' hs hs'
        simp only [hbv, hbe, decide_eq_true_eq, decide_eq_false_iff_not] at h0 he he' hs hs'
        refine absurd (hnd ⟨eV 0, Quotient.mk _ 0⟩) (not_le.mpr (Nat.lt_of_lt_of_le
          (by decide) (four_le_ndDegree h0 (eE.injective.ne hee) (hl e).inc_left
            (hl e').inc_left he he' (fun j ↦ ?_) (fun j ↦ ?_))))
        · exact not_isDanglingEdge_digon (hl e) h0 hs he j
        · exact not_isDanglingEdge_digon (hl e') h0 hs' he' j)
    refine ⟨isoOfFinTwo (T' := CoreSanity.tripod) φ.symm (fun v ↦ ?_) (fun t ↦ ?_)⟩
    · obtain ⟨x, rfl⟩ := eV.surjective v
      have hx : decide (M.vertexRel (eV x) 0 1) = ![false, true, true, true] x := congrFun hpv x
      have hsym : φ.symm.vertexEquiv (eV x) = ⟨x, Set.mem_univ x⟩ :=
        φ.symm_vertexEquiv_apply_vertexEquiv _
      change _ ↔ CoreSanity.thetaV (φ.symm.vertexEquiv (eV x)).val 0 1
      rw [congrArg Subtype.val hsym, CoreSanity.thetaV_apply,
        ← decide_eq_true_iff (p := M.vertexRel (eV x) 0 1), hx]
      fin_cases x <;> simp
    · obtain ⟨e, rfl⟩ := eE.surjective t
      have he : decide (M.edgeRel (eE e) 0 1) = ![false, false, false] e := congrFun hpe e
      change _ ↔ (⊥ : Setoid (Fin 2)) 0 1
      rw [← decide_eq_true_iff (p := M.edgeRel (eE e) 0 1), he]
      fin_cases e <;> simp
  · -- the path
    right
    obtain ⟨φ⟩ := hφ
    obtain ⟨hl, href⟩ := key φ
    set eV : Fin 4 ≃ V(T) := (Equiv.subtypeUnivEquiv fun x ↦ Set.mem_univ x).symm.trans
      φ.vertexEquiv with heV
    set eE : Fin 3 ≃ E(T) := (Equiv.subtypeUnivEquiv fun e ↦ by simp).symm.trans φ.edgeEquiv
      with heE
    have hc := genus_count eV eE hg
    simp only [Fin.sum_univ_three, Fin.sum_univ_four] at hc
    set bv : Fin 4 → Bool := fun x ↦ decide (M.vertexRel (eV x) 0 1) with hbv
    set be : Fin 3 → Bool := fun e ↦ decide (M.edgeRel (eE e) 0 1) with hbe
    have l0 : T.IsLink (eE 0).val (eV 0).val (eV 1).val := hl 0
    have l1 : T.IsLink (eE 1).val (eV 1).val (eV 2).val := hl 1
    have l2 : T.IsLink (eE 2).val (eV 2).val (eV 3).val := hl 2
    have n01 : eE 0 ≠ eE 1 := eE.injective.ne (by decide)
    have n02 : eE 0 ≠ eE 2 := eE.injective.ne (by decide)
    have n12 : eE 1 ≠ eE 2 := eE.injective.ne (by decide)
    have hfour : ∀ (x : Fin 4), 4 ≤ M.graph.ndDegree ⟨eV x, Quotient.mk _ 0⟩ → False :=
      fun x h ↦ absurd (hnd ⟨eV x, Quotient.mk _ 0⟩) (not_le.mpr (Nat.lt_of_lt_of_le
        (by decide) h))
    obtain ⟨hpv, hpe⟩ := path_pattern bv be
      (fun e h ↦ by simpa [hbv, hbe] using href e (by simpa [hbe] using h))
      (by simpa [hbv, hbe] using hc)
      (by
        -- digons above the edges `0` and `1` at the vertex `1`
        intro h1 h0 h2 e0 e1
        simp only [hbv, hbe, decide_eq_true_eq, decide_eq_false_iff_not] at h1 h0 h2 e0 e1
        exact hfour 1 (four_le_ndDegree h1 n01 l0.inc_right l1.inc_left e0 e1
          (not_isDanglingEdge_digon l0 h0 h1 e0) (not_isDanglingEdge_digon l1 h1 h2 e1)))
      (by
        -- digons above the edges `1` and `2` at the vertex `2`
        intro h2 h1 h3 e1 e2
        simp only [hbv, hbe, decide_eq_true_eq, decide_eq_false_iff_not] at h2 h1 h3 e1 e2
        exact hfour 2 (four_le_ndDegree h2 n12 l1.inc_right l2.inc_left e1 e2
          (not_isDanglingEdge_digon l1 h1 h2 e1) (not_isDanglingEdge_digon l2 h2 h3 e2)))
      (by
        -- at the vertex `2`: a digon above `2`, a square above `1` and `0`
        intro h2 h3 h0 e0 e1 e2
        simp only [hbv, hbe, decide_eq_true_eq, decide_eq_false_iff_not] at h2 h3 h0 e0 e1 e2
        exact hfour 2 (four_le_ndDegree h2 n12 l1.inc_right l2.inc_left e1 e2
          (not_isDanglingEdge_square l1.symm l0.symm n01 h2 h0 e1)
          (not_isDanglingEdge_digon l2 h2 h3 e2)))
      (by
        -- at the vertex `1`: a digon above `0`, a square above `1` and `2`
        intro h1 h0 h3 e0 e1 e2
        simp only [hbv, hbe, decide_eq_true_eq, decide_eq_false_iff_not] at h1 h0 h3 e0 e1 e2
        exact hfour 1 (four_le_ndDegree h1 n01 l0.inc_right l1.inc_left e0 e1
          (not_isDanglingEdge_digon l0 h0 h1 e0)
          (not_isDanglingEdge_square l1 l2 n12.symm h1 h3 e1)))
    refine ⟨isoOfFinTwo (T' := GenusTwo.pathTree) φ.symm (fun v ↦ ?_) (fun t ↦ ?_)⟩
    · obtain ⟨x, rfl⟩ := eV.surjective v
      have hx : decide (M.vertexRel (eV x) 0 1) = ![true, true, true, true] x := congrFun hpv x
      change _ ↔ (⊤ : Setoid (Fin 2)) 0 1
      rw [← decide_eq_true_iff (p := M.vertexRel (eV x) 0 1), hx]
      fin_cases x <;> simp [Setoid.top_def]
    · obtain ⟨e, rfl⟩ := eE.surjective t
      have he : decide (M.edgeRel (eE e) 0 1) = ![false, true, false] e := congrFun hpe e
      have hsym : φ.symm.edgeEquiv (eE e) = ⟨e, by simp⟩ := φ.symm_edgeEquiv_apply_edgeEquiv _
      change _ ↔ GenusTwo.dumbbellEdgeRel (φ.symm.edgeEquiv (eE e)).val 0 1
      rw [congrArg Subtype.val hsym, GenusTwo.dumbbellEdgeRel_apply,
        ← decide_eq_true_iff (p := M.edgeRel (eE e) 0 1), he]
      fin_cases e <;> simp

end GluingDatum

end DV19
