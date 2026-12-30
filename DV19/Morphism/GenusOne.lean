/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Background.Essential
public import DV19.CoolsDraisma.Concrete
public import DV19.Morphism.Tropical

/-!
# Theorem 2 in genus 1

DV19, Theorem 2 for `g = 1`: a metric graph of genus 1 has tree gonality at most
`⌈1/2⌉ + 1 = 2`. The formal proof of the odd case
(`DV19.Realization.hasTreeGonalityLE_of_odd_of_two_le`) attaches the lollipop to an edge of a
trivalent model of `𝐆`, which genus 1 lacks. Here instead:
* up to tropical modification, `𝐆` is a metric loop of some length `L` on one vertex
  (`DV19.Realization.exists_tropEquiv_loop_of_genus_eq_one`);
* the banana graph `B` (two vertices joined by two edges) maps onto a single edge `t`, both edges
  with index 1 and both vertices with index 2 (`DV19.GenusOne.fold`): a tropical morphism of
  degree 2 when `ℓ(t) = L/2`;
* smoothing a vertex of `B`, with both edges of length `L/2`, gives the loop of length `L`.

## Main statements

* `DV19.Realization.isLengthIso_of_loop`: metric loops on one vertex of the same length are
  isomorphic.
* `DV19.GenusOne.fold`, `DV19.GenusOne.hasDegree_fold`.
* `DV19.Realization.hasTreeGonalityLE_of_genus_eq_one`.
-/

@[expose] public section

open Graph

namespace DV19

namespace Realization

/-- Two realizations, each with one vertex and one edge (a loop), are isomorphic when the loops
have the same length: both graphs are isomorphic to the loop on `Unit`. -/
theorem isLengthIso_of_loop {α β α' β' : Type*} {G : Graph α β} {G' : Graph α' β'} {ℓ : β → ℝ}
    {ℓ' : β' → ℝ} {x : α} {e : β} {x' : α'} {e' : β'} (hV : V(G) = {x}) (hE : E(G) = {e})
    (he : G.IsLink e x x) (hV' : V(G') = {x'}) (hE' : E(G') = {e'}) (he' : G'.IsLink e' x' x')
    (hℓ : ℓ' e' = ℓ e) : IsLengthIso G ℓ G' ℓ' := by
  obtain ⟨f⟩ := nonempty_iso_ofEnds (G := G) (ends := fun _ : Unit ↦ ((), ()))
    (f := fun _ ↦ x) (g := fun _ ↦ e) (Function.injective_of_subsingleton _)
    (Function.injective_of_subsingleton _) (by rw [hV, Set.range_const])
    (by rw [hE, Set.range_const]) fun _ ↦ he
  obtain ⟨f'⟩ := nonempty_iso_ofEnds (G := G') (ends := fun _ : Unit ↦ ((), ()))
    (f := fun _ ↦ x') (g := fun _ ↦ e') (Function.injective_of_subsingleton _)
    (Function.injective_of_subsingleton _) (by rw [hV', Set.range_const])
    (by rw [hE', Set.range_const]) fun _ ↦ he'
  refine ⟨f.symm.trans f', fun ε ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp (hE'.subset ((f.symm.trans f').edgeEquiv ε).prop),
    Set.mem_singleton_iff.mp (hE.subset ε.prop), hℓ]

end Realization

namespace GenusOne

/-- The ends of the banana graph: two edges from `false` to `true`. -/
abbrev eB : Bool → Bool × Bool := fun _ ↦ (false, true)

/-- The ends of the target: one edge from `false` to `true`. -/
abbrev eI : Unit → Bool × Bool := fun _ ↦ (false, true)

instance : (ofEnds eB).Loopless := ofEnds_loopless (by decide)

instance : (ofEnds eI).Loopless := ofEnds_loopless (by decide)

/-- The data of the fold: vertices fixed, both edges onto the edge, edge indices 1, vertex
indices 2. -/
theorem isDTData : DTMorphism.IsDTData eB eI id (fun _ ↦ ()) (fun _ ↦ 2) (fun _ ↦ 1) := by
  decide

/-- The target, one edge, is a tree. -/
theorem isTree_ofEnds_eI : (ofEnds eI).IsTree := by
  rw [isTree_iff_connected_and_genus_eq_zero, genus_ofEnds]
  exact ⟨ofEnds_connected false (fun _ ↦ false) (fun _ ↦ ()) 1 (by decide) (by decide)
    (by decide), by simp⟩

/-- The banana graph is connected. -/
theorem connected_ofEnds_eB : (ofEnds eB).Connected :=
  ofEnds_connected false (fun _ ↦ false) (fun _ ↦ false) 1 (by decide) (by decide) (by decide)

/-- The banana graph has genus 1. -/
theorem genus_ofEnds_eB : (ofEnds eB).genus = 1 := by
  rw [genus_ofEnds]
  simp

/-- DV19, Theorem 2 in genus 1: the fold of the banana graph onto one edge of length `L / 2`, a
tropical morphism. -/
noncomputable def fold (L : ℝ) (hL : 0 < L) : TropicalMorphism (ofEnds eB) (ofEnds eI) :=
  { DTMorphism.ofData isDTData with
    targetLength := fun _ ↦ L / 2
    targetLength_pos := fun _ _ ↦ by positivity }

/-- The fold has degree 2. -/
theorem hasDegree_fold (L : ℝ) (hL : 0 < L) : (fold L hL).HasDegree 2 :=
  DTMorphism.ofData_hasDegree isDTData (by decide)

/-- Both edges of the banana graph have length `L / 2` in the source of the fold. -/
theorem sourceLength_fold (L : ℝ) (hL : 0 < L) (b : Bool) : (fold L hL).sourceLength b = L / 2 := by
  rw [TropicalMorphism.sourceLength_of_mem _ (by simp)]
  simp [fold, DTMorphism.ofData]

end GenusOne

namespace Realization

open GenusOne in
/-- DV19, Theorem 2 in genus 1: a metric graph of genus 1 has tree gonality at most 2. Up to
tropical modification it is a loop of length `L` on one vertex
(`DV19.Realization.exists_tropEquiv_loop_of_genus_eq_one`); the banana graph with both edges of
length `L / 2` folds onto one edge with degree 2 (`DV19.GenusOne.fold`), and smoothing one of its
vertices (`DV19.Realization.exists_isometryMove_of_incidenceSet_eq_pair`) gives a loop of length
`L` on one vertex. -/
theorem hasTreeGonalityLE_of_genus_eq_one (Γ : Realization) (hΓ : Γ.graph.Connected)
    (hg : Γ.genus = 1) : HasTreeGonalityLE Γ 2 := by
  obtain ⟨Γ', hΓ', x, e, hV, hE, hxe⟩ := Γ.exists_tropEquiv_loop_of_genus_eq_one hΓ hg
  have hL : 0 < Γ'.length e := Γ'.length_pos e hxe.edge_mem
  set L := Γ'.length e
  set τ := fold L hL
  set B := τ.sourceRealization (Set.toFinite _) (Set.toFinite _)
  refine ⟨Bool, Bool, Bool, Unit, ofEnds eB, ofEnds eI, inferInstance, inferInstance, τ,
    Set.toFinite _, Set.toFinite _, 2, isTree_ofEnds_eI, Set.toFinite _, Set.toFinite _, le_rfl,
    hasDegree_fold L hL, ?_⟩
  -- smooth the vertex `true` of the banana graph
  have hinc : B.graph.incidenceSet true = {false, true} := by
    change (ofEnds eB).incidenceSet true = {false, true}
    ext b
    simp only [mem_incidenceSet, ofEnds_inc, Set.mem_insert_iff, Set.mem_singleton_iff]
    cases b <;> simp
  obtain ⟨Γ₁, hm, hlt, -, o, ho, hlen⟩ := B.exists_isometryMove_of_incidenceSet_eq_pair
    (v := true) (x := false) (y := false) hinc Bool.false_ne_true (Or.inr ⟨rfl, rfl⟩)
    (Or.inr ⟨rfl, rfl⟩) Bool.false_ne_true Bool.false_ne_true
  have hc := TropMove.connected_iff_and_genus_eq (.isometry hm)
  have hΓ₁ : Γ₁.graph.Connected := hc.1.mpr connected_ofEnds_eB
  have hg₁ : Γ₁.graph.genus = 1 := hc.2.symm.trans genus_ofEnds_eB
  have hVB : V(B.graph).ncard = 2 := by
    change V(ofEnds eB).ncard = 2
    rw [vertexSet_ofEnds, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool]
  -- `Γ₁` has one vertex and one edge, a loop of length `L`
  obtain ⟨z, hz⟩ := hΓ₁.nonempty
  have hV₁ : V(Γ₁.graph) = {z} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨hz, fun w hw ↦ ?_⟩
    exact (Set.ncard_le_one Γ₁.finite_vertexSet).mp (by omega) w hw z hz
  have hE₁ : E(Γ₁.graph) = {o} := by
    have h1 : E(Γ₁.graph).ncard = 1 := by
      rw [genus_def, hV₁, Set.ncard_singleton] at hg₁
      omega
    obtain ⟨o', ho'⟩ := Set.ncard_eq_one.mp h1
    have hoo : o = o' := by
      rw [ho'] at ho
      exact ho
    rw [ho', hoo]
  obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet ho
  have ha : a = z := hV₁.subset hab.left_mem
  have hb : b = z := hV₁.subset hab.right_mem
  subst ha hb
  have hiso : IsLengthIso Γ₁.graph Γ₁.length Γ'.graph Γ'.length := by
    refine isLengthIso_of_loop hV₁ hE₁ hab hV hE hxe ?_
    rw [hlen]
    change L = τ.sourceLength false + τ.sourceLength true
    rw [sourceLength_fold, sourceLength_fold]
    ring
  exact (Relation.EqvGen.symm _ _ (.rel _ _ (.isometry hm))).trans _ _ _
    ((Relation.EqvGen.rel _ _ (.isometry (.iso hiso))).trans _ _ _ hΓ')

end Realization

end DV19
