/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Background.DanglingCount
public import DV19.ForMathlib.Graph.EdgeInduce

/-!
# The core of a subgraph made of whole chains

DV19, §5.4, the lollipop trick: deleting a path of the target and everything above it leaves a
subgraph `C` of `G` whose core `C̃` is formed by some chains of `G`. In general, let `R` be a
set of chains of `G` whose edges lie in `C`, such that the subgraph `K` of `G̃` they form has all
valencies at least 2, while every other chain has an edge outside `C`. Then `C̃ = K`
(`DV19.deleteDangling_eq_edgeInduce_of_chains`). `K ≤ C̃` because `C̃` is the largest subgraph of
`C` with valencies at least 2 (`DV19.le_deleteDangling`). Conversely `C̃ ≤ G̃`, and an edge of `C̃`
in another chain would bring the whole chain into `C̃`: at a divalent vertex of `G̃`, an edge of
`C̃` forces the other edge into `C̃`, since valencies in `C̃` are at least 2.

## Main statements

* `DV19.mem_edgeSet_deleteDangling_iff_of_chainStep`,
  `DV19.deleteDangling_eq_edgeInduce_of_chains`.
* `DV19.reachable_of_mem_chain`: the ends of the edges of one chain are joined along it.
-/

@[expose] public section

open Graph

namespace DV19

variable {α β : Type*} {G C : Graph α β}

/-- At a divalent vertex of `G̃`, an edge of `C̃` forces the other edge into `C̃`, for `C̃ ≤ G̃`:
the valencies of `C̃` are at least 2. -/
theorem mem_edgeSet_deleteDangling_iff_of_chainStep [G.Loopless] [Finite E(G)] [Finite V(C)]
    [Finite E(C)] [C.Loopless] (hC : C.Connected) (hle : C.deleteDangling ≤ G.deleteDangling)
    {y z : β}
    (h : ChainStep G y z) : y ∈ E(C.deleteDangling) ↔ z ∈ E(C.deleteDangling) := by
  have key : ∀ y z, ChainStep G y z → y ∈ E(C.deleteDangling) → z ∈ E(C.deleteDangling) := by
    rintro y z ⟨w, hw2, hyw, hzw⟩ hy
    by_contra hz
    have : Finite E(G.deleteDangling) := Finite.Set.subset E(G) edgeSet_deleteDangling_subset
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet hy
    have hw : C.deleteDangling.Inc y w := by
      rcases hyw.eq_or_eq_of_isLink (hle.isLink_mono hab) with rfl | rfl
      exacts [hab.inc_left, hab.inc_right]
    have h2 := two_le_degree_deleteDangling hC hw.vertex_mem
    have hsub : C.deleteDangling.incidenceSet w ⊆ G.deleteDangling.incidenceSet w \ {z} :=
      fun f hf ↦ ⟨by
        obtain ⟨u, hu⟩ := (hf : C.deleteDangling.Inc f w)
        exact (hle.isLink_mono hu).inc_left,
        fun hfz ↦ hz (hfz ▸ (hf : C.deleteDangling.Inc f w).edge_mem)⟩
    have hG2 : (G.deleteDangling.incidenceSet w).ncard = 2 := by
      rw [← incidenceCount_def, ← degree_eq_incidenceCount, hw2]
    have hfin : (G.deleteDangling.incidenceSet w).Finite :=
      (Set.toFinite E(G.deleteDangling)).subset fun f hf ↦ (hf : G.deleteDangling.Inc f w).edge_mem
    have h1 : (G.deleteDangling.incidenceSet w \ {z}).ncard = 1 := by
      rw [Set.ncard_sdiff_singleton_of_mem (show z ∈ G.deleteDangling.incidenceSet w from hzw),
        hG2]
    have hle1 := Set.ncard_le_ncard hsub (hfin.subset Set.sdiff_subset)
    rw [h1, ← incidenceCount_def, ← degree_eq_incidenceCount] at hle1
    omega
  exact ⟨key y z h, key z y (by obtain ⟨w, h1, h2, h3⟩ := h; exact ⟨w, h1, h3, h2⟩)⟩

/-- DV19, §5.4. If the subgraph `K` of `G̃` formed by a set `R` of chains lies in the connected
subgraph `C` and has valencies at least 2, and every other chain has an edge outside `C`, then
`C̃ = K`. -/
theorem deleteDangling_eq_edgeInduce_of_chains [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hG : G.Connected) (hC : C.Connected) (hCG : C ≤ G) {R : Set (Set β)}
    (hRC : G.deleteDangling.edgeInduce (⋃₀ R) ≤ C)
    (h2 : ∀ x ∈ V(G.deleteDangling.edgeInduce (⋃₀ R)),
      2 ≤ (G.deleteDangling.edgeInduce (⋃₀ R)).degree x)
    (hout : ∀ e ∈ E(G.deleteDangling), chain G e ∉ R → ∃ f ∈ chain G e, f ∉ E(C)) :
    C.deleteDangling = G.deleteDangling.edgeInduce (⋃₀ R) := by
  have : Finite V(C) := Finite.Set.subset V(G) hCG.vertexSet_mono
  have : Finite E(C) := Finite.Set.subset E(G) hCG.edgeSet_mono
  have : C.Loopless := Loopless.anti hCG
  have hle : C.deleteDangling ≤ G.deleteDangling :=
    le_deleteDangling hG (deleteDangling_le.trans hCG) fun x hx ↦ two_le_degree_deleteDangling hC hx
  have hKC : G.deleteDangling.edgeInduce (⋃₀ R) ≤ C.deleteDangling := le_deleteDangling hC hRC h2
  have hprop : ∀ a b, Relation.EqvGen (ChainStep G) a b →
      (a ∈ E(C.deleteDangling) ↔ b ∈ E(C.deleteDangling)) := by
    intro a b hab
    induction hab with
    | rel a b h => exact mem_edgeSet_deleteDangling_iff_of_chainStep hC hle h
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have key : ∀ e ∈ E(C.deleteDangling), e ∈ ⋃₀ R := by
    intro e he
    have heG : e ∈ E(G.deleteDangling) := hle.edgeSet_mono he
    by_contra hnot
    have hnR : chain G e ∉ R := fun hR ↦ hnot ⟨_, hR, mem_chain_self heG⟩
    obtain ⟨f, ⟨-, hef⟩, hfC⟩ := hout e heG hnR
    exact hfC (deleteDangling_le.edgeSet_mono ((hprop e f hef).mp he))
  refine le_antisymm (IsSubgraph.mk (fun x hx ↦ ?_) (fun e u v h ↦ ?_)) hKC
  · have h2x := two_le_degree_deleteDangling hC hx
    obtain ⟨e, y, hy⟩ := exists_inc_of_degree_ne_zero (G := C.deleteDangling) (x := x)
      (by omega)
    exact ⟨e, key e hy.edge_mem, (hle.isLink_mono hy).inc_left⟩
  · exact edgeInduce_isLink.mpr ⟨key e h.edge_mem, hle.isLink_mono h⟩

/-- The ends of two edges of one chain are joined in any graph `P` in which the edges of `G̃` of
that chain join their ends: consecutive edges of the chain share a vertex. -/
theorem reachable_of_mem_chain {P : Graph α β} {e : β}
    (hP : ∀ y ∈ chain G e, ∀ u v, G.deleteDangling.IsLink y u v → P.Reachable u v)
    {y y' : β} (hy : y ∈ chain G e) (hy' : y' ∈ chain G e) {u u' : α}
    (hu : G.deleteDangling.Inc y u) (hu' : G.deleteDangling.Inc y' u') : P.Reachable u u' := by
  have hend : ∀ a ∈ chain G e, ∀ u w, G.deleteDangling.Inc a u → G.deleteDangling.Inc a w →
      P.Reachable u w := by
    rintro a ha u w ⟨x, hx⟩ ⟨z, hz⟩
    rcases hx.left_eq_or_eq hz with h | h
    · rw [h]
      exact Reachable.refl (hP a ha _ _ hz).left_mem
    · rw [h]
      exact (hP a ha _ _ hz).symm
  have key : ∀ a b, Relation.EqvGen (ChainStep G) a b →
      (a ∈ E(G.deleteDangling) ↔ b ∈ E(G.deleteDangling)) ∧ (a ∈ chain G e → ∀ u w,
        G.deleteDangling.Inc a u → G.deleteDangling.Inc b w → P.Reachable u w) := by
    intro a b hab
    induction hab with
    | rel a b h =>
      obtain ⟨x, hx2, hax, hbx⟩ := h
      refine ⟨⟨fun _ ↦ hbx.edge_mem, fun _ ↦ hax.edge_mem⟩, fun ha u w hau hbw ↦ ?_⟩
      have hb : b ∈ chain G e :=
        ⟨hbx.edge_mem, ha.2.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨x, hx2, hax, hbx⟩)⟩
      exact (hend a ha u x hau hax).trans (hend b hb x w hbx hbw)
    | refl a => exact ⟨Iff.rfl, fun ha u w hau haw ↦ hend a ha u w hau haw⟩
    | symm a b hab ih =>
      refine ⟨ih.1.symm, fun hb u w hbu haw ↦ ?_⟩
      have ha : a ∈ chain G e := ⟨ih.1.mpr hb.1, hb.2.trans _ _ _ (Relation.EqvGen.symm _ _ hab)⟩
      exact (ih.2 ha w u haw hbu).symm
    | trans a b d hab hbd ih₁ ih₂ =>
      refine ⟨ih₁.1.trans ih₂.1, fun ha u w hau hdw ↦ ?_⟩
      have hb : b ∈ chain G e := ⟨ih₁.1.mp ha.1, ha.2.trans _ _ _ hab⟩
      obtain ⟨x, z, hxz⟩ := exists_isLink_of_mem_edgeSet hb.1
      exact (ih₁.2 ha u x hau hxz.inc_left).trans (ih₂.2 hb x w hxz.inc_left hdw)
  exact (key y y' ((Relation.EqvGen.symm _ _ hy.2).trans _ _ _ hy'.2)).2 hy u u' hu hu'

end DV19
