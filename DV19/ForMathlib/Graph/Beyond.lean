/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Maps

/-!
# The vertices beyond an edge

`Graph.Beyond T t y x`: `x` is reachable from `y` once the edge `t` is deleted. For an edge `t = wy`
of a forest these are the vertices on the side of `y` (DV19 uses it to permute the sheets over one
side of a tree edge, Gluing/Relabel, and to assemble isomorphisms of regrown datums,
Constructions/RegrowIso).

Not in Mathlib or Tau Ceti under this name; it is Tau Ceti's reachability in
`Graph.deleteEdges`, named for the side of a bridge (every edge of a forest is one,
`Graph.IsForest.isBridge`).

## Main statements

* `Graph.not_beyond_of_isBridge`, `Graph.beyond_iff_of_isLink`.
* `Graph.eq_of_beyond_of_beyond`: in a forest, a vertex lies beyond at most one edge at `w`.
* `Graph.beyond_of_inc_of_beyond`.
* `Graph.Connected.beyond_or_beyond`, `Graph.IsForest.not_beyond_and_beyond`: each vertex of a tree
  lies beyond an edge from exactly one of its ends.
-/

@[expose] public section

namespace Graph

variable {α β : Type*} {T : Graph α β}

/-- The vertices of `T` beyond the edge `t` from its end `w`: those reachable from the other end
`y` without `t`. -/
def Beyond (T : Graph α β) (t : β) (y x : α) : Prop := (T.deleteEdges {t}).Reachable y x

theorem beyond_self {t : β} {y : α} (hy : y ∈ V(T)) : Beyond T t y y :=
  Reachable.refl (by simpa using hy)

theorem not_beyond_of_isBridge {t : β} {w y : α} (ht : T.IsBridge t) (hwy : T.IsLink t w y) :
    ¬ Beyond T t y w := fun h ↦ ht.not_reachable_deleteEdges hwy h.symm

theorem beyond_iff_of_isLink {t e : β} {y a b : α} (he : e ≠ t) (hab : T.IsLink e a b) :
    Beyond T t y a ↔ Beyond T t y b := by
  have hl : (T.deleteEdges {t}).IsLink e a b := by
    rw [deleteEdges_isLink]; exact ⟨hab, he⟩
  exact ⟨fun h ↦ h.trans hl.reachable, fun h ↦ h.trans hl.reachable.symm⟩

/-- In a forest, a vertex `z` lies beyond at most one edge at `w`: if `z` is beyond `e₁ = wy₁` and
`e₂ = wy₂`, then `e₁ = e₂`. A walk from `y₂` to `z` avoiding `e₂` either uses `e₁`, and then
passes through `w`, or avoids it, and then joins `y₁` to `w` avoiding `e₁`. -/
theorem eq_of_beyond_of_beyond (hT : T.IsForest) {e₁ e₂ : β} {w y₁ y₂ z : α}
    (h₁ : T.IsLink e₁ w y₁) (h₂ : T.IsLink e₂ w y₂) (hz₁ : Beyond T e₁ y₁ z)
    (hz₂ : Beyond T e₂ y₂ z) : e₁ = e₂ := by
  classical
  by_contra hne
  have hb₁ := hT.isBridge h₁.edge_mem
  have hb₂ := hT.isBridge h₂.edge_mem
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hz₂
  by_cases hp : e₁ ∈ p.edges
  · -- `p` passes through `w`, so `y₂` reaches `w` without `e₂`.
    have hl : (T.deleteEdges {e₂}).IsLink e₁ w y₁ := by
      rw [deleteEdges_isLink, Set.mem_singleton_iff]
      exact ⟨h₁, hne⟩
    have hw := p.mem_support_of_isLink_of_mem_edges hl hp
    exact not_beyond_of_isBridge hb₂ h₂
      (reachable_def.mpr ⟨(reachable_def.mp hz₂).1, ⟨p.takeUntil w hw⟩⟩)
  · -- `p` avoids `e₁`: then `y₁` reaches `y₂`, hence `w`, without `e₁`.
    have hE : ∀ g, g ∈ (p.mapLe deleteEdges_le).edges → g ∈ E(T.deleteEdges {e₁}) := by
      intro g hg
      rw [Walk.edges_mapLe_eq_edges] at hg
      have hg' := p.edges_subset_edgeSet hg
      rw [edgeSet_deleteEdges] at hg' ⊢
      exact ⟨hg'.1, fun h ↦ hp (Set.mem_singleton_iff.mp h ▸ hg)⟩
    have hy₂z : Beyond T e₁ y₂ z := reachable_def.mpr
      ⟨by rw [vertexSet_deleteEdges]; exact h₂.right_mem,
        ⟨(p.mapLe deleteEdges_le).transfer deleteEdges_le hE⟩⟩
    have hl : (T.deleteEdges {e₁}).IsLink e₂ y₂ w := by
      rw [deleteEdges_isLink, Set.mem_singleton_iff]
      exact ⟨h₂.symm, fun h ↦ hne h.symm⟩
    exact not_beyond_of_isBridge hb₁ h₁ ((hz₁.trans hy₂z.symm).trans hl.reachable)

/-- An end `a ≠ w` of an edge `b` with an end beyond `e = wy` is beyond `e`. -/
theorem beyond_of_inc_of_beyond {e b : β} {w y a z : α} (hl : T.IsLink e w y) (hba : T.Inc b a)
    (ha : a ≠ w) (hbz : T.Inc b z) (hz : Beyond T e y z) : Beyond T e y a := by
  obtain ⟨a', hab⟩ := hba
  rcases hbz.eq_or_eq_of_isLink hab with rfl | rfl
  · exact hz
  · by_cases hbe : b = e
    · subst hbe
      rcases hab.left_eq_or_eq hl with rfl | rfl
      · exact absurd rfl ha
      · exact beyond_self hl.right_mem
    · exact (beyond_iff_of_isLink hbe hab).mpr hz

/-- In a connected graph every vertex lies beyond an edge `t = wy` from `w` or from `y`. -/
theorem Connected.beyond_or_beyond (hT : T.Connected) {t : β} {w y q : α} (h : T.IsLink t w y)
    (hq : q ∈ V(T)) : Beyond T t w q ∨ Beyond T t y q :=
  h.reachable_iff_reachable_deleteEdges_or.mp (hT.reachable h.left_mem hq)

/-- In a forest no vertex lies beyond an edge `t = wy` from both of its ends. -/
theorem IsForest.not_beyond_and_beyond (hT : T.IsForest) {t : β} {w y q : α}
    (h : T.IsLink t w y) (hw : Beyond T t w q) (hy : Beyond T t y q) : False :=
  not_beyond_of_isBridge (hT.isBridge h.edge_mem) h (hy.trans hw.symm)

end Graph
