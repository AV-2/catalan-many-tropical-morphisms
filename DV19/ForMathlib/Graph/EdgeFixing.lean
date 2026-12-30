/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.Isomorphism.Basic

/-!
# Edge-fixing automorphisms fix every vertex

Let `G` be a connected graph with at least three vertices. A map of its vertices that sends the
ends of every edge to ends of the same edge is the identity on `V(G)`
(`Graph.Connected.eq_of_forall_isLink`). So an automorphism of `G` that fixes every edge also fixes
every vertex (`Graph.Iso.vertexEquiv_eq_self_of_edgeEquiv`). Three vertices are needed: the theta
graph (two vertices, three parallel edges) has an automorphism that fixes every edge and swaps
the two vertices.

Use: Var26 at a T-wall (item 1). A label-fixing automorphism of the limit induces on `H₀` an
automorphism fixing every edge, so it fixes every essential vertex.
-/

@[expose] public section

namespace Graph

variable {α β : Type*} {G : Graph α β}

/-- A vertex map of a connected graph with at least three vertices that sends the ends of every
edge to ends of the same edge fixes every vertex. If `φ x = y ≠ x`, every edge at `x` ends at `y`
and every edge at `y` ends at `x`, so `V(G) = {x, y}`. -/
theorem Connected.eq_of_forall_isLink (hG : G.Connected) (hV : 2 < V(G).encard) {φ : α → α}
    (hl : ∀ e x y, G.IsLink e x y → G.IsLink e (φ x) (φ y)) {x : α} (hx : x ∈ V(G)) :
    φ x = x := by
  by_contra hne
  -- every edge at `x` ends at `φ x`
  have hX : ∀ e z, G.IsLink e x z → z = φ x := fun e z he ↦
    (((hl e x z he).left_eq_or_eq he).resolve_left hne).symm
  -- an edge at `x`
  obtain ⟨w, hw, hwx⟩ : ∃ w ∈ V(G), w ≠ x := by
    by_contra! h
    have : V(G) ⊆ {x} := fun w hw ↦ h w hw
    have := (Set.encard_le_encard this).trans_eq (Set.encard_singleton x)
    exact absurd hV (not_lt.mpr (this.trans one_le_two))
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (hG.reachable hx hw)
  obtain ⟨e₀, he₀⟩ : ∃ e₀, G.IsLink e₀ x (φ x) := by
    cases p with
    | nil => exact absurd rfl hwx
    | cons e he _ => exact ⟨e, hX e _ he ▸ he⟩
  have hy : φ (φ x) = x := (he₀.symm.right_unique (hl e₀ x (φ x) he₀)).symm
  -- every edge at `φ x` ends at `x`
  have hY : ∀ e z, G.IsLink e (φ x) z → z = x := fun e z he ↦ by
    have h' := hl e (φ x) z he
    rw [hy] at h'
    exact ((h'.left_eq_or_eq he).resolve_left (Ne.symm hne)).symm
  -- so `{x, φ x}` is all of `V(G)`
  have hS : ∀ u v, G.Walk u v → v ∈ ({x, φ x} : Set α) → u ∈ ({x, φ x} : Set α) := by
    intro u v q
    induction q with
    | nil => exact id
    | cons e he q ih =>
      intro hv
      rcases ih hv with h | h
      · subst h
        exact .inr (hX e _ he.symm)
      · rw [h] at he
        exact .inl (hY e _ he.symm)
  have hsub : V(G) ⊆ {x, φ x} := fun u hu ↦ by
    obtain ⟨-, ⟨q⟩⟩ := reachable_def.mp (hG.reachable hu hx)
    exact hS u x q (.inl rfl)
  exact absurd hV
    (not_lt.mpr ((Set.encard_le_encard hsub).trans_eq (Set.encard_pair (Ne.symm hne))))

/-- An automorphism of a connected graph with at least three vertices that fixes every edge fixes
every vertex. -/
theorem Iso.vertexEquiv_eq_self_of_edgeEquiv (hG : G.Connected) (hV : 2 < V(G).encard)
    (φ : G.Iso G) (he : ∀ e, φ.edgeEquiv e = e) (x : V(G)) : φ.vertexEquiv x = x := by
  classical
  let ψ : α → α := fun a ↦ if ha : a ∈ V(G) then (φ.vertexEquiv ⟨a, ha⟩).val else a
  have hψ : ∀ a : V(G), ψ a = (φ.vertexEquiv a).val := fun a ↦ by simp [ψ]
  have hl : ∀ e a b, G.IsLink e a b → G.IsLink e (ψ a) (ψ b) := fun e a b hab ↦ by
    have h := (φ.map_isLink_iff ⟨e, hab.edge_mem⟩ ⟨a, hab.left_mem⟩ ⟨b, hab.right_mem⟩).mpr hab
    rw [he] at h
    rwa [hψ ⟨a, hab.left_mem⟩, hψ ⟨b, hab.right_mem⟩]
  exact Subtype.ext ((hψ x).symm.trans (hG.eq_of_forall_isLink hV hl x.prop))

end Graph
