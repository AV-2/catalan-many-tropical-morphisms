/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.Hom
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic

/-!
# Homomorphisms preserve reachability

`Graph.Hom.reachable`: a homomorphism of graphs maps reachable vertices to reachable vertices.
-/

@[expose] public section

open Graph

/-- A homomorphism maps reachable vertices to reachable vertices. -/
theorem Graph.Hom.reachable {α β α' β' : Type*} {G : Graph α β} {H : Graph α' β'} (f : G.Hom H)
    {x y : V(G)} (h : G.Reachable x.val y.val) :
    H.Reachable (f.vertexMap x).val (f.vertexMap y).val := by
  have key : ∀ (u w : α) (p : G.Walk u w) (hu : u ∈ V(G)) (hw : w ∈ V(G)),
      H.Reachable (f.vertexMap ⟨u, hu⟩).val (f.vertexMap ⟨w, hw⟩).val := by
    intro u w p
    induction p with
    | nil => intro hu _; exact Reachable.refl (f.vertexMap ⟨_, hu⟩).prop
    | cons e h p ih =>
      intro hu hw
      exact (f.map_isLink (e := ⟨e, h.edge_mem⟩) (x := ⟨_, hu⟩) (y := ⟨_, h.right_mem⟩)
        h).reachable.trans (ih h.right_mem hw)
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp h
  exact key _ _ p x.prop y.prop
