/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.Contract

/-!
# Contracting one non-loop edge keeps the genus

Every cycle of `G` leaves a non-loop edge `e` (a cycle through `e` alone would be the loop `e`),
so contracting `e` keeps the genus (`Graph.CyclesLeave.genus_contract_eq`).
-/

@[expose] public section

namespace Graph

variable {α β : Type*} {G : Graph α β}

/-- Every cycle leaves a non-loop edge: a cycle using only `e` would be the loop `e`. -/
theorem cyclesLeave_singleton {e : β} (he : ∀ x, ¬ G.IsLoopAt e x) : G.CyclesLeave {e} := by
  intro u C hC
  by_contra! hall
  have hne := hC.ne_nil
  have hnd : C.edges.Nodup := (Walk.isTrail_def C).mp hC.isTrail
  cases C with
  | nil => exact hne rfl
  | cons f hf p =>
    have hfe : f = e := hall f (by simp)
    cases p with
    | nil => exact he u (hfe ▸ hf)
    | cons f' hf' p' =>
      have hf'e : f' = e := hall f' (by simp)
      simp [hfe, hf'e] at hnd

/-- Contracting a non-loop edge of a finite graph keeps the genus. -/
theorem genus_contract_singleton [Finite V(G)] [Finite E(G)] {e : β}
    (he : ∀ x, ¬ G.IsLoopAt e x) : (G.contract {e}).genus = G.genus :=
  (cyclesLeave_singleton he).genus_contract_eq

end Graph
