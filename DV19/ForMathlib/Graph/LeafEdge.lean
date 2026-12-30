/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.Degree

/-!
# The only edge at a leaf

At a vertex of valency `1` there is only one incident edge (`Graph.eq_of_inc_of_degree_eq_one`).
-/

@[expose] public section

namespace Graph

variable {α β : Type*} {K : Graph α β}

/-- At a vertex of valency `1`, two incident edges are equal. -/
theorem eq_of_inc_of_degree_eq_one [K.Loopless] {x : α} (hx : K.degree x = 1) {e e' : β}
    (he : K.Inc e x) (he' : K.Inc e' x) :
    e = e' := by
  rw [degree_eq_incidenceCount, incidenceCount_def] at hx
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hx
  have h1 : e ∈ K.incidenceSet x := he
  have h2 : e' ∈ K.incidenceSet x := he'
  rw [ha] at h1 h2
  exact h1.trans h2.symm

end Graph
