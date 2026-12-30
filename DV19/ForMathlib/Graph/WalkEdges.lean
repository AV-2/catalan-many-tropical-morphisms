/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.WalkInc

/-!
# The first and the last edge of a walk

For a walk `p` of a multigraph `G` from `x` to `y`:
* its first edge (`p.edges.head?`) meets `x`, its last edge (`p.edges.getLast?`) meets `y`
  (`Graph.Walk.inc_of_mem_head?_edges`, `Graph.Walk.inc_of_mem_getLast?_edges`);
* if `x ≠ y`, every vertex of `p` is an end of one of its edges
  (`Graph.Walk.exists_inc_of_mem_support_of_ne`);
* a path from a vertex to itself has length 0 (`Graph.Walk.IsPath.length_eq_zero_of_eq`), and a
  path whose first and last edges agree has length at most 1
  (`Graph.Walk.IsPath.length_le_one_of_mem_head?_of_mem_getLast?`).

Used for the caterpillar of loops (Var26, Lemma 3.9), where the images of the edges of `H` are
chained into one path of the tree.
-/

@[expose] public section

namespace Graph.Walk

variable {α β : Type*} {G : Graph α β} {x y z : α}

/-- The first edge of a walk meets its first vertex. -/
theorem inc_of_mem_head?_edges (p : G.Walk x y) {a : β} (ha : a ∈ p.edges.head?) : G.Inc a x := by
  cases p with
  | nil => simp [edges_nil] at ha
  | cons e h p =>
    simp only [edges_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at ha
    exact ha ▸ h.inc_left

/-- The last edge of a walk meets its last vertex. -/
theorem inc_of_mem_getLast?_edges (p : G.Walk x y) {a : β} (ha : a ∈ p.edges.getLast?) :
    G.Inc a y :=
  p.reverse.inc_of_mem_head?_edges (by rwa [edges_reverse, List.head?_reverse])

/-- Every vertex of a walk between distinct vertices is an end of one of its edges. -/
theorem exists_inc_of_mem_support_of_ne (p : G.Walk x y) (hxy : x ≠ y) (hz : z ∈ p.support) :
    ∃ a ∈ p.edges, G.Inc a z := by
  rcases p.eq_or_exists_inc_of_mem_support hz with rfl | h
  · obtain ⟨a, ha, w, hl⟩ := p.reverse.exists_isLink_of_ne hxy.symm
    exact ⟨a, by simpa [edges_reverse] using ha, hl.inc_left⟩
  · exact h

/-- A path from a vertex to itself has length 0. -/
theorem IsPath.length_eq_zero_of_eq {p : G.Walk x y} (hp : p.IsPath) (h : x = y) :
    p.length = 0 := by
  subst h
  exact length_eq_zero_iff.mpr (isPath_iff_nil.mp hp)

/-- A path whose first and last edges agree has length at most 1. -/
theorem IsPath.length_le_one_of_mem_head?_of_mem_getLast? {p : G.Walk x y} (hp : p.IsPath)
    {a : β} (h₁ : a ∈ p.edges.head?) (h₂ : a ∈ p.edges.getLast?) : p.length ≤ 1 := by
  have hnd := p.edges_nodup_of_support_nodup hp.support_nodup
  rw [← length_edges]
  rcases hl : p.edges with _ | ⟨b, _ | ⟨c, l⟩⟩
  · simp
  · simp
  · rw [hl] at h₁ h₂ hnd
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at h₁
    subst h₁
    rw [List.getLast?_cons_cons] at h₂
    exact absurd (List.mem_of_mem_getLast? h₂) (List.nodup_cons.mp hnd).1

/-! ### Sanity examples -/

/-- The one-edge walk along a loop-free edge: its first edge meets its start. -/
example {e : β} (h : G.IsLink e x y) : G.Inc e x :=
  (cons e h nil).inc_of_mem_head?_edges (by simp [edges_cons, edges_nil])

/-- Degenerate: the trivial walk is a path of length 0 from a vertex to itself. -/
example : (nil : G.Walk x x).length = 0 :=
  IsPath.length_eq_zero_of_eq (by simp) rfl

end Graph.Walk
