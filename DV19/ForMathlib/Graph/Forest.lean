/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition

/-!
# Paths in forests

In a forest, a path `q` from `w` cannot be extended backwards by an edge `t = uw` to a walk that
returns to `u`, unless `q` starts with `t`: paths in a forest are unique
(`Graph.IsForest.eq_of_isPath`), so a part of `q` from `w` to `u` would be the edge `t` itself.
This is the step that shows that a walk without backtracking in a tree is a path (used for DV19,
Cor. 58).

## Main statements

* `Graph.IsForest.notMem_support_of_isLink`.
* `Graph.IsForest.isPath_append`: a path followed by a path whose first edge is not the last edge
  of the first is a path.
* `Graph.Walk.IsPath.not_inc_of_getLast?`: the last edge of a path from `x` with at least two
  edges is not at `x`.
-/

@[expose] public section

namespace Graph

variable {α β : Type*} {G : Graph α β}

/-- In a forest, if `t = uw` is not the first edge of a path `q` from `w`, then `q` does not visit
`u`. -/
theorem IsForest.notMem_support_of_isLink (hG : G.IsForest) {t : β} {u w v : α}
    (ht : G.IsLink t u w) {q : G.Walk w v} (hq : q.IsPath) (hne : q.edges.head? ≠ some t) :
    u ∉ q.support := by
  classical
  have := hG.loopless
  intro hu
  have h1 : (Walk.cons t ht.symm Walk.nil : G.Walk w u).IsPath := by
    rw [Walk.isPath_cons]
    exact ⟨by simp, by simpa using ht.ne.symm⟩
  have hpre := q.edges_takeUntil_prefix_edges hu
  rw [hG.eq_of_isPath (hq.takeUntil hu) h1] at hpre
  obtain ⟨l, hl⟩ := hpre
  exact hne (by rw [← hl]; simp)

/-- In a forest, a path `p` to `y` followed by a path `q` from `y` is a path, provided `q` does not
start with the last edge of `p`. -/
theorem IsForest.isPath_append (hG : G.IsForest) {x y z : α} {p : G.Walk x y} {q : G.Walk y z}
    (hp : p.IsPath) (hq : q.IsPath) (hne : ∀ s ∈ p.edges.getLast?, q.edges.head? ≠ some s) :
    (p.append q).IsPath := by
  have := hG.loopless
  induction q generalizing x with
  | nil => simpa [Walk.append_nil] using hp
  | @cons y y' z s hs q ih =>
    rw [Walk.isPath_cons] at hq
    have hy' : y' ∉ p.support := by
      have := hG.notMem_support_of_isLink hs.symm (q := p.reverse)
        ((Walk.isPath_reverse _).mpr hp) (by
          rw [Walk.edges_reverse, List.head?_reverse]
          intro h
          exact hne s h (by simp))
      simpa [Walk.support_reverse] using this
    have hp' : (p.append (Walk.cons s hs Walk.nil)).IsPath := by
      rw [Walk.isPath_append]
      refine ⟨hp, by simpa using hs.ne, ?_⟩
      simpa [Walk.support_cons, Walk.support_nil] using hy'
    have key := ih hp' hq.1 (by
      intro s' hs' hq'
      simp only [Walk.edges_append, Walk.edges_cons, Walk.edges_nil, List.getLast?_append,
        List.getLast?_singleton, Option.some_or, Option.mem_def, Option.some.injEq] at hs'
      subst hs'
      exact hq.2 (q.mem_support_of_isLink_of_mem_edges hs (List.mem_of_mem_head? hq')))
    rw [← Walk.append_assoc, Walk.cons_append, Walk.nil_append] at key
    exact key

/-- The last edge of a path from `x` with at least two edges is not at `x`. -/
theorem Walk.IsPath.not_inc_of_getLast? {x y : α} {p : G.Walk x y} (hp : p.IsPath)
    (hlen : 2 ≤ p.length) {s : β} (hs : p.edges.getLast? = some s) : ¬ G.Inc s x := by
  cases p with
  | nil => simp at hlen
  | cons e h q =>
    cases q with
    | nil => simp at hlen
    | cons e' h' q' =>
      rw [Walk.isPath_cons] at hp
      rintro ⟨z, hz⟩
      rw [Walk.edges_cons, Walk.edges_cons, List.getLast?_cons_cons] at hs
      have hmem : s ∈ (Walk.cons e' h' q').edges := by
        rw [Walk.edges_cons]
        exact List.mem_of_getLast? hs
      exact hp.2 ((Walk.cons e' h' q').mem_support_of_isLink_of_mem_edges hz hmem)

/-- Two edges of a forest, each incident to both of two distinct vertices `v ≠ w`, are equal:
both join `v` to `w`, and a forest has no parallel edges (`Graph.IsForest.eq_of_isLink`). -/
theorem IsForest.eq_of_inc_of_inc (hG : G.IsForest) {s t : β} {v w : α} (hvw : v ≠ w)
    (hsv : G.Inc s v) (hsw : G.Inc s w) (htv : G.Inc t v) (htw : G.Inc t w) : s = t := by
  obtain ⟨y, hs⟩ := hsv
  obtain ⟨z, ht⟩ := htv
  have hy : w = y := (hsw.eq_or_eq_of_isLink hs).resolve_left (Ne.symm hvw)
  have hz : w = z := (htw.eq_or_eq_of_isLink ht).resolve_left (Ne.symm hvw)
  subst hy hz
  exact (hG.eq_of_isLink hs ht).symm

end Graph
