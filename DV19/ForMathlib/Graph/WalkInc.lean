/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition

/-!
# Walks and incidence

Three facts about Tau Ceti's walks that relate their vertices and edges: the ends of an edge of a
walk lie on it; a vertex of a walk is its last vertex or an end of one of its edges; a walk
between distinct vertices starts with an edge.

## Main statements

* `Graph.Walk.mem_support_of_inc`, `Graph.Walk.eq_or_exists_inc_of_mem_support`,
  `Graph.Walk.exists_isLink_of_ne`.
* `Graph.Walk.isLink_getD`: the `i`-th edge (`p.edges.getD i b`) joins the `i`-th and
  `(i + 1)`-th vertices (`p.support.getD i a`); `Graph.Walk.getD_edges_zero_of_inc`,
  `Graph.Walk.getD_edges_one_of_inc`: the first two edges of a path.
-/

@[expose] public section

namespace Graph.Walk

variable {α β : Type*} {G : Graph α β}

/-- The ends of an edge of a walk lie on the walk. -/
theorem mem_support_of_inc {x y : α} (p : G.Walk x y) {a : β} (ha : a ∈ p.edges) {z : α}
    (hz : G.Inc a z) : z ∈ p.support := by
  induction p with
  | nil => simp [edges_nil] at ha
  | cons e hl p ih =>
    rw [support_cons]
    rw [edges_cons, List.mem_cons] at ha
    rcases ha with rfl | ha
    · rcases hz.eq_or_eq_of_isLink hl with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ p.start_mem_support
    · exact List.mem_cons_of_mem _ (ih ha)

/-- A vertex of a walk is its last vertex or an end of one of its edges. -/
theorem eq_or_exists_inc_of_mem_support {x y : α} (p : G.Walk x y) {z : α}
    (hz : z ∈ p.support) : z = y ∨ ∃ a ∈ p.edges, G.Inc a z := by
  induction p with
  | nil =>
    rw [support_nil, List.mem_singleton] at hz
    exact .inl hz
  | cons e hl p ih =>
    rw [support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact .inr ⟨e, by simp [edges_cons], hl.inc_left⟩
    · rcases ih hz with h | ⟨a, ha, hza⟩
      · exact .inl h
      · exact .inr ⟨a, by simp [edges_cons, ha], hza⟩

/-- A walk between distinct vertices has a first edge, at its first vertex. -/
theorem exists_isLink_of_ne {x y : α} (p : G.Walk x y) (hxy : x ≠ y) :
    ∃ a ∈ p.edges, ∃ w, G.IsLink a x w := by
  cases p with
  | nil => exact absurd rfl hxy
  | cons e hl p => exact ⟨e, by simp [edges_cons], _, hl⟩

/-! ### Walks as indexed sequences

`p.support.getD i a` is the `i`-th vertex and `p.edges.getD i b` the `i`-th edge of `p`, for
`i < p.length` (any defaults). The `i`-th edge joins the `i`-th and the `(i + 1)`-th vertex. -/

theorem support_getD_zero {x y : α} (p : G.Walk x y) (a : α) : p.support.getD 0 a = x := by
  cases p <;> simp [support_cons, support_nil]

/-- The `i`-th edge of a walk joins its `i`-th and `(i + 1)`-th vertices. -/
theorem isLink_getD {x y : α} (p : G.Walk x y) (a : α) (b : β) {i : ℕ} (hi : i < p.length) :
    G.IsLink (p.edges.getD i b) (p.support.getD i a) (p.support.getD (i + 1) a) := by
  induction p generalizing i with
  | nil => simp [length_nil] at hi
  | cons e hl p ih =>
    rw [edges_cons, support_cons]
    cases i with
    | zero =>
      rw [List.getD_cons_zero, List.getD_cons_zero, List.getD_cons_succ, support_getD_zero]
      exact hl
    | succ i =>
      rw [List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
      exact ih (by simp [length_cons] at hi; omega)

theorem getD_edges_mem {x y : α} (p : G.Walk x y) (b : β) {i : ℕ} (hi : i < p.length) :
    p.edges.getD i b ∈ p.edges := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_edges]; exact hi)]
  exact List.getElem_mem _

/-- Every edge of a walk is its `i`-th edge for some `i < p.length`. -/
theorem exists_getD_edges_eq {x y : α} (p : G.Walk x y) (b : β) {e : β} (he : e ∈ p.edges) :
    ∃ i < p.length, p.edges.getD i b = e := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  refine ⟨i, by rwa [← length_edges], ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

/-- On a walk with distinct edges, the index of an edge is unique. -/
theorem getD_edges_injOn {x y : α} (p : G.Walk x y) (hp : p.edges.Nodup) (b : β) {i j : ℕ}
    (hi : i < p.length) (hj : j < p.length) (hij : p.edges.getD i b = p.edges.getD j b) :
    i = j := by
  rw [← length_edges] at hi hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj, Option.getD_some, Option.getD_some] at hij
  exact (hp.getElem_inj (hi := hi) (hj := hj)).mp hij

/-- On a path, the only edge at its first vertex is its first edge. -/
theorem getD_edges_zero_of_inc {x y : α} (p : G.Walk x y) (hp : p.IsPath) (b : β) {a : β}
    (ha : a ∈ p.edges) (hax : G.Inc a x) : p.edges.getD 0 b = a := by
  cases p with
  | nil => simp [edges_nil] at ha
  | cons e hl p =>
    rw [edges_cons, List.getD_cons_zero]
    rw [edges_cons, List.mem_cons] at ha
    rcases ha with rfl | ha
    · rfl
    · have hp' := (isPath_def _).mp hp
      rw [support_cons] at hp'
      exact absurd (p.mem_support_of_inc ha hax) (List.nodup_cons.mp hp').1

/-- On a path, an edge other than the first at its second vertex is its second edge. -/
theorem getD_edges_one_of_inc {x y : α} (p : G.Walk x y) (hp : p.IsPath) (a₀ : α) (b : β)
    {a : β} (ha : a ∈ p.edges) (ha₀ : a ≠ p.edges.getD 0 b)
    (haz : G.Inc a (p.support.getD 1 a₀)) : p.edges.getD 1 b = a := by
  cases p with
  | nil => simp [edges_nil] at ha
  | cons e hl p =>
    rw [edges_cons, List.getD_cons_zero] at ha₀
    rw [support_cons, List.getD_cons_succ, support_getD_zero] at haz
    rw [edges_cons, List.mem_cons] at ha
    rw [edges_cons, List.getD_cons_succ]
    have hp' := (isPath_def _).mp hp
    rw [support_cons] at hp'
    exact p.getD_edges_zero_of_inc ((isPath_def _).mpr (List.nodup_cons.mp hp').2) b
      (ha.resolve_left ha₀) haz


/-- A walk between two distinct vertices of a graph in which each vertex meets at most one edge
is that edge: a second edge would meet the second vertex of the walk too. -/
theorem exists_isLink_of_forall_inc_eq (hG : ∀ x f f', G.Inc f x → G.Inc f' x → f = f')
    {a b : α} (p : G.Walk a b) (hab : a ≠ b) : ∃ f, G.IsLink f a b := by
  induction p with
  | nil => exact absurd rfl hab
  | @cons x y z f hl p ih =>
    by_cases hyz : y = z
    · subst hyz
      exact ⟨f, hl⟩
    · obtain ⟨f', hf'⟩ := ih hyz
      obtain rfl : f = f' := hG y f f' hl.inc_right hf'.inc_left
      exact absurd (hl.symm.right_unique hf') hab

end Graph.Walk
