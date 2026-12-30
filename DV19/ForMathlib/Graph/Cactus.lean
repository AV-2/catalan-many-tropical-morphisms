/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.CutVertex
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Trace
public import DV19.ForMathlib.Graph.Degree

/-!
# Cactus graphs

[CD18], §4, L991: "A metric graph `Γ` is called a *cactus graph* if any two simple cycles (i.e.,
injective, continuous images of `S¹`) intersect in at most one point." On a model `G` of `Γ` the
simple cycles are the cycles of `G` (Tau Ceti's `Graph.Walk.IsCycle`, which allows loops and
two parallel edges), and two cycles are the same when they trace the same subgraph
(`Graph.walkGraph`). Two distinct cycles that share a non-loop edge share both its ends, and a
loop is a cycle on its own; so "at most one point in common" is "at most one vertex in common".
The condition does not change under subdivision.

[CD18], §4, L921–L971 (proof of Thm 2): a trivalent graph in which every vertex separates is a
cactus. With loops the statement must exclude vertices that carry a loop (not 2): every connected
trivalent graph is a cactus or has a loopless vertex that is not a cut vertex. [CD18] argues
through blocks; we argue directly. If two distinct cycles `C₁`, `C₂` share two vertices, one of
them, say `C₂`, has an edge outside the other, and walking along `C₂` from a common vertex finds
a common vertex `a` with an edge of `C₂` outside `C₁`
(`Graph.Walk.exists_mem_support_inc_of_not_mem_edges`). Its two edges on `C₁` and that edge are
three non-loop edges, so by trivalence they are all the edges at `a` and `a` has no loop. Every
vertex of `C₁ ∪ C₂` other than `a` stays connected in `G - a`
(`Graph.Walk.IsCycle.reachable_deleteVerts`, the cycles share a second vertex), and every other
vertex reaches `C₁ ∪ C₂` in `G - a` by a path whose first vertex on `C₁ ∪ C₂` is not `a`, as all
edges at `a` lie on the cycles (`Graph.exists_not_isCutVertex_of_isCycle`).

## Main definitions

* `Graph.IsCactus`.

## Main statements

* `Graph.isCactus_or_exists_not_isCutVertex` ([CD18]).
* `Graph.Walk.IsCycle.reachable_deleteVerts`: a cycle minus a vertex stays connected.
-/

@[expose] public section

namespace Graph

variable {α β : Type*} (G : Graph α β)

/-- [CD18], §4. `G` is a *cactus graph*: any two distinct cycles of `G` share at most one
vertex. Cycles are Tau Ceti's `Graph.Walk.IsCycle` (a loop and two parallel edges are cycles), and
two cycles are distinct when they trace distinct subgraphs (`Graph.walkGraph`), so a cycle and its
rotations and reversal count once. -/
def IsCactus : Prop :=
  ∀ ⦃x y : α⦄ (p : G.Walk x x) (q : G.Walk y y), p.IsCycle → q.IsCycle →
    G.walkGraph p ≠ G.walkGraph q → (V(G.walkGraph p) ∩ V(G.walkGraph q)).Subsingleton

variable {G}

namespace Walk

variable {x y : α}

theorem mem_support_append_iff {z : α} (p : G.Walk x y) (q : G.Walk y z) (u : α) :
    u ∈ (p.append q).support ↔ u ∈ p.support ∨ u ∈ q.support := by
  rw [support_append, List.mem_append]
  constructor
  · rintro (h | h)
    · exact .inl h
    · exact .inr (List.mem_of_mem_tail h)
  · rintro (h | h)
    · exact .inl h
    · cases q with
      | nil =>
        simp only [support_nil, List.mem_singleton] at h
        exact .inl (h ▸ p.end_mem_support)
      | cons e he q =>
        simp only [support_cons, List.mem_cons] at h
        rcases h with rfl | h
        · exact .inl p.end_mem_support
        · exact .inr (by simpa using h)

/-- A cycle through `a` and another vertex `b`, read from `a`: an edge `e₁` from `a` to `v`, a walk
`s` from `z` to `v` avoiding `a`, and an edge `e₂ ≠ e₁` from `a` to `z`. -/
theorem IsCycle.exists_decomp {p : G.Walk x x} (hp : p.IsCycle) {a b : α}
    (ha : a ∈ p.support) (hb : b ∈ p.support) (hba : b ≠ a) :
    ∃ (v z : α) (e₁ e₂ : β) (s : G.Walk z v), G.IsLink e₁ a v ∧ G.IsLink e₂ a z ∧ e₁ ≠ e₂ ∧
      a ∉ s.support ∧ (∀ u, u ∈ p.support ↔ u = a ∨ u ∈ s.support) ∧
      (∀ e, e ∈ p.edges ↔ e = e₁ ∨ e = e₂ ∨ e ∈ s.edges) := by
  classical
  have hsplit := takeUntil_append_dropUntil p ha
  set p₁ := p.takeUntil a ha
  set p₂ := p.dropUntil a ha
  -- the rotation `r = p₂ p₁` of `p` to `a`
  have hsupp : ∀ u, u ∈ (p₂.append p₁).support ↔ u ∈ p.support := fun u ↦ by
    rw [← hsplit, mem_support_append_iff, mem_support_append_iff, or_comm]
  have hedges : ∀ e, e ∈ (p₂.append p₁).edges ↔ e ∈ p.edges := fun e ↦ by
    rw [← hsplit, edges_append, edges_append, List.mem_append, List.mem_append, or_comm]
  have hnodup : (p₂.append p₁).edges.Nodup := by
    have := ((isCycle_def p).mp hp).2.1
    rw [← hsplit, edges_append] at this
    rw [edges_append]
    exact List.perm_append_comm.nodup_iff.mp this
  have htail : (p₂.append p₁).support.tail.Nodup := by
    have := ((isCycle_def p).mp hp).2.2
    rw [← hsplit, support_append, List.tail_append_of_ne_nil (support_ne_nil _)] at this
    rw [support_append, List.tail_append_of_ne_nil (support_ne_nil _)]
    exact List.perm_append_comm.nodup_iff.mp this
  generalize p₂.append p₁ = r at hsupp hedges hnodup htail
  cases r with
  | nil =>
    simp only [support_nil, List.mem_singleton] at hsupp
    exact absurd ((hsupp b).mpr hb) hba
  | @cons _ v _ e₁ h₁ r' =>
    simp only [support_cons, List.tail_cons] at htail
    simp only [edges_cons, List.nodup_cons] at hnodup
    have hrev := htail
    rw [← List.nodup_reverse, ← support_reverse] at hrev
    have hsr : ∀ u, u ∈ r'.reverse.support ↔ u ∈ r'.support := fun u ↦ by
      rw [support_reverse, List.mem_reverse]
    have her : ∀ e, e ∈ r'.reverse.edges ↔ e ∈ r'.edges := fun e ↦ by
      rw [edges_reverse, List.mem_reverse]
    generalize r'.reverse = t at hrev hsr her
    cases t with
    | nil =>
      simp only [support_nil, List.mem_singleton] at hsr
      have hb' := (hsupp b).mpr hb
      simp only [support_cons, List.mem_cons] at hb'
      rcases hb' with h | h
      · exact absurd h hba
      · exact absurd ((hsr b).mpr h) hba
    | @cons _ z _ e₂ h₂ s =>
      simp only [support_cons, List.nodup_cons] at hrev
      refine ⟨v, z, e₁, e₂, s, h₁, h₂, ?_, hrev.1, fun u ↦ ?_, fun e ↦ ?_⟩
      · rintro rfl
        exact hnodup.1 ((her e₁).mp (by simp))
      · rw [← hsupp, support_cons, List.mem_cons, ← hsr, support_cons, List.mem_cons]
        constructor
        · rintro (h | h | h)
          exacts [.inl h, .inl h, .inr h]
        · rintro (h | h)
          exacts [.inl h, .inr (.inr h)]
      · rw [← hedges, edges_cons, List.mem_cons, ← her, edges_cons, List.mem_cons]

/-- A walk avoiding `a` connects its start to every vertex on it in `G - a`. -/
theorem reachable_deleteVerts_of_mem_support {z v : α} (s : G.Walk z v) (hz : z ∈ V(G))
    {a u : α} (ha : a ∉ s.support) (hu : u ∈ s.support) : (G.deleteVerts {a}).Reachable z u := by
  classical
  rw [reachable_deleteVerts_iff_exists_walk]
  refine ⟨s.takeUntil u hu, hz, fun w hw ↦ ?_⟩
  rw [Set.mem_singleton_iff]
  rintro rfl
  exact ha (s.support_takeUntil_subset_support hu hw)

/-- Removing a vertex `a` from a cycle leaves its other vertices connected. -/
theorem IsCycle.reachable_deleteVerts {p : G.Walk x x} (hp : p.IsCycle) {a u w : α}
    (hu : u ∈ p.support) (hw : w ∈ p.support) (hua : u ≠ a) (hwa : w ≠ a) :
    (G.deleteVerts {a}).Reachable u w := by
  have hV : ∀ c ∈ p.support, c ∈ V(G) := fun c hc ↦ p.support_subset_vertexSet hp.start_mem c hc
  by_cases ha : a ∈ p.support
  · obtain ⟨v, z, e₁, e₂, s, -, -, -, has, hsupp, -⟩ := hp.exists_decomp ha hu hua
    have hu' : u ∈ s.support := ((hsupp u).mp hu).resolve_left hua
    have hw' : w ∈ s.support := ((hsupp w).mp hw).resolve_left hwa
    have hz : z ∈ V(G) := hV z ((hsupp z).mpr (.inr s.start_mem_support))
    exact (reachable_deleteVerts_of_mem_support s hz has hu').symm.trans
      (reachable_deleteVerts_of_mem_support s hz has hw')
  · exact (reachable_deleteVerts_of_mem_support p hp.start_mem ha hu).symm.trans
      (reachable_deleteVerts_of_mem_support p hp.start_mem ha hw)

/-- If a closed walk `q` meets the support of `p` and uses an edge outside `p`, then some vertex
of both carries an edge of `q` outside `p`. -/
theorem exists_mem_support_inc_of_not_mem_edges {x' : α} (p : G.Walk x' x') {q : G.Walk y y}
    {b : α} (hbp : b ∈ p.support) (hbq : b ∈ q.support) {f : β} (hfq : f ∈ q.edges)
    (hfp : f ∉ p.edges) :
    ∃ a ∈ p.support, a ∈ q.support ∧ ∃ g ∈ q.edges, g ∉ p.edges ∧ G.Inc g a := by
  classical
  by_contra hcon
  push Not at hcon
  have key : ∀ {s t : α} (r : G.Walk s t), r.edges ⊆ q.edges → (∀ w ∈ r.support, w ∈ q.support) →
      s ∈ p.support → r.edges ⊆ p.edges := by
    intro s t r
    induction r with
    | nil => simp
    | cons e h r ih =>
      intro hE hS hs
      simp only [edges_cons, List.cons_subset] at hE ⊢
      have he : e ∈ p.edges := by
        by_contra hne
        exact hcon _ hs (hS _ (by simp)) e hE.1 hne h.inc_left
      exact ⟨he, ih hE.2 (fun w hw ↦ hS w (by simp [hw]))
        (p.mem_support_of_isLink_of_mem_edges h.symm he)⟩
  have hsplit := takeUntil_append_dropUntil q hbq
  have h₂ : (q.dropUntil b hbq).edges ⊆ p.edges :=
    key _ (edges_dropUntil_subset_edges q hbq)
      (fun w hw ↦ support_dropUntil_subset_support q hbq hw) hbp
  have hy : y ∈ p.support := end_mem_support_of_edges_subset _ p h₂ hbp
  have h₁ : (q.takeUntil b hbq).edges ⊆ p.edges :=
    key _ (edges_takeUntil_subset_edges q hbq)
      (fun w hw ↦ support_takeUntil_subset_support q hbq hw) hy
  apply hfp
  rw [← hsplit, edges_append, List.mem_append] at hfq
  rcases hfq with h | h
  exacts [h₁ h, h₂ h]

/-- The vertices of a walk with at least one step are the ends of its edges. -/
theorem mem_support_iff_exists_mem_edges_inc {p : G.Walk x y} (hp : 0 < p.length) (u : α) :
    u ∈ p.support ↔ ∃ e ∈ p.edges, G.Inc e u := by
  refine ⟨fun hu ↦ ?_, fun ⟨e, he, w, hl⟩ ↦ p.mem_support_of_isLink_of_mem_edges hl he⟩
  induction p with
  | nil => simp at hp
  | @cons _ y' _ e h r ih =>
    simp only [support_cons, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact ⟨e, by simp, h.inc_left⟩
    · cases r with
      | nil =>
        simp only [support_nil, List.mem_singleton] at hu
        exact ⟨e, by simp, hu ▸ h.inc_right⟩
      | cons e' h' r' =>
        obtain ⟨f, hf, hfu⟩ := ih (by simp) hu
        exact ⟨f, by rw [edges_cons]; exact List.mem_cons_of_mem _ hf, hfu⟩

/-- Two walks with at least one step and the same edges trace the same subgraph. -/
theorem walkGraph_eq_of_mem_edges_iff {x' y' : α} {p : G.Walk x y} {q : G.Walk x' y'}
    (hp : 0 < p.length) (hq : 0 < q.length) (h : ∀ e, e ∈ p.edges ↔ e ∈ q.edges) :
    G.walkGraph p = G.walkGraph q := by
  refine Graph.ext ?_ fun e a b ↦ ?_
  · ext u
    simp only [vertexSet_walkGraph, Set.mem_ofPred_eq]
    rw [mem_support_iff_exists_mem_edges_inc hp, mem_support_iff_exists_mem_edges_inc hq]
    simp only [h]
  · rw [walkGraph_isLink, walkGraph_isLink, h]

end Walk

open Walk

/-- Two distinct cycles of a connected trivalent graph that share two vertices, the second using
an edge outside the first, give a vertex without loops that is not a cut vertex. -/
theorem exists_not_isCutVertex_of_isCycle [Finite E(G)] (hG : G.Connected)
    (h3 : ∀ x ∈ V(G), G.degree x = 3) {x y : α} {p : G.Walk x x} {q : G.Walk y y}
    (hp : p.IsCycle) (hq : q.IsCycle) {b₁ b₂ : α} (hb₁p : b₁ ∈ p.support)
    (hb₁q : b₁ ∈ q.support) (hb₂p : b₂ ∈ p.support) (hb₂q : b₂ ∈ q.support) (hb : b₁ ≠ b₂)
    {f : β} (hfq : f ∈ q.edges) (hfp : f ∉ p.edges) :
    ∃ a ∈ V(G), (∀ e, ¬ G.IsLoopAt e a) ∧ ¬ G.IsCutVertex a := by
  classical
  have hV : ∀ c ∈ p.support, c ∈ V(G) := fun c hc ↦ p.support_subset_vertexSet hp.start_mem c hc
  obtain ⟨a, hap, haq, g, hgq, hgp, hga⟩ :=
    exists_mem_support_inc_of_not_mem_edges p hb₁p hb₁q hfq hfp
  obtain ⟨b, hbp, hbq, hba⟩ : ∃ b, b ∈ p.support ∧ b ∈ q.support ∧ b ≠ a := by
    by_cases h : b₁ = a
    · exact ⟨b₂, hb₂p, hb₂q, fun h' ↦ hb (h.trans h'.symm)⟩
    · exact ⟨b₁, hb₁p, hb₁q, h⟩
  obtain ⟨v, z, e₁, e₂, s, h₁, h₂, h12, has, hsupp, hedges⟩ := hp.exists_decomp hap hbp hba
  obtain ⟨v', z', e₁', e₂', s', h₁', h₂', -, has', hsupp', hedges'⟩ :=
    hq.exists_decomp haq hbq hba
  have hva : v ≠ a := fun h ↦ has (h ▸ s.end_mem_support)
  have hza : z ≠ a := fun h ↦ has (h ▸ s.start_mem_support)
  have hva' : v' ≠ a := fun h ↦ has' (h ▸ s'.end_mem_support)
  have hza' : z' ≠ a := fun h ↦ has' (h ▸ s'.start_mem_support)
  have he₁p : e₁ ∈ p.edges := (hedges e₁).mpr (.inl rfl)
  have he₂p : e₂ ∈ p.edges := (hedges e₂).mpr (.inr (.inl rfl))
  -- `g` is not a loop at `a`
  have hgl : ¬ G.IsLoopAt g a := by
    intro hl
    rcases (hedges' g).mp hgq with rfl | rfl | hgs
    · exact hva' (h₁'.right_unique hl)
    · exact hza' (h₂'.right_unique hl)
    · exact has' (s'.mem_support_of_isLink_of_mem_edges hl hgs)
  have hg1 : g ≠ e₁ := fun h ↦ hgp (h ▸ he₁p)
  have hg2 : g ≠ e₂ := fun h ↦ hgp (h ▸ he₂p)
  -- valency 3: the edges at `a` are `e₁`, `e₂` and `g`
  have h4 : ∀ e, G.Inc e a → e ≠ e₁ → e ≠ e₂ → e ≠ g → False := by
    intro e he hne1 hne2 hne3
    have hsub : ({e, e₁, e₂, g} : Set β) ⊆ G.incidenceSet a := by
      intro c hc
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
      rw [mem_incidenceSet]
      rcases hc with rfl | rfl | rfl | rfl
      exacts [he, h₁.inc_left, h₂.inc_left, hga]
    have hcard : ({e, e₁, e₂, g} : Set β).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (by simp [hne1, hne2, hne3]),
        Set.ncard_insert_of_notMem (by simp [h12, Ne.symm hg1]), Set.ncard_pair (Ne.symm hg2)]
    have hle := Set.ncard_le_ncard hsub (G.finite_incidenceSet a)
    have hdeg := h3 a (hV a hap)
    rw [degree_def, incidenceCount_def] at hdeg
    omega
  have hloop : ∀ e, ¬ G.IsLoopAt e a := by
    intro e hl
    refine h4 e hl.inc ?_ ?_ ?_
    · rintro rfl
      exact hva (h₁.right_unique hl)
    · rintro rfl
      exact hza (h₂.right_unique hl)
    · rintro rfl
      exact hgl hl
  refine ⟨a, hV a hap, hloop, ?_⟩
  -- every vertex `u ≠ a` reaches `b` in `G - a`
  have hU : ∀ c, (c ∈ p.support ∨ c ∈ q.support) → c ≠ a → (G.deleteVerts {a}).Reachable c b := by
    rintro c (hc | hc) hca
    · exact hp.reachable_deleteVerts hc hbp hca hba
    · exact hq.reachable_deleteVerts hc hbq hca hba
  have hall : ∀ u ∈ V(G), u ≠ a → (G.deleteVerts {a}).Reachable u b := by
    intro u hu hua
    by_cases huU : u ∈ p.support ∨ u ∈ q.support
    · exact hU u huU hua
    obtain ⟨r, hr⟩ := (hG.reachable hu (hV b hbp)).exists_isPath
    obtain ⟨c, r', hr', hcU, hint, -, -⟩ :=
      hr.exists_initialSegment_to_set (S := {c | c ∈ p.support ∨ c ∈ q.support}) (.inl hbp)
    have hca : c ≠ a := by
      rintro rfl
      have hrev : r'.reverse.IsPath := by
        rw [isPath_def, support_reverse, List.nodup_reverse]
        exact (isPath_def r').mp hr'
      have hsr : ∀ w, w ∈ r'.reverse.support ↔ w ∈ r'.support := fun w ↦ by
        rw [support_reverse, List.mem_reverse]
      generalize r'.reverse = t at hrev hsr
      cases t with
      | nil => exact hua rfl
      | @cons _ w' _ e h r'' =>
        rw [isPath_cons] at hrev
        have hw'r : w' ∈ r'.support := (hsr w').mp (by simp)
        have hw'a : w' ≠ c := fun h' ↦ hrev.2 (h' ▸ r''.start_mem_support)
        have hw'U : w' ∈ p.support ∨ w' ∈ q.support := by
          by_cases hn1 : e = e₁
          · subst hn1
            exact .inl ((h₁.right_unique h) ▸ (hsupp v).mpr (.inr s.end_mem_support))
          by_cases hn2 : e = e₂
          · subst hn2
            exact .inl ((h₂.right_unique h) ▸ (hsupp z).mpr (.inr s.start_mem_support))
          by_cases hn3 : e = g
          · subst hn3
            exact .inr (q.mem_support_of_isLink_of_mem_edges h.symm hgq)
          exact (h4 e h.inc_left hn1 hn2 hn3).elim
        by_cases hwu : w' = u
        · exact huU (hwu ▸ hw'U)
        · exact hint w' hw'r hwu hw'a hw'U
    have hr'a : ∀ w ∈ r'.support, w ∉ ({a} : Set α) := by
      intro w hw hwa
      rw [Set.mem_singleton_iff] at hwa
      subst hwa
      by_cases hwu : w = u
      · exact hua hwu.symm
      by_cases hwc : w = c
      · exact hca hwc.symm
      exact hint w hw hwu hwc (.inl hap)
    exact (reachable_deleteVerts_iff_exists_walk.mpr ⟨r', hu, hr'a⟩).trans (hU c hcU hca)
  rw [isCutVertex_def]
  rintro ⟨u, w, hua, hwa, huw, hnot⟩
  exact hnot ((hall u huw.left_mem hua).trans (hall w huw.right_mem hwa).symm)

variable (G)

/-- [CD18], §4, L966–L971 ("If, on the other hand, removing any vertex `y` of `G` disconnects `G`,
then any two distinct simple cycles in `G` intersect in at most one vertex"). A connected graph all
of whose vertices have degree 3 is a cactus, or it has a vertex `y` without loops that is not a cut
vertex. -/
theorem isCactus_or_exists_not_isCutVertex [Finite E(G)] (hG : G.Connected)
    (h3 : ∀ x ∈ V(G), G.degree x = 3) :
    G.IsCactus ∨ ∃ y ∈ V(G), (∀ e, ¬ G.IsLoopAt e y) ∧ ¬ G.IsCutVertex y := by
  by_cases hc : G.IsCactus
  · exact .inl hc
  right
  simp only [IsCactus, not_forall] at hc
  obtain ⟨x, y, p, q, hp, hq, hpq, hns⟩ := hc
  rw [Set.not_subsingleton_iff] at hns
  obtain ⟨b₁, ⟨hb₁p, hb₁q⟩, b₂, ⟨hb₂p, hb₂q⟩, hb⟩ := hns
  simp only [vertexSet_walkGraph, Set.mem_ofPred_eq] at hb₁p hb₁q hb₂p hb₂q
  by_cases hf : ∃ f ∈ q.edges, f ∉ p.edges
  · obtain ⟨f, hfq, hfp⟩ := hf
    exact exists_not_isCutVertex_of_isCycle hG h3 hp hq hb₁p hb₁q hb₂p hb₂q hb hfq hfp
  by_cases hf' : ∃ f ∈ p.edges, f ∉ q.edges
  · obtain ⟨f, hfp, hfq⟩ := hf'
    exact exists_not_isCutVertex_of_isCycle hG h3 hq hp hb₁q hb₁p hb₂q hb₂p hb hfp hfq
  push Not at hf hf'
  exact (hpq (walkGraph_eq_of_mem_edges_iff hp.length_pos hq.length_pos
    fun e ↦ ⟨hf' e, hf e⟩)).elim

end Graph
