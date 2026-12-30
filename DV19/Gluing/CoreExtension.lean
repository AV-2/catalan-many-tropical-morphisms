/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Gluing.SingletonBranch

/-!
# Extending a matching of the cores to an isomorphism of gluing datums

DV19, §6.7, and Var26, Prop. 3.10(2): a full-dimensional morphism is determined by its
non-dangling part, because under dangling-no-glue (DV19, Def. 48) the dangling trees carry no
information. This file proves it at the level of gluing datums.

Let `M` and `M'` be gluing datums on the same tree `T` that satisfy dangling-no-glue. Call `j` a
*core sheet* at a vertex `x` (an edge `t`) of `T` when the vertex `[x, j]` (the edge `[t, j]`) of
`W/∼` is not dangling. Suppose that permutations `ρ_x` of the sheets, one for each vertex and each
edge of `T`,
* send core sheets to core sheets and dangling ones to dangling ones,
* keep the relations on the core sheets,
* put `ρ_t(j)` in the class of `ρ_v(j)` for every core edge `[t, j]` at `v`, and
* at each core vertex `[v, i]` and edge `t` at `v`, leave the number of dangling edges `[t, k]` at
  `[v, i]` unchanged.

Then `M ≅ M'` over the identity of `T` (`DV19.GluingDatum.exists_iso_of_core`).

The dangling sheets are matched through their *attachments*. A dangling `[x, j]` lies beyond a
unique edge `t = wy` of `T` such that `[w, j]` is not dangling and `[t, j]` is dangling
(`DV19.GluingDatum.exists_attach`, `DV19.GluingDatum.attach_unique`), and every `[x, j]` beyond
such an edge is dangling (`DV19.GluingDatum.isDanglingVertex_of_beyond`, from Gluing/
SingletonBranch). The sheets attached at `(w, t)` are matched by one bijection that respects the
classes of `∼_w` (`DV19.GluingDatum.exists_perm_attach`), and a dangling sheet keeps its image
across the whole tree it hangs in. This is the core-extension step, done with sheets instead of
graph isomorphisms.

`DV19.GluingDatum.exists_iso_of_coreShape` is the case used for the caterpillar of loops (Var26,
Prop. 3.10(2)): every vertex of `T` carries one core class in both datums, every edge one core
class or only singleton core classes (the same in both), and the numbers of core sheets agree
cell by cell.

Not in Mathlib or Tau Ceti (gluing datums are DV19's). Gluing/SingletonBranch and the case files
of §6.7 match sheets case by case; nothing general.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type*} {T : Graph α β} {d : ℕ}

section Transport

variable {α' β' : Type*} {T' : Graph α' β'} {M : GluingDatum T d} {M' : GluingDatum T' d}

/-- An isomorphism of gluing datums keeps dangling vertices: `[τ(v), π_v(i)]` is dangling exactly
when `[v, i]` is. -/
theorem Iso.isDanglingVertex_mk_iff (ψ : M.Iso M') (v : V(T)) (i : Fin d) :
    M'.graph.IsDanglingVertex ⟨ψ.tree.vertexEquiv v, Quotient.mk _ (ψ.vertexPerm v i)⟩ ↔
      M.graph.IsDanglingVertex ⟨v, Quotient.mk _ i⟩ := by
  have h := ψ.toGraphIso.isDanglingVertex_vertexEquiv_iff M.connected_graph
    ⟨⟨v, Quotient.mk _ i⟩, M.mem_vertexSet_graph _⟩
  rwa [ψ.toGraphIso_vertexEquiv_apply, ψ.graphVertex_mk] at h

/-- An isomorphism of gluing datums keeps dangling edges: `[τ(t), π_t(j)]` is dangling exactly
when `[t, j]` is. -/
theorem Iso.isDanglingEdge_mk_iff (ψ : M.Iso M') (t : E(T)) (j : Fin d) :
    M'.graph.IsDanglingEdge ⟨ψ.tree.edgeEquiv t, Quotient.mk _ (ψ.edgePerm t j)⟩ ↔
      M.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩ := by
  have h := ψ.toGraphIso.isDanglingEdge_edgeEquiv_iff M.connected_graph
    ⟨⟨t, Quotient.mk _ j⟩, by simp⟩
  rwa [ψ.toGraphIso_edgeEquiv_apply, ψ.graphEdge_mk] at h

end Transport

section Sheets

variable (M : GluingDatum T d)

/-- Two sheets in one class of `∼_v` give the same vertex of `W/∼`, so they are dangling
together. -/
theorem isDanglingVertex_mk_iff_of_vertexRel {v : V(T)} {i j : Fin d} (h : M.vertexRel v i j) :
    M.graph.IsDanglingVertex ⟨v, Quotient.mk _ i⟩ ↔
      M.graph.IsDanglingVertex ⟨v, Quotient.mk _ j⟩ := by
  rw [Quotient.sound h]

/-- Two sheets in one class of `∼_t` give the same edge of `W/∼`, so they are dangling
together. -/
theorem isDanglingEdge_mk_iff_of_edgeRel {t : E(T)} {i j : Fin d} (h : M.edgeRel t i j) :
    M.graph.IsDanglingEdge ⟨t, Quotient.mk _ i⟩ ↔ M.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩ := by
  rw [Quotient.sound h]

/-- An edge `[t, j]` at a dangling vertex `[v, j]` is dangling. -/
theorem isDanglingEdge_of_isDanglingVertex {v : V(T)} {t : E(T)} (h : T.Inc t.val v.val)
    {j : Fin d} (hv : M.graph.IsDanglingVertex ⟨v, Quotient.mk _ j⟩) :
    M.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩ :=
  hv.2 _ (M.graph_inc.mpr ⟨h, j, rfl, rfl⟩)

/-- A dangling edge `[t, j]` has a dangling end `[x, j]`: the end on its tree side. -/
theorem exists_isDanglingVertex_of_isDanglingEdge {t : E(T)} {j : Fin d}
    (h : M.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩) :
    ∃ x : V(T), T.Inc t.val x.val ∧ M.graph.IsDanglingVertex ⟨x, Quotient.mk _ j⟩ := by
  obtain ⟨c, z, K, hl, hK, hc, -⟩ := h.exists_isTree M.connected_graph
  have hcd := isDanglingVertex_of_mem_vertexSet_isTree M.connected_graph h hl hK hc
  obtain ⟨hT, i, hi, hci, -⟩ := M.graph_isLink.mp hl
  refine ⟨c.1, ⟨_, hT⟩, ?_⟩
  obtain ⟨x, a⟩ := c
  dsimp only at hi hci hT
  have hij := M.mk_eq_mk_of_mk_eq_mk (v := x) ⟨_, hT⟩ hi
  rwa [← hci, hij] at hcd

/-- The vertices beyond an edge `t = wy` with `[w, k]` not dangling and `[t, k]` dangling carry
dangling vertices `[x, k]`: they lie in the tree side of `[t, k]`. -/
theorem isDanglingVertex_of_beyond {t : E(T)} {w y : V(T)} (hwy : T.IsLink t.val w.val y.val)
    {k : Fin d} (hw : ¬ M.graph.IsDanglingVertex ⟨w, Quotient.mk _ k⟩)
    (ht : M.graph.IsDanglingEdge ⟨t, Quotient.mk _ k⟩) {x : V(T)}
    (hx : Beyond T t.val y.val x.val) : M.graph.IsDanglingVertex ⟨x, Quotient.mk _ k⟩ := by
  obtain ⟨K, hK, hmem⟩ := M.exists_isTree_mem_of_isDanglingEdge hwy ht hw
  exact isDanglingVertex_of_mem_vertexSet_isTree M.connected_graph ht (M.isLink_mk hwy k) hK
    (hmem x hx)

/-- DV19, §6.7: the attachment of a dangling sheet is unique. If `[x, k]` lies beyond the edges
`t = wy` and `t' = w'y'` of `T`, where `[w, k]`, `[w', k]` are not dangling and `[t, k]`,
`[t', k]` are dangling, then `w = w'` and `t = t'`. A walk from `y'` to `x` avoiding `t'` must
cross `t`, and it reaches `t` at `w`; then `w` is beyond `t'`, so `[w, k]` would be dangling. -/
theorem attach_unique {k : Fin d} {t t' : E(T)} {w y w' y' : V(T)}
    (hwy : T.IsLink t.val w.val y.val) (hw : ¬ M.graph.IsDanglingVertex ⟨w, Quotient.mk _ k⟩)
    (ht : M.graph.IsDanglingEdge ⟨t, Quotient.mk _ k⟩) (hwy' : T.IsLink t'.val w'.val y'.val)
    (hw' : ¬ M.graph.IsDanglingVertex ⟨w', Quotient.mk _ k⟩)
    (ht' : M.graph.IsDanglingEdge ⟨t', Quotient.mk _ k⟩) {x : α}
    (hx : Beyond T t.val y.val x) (hx' : Beyond T t'.val y'.val x) : w = w' ∧ t = t' := by
  have htt : t = t' := by
    by_contra hne
    have hne' : t'.val ≠ t.val := fun h ↦ hne (Subtype.ext h).symm
    have hPy' : ¬ Beyond T t.val y.val y'.val := fun h ↦
      hw' (M.isDanglingVertex_of_beyond hwy hw ht ((beyond_iff_of_isLink hne' hwy').mpr h))
    obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hx'
    have key : ∀ (a b : α) (_ : (T.deleteEdges {t'.val}).Walk a b), Beyond T t'.val y'.val a →
        ¬ Beyond T t.val y.val a → Beyond T t.val y.val b → Beyond T t'.val y'.val w.val := by
      intro a b p
      induction p with
      | nil => exact fun _ h h' ↦ absurd h' h
      | @cons a a' b s hs q ih =>
        intro hQ hnP hPb
        rw [deleteEdges_isLink, Set.mem_singleton_iff] at hs
        obtain ⟨hs, hst'⟩ := hs
        have hQ' : Beyond T t'.val y'.val a' := (beyond_iff_of_isLink hst' hs).mp hQ
        by_cases hPa' : Beyond T t.val y.val a'
        · have hst : s = t.val := by
            by_contra h
            exact hnP ((beyond_iff_of_isLink h hs).mpr hPa')
          subst hst
          rcases hs.eq_and_eq_or_eq_and_eq hwy with ⟨h1, -⟩ | ⟨h1, -⟩
          · rwa [h1] at hQ
          · exact absurd (by rw [h1]; exact beyond_self y.prop) hnP
        · exact ih hQ' hPa' hPb
    exact hw (M.isDanglingVertex_of_beyond hwy' hw' ht' (key _ _ p (beyond_self y'.prop) hPy' hx))
  subst htt
  refine ⟨?_, rfl⟩
  rcases hwy.eq_and_eq_or_eq_and_eq hwy' with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact Subtype.ext h1
  · exact absurd (M.isDanglingVertex_of_beyond hwy hw ht (x := w')
      (by rw [← h2]; exact beyond_self y.prop)) hw'

variable {M} [T.Loopless]

omit [T.Loopless] in
/-- An attachment `t = wy` of the sheet `k` at `x` (`x` beyond `t`, `[w, k]` not dangling) is one
at every neighbour `x'` of `x` with `[x', k]` dangling. -/
theorem beyond_of_isLink_of_isDanglingVertex {t : E(T)} {w y : V(T)}
    (hwy : T.IsLink t.val w.val y.val) {k : Fin d}
    (hw : ¬ M.graph.IsDanglingVertex ⟨w, Quotient.mk _ k⟩) {e : β} {x x' : V(T)}
    (hx : Beyond T t.val y.val x.val) (he : T.IsLink e x.val x'.val)
    (hx' : M.graph.IsDanglingVertex ⟨x', Quotient.mk _ k⟩) : Beyond T t.val y.val x'.val := by
  by_cases het : e = t.val
  · subst het
    rcases he.eq_and_eq_or_eq_and_eq hwy with ⟨-, h2⟩ | ⟨-, h2⟩
    · rw [h2]
      exact beyond_self y.prop
    · have : x' = w := Subtype.ext h2
      exact absurd (this ▸ hx') hw
  · exact (beyond_iff_of_isLink het he).mp hx

/-- Under dangling-no-glue, the class of a dangling vertex `[v, j]` is `{j}`. -/
theorem setOf_vertexRel_eq_singleton_of_isDanglingVertex (hdng : M.toDTMorphism.DanglingNoGlue)
    {v : V(T)} {j : Fin d} (h : M.graph.IsDanglingVertex ⟨v, Quotient.mk _ j⟩) :
    {k | M.vertexRel v j k} = {j} := by
  have h1 := hdng.1 ⟨_, M.mem_vertexSet_graph _⟩ h
  change M.vertexIndex ⟨_, M.mem_vertexSet_graph _⟩ = 1 at h1
  rw [vertexIndex_mk] at h1
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h1
  have hk : j ∈ {k | M.vertexRel v j k} := (M.vertexRel v).iseqv.refl j
  rw [ha, Set.mem_singleton_iff] at hk
  rw [ha, hk]

/-- Under dangling-no-glue, the class of a dangling edge `[t, j]` is `{j}`. -/
theorem setOf_edgeRel_eq_singleton_of_isDanglingEdge (hdng : M.toDTMorphism.DanglingNoGlue)
    {t : E(T)} {j : Fin d} (h : M.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩) :
    {k | M.edgeRel t j k} = {j} := by
  have h1 := hdng.2 ⟨_, by simp⟩ h
  change {k | Quotient.mk (M.edgeRel t) k = Quotient.mk _ j}.ncard = 1 at h1
  have hset : {k | Quotient.mk (M.edgeRel t) k = Quotient.mk _ j} = {k | M.edgeRel t j k} := by
    ext k
    exact ⟨fun h ↦ (M.edgeRel t).iseqv.symm (Quotient.exact h),
      fun h ↦ Quotient.sound ((M.edgeRel t).iseqv.symm h)⟩
  rw [hset] at h1
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h1
  have hk : j ∈ {k | M.edgeRel t j k} := (M.edgeRel t).iseqv.refl j
  rw [ha, Set.mem_singleton_iff] at hk
  rw [ha, hk]

/-- Under dangling-no-glue, a dangling `[v, j]` is related to no other sheet. -/
theorem vertexRel_iff_eq_of_isDanglingVertex (hdng : M.toDTMorphism.DanglingNoGlue) {v : V(T)}
    {j : Fin d} (h : M.graph.IsDanglingVertex ⟨v, Quotient.mk _ j⟩) (k : Fin d) :
    M.vertexRel v j k ↔ j = k := by
  have := Set.ext_iff.mp (setOf_vertexRel_eq_singleton_of_isDanglingVertex hdng h) k
  simpa [eq_comm] using this

/-- Under dangling-no-glue, a dangling `[t, j]` is related to no other sheet. -/
theorem edgeRel_iff_eq_of_isDanglingEdge (hdng : M.toDTMorphism.DanglingNoGlue) {t : E(T)}
    {j : Fin d} (h : M.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩) (k : Fin d) :
    M.edgeRel t j k ↔ j = k := by
  have := Set.ext_iff.mp (setOf_edgeRel_eq_singleton_of_isDanglingEdge hdng h) k
  simpa [eq_comm] using this

/-- Under dangling-no-glue, if some vertex of `W/∼` is not dangling, then every sheet `j` has a
vertex `[v, j]` that is not dangling. Otherwise every `[v, j]` would be dangling, hence alone in
its class, and the copy of `T` on sheet `j` would be all of the connected graph `W/∼`. -/
theorem exists_not_isDanglingVertex (hdng : M.toDTMorphism.DanglingNoGlue)
    (hc : ∃ (x : V(T)) (i : Fin d), ¬ M.graph.IsDanglingVertex ⟨x, Quotient.mk _ i⟩)
    (j : Fin d) : ∃ v : V(T), ¬ M.graph.IsDanglingVertex ⟨v, Quotient.mk _ j⟩ := by
  by_contra! hall
  obtain ⟨x, i, hxi⟩ := hc
  have key : ∀ (a b : Σ v : V(T), Quotient (M.vertexRel v)) (_ : M.graph.Walk a b),
      (∃ y, a = ⟨y, Quotient.mk _ j⟩) → ∃ y, b = ⟨y, Quotient.mk _ j⟩ := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons a a' b e h q ih =>
      rintro ⟨y, rfl⟩
      apply ih
      obtain ⟨-, k, -, hka, hkb⟩ := M.graph_isLink.mp h
      have hjk : M.vertexRel y j k := (M.vertexRel y).iseqv.symm (Quotient.exact hka)
      rw [vertexRel_iff_eq_of_isDanglingVertex hdng (hall y)] at hjk
      subst hjk
      exact ⟨a'.1, Sigma.ext rfl (heq_of_eq hkb.symm)⟩
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (M.connected_graph.reachable
    (M.mem_vertexSet_graph ⟨x, Quotient.mk _ j⟩) (M.mem_vertexSet_graph ⟨x, Quotient.mk _ i⟩))
  obtain ⟨z, hz⟩ := key _ _ p ⟨x, rfl⟩
  have := hall z
  rw [← hz] at this
  exact hxi this

/-- DV19, §6.7: every dangling `[x, j]` has an attachment. Under dangling-no-glue, if some vertex
of `W/∼` is not dangling, there is an edge `t = wy` of `T` with `[w, j]` not dangling, `[t, j]`
dangling and `x` beyond `t` from `w`: walk in `T` from `x` to a vertex `v` with `[v, j]` not
dangling (`DV19.GluingDatum.exists_not_isDanglingVertex`) and stop at the first such vertex. -/
theorem exists_attach (hdng : M.toDTMorphism.DanglingNoGlue)
    (hc : ∃ (x : V(T)) (i : Fin d), ¬ M.graph.IsDanglingVertex ⟨x, Quotient.mk _ i⟩)
    {x : V(T)} {j : Fin d} (hx : M.graph.IsDanglingVertex ⟨x, Quotient.mk _ j⟩) :
    ∃ (w y : V(T)) (t : E(T)), T.IsLink t.val w.val y.val ∧
      ¬ M.graph.IsDanglingVertex ⟨w, Quotient.mk _ j⟩ ∧
      M.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩ ∧ Beyond T t.val y.val x.val := by
  obtain ⟨v₀, hv₀⟩ := exists_not_isDanglingVertex hdng hc j
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (M.isTree.connected.reachable x.prop v₀.prop)
  have key : ∀ (a b : α) (_ : T.Walk a b) (ha : a ∈ V(T)) (hb : b ∈ V(T)),
      M.graph.IsDanglingVertex ⟨⟨a, ha⟩, Quotient.mk _ j⟩ →
      ¬ M.graph.IsDanglingVertex ⟨⟨b, hb⟩, Quotient.mk _ j⟩ →
      ∃ (w y : V(T)) (t : E(T)), T.IsLink t.val w.val y.val ∧
        ¬ M.graph.IsDanglingVertex ⟨w, Quotient.mk _ j⟩ ∧
        M.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩ ∧ Beyond T t.val y.val a := by
    intro a b p
    induction p with
    | nil => exact fun _ _ h h' ↦ absurd h h'
    | @cons a a' b s hs q ih =>
      intro ha hb hda hdb
      by_cases hda' : M.graph.IsDanglingVertex ⟨⟨a', hs.right_mem⟩, Quotient.mk _ j⟩
      · obtain ⟨w, y, t, hwy, hw, ht, hy⟩ := ih hs.right_mem hb hda' hdb
        refine ⟨w, y, t, hwy, hw, ht, ?_⟩
        have hst : s ≠ t.val := by
          rintro rfl
          rcases hs.eq_and_eq_or_eq_and_eq hwy with ⟨h1, -⟩ | ⟨-, h2⟩
          · have : (⟨a, ha⟩ : V(T)) = w := Subtype.ext h1
            rw [this] at hda
            exact hw hda
          · have : (⟨a', hs.right_mem⟩ : V(T)) = w := Subtype.ext h2
            rw [this] at hda'
            exact hw hda'
        exact (beyond_iff_of_isLink hst hs).mpr hy
      · exact ⟨⟨a', hs.right_mem⟩, ⟨a, ha⟩, ⟨s, hs.edge_mem⟩, hs.symm, hda',
          M.isDanglingEdge_of_isDanglingVertex (v := ⟨a, ha⟩) (t := ⟨s, hs.edge_mem⟩) hs.inc_left
            hda, beyond_self ha⟩
  exact key _ _ p x.prop v₀.prop hx hv₀

omit [T.Loopless] in
/-- At a vertex `v` and an edge `t` at `v`: a permutation `σ` of the sheets that sends the sheets
attached at `(v, t)` in `M` (`[v, k]` not dangling, `[t, k]` dangling) to sheets attached at
`(v, t)` in `M'`, each into the class of its image under `ρ`. It exists when `ρ` matches the
core sheets at `v` and their classes, and the numbers of attached sheets agree class by class;
the bijection is built fibre by fibre over the classes of `∼'_v`. -/
theorem exists_perm_attach {M M' : GluingDatum T d} (ρ : Equiv.Perm (Fin d)) (v : V(T))
    (t : E(T))
    (h1 : ∀ j, M'.graph.IsDanglingVertex ⟨v, Quotient.mk _ (ρ j)⟩ ↔
      M.graph.IsDanglingVertex ⟨v, Quotient.mk _ j⟩)
    (h2 : ∀ i j, ¬ M.graph.IsDanglingVertex ⟨v, Quotient.mk _ i⟩ →
      (M'.vertexRel v (ρ i) (ρ j) ↔ M.vertexRel v i j))
    (h4 : ∀ i, ¬ M.graph.IsDanglingVertex ⟨v, Quotient.mk _ i⟩ →
      {k | M.vertexRel v i k ∧ M.graph.IsDanglingEdge ⟨t, Quotient.mk _ k⟩}.ncard =
        {k | M'.vertexRel v (ρ i) k ∧ M'.graph.IsDanglingEdge ⟨t, Quotient.mk _ k⟩}.ncard) :
    ∃ σ : Equiv.Perm (Fin d), ∀ k, ¬ M.graph.IsDanglingVertex ⟨v, Quotient.mk _ k⟩ →
      M.graph.IsDanglingEdge ⟨t, Quotient.mk _ k⟩ →
        M'.graph.IsDanglingEdge ⟨t, Quotient.mk _ (σ k)⟩ ∧ M'.vertexRel v (ρ k) (σ k) := by
  classical
  set p : Fin d → Prop := fun k ↦ ¬ M.graph.IsDanglingVertex ⟨v, Quotient.mk _ k⟩ ∧
    M.graph.IsDanglingEdge ⟨t, Quotient.mk _ k⟩ with hp
  set q : Fin d → Prop := fun k ↦ ¬ M'.graph.IsDanglingVertex ⟨v, Quotient.mk _ k⟩ ∧
    M'.graph.IsDanglingEdge ⟨t, Quotient.mk _ k⟩ with hq
  let F : {k // p k} → Quotient (M'.vertexRel v) := fun k ↦ Quotient.mk _ (ρ k.val)
  let G : {k // q k} → Quotient (M'.vertexRel v) := fun k ↦ Quotient.mk _ k.val
  have hfib : ∀ c, Nonempty ({a // F a = c} ≃ {b // G b = c}) := by
    intro c
    obtain ⟨k₀, rfl⟩ := Quotient.exists_rep c
    obtain ⟨i, rfl⟩ := ρ.surjective k₀
    rw [← Finite.card_eq,
      Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p
        (fun k ↦ Quotient.mk (M'.vertexRel v) (ρ k) = Quotient.mk _ (ρ i))),
      Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter q
        (fun k ↦ Quotient.mk (M'.vertexRel v) k = Quotient.mk _ (ρ i)))]
    by_cases hi : M.graph.IsDanglingVertex ⟨v, Quotient.mk _ i⟩
    · -- both fibres are empty: the class of `ρ i` is dangling in `M'`
      have hi' := (h1 i).mpr hi
      have e1 : IsEmpty {k // p k ∧ Quotient.mk (M'.vertexRel v) (ρ k) = Quotient.mk _ (ρ i)} :=
        ⟨fun ⟨k, ⟨hk, _⟩, hki⟩ ↦ hk ((h1 k).mp (by rwa [hki]))⟩
      have e2 : IsEmpty {k // q k ∧ Quotient.mk (M'.vertexRel v) k = Quotient.mk _ (ρ i)} :=
        ⟨fun ⟨k, ⟨hk, _⟩, hki⟩ ↦ hk (by rwa [hki])⟩
      rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]
    · have e1 : {k // p k ∧ Quotient.mk (M'.vertexRel v) (ρ k) = Quotient.mk _ (ρ i)} ≃
          {k | M.vertexRel v i k ∧ M.graph.IsDanglingEdge ⟨t, Quotient.mk _ k⟩} :=
        Equiv.subtypeEquivRight fun k ↦ by
          rw [Set.mem_ofPred_eq, Quotient.eq, (M'.vertexRel v).comm', h2 i k hi]
          exact ⟨fun ⟨⟨_, hk⟩, hik⟩ ↦ ⟨hik, hk⟩, fun ⟨hik, hk⟩ ↦
            ⟨⟨fun h ↦ hi ((M.isDanglingVertex_mk_iff_of_vertexRel hik).mpr h), hk⟩, hik⟩⟩
      have e2 : {k // q k ∧ Quotient.mk (M'.vertexRel v) k = Quotient.mk _ (ρ i)} ≃
          {k | M'.vertexRel v (ρ i) k ∧ M'.graph.IsDanglingEdge ⟨t, Quotient.mk _ k⟩} :=
        Equiv.subtypeEquivRight fun k ↦ by
          rw [Set.mem_ofPred_eq, Quotient.eq, (M'.vertexRel v).comm']
          refine ⟨fun ⟨⟨_, hk⟩, hik⟩ ↦ ⟨hik, hk⟩, fun ⟨hik, hk⟩ ↦ ⟨⟨fun h ↦ hi ?_, hk⟩, hik⟩⟩
          exact (h1 i).mp ((M'.isDanglingVertex_mk_iff_of_vertexRel hik).mpr h)
      rw [Nat.card_congr e1, Nat.card_congr e2, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      exact h4 i hi
  let E := Equiv.ofFiberEquiv fun c ↦ (hfib c).some
  refine ⟨E.extendSubtype, fun k hk hkt ↦ ?_⟩
  rw [E.extendSubtype_apply_of_mem k ⟨hk, hkt⟩]
  refine ⟨(E ⟨k, hk, hkt⟩).prop.2, ?_⟩
  have hmap := Equiv.ofFiberEquiv_map (fun c ↦ (hfib c).some) (⟨k, hk, hkt⟩ : {k // p k})
  exact (M'.vertexRel v).iseqv.symm (Quotient.exact hmap)

end Sheets

section Extension

variable [T.Loopless]

/-- DV19, §6.7 (core extension), Var26, Prop. 3.10(2). Let `M` and `M'` satisfy dangling-no-glue,
with some vertex of `W/∼` not dangling in `M`, and let `ρ_x` be permutations of the sheets, one per
vertex and per edge of `T`, that
* send core sheets to core sheets (`h1v`, `h1e`; `j` is a core sheet at `x` when `[x, j]` is not
  dangling),
* keep the relations on core sheets (`h2v`, `h2e`),
* put `ρ_t(j)` in the class of `ρ_v(j)` for every core edge `[t, j]` at `v` (`h3`), and
* at each core vertex `[v, i]` and edge `t` at `v`, keep the number of dangling edges `[t, k]` at
  `[v, i]` (`h4`).

Then there is an isomorphism `M ≅ M'` over the identity of `T` that is `ρ` on the core sheets; a
dangling sheet `j` at `x` goes through its attachment `(w, t)` by the matching `β_{w,t}` of
`DV19.GluingDatum.exists_perm_attach`, the same at every cell of the tree it hangs in. -/
theorem exists_iso_of_core (M M' : GluingDatum T d) (hdng : M.toDTMorphism.DanglingNoGlue)
    (hdng' : M'.toDTMorphism.DanglingNoGlue)
    (hc : ∃ (x : V(T)) (i : Fin d), ¬ M.graph.IsDanglingVertex ⟨x, Quotient.mk _ i⟩)
    (ρv : V(T) → Equiv.Perm (Fin d)) (ρe : E(T) → Equiv.Perm (Fin d))
    (h1v : ∀ x j, M'.graph.IsDanglingVertex ⟨x, Quotient.mk _ (ρv x j)⟩ ↔
      M.graph.IsDanglingVertex ⟨x, Quotient.mk _ j⟩)
    (h1e : ∀ t j, M'.graph.IsDanglingEdge ⟨t, Quotient.mk _ (ρe t j)⟩ ↔
      M.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩)
    (h2v : ∀ x i j, ¬ M.graph.IsDanglingVertex ⟨x, Quotient.mk _ i⟩ →
      (M'.vertexRel x (ρv x i) (ρv x j) ↔ M.vertexRel x i j))
    (h2e : ∀ t i j, ¬ M.graph.IsDanglingEdge ⟨t, Quotient.mk _ i⟩ →
      (M'.edgeRel t (ρe t i) (ρe t j) ↔ M.edgeRel t i j))
    (h3 : ∀ v t, T.Inc t.val v.val → ∀ j, ¬ M.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩ →
      M'.vertexRel v (ρv v j) (ρe t j))
    (h4 : ∀ v t, T.Inc t.val v.val → ∀ i, ¬ M.graph.IsDanglingVertex ⟨v, Quotient.mk _ i⟩ →
      {k | M.vertexRel v i k ∧ M.graph.IsDanglingEdge ⟨t, Quotient.mk _ k⟩}.ncard =
        {k | M'.vertexRel v (ρv v i) k ∧ M'.graph.IsDanglingEdge ⟨t, Quotient.mk _ k⟩}.ncard) :
    ∃ ψ : M.Iso M', ψ.tree = Graph.Iso.refl T ∧
      (∀ x i, ¬ M.graph.IsDanglingVertex ⟨x, Quotient.mk _ i⟩ → ψ.vertexPerm x i = ρv x i) ∧
      ∀ t j, ¬ M.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩ → ψ.edgePerm t j = ρe t j := by
  classical
  -- the matchings `β_{v,t}` of the attached sheets
  have hβ : ∀ (v : V(T)) (t : E(T)), ∃ σ : Equiv.Perm (Fin d), T.Inc t.val v.val → ∀ k,
      ¬ M.graph.IsDanglingVertex ⟨v, Quotient.mk _ k⟩ →
      M.graph.IsDanglingEdge ⟨t, Quotient.mk _ k⟩ →
        M'.graph.IsDanglingEdge ⟨t, Quotient.mk _ (σ k)⟩ ∧ M'.vertexRel v (ρv v k) (σ k) := by
    intro v t
    by_cases h : T.Inc t.val v.val
    · obtain ⟨σ, hσ⟩ := exists_perm_attach (ρv v) v t (h1v v) (h2v v) (h4 v t h)
      exact ⟨σ, fun _ ↦ hσ⟩
    · exact ⟨1, fun h' ↦ absurd h' h⟩
  choose β hβ using hβ
  -- the attachment `(aw, atE)` of each dangling `[x, j]`, and a dangling end of each dangling edge
  choose aw ay atE hlink hcore hdE hbey using fun (x : V(T)) (j : Fin d)
    (h : M.graph.IsDanglingVertex ⟨x, Quotient.mk _ j⟩) ↦ exists_attach hdng hc h
  choose dend hdendI hdendD using fun (t : E(T)) (j : Fin d)
    (h : M.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩) ↦
    M.exists_isDanglingVertex_of_isDanglingEdge h
  have huniq : ∀ (x : V(T)) (j : Fin d) (h : M.graph.IsDanglingVertex ⟨x, Quotient.mk _ j⟩)
      (w y : V(T)) (t : E(T)), T.IsLink t.val w.val y.val →
      ¬ M.graph.IsDanglingVertex ⟨w, Quotient.mk _ j⟩ →
      M.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩ → Beyond T t.val y.val x.val →
        aw x j h = w ∧ atE x j h = t := fun x j h _ _ _ hwy hw ht hx ↦
    M.attach_unique (hlink x j h) (hcore x j h) (hdE x j h) hwy hw ht (hbey x j h) hx
  -- the image of a dangling sheet hangs from the same attachment in `M'`
  have himg : ∀ (x : V(T)) (j : Fin d) (h : M.graph.IsDanglingVertex ⟨x, Quotient.mk _ j⟩),
      ¬ M'.graph.IsDanglingVertex ⟨aw x j h, Quotient.mk _ (β (aw x j h) (atE x j h) j)⟩ ∧
      M'.graph.IsDanglingEdge ⟨atE x j h, Quotient.mk _ (β (aw x j h) (atE x j h) j)⟩ ∧
      M'.vertexRel (aw x j h) (ρv (aw x j h) j) (β (aw x j h) (atE x j h) j) := by
    intro x j h
    obtain ⟨hd', hrel⟩ := hβ _ _ (hlink x j h).inc_left j (hcore x j h) (hdE x j h)
    refine ⟨?_, hd', hrel⟩
    rw [← M'.isDanglingVertex_mk_iff_of_vertexRel hrel, h1v]
    exact hcore x j h
  have himgD : ∀ (x : V(T)) (j : Fin d) (h : M.graph.IsDanglingVertex ⟨x, Quotient.mk _ j⟩),
      M'.graph.IsDanglingVertex ⟨x, Quotient.mk _ (β (aw x j h) (atE x j h) j)⟩ :=
    fun x j h ↦ M'.isDanglingVertex_of_beyond (hlink x j h) (himg x j h).1 (himg x j h).2.1
      (hbey x j h)
  -- two dangling sheets at `x` with the same image have the same attachment
  have hsame : ∀ (x x' : V(T)) (j k : Fin d) (hj : M.graph.IsDanglingVertex ⟨x, Quotient.mk _ j⟩)
      (hk : M.graph.IsDanglingVertex ⟨x', Quotient.mk _ k⟩),
      (x = x' ∨ ∃ e, T.IsLink e x.val x'.val) →
      β (aw x j hj) (atE x j hj) j = β (aw x' k hk) (atE x' k hk) k →
        aw x j hj = aw x' k hk ∧ atE x j hj = atE x' k hk := by
    intro x x' j k hj hk hxx' hjk
    have hb : Beyond T (atE x j hj).val (ay x j hj).val x'.val := by
      rcases hxx' with rfl | ⟨e, he⟩
      · exact hbey x j hj
      · refine M'.beyond_of_isLink_of_isDanglingVertex (hlink x j hj) (himg x j hj).1
          (hbey x j hj) he ?_
        rw [hjk]
        exact himgD x' k hk
    have := M'.attach_unique (hlink x j hj) (himg x j hj).1 (himg x j hj).2.1 (hlink x' k hk)
      (by rw [hjk]; exact (himg x' k hk).1) (by rw [hjk]; exact (himg x' k hk).2.1) hb
      (hbey x' k hk)
    exact this
  -- the permutations
  let πv : V(T) → Fin d → Fin d := fun x j ↦
    if h : M.graph.IsDanglingVertex ⟨x, Quotient.mk _ j⟩ then β (aw x j h) (atE x j h) j
    else ρv x j
  let πe : E(T) → Fin d → Fin d := fun t j ↦
    if h : M.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩ then
      β (aw (dend t j h) j (hdendD t j h)) (atE (dend t j h) j (hdendD t j h)) j
    else ρe t j
  have hπvd : ∀ x j (h : M.graph.IsDanglingVertex ⟨x, Quotient.mk _ j⟩),
      πv x j = β (aw x j h) (atE x j h) j := fun x j h ↦ by simp only [πv, h, ↓reduceDIte]
  have hπvc : ∀ x j, ¬ M.graph.IsDanglingVertex ⟨x, Quotient.mk _ j⟩ → πv x j = ρv x j :=
    fun x j h ↦ by simp only [πv, h, ↓reduceDIte]
  have hπed : ∀ t j (h : M.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩),
      πe t j = β (aw (dend t j h) j (hdendD t j h)) (atE (dend t j h) j (hdendD t j h)) j :=
    fun t j h ↦ by simp only [πe, h, ↓reduceDIte]
  have hπec : ∀ t j, ¬ M.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩ → πe t j = ρe t j :=
    fun t j h ↦ by simp only [πe, h, ↓reduceDIte]
  -- dangling goes to dangling
  have hπvD : ∀ x j, M.graph.IsDanglingVertex ⟨x, Quotient.mk _ j⟩ →
      M'.graph.IsDanglingVertex ⟨x, Quotient.mk _ (πv x j)⟩ := fun x j h ↦ by
    rw [hπvd x j h]
    exact himgD x j h
  have hπeD : ∀ t j, M.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩ →
      M'.graph.IsDanglingEdge ⟨t, Quotient.mk _ (πe t j)⟩ := fun t j h ↦ by
    rw [hπed t j h]
    exact M'.isDanglingEdge_of_isDanglingVertex (hdendI t j h) (himgD _ _ _)
  -- the ends of an edge
  have hends : ∀ (t : E(T)) (x x' : V(T)), T.Inc t.val x.val → T.Inc t.val x'.val →
      x = x' ∨ ∃ e, T.IsLink e x.val x'.val := by
    intro t x x' hx hx'
    obtain ⟨z, hz⟩ := hx
    rcases hx'.eq_or_eq_of_isLink hz with h | h
    · exact .inl (Subtype.ext h.symm)
    · exact .inr ⟨_, h ▸ hz⟩
  have hπv : ∀ x, Function.Injective (πv x) := by
    intro x j k hjk
    by_cases hj : M.graph.IsDanglingVertex ⟨x, Quotient.mk _ j⟩ <;>
      by_cases hk : M.graph.IsDanglingVertex ⟨x, Quotient.mk _ k⟩
    · rw [hπvd x j hj, hπvd x k hk] at hjk
      obtain ⟨h1, h2⟩ := hsame x x j k hj hk (.inl rfl) hjk
      rw [h1, h2] at hjk
      exact (β _ _).injective hjk
    · have := hπvD x j hj
      rw [hjk, hπvc x k hk, h1v] at this
      exact absurd this hk
    · have := hπvD x k hk
      rw [← hjk, hπvc x j hj, h1v] at this
      exact absurd this hj
    · rw [hπvc x j hj, hπvc x k hk] at hjk
      exact (ρv x).injective hjk
  have hπe : ∀ t, Function.Injective (πe t) := by
    intro t j k hjk
    by_cases hj : M.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩ <;>
      by_cases hk : M.graph.IsDanglingEdge ⟨t, Quotient.mk _ k⟩
    · rw [hπed t j hj, hπed t k hk] at hjk
      obtain ⟨h1, h2⟩ := hsame _ _ j k _ _ (hends t _ _ (hdendI t j hj) (hdendI t k hk)) hjk
      rw [h1, h2] at hjk
      exact (β _ _).injective hjk
    · have := hπeD t j hj
      rw [hjk, hπec t k hk, h1e] at this
      exact absurd this hk
    · have := hπeD t k hk
      rw [← hjk, hπec t j hj, h1e] at this
      exact absurd this hj
    · rw [hπec t j hj, hπec t k hk] at hjk
      exact (ρe t).injective hjk
  refine ⟨Iso.ofPerms M M' (fun x ↦ Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hπv x)))
    (fun t ↦ Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hπe t))) ?_ ?_ ?_, rfl,
    fun x i hi ↦ hπvc x i hi, fun t j hj ↦ hπec t j hj⟩
  · -- the relations at the vertices
    intro x i j
    simp only [Equiv.ofBijective_apply]
    by_cases hi : M.graph.IsDanglingVertex ⟨x, Quotient.mk _ i⟩
    · rw [vertexRel_iff_eq_of_isDanglingVertex hdng hi,
        vertexRel_iff_eq_of_isDanglingVertex hdng' (hπvD x i hi), (hπv x).eq_iff]
    · rw [hπvc x i hi]
      by_cases hj : M.graph.IsDanglingVertex ⟨x, Quotient.mk _ j⟩
      · refine ⟨fun h ↦ absurd ((M.isDanglingVertex_mk_iff_of_vertexRel h).mpr hj) hi,
          fun h ↦ absurd ((h1v x i).mp ?_) hi⟩
        exact (M'.isDanglingVertex_mk_iff_of_vertexRel h).mpr (hπvD x j hj)
      · rw [hπvc x j hj]
        exact (h2v x i j hi).symm
  · -- the relations at the edges
    intro t i j
    simp only [Equiv.ofBijective_apply]
    by_cases hi : M.graph.IsDanglingEdge ⟨t, Quotient.mk _ i⟩
    · rw [edgeRel_iff_eq_of_isDanglingEdge hdng hi,
        edgeRel_iff_eq_of_isDanglingEdge hdng' (hπeD t i hi), (hπe t).eq_iff]
    · rw [hπec t i hi]
      by_cases hj : M.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩
      · refine ⟨fun h ↦ absurd ((M.isDanglingEdge_mk_iff_of_edgeRel h).mpr hj) hi,
          fun h ↦ absurd ((h1e t i).mp ?_) hi⟩
        exact (M'.isDanglingEdge_mk_iff_of_edgeRel h).mpr (hπeD t j hj)
      · rw [hπec t j hj]
        exact (h2e t i j hi).symm
  · -- the incidences
    intro v t hvt j
    simp only [Equiv.ofBijective_apply]
    by_cases htj : M.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩
    · set x := dend t j htj with hx
      by_cases hvj : M.graph.IsDanglingVertex ⟨v, Quotient.mk _ j⟩
      · -- both dangling: one attachment, one image
        have h := hsame v x j j hvj (hdendD t j htj) (hends t v x hvt (hdendI t j htj))
        rw [hπvd v j hvj, hπed t j htj]
        have hb : Beyond T (atE v j hvj).val (ay v j hvj).val x.val := by
          rcases hends t v x hvt (hdendI t j htj) with h' | ⟨e, he⟩
          · rw [← h']
            exact hbey v j hvj
          · exact M.beyond_of_isLink_of_isDanglingVertex (hlink v j hvj) (hcore v j hvj)
              (hbey v j hvj) he (hdendD t j htj)
        obtain ⟨h1, h2⟩ := huniq x j (hdendD t j htj) _ _ _ (hlink v j hvj) (hcore v j hvj)
          (hdE v j hvj) hb
        rw [h1, h2]
      · -- `[v, j]` is the core end of the dangling edge `[t, j]`: the attachment is `(v, t)`
        have hxv : x ≠ v := fun h ↦ hvj (h ▸ hdendD t j htj)
        obtain ⟨e, he⟩ := (hends t v x hvt (hdendI t j htj)).resolve_left (Ne.symm hxv)
        have hlt : T.IsLink t.val v.val x.val := by
          obtain ⟨z, hz⟩ := hvt
          rcases (hdendI t j htj).eq_or_eq_of_isLink hz with h | h
          · exact absurd (Subtype.ext h) hxv
          · rwa [← h] at hz
        obtain ⟨h1, h2⟩ := huniq x j (hdendD t j htj) v x t hlt hvj htj (beyond_self x.prop)
        rw [hπvc v j hvj, hπed t j htj, h1, h2]
        exact (hβ v t hvt j hvj htj).2
    · have hvj : ¬ M.graph.IsDanglingVertex ⟨v, Quotient.mk _ j⟩ := fun h ↦
        htj (M.isDanglingEdge_of_isDanglingVertex hvt h)
      rw [hπvc v j hvj, hπec t j htj]
      exact h3 v t hvt j htj

/-- `DV19.GluingDatum.exists_iso_of_core` when the cores have one shape: at every vertex `x` of
`T` the core sheets of `M` form one class of `∼_x`, and those of `M'` one class of `∼'_x`; at every
edge `t` the core sheets form one class in both, or are all alone in their classes in both; and the
numbers of core sheets agree cell by cell. Then `M ≅ M'` over the identity of `T`. Var26,
Prop. 3.10(2): two full-dimensional morphisms over the caterpillar of loops with the same slopes. -/
theorem exists_iso_of_coreShape (M M' : GluingDatum T d) (hdng : M.toDTMorphism.DanglingNoGlue)
    (hdng' : M'.toDTMorphism.DanglingNoGlue)
    (hc : ∃ (x : V(T)) (i : Fin d), ¬ M.graph.IsDanglingVertex ⟨x, Quotient.mk _ i⟩)
    (hV : ∀ x i j, ¬ M.graph.IsDanglingVertex ⟨x, Quotient.mk _ i⟩ →
      ¬ M.graph.IsDanglingVertex ⟨x, Quotient.mk _ j⟩ → M.vertexRel x i j)
    (hV' : ∀ x i j, ¬ M'.graph.IsDanglingVertex ⟨x, Quotient.mk _ i⟩ →
      ¬ M'.graph.IsDanglingVertex ⟨x, Quotient.mk _ j⟩ → M'.vertexRel x i j)
    (hVn : ∀ x, {j | ¬ M.graph.IsDanglingVertex ⟨x, Quotient.mk _ j⟩}.ncard =
      {j | ¬ M'.graph.IsDanglingVertex ⟨x, Quotient.mk _ j⟩}.ncard)
    (hEn : ∀ t, {j | ¬ M.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩}.ncard =
      {j | ¬ M'.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩}.ncard)
    (hE : ∀ t,
      ((∀ i j, ¬ M.graph.IsDanglingEdge ⟨t, Quotient.mk _ i⟩ →
          ¬ M.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩ → M.edgeRel t i j) ∧
        ∀ i j, ¬ M'.graph.IsDanglingEdge ⟨t, Quotient.mk _ i⟩ →
          ¬ M'.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩ → M'.edgeRel t i j) ∨
      ((∀ i j, ¬ M.graph.IsDanglingEdge ⟨t, Quotient.mk _ i⟩ → M.edgeRel t i j → i = j) ∧
        ∀ i j, ¬ M'.graph.IsDanglingEdge ⟨t, Quotient.mk _ i⟩ → M'.edgeRel t i j → i = j)) :
    ∃ ψ : M.Iso M', ψ.tree = Graph.Iso.refl T := by
  classical
  have hperm : ∀ p q : Fin d → Prop, {j | p j}.ncard = {j | q j}.ncard →
      ∃ σ : Equiv.Perm (Fin d), ∀ j, q (σ j) ↔ p j := by
    intro p q h
    obtain ⟨e⟩ := Finite.card_eq.mp (show Nat.card {j // p j} = Nat.card {j // q j} from h)
    refine ⟨e.extendSubtype, fun j ↦ ⟨fun hq ↦ ?_, fun hp ↦ e.extendSubtype_mem j hp⟩⟩
    by_contra hp
    exact e.extendSubtype_not_mem j hp hq
  choose ρv hρv using fun x ↦ hperm _ _ (hVn x)
  choose ρe hρe using fun t ↦ hperm _ _ (hEn t)
  refine Exists.imp (fun _ h ↦ h.1) (exists_iso_of_core M M' hdng hdng' hc ρv ρe
    (fun x j ↦ not_iff_not.mp (hρv x j)) (fun t j ↦ not_iff_not.mp (hρe t j)) ?_ ?_ ?_ ?_)
  · intro x i j hi
    have hi' := (hρv x i).mpr hi
    by_cases hj : M.graph.IsDanglingVertex ⟨x, Quotient.mk _ j⟩
    · have hj' : M'.graph.IsDanglingVertex ⟨x, Quotient.mk _ (ρv x j)⟩ := by
        by_contra h
        exact (hρv x j).mp h hj
      exact ⟨fun h ↦ absurd ((M'.isDanglingVertex_mk_iff_of_vertexRel h).mpr hj') hi',
        fun h ↦ absurd ((M.isDanglingVertex_mk_iff_of_vertexRel h).mpr hj) hi⟩
    · exact ⟨fun _ ↦ hV x i j hi hj, fun _ ↦ hV' x _ _ hi' ((hρv x j).mpr hj)⟩
  · intro t i j hi
    have hi' := (hρe t i).mpr hi
    rcases hE t with ⟨hs, hs'⟩ | ⟨hd, hd'⟩
    · by_cases hj : M.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩
      · have hj' : M'.graph.IsDanglingEdge ⟨t, Quotient.mk _ (ρe t j)⟩ := by
          by_contra h
          exact (hρe t j).mp h hj
        exact ⟨fun h ↦ absurd ((M'.isDanglingEdge_mk_iff_of_edgeRel h).mpr hj') hi',
          fun h ↦ absurd ((M.isDanglingEdge_mk_iff_of_edgeRel h).mpr hj) hi⟩
      · exact ⟨fun _ ↦ hs i j hi hj, fun _ ↦ hs' _ _ hi' ((hρe t j).mpr hj)⟩
    · constructor
      · intro h
        rw [(ρe t).injective (hd' _ _ hi' h)]
      · intro h
        rw [hd i j hi h]
  · intro v t hvt j hj
    have hvj : ¬ M.graph.IsDanglingVertex ⟨v, Quotient.mk _ j⟩ := fun h ↦
      hj (M.isDanglingEdge_of_isDanglingVertex hvt h)
    have htj' := (hρe t j).mpr hj
    exact hV' v _ _ ((hρv v j).mpr hvj) fun h ↦
      htj' (M'.isDanglingEdge_of_isDanglingVertex hvt h)
  · intro v t hvt i hi
    have key : ∀ (N : GluingDatum T d) (i' : Fin d),
        ¬ N.graph.IsDanglingVertex ⟨v, Quotient.mk _ i'⟩ →
        (∀ i j, ¬ N.graph.IsDanglingVertex ⟨v, Quotient.mk _ i⟩ →
          ¬ N.graph.IsDanglingVertex ⟨v, Quotient.mk _ j⟩ → N.vertexRel v i j) →
        {k | N.vertexRel v i' k ∧ N.graph.IsDanglingEdge ⟨t, Quotient.mk _ k⟩} =
          {k | ¬ N.graph.IsDanglingVertex ⟨v, Quotient.mk _ k⟩} \
            {k | ¬ N.graph.IsDanglingEdge ⟨t, Quotient.mk _ k⟩} := by
      intro N i' hi' hN
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_not]
      exact ⟨fun ⟨hk, hkt⟩ ↦ ⟨fun h ↦ hi' ((N.isDanglingVertex_mk_iff_of_vertexRel hk).mpr h),
        hkt⟩, fun ⟨hk, hkt⟩ ↦ ⟨hN _ _ hi' hk, hkt⟩⟩
    have hsub : ∀ N : GluingDatum T d, {k | ¬ N.graph.IsDanglingEdge ⟨t, Quotient.mk _ k⟩} ⊆
        {k | ¬ N.graph.IsDanglingVertex ⟨v, Quotient.mk _ k⟩} := fun N _ hk h ↦
      hk (N.isDanglingEdge_of_isDanglingVertex hvt h)
    rw [key M i hi (hV v), key M' _ ((hρv v i).mpr hi) (hV' v), Set.ncard_sdiff' (hsub M),
      Set.ncard_sdiff' (hsub M'), hVn v, hEn t]

end Extension

end GluingDatum

end DV19
