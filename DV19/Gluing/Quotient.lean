/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Gluing.Basic
public import DV19.ForMathlib.Graph.Hom
public import DV19.Morphism.Basic
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Data.Fintype.EquivFin

/-!
# The graph `W/∼` of a gluing datum

DV19, §3.1, after Def. 37: "The quotient `G = W/∼` has the following natural structure of a
loopless graph: the classes `[x]_k` in `W/∼` with `x` in `V(T)` are the vertices of `G`; those
with `x` in `E(T)` are the edges of `G`; an edge `[t]_i` in `E(G)` is incident to a vertex
`[v]_k` in `V(G)` if and only if `t` and `v` are incident in `T` and `i ∈ [v]_k`. [...] Consider
the natural map `φ_M : G → T` given by `φ_M [x]_k = x`, and the index map
`m_{φ_M} [x]_k = |[x]_k|`."

The vertices of `M.graph` are the pairs `⟨v, a⟩` of a vertex `v` of `T` and a class `a` of `∼_v`,
and the edges the pairs `⟨t, b⟩` of an edge `t` of `T` and a class `b` of `∼_t`. The edge
`⟨t, b⟩` links `⟨v, ⟦i⟧⟩` and `⟨w, ⟦i⟧⟩` for `t` with ends `v`, `w` and any `i ∈ b`; by
refinement the ends do not depend on `i`.

## Main definitions

* `DV19.GluingDatum.graph M`: the graph `G = W/∼`.
* `DV19.GluingDatum.projection M`: the homomorphism `φ_M : W/∼ → T`, `[x]_k ↦ x`.
* `DV19.GluingDatum.vertexIndex M`, `DV19.GluingDatum.edgeIndex M`: `m([x]_k) = |[x]_k|`.
* `DV19.GluingDatum.toDTMorphism M`: `φ_M` as a DT-morphism (DV19, Lemma 38, after [CD18, Prop. 5]).
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type*} {T : Graph α β} {d : ℕ} (M : GluingDatum T d)

/-- Two indices in the same class of `∼_t` are in the same class of `∼_v` for `v` at `t`. -/
theorem mk_eq_mk_of_mk_eq_mk {v : V(T)} {t : E(T)} (h : T.Inc t.val v.val) {i j : Fin d}
    (hij : Quotient.mk (M.edgeRel t) i = Quotient.mk (M.edgeRel t) j) :
    Quotient.mk (M.vertexRel v) i = Quotient.mk (M.vertexRel v) j :=
  Quotient.sound (M.refinement v t h (Quotient.exact hij))

/-- DV19, §3.1. The graph `G = W/∼` of a gluing datum. -/
def graph : Graph (Σ v : V(T), Quotient (M.vertexRel v)) (Σ t : E(T), Quotient (M.edgeRel t)) where
  vertexSet := Set.univ
  IsLink e x y := T.IsLink e.1.val x.1.val y.1.val ∧
    ∃ i, Quotient.mk _ i = e.2 ∧ Quotient.mk _ i = x.2 ∧ Quotient.mk _ i = y.2
  isLink_symm := fun _ _ ↦
    ⟨fun _ _ ⟨h, i, h₁, h₂, h₃⟩ ↦ ⟨h.symm, i, h₁, h₃, h₂⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro ⟨t, b⟩ ⟨v, a⟩ ⟨w, c⟩ ⟨v', a'⟩ ⟨w', c'⟩ ⟨h, i, hi, ha, -⟩ ⟨h', j, hj, ha', hc'⟩
    dsimp only at h h' hi ha hj ha' hc'
    have key : ∀ {u : V(T)}, T.Inc t.val u.val →
        Quotient.mk (M.vertexRel u) i = Quotient.mk (M.vertexRel u) j :=
      fun hu ↦ M.mk_eq_mk_of_mk_eq_mk hu (hi.trans hj.symm)
    rcases T.eq_or_eq_of_isLink_of_isLink h h' with hvv | hvw
    · left
      obtain rfl : v = v' := Subtype.ext hvv
      rw [← ha, ← ha', key h.inc_left]
    · right
      obtain rfl : v = w' := Subtype.ext hvw
      rw [← ha, ← hc', key h.inc_left]
  left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _

theorem graph_isLink {e : Σ t : E(T), Quotient (M.edgeRel t)}
    {x y : Σ v : V(T), Quotient (M.vertexRel v)} :
    M.graph.IsLink e x y ↔ T.IsLink e.1.val x.1.val y.1.val ∧
      ∃ i, Quotient.mk _ i = e.2 ∧ Quotient.mk _ i = x.2 ∧ Quotient.mk _ i = y.2 :=
  Iff.rfl

@[simp]
theorem vertexSet_graph : V(M.graph) = Set.univ := rfl

@[simp]
theorem mem_vertexSet_graph (A : Σ v : V(T), Quotient (M.vertexRel v)) : A ∈ V(M.graph) :=
  Set.mem_univ A

/-- The edge `⟨t, ⟦i⟧⟩` links `⟨v, ⟦i⟧⟩` and `⟨w, ⟦i⟧⟩` when `t` links `v` and `w` in `T`. -/
theorem isLink_mk {t : E(T)} {v w : V(T)} (h : T.IsLink t.val v.val w.val) (i : Fin d) :
    M.graph.IsLink ⟨t, Quotient.mk _ i⟩ ⟨v, Quotient.mk _ i⟩ ⟨w, Quotient.mk _ i⟩ :=
  ⟨h, i, rfl, rfl, rfl⟩

/-- Every pair `⟨t, b⟩` of an edge of `T` and a class of `∼_t` is an edge of `W/∼`. -/
@[simp]
theorem edgeSet_graph : E(M.graph) = Set.univ := by
  ext ⟨t, b⟩
  simp only [Set.mem_univ, iff_true]
  obtain ⟨i, rfl⟩ := Quotient.exists_rep b
  obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet t.prop
  exact (M.isLink_mk (v := ⟨x, h.left_mem⟩) (w := ⟨y, h.right_mem⟩) h i).edge_mem

/-- `⟨t, b⟩` is incident to `⟨v, a⟩` if and only if `t` is incident to `v` in `T` and the
classes `b` and `a` share an index. -/
theorem graph_inc {e : Σ t : E(T), Quotient (M.edgeRel t)}
    {x : Σ v : V(T), Quotient (M.vertexRel v)} :
    M.graph.Inc e x ↔ T.Inc e.1.val x.1.val ∧
      ∃ i, Quotient.mk _ i = e.2 ∧ Quotient.mk _ i = x.2 := by
  refine ⟨fun ⟨y, h, i, h₁, h₂, _⟩ ↦ ⟨⟨_, h⟩, i, h₁, h₂⟩, fun ⟨⟨w, hw⟩, i, h₁, h₂⟩ ↦ ?_⟩
  exact ⟨⟨⟨w, hw.right_mem⟩, Quotient.mk _ i⟩, hw, i, h₁, h₂, rfl⟩

/-- DV19, §3.1. The natural map `φ_M : W/∼ → T`, `[x]_k ↦ x`. -/
def projection : M.graph.Hom T where
  vertexMap x := x.val.1
  edgeMap e := e.val.1
  map_isLink := fun _ _ _ h ↦ h.1

/-- DV19, §3.1. The index `m([v]_k) = |[v]_k|` of a vertex of `W/∼`. -/
noncomputable def vertexIndex (x : V(M.graph)) : ℕ :=
  {i | Quotient.mk (M.vertexRel x.val.1) i = x.val.2}.ncard

/-- DV19, §3.1. The index `m([t]_k) = |[t]_k|` of an edge of `W/∼`. -/
noncomputable def edgeIndex (e : E(M.graph)) : ℕ :=
  {i | Quotient.mk (M.edgeRel e.val.1) i = e.val.2}.ncard

theorem vertexIndex_pos (x : V(M.graph)) : 0 < M.vertexIndex x := by
  obtain ⟨i, hi⟩ := Quotient.exists_rep x.val.2
  exact Set.ncard_pos (Set.toFinite _) |>.2 ⟨i, hi⟩

theorem edgeIndex_pos (e : E(M.graph)) : 0 < M.edgeIndex e := by
  obtain ⟨i, hi⟩ := Quotient.exists_rep e.val.2
  exact Set.ncard_pos (Set.toFinite _) |>.2 ⟨i, hi⟩

/-- DV19, §3.1: `W/∼` has no loops, "by the verticality property and the fact that `T` is a
tree". -/
theorem loopless_graph : M.graph.Loopless := by
  have := M.isTree.loopless
  exact ⟨fun _ _ h ↦ h.1.ne rfl⟩

instance : M.graph.Loopless := M.loopless_graph

/-- DV19, §3.1: `W/∼` is connected, "by the connectedness property". -/
theorem connected_graph : M.graph.Connected := by
  -- send `(v, i)` to `⟨v, ⟦i⟧⟩` and `(t, i)` to `⟨c t, ⟦i⟧⟩`, for an end `c t` of `t`
  have hend : ∀ t : E(T), ∃ u : V(T), T.Inc t.val u.val := fun t ↦ by
    obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet t.prop
    exact ⟨⟨x, h.left_mem⟩, h.inc_left⟩
  choose c hc using hend
  have hreach : ∀ (t : E(T)) (u : V(T)) (i : Fin d), T.Inc t.val u.val →
      M.graph.Reachable ⟨u, Quotient.mk _ i⟩ ⟨c t, Quotient.mk _ i⟩ := by
    rintro t u i ⟨w, hw⟩
    rcases (hc t).eq_or_eq_of_isLink hw with h | h
    · obtain rfl : c t = u := Subtype.ext h
      exact Reachable.refl (Set.mem_univ _)
    · rw [show c t = ⟨w, hw.right_mem⟩ from Subtype.ext h]
      exact (M.isLink_mk hw i).reachable
  have key : ∀ p q, Relation.EqvGen (GluingStep T M.vertexRel M.edgeRel) p q →
      M.graph.Reachable ⟨Sum.elim id c p.1, Quotient.mk _ p.2⟩
        ⟨Sum.elim id c q.1, Quotient.mk _ q.2⟩ := by
    intro p q h
    induction h with
    | rel p q h =>
      rcases p with ⟨v | t, i⟩ <;> rcases q with ⟨w | u, j⟩
      · obtain ⟨rfl, hij⟩ := h
        change M.graph.Reachable ⟨v, Quotient.mk _ i⟩ ⟨v, Quotient.mk _ j⟩
        rw [show Quotient.mk (M.vertexRel v) i = Quotient.mk _ j from Quotient.sound hij]
        exact Reachable.refl (Set.mem_univ _)
      · obtain ⟨hv, rfl⟩ := h
        exact hreach u v i hv
      · obtain ⟨hv, rfl⟩ := h
        exact (hreach t w i hv).symm
      · obtain ⟨rfl, hij⟩ := h
        change M.graph.Reachable ⟨c t, Quotient.mk _ i⟩ ⟨c t, Quotient.mk _ j⟩
        rw [M.mk_eq_mk_of_mk_eq_mk (hc t) (Quotient.sound hij)]
        exact Reachable.refl (Set.mem_univ _)
    | refl p => exact Reachable.refl (Set.mem_univ _)
    | symm p q _ ih => exact ih.symm
    | trans p q r _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  refine connected_iff_forall_reachable.mpr ⟨?_, fun x y _ _ ↦ ?_⟩
  · obtain ⟨v, hv⟩ := M.isTree.connected.nonempty
    exact ⟨⟨⟨v, hv⟩, Quotient.mk _ ⟨0, M.pos⟩⟩, Set.mem_univ _⟩
  · obtain ⟨v, a⟩ := x
    obtain ⟨w, b⟩ := y
    obtain ⟨i, rfl⟩ := Quotient.exists_rep a
    obtain ⟨j, rfl⟩ := Quotient.exists_rep b
    exact key (.inl v, i) (.inl w, j) (M.connectedness _ _)

/-- DV19, Lemma 38 (balancing). For a vertex `A = [v]_k` of `W/∼` and an edge `t` of `T` at `v`,
`|A|` is the sum of the sizes of the classes `[t]_i` incident to `A`. -/
theorem balancing_projection (A : V(M.graph)) (t : E(T))
    (ht : T.Inc t.val (M.projection.vertexMap A).val) :
    M.vertexIndex A = ∑ᶠ (e : E(M.graph)) (_ : M.graph.Inc e.val A.val ∧
      M.projection.edgeMap e = t), M.edgeIndex e := by
  classical
  obtain ⟨⟨v, a⟩, hA⟩ := A
  change T.Inc t.val v.val at ht
  -- the classes of `∼_t` inside `a` are the edges at `A` above `t`; they partition `a`
  set S : Finset (Fin d) := Finset.univ.filter fun i ↦ Quotient.mk (M.vertexRel v) i = a with hS
  set g : Fin d → E(M.graph) := fun i ↦ ⟨⟨t, Quotient.mk _ i⟩, by simp⟩ with hg
  have hiff : ∀ e : E(M.graph), (M.graph.Inc e.val (⟨v, a⟩ : Σ v : V(T), Quotient (M.vertexRel v)) ∧
      M.projection.edgeMap e = t) ↔ e ∈ S.image g := by
    rintro ⟨⟨t', b⟩, he⟩
    rw [Finset.mem_image, graph_inc]
    constructor
    · rintro ⟨⟨-, i, hb, hi⟩, h'⟩
      change t' = t at h'
      subst h'
      exact ⟨i, by simpa [hS] using hi, Subtype.ext (by simp [hg, hb])⟩
    · rintro ⟨i, hi, hgi⟩
      simp only [hg, Subtype.mk.injEq, Sigma.mk.inj_iff] at hgi
      obtain ⟨rfl, hb⟩ := hgi
      refine ⟨⟨ht, i, eq_of_heq hb, by simpa [hS] using hi⟩, rfl⟩
  rw [finsum_cond_eq_sum_of_cond_iff _ (t := S.image g) fun {e} _ ↦ hiff e]
  have hcard : M.vertexIndex ⟨⟨v, a⟩, hA⟩ = S.card := by
    rw [← Set.ncard_coe_finset]
    simp [vertexIndex, hS]
  rw [hcard, Finset.card_eq_sum_card_image g S]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp he
  rw [edgeIndex, ← Set.ncard_coe_finset]
  congr 1
  ext i
  simp only [hS, hg, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
    Set.mem_ofPred_eq, Subtype.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  exact (M.mk_eq_mk_of_mk_eq_mk ht h).trans (by simpa [hS] using hi₀)

instance : Finite V(M.graph) := by
  have := M.finite_vertexSet.to_subtype
  rw [vertexSet_graph]
  infer_instance

instance : Finite E(M.graph) := by
  have := M.finite_edgeSet.to_subtype
  rw [edgeSet_graph]
  infer_instance

/-- The index of the vertex `[v, i]` is the size of the class of `i` under `∼_v`. -/
theorem vertexIndex_mk (v : V(T)) (i : Fin d) (hA : ⟨v, Quotient.mk _ i⟩ ∈ V(M.graph)) :
    M.vertexIndex ⟨⟨v, Quotient.mk _ i⟩, hA⟩ = {j | M.vertexRel v i j}.ncard := by
  simp only [vertexIndex]
  congr 1
  ext j
  exact ⟨fun h ↦ (M.vertexRel v).iseqv.symm (Quotient.exact h), fun h ↦
    Quotient.sound ((M.vertexRel v).iseqv.symm h)⟩

/-- DV19, §3.1: the edges at `[v, i]` are the classes of `∼_t` meeting the class of `i` under
`∼_v`, over the edges `t` at `v`. -/
theorem degree_graph_mk (v : V(T)) (i : Fin d) :
    M.graph.degree ⟨v, Quotient.mk _ i⟩ = ∑ᶠ (t : E(T)) (_ : T.Inc t.val v.val),
      (Quotient.mk (M.edgeRel t) '' {j | M.vertexRel v i j}).ncard := by
  classical
  have := M.finite_edgeSet.fintype
  set Av : Finset (Fin d) := Finset.univ.filter fun j ↦ M.vertexRel v i j with hAv
  have hset : {j | M.vertexRel v i j} = (Av : Set (Fin d)) := by simp [hAv]
  rw [degree_eq_incidenceCount, incidenceCount_def]
  have hF : M.graph.incidenceSet ⟨v, Quotient.mk _ i⟩ =
      ((Finset.univ.filter fun t : E(T) ↦ T.Inc t.val v.val).sigma
        fun t ↦ Av.image (Quotient.mk (M.edgeRel t)) : Set _) := by
    ext ⟨t, b⟩
    simp only [incidenceSet, Set.mem_ofPred_eq, graph_inc, Finset.mem_coe, Finset.mem_sigma,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hAv]
    refine and_congr_right fun _ ↦ ⟨fun ⟨j, h₁, h₂⟩ ↦ ?_, fun ⟨j, h₁, h₂⟩ ↦ ?_⟩
    · exact ⟨j, (M.vertexRel v).iseqv.symm (Quotient.exact h₂), h₁⟩
    · exact ⟨j, h₂, Quotient.sound ((M.vertexRel v).iseqv.symm h₁)⟩
  rw [hF, Set.ncard_coe_finset, Finset.card_sigma, finsum_cond_eq_sum_of_cond_iff _
    (t := Finset.univ.filter fun t : E(T) ↦ T.Inc t.val v.val) (by simp)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [hset, ← Finset.coe_image, Set.ncard_coe_finset]

/-- DV19, Lemma 38 (the RH-condition). The RH-condition of the gluing datum gives
`r_{φ_M}(A) ≥ 0` for every vertex `A` of `W/∼`. -/
theorem rh_projection [T.Loopless] (A : V(M.graph)) :
    0 ≤ ((M.graph.degree A.val : ℤ) - 2) -
      ((T.degree (M.projection.vertexMap A).val : ℤ) - 2) * M.vertexIndex A := by
  obtain ⟨⟨v, a⟩, hA⟩ := A
  obtain ⟨i, rfl⟩ := Quotient.exists_rep a
  change 0 ≤ ((M.graph.degree ⟨v, Quotient.mk _ i⟩ : ℤ) - 2) -
    ((T.degree v.val : ℤ) - 2) * M.vertexIndex ⟨⟨v, Quotient.mk _ i⟩, hA⟩
  rw [M.degree_graph_mk, M.vertexIndex_mk]
  have h := M.rh v i
  rw [mul_comm] at h
  exact sub_nonneg.mpr h

/-- DV19, Lemma 38 ([CD18, Prop. 5]). `φ_M : W/∼ → T`, `[x]_k ↦ x`, with index map
`m([x]_k) = |[x]_k|`, is a DT-morphism. -/
noncomputable def toDTMorphism [T.Loopless] : DTMorphism M.graph T where
  toHom := M.projection
  vertexIndex := M.vertexIndex
  edgeIndex := M.edgeIndex
  vertexIndex_pos := M.vertexIndex_pos
  edgeIndex_pos := M.edgeIndex_pos
  balancing := M.balancing_projection
  rh := M.rh_projection

/-- DV19, §3.1: `r_{φ_M}([v, i]) = ∑_{t ∋ v} k_t - 2 - |A| (val v - 2)`, for `A` the class of `i`
under `∼_v` and `k_t` the number of classes of `∼_t` in `A`. -/
theorem toDTMorphism_r_mk [T.Loopless] (v : V(T)) (i : Fin d)
    (hA : ⟨v, Quotient.mk _ i⟩ ∈ V(M.graph)) :
    M.toDTMorphism.r ⟨⟨v, Quotient.mk _ i⟩, hA⟩ =
      ((∑ᶠ (t : E(T)) (_ : T.Inc t.val v.val),
          (Quotient.mk (M.edgeRel t) '' {j | M.vertexRel v i j}).ncard : ℕ) : ℤ) - 2 -
        ({j | M.vertexRel v i j}.ncard : ℤ) * ((T.degree v.val : ℤ) - 2) := by
  change ((M.graph.degree ⟨v, Quotient.mk _ i⟩ : ℤ) - 2) -
    ((T.degree v.val : ℤ) - 2) * M.vertexIndex ⟨⟨v, Quotient.mk _ i⟩, hA⟩ = _
  rw [M.degree_graph_mk, M.vertexIndex_mk, mul_comm ((T.degree v.val : ℤ) - 2)]

/-- DV19, Lemma 38. `φ_M` has degree `d`. -/
theorem hasDegree_toDTMorphism [T.Loopless] : M.toDTMorphism.HasDegree d := by
  classical
  intro w
  -- the vertices above `w` are the classes of `∼_w`, which partition `[d]`
  set g : Fin d → V(M.graph) := fun i ↦ ⟨⟨w, Quotient.mk _ i⟩, Set.mem_univ _⟩ with hg
  have hiff : ∀ A : V(M.graph), M.toDTMorphism.vertexMap A = w ↔ A ∈ Finset.univ.image g := by
    rintro ⟨⟨w', a⟩, hA⟩
    rw [Finset.mem_image]
    constructor
    · intro h
      change w' = w at h
      subst h
      obtain ⟨i, rfl⟩ := Quotient.exists_rep a
      exact ⟨i, Finset.mem_univ _, rfl⟩
    · rintro ⟨i, -, hgi⟩
      exact (congrArg (fun A : V(M.graph) ↦ A.val.1) hgi).symm
  rw [DTMorphism.degreeAt,
    finsum_cond_eq_sum_of_cond_iff _ (t := Finset.univ.image g) fun {A} _ ↦ hiff A]
  refine Eq.trans ?_ (Finset.card_fin d)
  rw [Finset.card_eq_sum_card_image g Finset.univ]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.mp hA
  change {i | Quotient.mk (M.vertexRel w) i = Quotient.mk _ i₀}.ncard = _
  rw [← Set.ncard_coe_finset]
  congr 1
  ext i
  simp [hg, Subtype.ext_iff]

end GluingDatum

end DV19
