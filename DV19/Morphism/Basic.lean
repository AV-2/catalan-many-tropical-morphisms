/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.Degree
public import DV19.ForMathlib.Graph.Hom
public import DV19.ForMathlib.Graph.Genus
public import Mathlib.Algebra.BigOperators.Finprod
public import DV19.ForMathlib.Graph.Handshake
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Discrete tropical morphisms

DV19, §2.1, Def. 10. Let `G`, `G'` be loopless graphs, `φ : G → G'` a morphism and
`m_φ : G → ℤ_{≥0}` a map (on vertices and edges).
(a) `m_φ` is an *index map* if `φ(e) ∈ V(G')` iff `m_φ(e) = 0`;
(b) `φ` is *harmonic* if for every `A ∈ V(G)` and `e'` incident to `φ(A)`,
    `m_φ(A) = ∑_{e ∈ E(A) ∩ φ⁻¹(e')} m_φ(e)` (the balancing condition);
(c) `φ` is *non-degenerate* if `m_φ(x) ≥ 1` for all `x` in `G`;
(d) `φ` satisfies the *RH-condition* if `r_φ(A) = (val A - 2) - (val φ(A) - 2) · m_φ(A) ≥ 0`;
(e) a *DT-morphism* is a non-degenerate harmonic morphism with index map that satisfies the
    RH-condition.

By (a) and (c) a DT-morphism contracts no edge ("The non-degeneracy condition ensures that no
edge is collapsed", Remark after Def. 10), so it is a homomorphism (`Graph.Hom`) and (a) holds
automatically. `DV19.DTMorphism` is therefore a homomorphism with positive indices satisfying
balancing and RH. Indices are natural numbers; `r_φ` and the change live in `ℤ`.

The degree `deg φ = ∑_{φ(A) = A'} m_φ(A)` is "independent of `A'`" when the target is connected;
we define the count `DTMorphism.degreeAt` at each target vertex and the predicate
`DTMorphism.HasDegree φ d` (the count is `d` at every target vertex), so that no vertex is chosen.

Mathlib and Tau Ceti have no harmonic or tropical morphisms of graphs (`balancing`,
`Riemann-Hurwitz`, `index map`; Tau Ceti's `HarmonicCochain` and `Orientation/Harmonic` are about
harmonic cochains).

## Main definitions

* `DV19.DTMorphism G T`: a DT-morphism from `G` to `T` (Def. 10).
* `DV19.DTMorphism.r`: `r_φ(A)` (Def. 10(d)); `DV19.DTMorphism.change`: `ch(v)` (§3.1).
* `DV19.DTMorphism.degreeAt`, `DV19.DTMorphism.HasDegree`: the degree (§2.1).
-/

@[expose] public section

open Graph

namespace DV19

variable {α β α' β' : Type*}

/-- DV19, Def. 10(e). A *discrete tropical morphism* (DT-morphism) from the loopless graph `G` to
the loopless graph `T`: a homomorphism with an index map `m` on vertices and edges such that
* (c) every index is at least 1;
* (b) balancing: for every vertex `A` and every edge `e'` incident to `φ(A)`,
  `m(A) = ∑_{e ∈ E(A), φ(e) = e'} m(e)`;
* (d) Riemann–Hurwitz: `r_φ(A) = (val A - 2) - (val φ(A) - 2) · m(A) ≥ 0` for every vertex `A`.

Condition (a) holds because a homomorphism contracts no edge. -/
structure DTMorphism (G : Graph α β) (T : Graph α' β') [G.Loopless] [T.Loopless]
    extends G.Hom T where
  /-- The index `m(A)` of a vertex. -/
  vertexIndex : V(G) → ℕ
  /-- The index `m(e)` of an edge. -/
  edgeIndex : E(G) → ℕ
  /-- Def. 10(c), on vertices. -/
  vertexIndex_pos : ∀ A, 0 < vertexIndex A
  /-- Def. 10(c), on edges. -/
  edgeIndex_pos : ∀ e, 0 < edgeIndex e
  /-- Def. 10(b), the balancing condition. -/
  balancing : ∀ (A : V(G)) (e' : E(T)), T.Inc e'.val (vertexMap A).val →
    vertexIndex A = ∑ᶠ (e : E(G)) (_ : G.Inc e.val A.val ∧ edgeMap e = e'), edgeIndex e
  /-- Def. 10(d), the RH-condition. -/
  rh : ∀ A : V(G),
    0 ≤ ((G.degree A.val : ℤ) - 2) - ((T.degree (vertexMap A).val : ℤ) - 2) * vertexIndex A

namespace DTMorphism

variable {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless] (φ : DTMorphism G T)

/-- DV19, Def. 10(d). `r_φ(A) = (val A - 2) - (val φ(A) - 2) · m_φ(A)`, in `ℤ`. -/
noncomputable def r (A : V(G)) : ℤ :=
  ((G.degree A.val : ℤ) - 2) - ((T.degree (φ.vertexMap A).val : ℤ) - 2) * φ.vertexIndex A

theorem r_nonneg (A : V(G)) : 0 ≤ φ.r A :=
  φ.rh A

/-- DV19, §3.1. The *change* at a target vertex `v`: `ch(v) = ∑_{A ∈ φ⁻¹(v)} r_φ(A)`. -/
noncomputable def change (v : V(T)) : ℤ :=
  ∑ᶠ (A : V(G)) (_ : φ.vertexMap A = v), φ.r A

/-- DV19, §2.1. The count `∑_{φ(A) = v} m_φ(A)` at a target vertex `v`; for a connected target it
does not depend on `v`, and it is then the *degree* of `φ`. -/
noncomputable def degreeAt (v : V(T)) : ℕ :=
  ∑ᶠ (A : V(G)) (_ : φ.vertexMap A = v), φ.vertexIndex A

/-- DV19, §2.1. `φ` has *degree* `d`: the count `∑_{φ(A) = v} m_φ(A)` is `d` at every target
vertex `v`. -/
def HasDegree (d : ℕ) : Prop :=
  ∀ v : V(T), φ.degreeAt v = d


open Finset in
open scoped Classical in
/-- Balancing as a `Finset` sum: the indices of the edges at `A` above an edge `e'` at `φ(A)` add
up to `m(A)`. -/
theorem sum_edgeIndex_filter [Fintype E(G)] (A : V(G)) {e' : E(T)}
    (he' : T.Inc e'.val (φ.vertexMap A).val) :
    ∑ e ∈ {e : E(G) | G.Inc e.val A.val ∧ φ.edgeMap e = e'}, φ.edgeIndex e = φ.vertexIndex A := by
  rw [φ.balancing A e' he', finsum_cond_eq_sum_of_cond_iff _
    (t := {e : E(G) | G.Inc e.val A.val ∧ φ.edgeMap e = e'}) (by simp)]

open Finset in
open scoped Classical in
/-- DV19, proof of Lemma 13: the indices of the edges at `A` add up to `val φ(A) · m(A)`. -/
theorem sum_edgeIndex_inc [Fintype E(G)] [Fintype E(T)] (A : V(G)) :
    ∑ e ∈ {e : E(G) | G.Inc e.val A.val}, φ.edgeIndex e =
      #{e' : E(T) | T.Inc e'.val (φ.vertexMap A).val} * φ.vertexIndex A := by
  rw [← sum_fiberwise_of_maps_to (g := φ.edgeMap)
    (t := {e' : E(T) | T.Inc e'.val (φ.vertexMap A).val}) (fun e he ↦ by
      simp only [mem_filter, mem_univ, true_and] at he ⊢
      exact φ.map_inc he), ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun e' he' ↦ ?_
  simp only [mem_filter, mem_univ, true_and] at he'
  rw [← φ.sum_edgeIndex_filter A he', filter_filter]

open Finset in
open scoped Classical in
/-- Above an edge `e'` of `T` with ends `v`, `w`, each edge of `G` has exactly one end above `v`. -/
theorem card_filter_vertexMap_inc [Fintype V(G)] {v w : V(T)} {e' : E(T)}
    (h : T.IsLink e'.val v.val w.val) {e : E(G)} (he : φ.edgeMap e = e') :
    #{A : V(G) | φ.vertexMap A = v ∧ G.Inc e.val A.val} = 1 := by
  obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet e.prop
  have hT := φ.map_isLink (e := e) (x := ⟨x, hxy.left_mem⟩) (y := ⟨y, hxy.right_mem⟩) hxy
  rw [he] at hT
  have hne := hT.ne
  rw [card_eq_one]
  rcases h.inc_left.eq_or_eq_of_isLink hT with hv | hv
  · refine ⟨⟨x, hxy.left_mem⟩, ?_⟩
    ext A
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨fun ⟨hA, hi⟩ ↦ ?_, fun hA ↦ hA ▸ ⟨Subtype.ext hv.symm, hxy.inc_left⟩⟩
    rcases hi.eq_or_eq_of_isLink hxy with h' | h'
    · exact Subtype.ext h'
    · refine absurd ?_ hne
      rw [← hv, ← hA]
      exact congrArg _ (congrArg _ (Subtype.ext h'))
  · refine ⟨⟨y, hxy.right_mem⟩, ?_⟩
    ext A
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨fun ⟨hA, hi⟩ ↦ ?_, fun hA ↦ hA ▸ ⟨Subtype.ext hv.symm, hxy.inc_right⟩⟩
    rcases hi.eq_or_eq_of_isLink hxy with h' | h'
    · refine absurd ?_ hne
      rw [← hv, ← hA]
      exact congrArg _ (congrArg _ (Subtype.ext h'.symm))
    · exact Subtype.ext h'

open Finset in
/-- For an edge `e'` of `T` with ends `v`, `w`, the count at `v` is the sum of the indices of the
edges above `e'` (balancing at each vertex above `v`). -/
theorem degreeAt_eq_finsum_edgeIndex [Finite V(G)] [Finite E(G)] {v w : V(T)} {e' : E(T)}
    (h : T.IsLink e'.val v.val w.val) :
    φ.degreeAt v = ∑ᶠ (e : E(G)) (_ : φ.edgeMap e = e'), φ.edgeIndex e := by
  classical
  have := Fintype.ofFinite V(G)
  have := Fintype.ofFinite E(G)
  rw [degreeAt, finsum_cond_eq_sum_of_cond_iff _ (t := {A : V(G) | φ.vertexMap A = v})
      (by simp), finsum_cond_eq_sum_of_cond_iff _ (t := {e : E(G) | φ.edgeMap e = e'}) (by simp)]
  have step : ∀ A ∈ ({A : V(G) | φ.vertexMap A = v} : Finset V(G)), φ.vertexIndex A =
      ∑ e ∈ {e : E(G) | G.Inc e.val A.val ∧ φ.edgeMap e = e'}, φ.edgeIndex e := by
    intro A hA
    simp only [mem_filter, mem_univ, true_and] at hA
    exact (φ.sum_edgeIndex_filter A (hA ▸ h.inc_left)).symm
  rw [sum_congr rfl step, sum_comm' (t' := {e : E(G) | φ.edgeMap e = e'})
    (s' := fun e ↦ {A : V(G) | φ.vertexMap A = v ∧ G.Inc e.val A.val}) (by
      intro A e
      simp only [mem_filter, mem_univ, true_and]
      tauto)]
  refine sum_congr rfl fun e he ↦ ?_
  simp only [mem_filter, mem_univ, true_and] at he
  rw [sum_const, φ.card_filter_vertexMap_inc h he, one_smul]

/-- DV19, §2.1. For a finite source and a connected target the count does not depend on the
target vertex. -/
theorem degreeAt_eq_degreeAt [Finite V(G)] [Finite E(G)] (hT : T.Connected) (v w : V(T)) :
    φ.degreeAt v = φ.degreeAt w := by
  have key : ∀ (x y : α') (p : T.Walk x y) (hx : x ∈ V(T)) (hy : y ∈ V(T)),
      φ.degreeAt ⟨x, hx⟩ = φ.degreeAt ⟨y, hy⟩ := by
    intro x y p
    induction p with
    | nil => intro _ _; rfl
    | cons e h p ih =>
      intro hx hy
      rw [φ.degreeAt_eq_finsum_edgeIndex (v := ⟨_, hx⟩) (w := ⟨_, h.right_mem⟩)
        (e' := ⟨e, h.edge_mem⟩) h, ← φ.degreeAt_eq_finsum_edgeIndex (v := ⟨_, h.right_mem⟩)
        (w := ⟨_, hx⟩) (e' := ⟨e, h.edge_mem⟩) h.symm]
      exact ih _ hy
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp ((connected_iff_forall_reachable.mp hT).2 v.prop w.prop)
  exact key _ _ p v.prop w.prop

open Finset in
/-- The valency of `A` is at most `val φ(A) · m(A)`: the edges at `A` have index at least 1. -/
theorem degree_le_mul_vertexIndex [Finite E(G)] [Finite E(T)] (A : V(G)) :
    G.degree A.val ≤ T.degree (φ.vertexMap A).val * φ.vertexIndex A := by
  classical
  have := Fintype.ofFinite E(G)
  have := Fintype.ofFinite E(T)
  rw [degree_eq_incidenceCount, degree_eq_incidenceCount, incidenceCount_eq_card_filter,
    incidenceCount_eq_card_filter, ← φ.sum_edgeIndex_inc]
  have h := Finset.card_nsmul_le_sum ({e : E(G) | G.Inc e.val A.val} : Finset E(G))
    φ.edgeIndex 1 fun e _ ↦ φ.edgeIndex_pos e
  simpa using h

/-- An edge at `A` has index at most `m(A)` (balancing over its image). -/
theorem edgeIndex_le_vertexIndex [Finite E(G)] {A : V(G)} {e : E(G)} (h : G.Inc e.val A.val) :
    φ.edgeIndex e ≤ φ.vertexIndex A := by
  classical
  have := Fintype.ofFinite E(G)
  rw [← φ.sum_edgeIndex_filter A (φ.map_inc h)]
  exact Finset.single_le_sum (f := φ.edgeIndex) (fun _ _ ↦ Nat.zero_le _)
    (by simp [h])

/-- DV19, Lemma 13 (formula for `r_φ`).
`r_φ(A) = 2(m_φ(A) - 1) - ∑_{e ∈ E(A)} (m_φ(e) - 1)`. -/
theorem r_eq [Finite E(G)] [Finite E(T)] (A : V(G)) :
    φ.r A = 2 * ((φ.vertexIndex A : ℤ) - 1) -
      ∑ᶠ (e : E(G)) (_ : G.Inc e.val A.val), ((φ.edgeIndex e : ℤ) - 1) := by
  classical
  have := Fintype.ofFinite E(G)
  have := Fintype.ofFinite E(T)
  rw [finsum_cond_eq_sum_of_cond_iff _ (t := {e : E(G) | G.Inc e.val A.val}) (by simp),
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_sum,
    sum_edgeIndex_inc, ← incidenceCount_eq_card_filter, ← degree_eq_incidenceCount,
    ← incidenceCount_eq_card_filter, ← degree_eq_incidenceCount, r]
  push_cast
  ring

/-- DV19, Lemma 15 (Riemann–Hurwitz formula).
`2g(G) - 2 = deg φ · (2g(G') - 2) + ∑_{A ∈ V(G)} r_φ(A)`. -/
theorem riemann_hurwitz [Finite V(G)] [Finite E(G)] [Finite V(T)] [Finite E(T)] {d : ℕ}
    (hd : φ.HasDegree d) :
    2 * G.genus - 2 = d * (2 * T.genus - 2) + ∑ᶠ A : V(G), φ.r A := by
  classical
  have := Fintype.ofFinite V(G)
  have := Fintype.ofFinite E(G)
  have := Fintype.ofFinite V(T)
  have := Fintype.ofFinite E(T)
  have h2 : ∑ A : V(G), ((G.degree A.val : ℤ) - 2) =
      2 * Fintype.card E(G) - 2 * Fintype.card V(G) := by
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, G.sum_degree_eq_two_mul_card_edgeSet]
    simp [mul_comm]
  have h3 : ∑ A : V(G), ((T.degree (φ.vertexMap A).val : ℤ) - 2) * φ.vertexIndex A =
      ∑ v : V(T), ((T.degree v.val : ℤ) - 2) * d := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := φ.vertexMap) fun _ _ ↦ Finset.mem_univ _]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_congr rfl fun A hA ↦ by rw [(Finset.mem_filter.mp hA).2], ← Finset.mul_sum,
      ← Nat.cast_sum, ← hd v, degreeAt, finsum_cond_eq_sum_of_cond_iff _
        (t := {A : V(G) | φ.vertexMap A = v}) (by simp)]
  have h4 : ∑ v : V(T), ((T.degree v.val : ℤ) - 2) * d =
      (2 * Fintype.card E(T) - 2 * Fintype.card V(T)) * d := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Nat.cast_sum,
      T.sum_degree_eq_two_mul_card_edgeSet]
    simp [mul_comm]
  rw [finsum_eq_sum_of_fintype]
  simp only [r]
  rw [Finset.sum_sub_distrib, h2, h3, h4, genus_def, genus_def]
  simp only [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  ring

end DTMorphism

end DV19
