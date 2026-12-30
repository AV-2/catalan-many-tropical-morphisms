/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.Degree
public import DV19.ForMathlib.Graph.Genus
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Relation

/-!
# Gluing datums

DV19, §3.1, Def. 37. "Let `T` be a finite tree, `d` a positive integer, and `∼` an equivalence
relation on `W = T × [d]`. [...] The triple `(T, d, ∼)` is a *gluing datum* when `∼` satisfies:
1. Verticality: if `(x, i) ∼ (x', i')` then `x = x'`. Each `x` in `T` defines a relation `∼_x`
   on `[d]` [...]. By verticality these relations determine `∼`.
2. Refinement: if `v ∈ V(T)` and `t` is incident to `v`, then `∼_t` is a refinement of `∼_v`.
3. Connectedness: for any two classes `[x]_k`, `[x']_{k'}` there is a sequence of classes from one
   to the other, consecutive ones lying over incident elements of `T` and sharing an index `j`.
4. Riemann–Hurwitz: for `v ∈ V(T)` and `i ∈ [d]`, let `A ⊆ [d]` be the class of `i` under `∼_v`,
   `l = val v` and `E(v) = {t_1, …, t_l}`; if `∼_{t_q}` partitions `A` into `k_q` sets, then
   `(k_1 + ⋯ + k_l) - 2 ≥ |A| · (l - 2)`."

By verticality, `∼` is the family of relations `∼_x` (`DV19.GluingDatum.vertexRel`,
`DV19.GluingDatum.edgeRel`), each a Mathlib `Setoid` on `Fin d` (for `[d]`). Connectedness is
stated on the elements of `W`: any two are joined by steps inside a relation `∼_x` and steps
`(v, j)`–`(t, j)` between incident `v` and `t`; a sequence of classes as in the paper gives such
steps and conversely.

The quotient graph `G = W/∼` and the DT-morphism `φ_M : G → T` (DV19, Lemma 38) are defined with
the statements. Pflueger's `brill-noether-graphs` uses a bespoke `SheetPartition`; Mathlib's
`Setoid` and `Finpartition` cover the partitions here.

## Main definitions

* `DV19.GluingStep`: the steps of the connectedness condition.
* `DV19.GluingDatum T d`: a gluing datum with base tree `T` (Def. 37).
-/

@[expose] public section

open Graph

namespace DV19

variable {α β : Type*}

/-- The elementary steps of the connectedness condition of DV19, Def. 37, on
`W = (V(T) ⊕ E(T)) × [d]`: inside a gluing relation `∼_x`, or between `(v, j)` and `(t, j)` for
`v` and `t` incident. -/
def GluingStep (T : Graph α β) {d : ℕ} (vertexRel : V(T) → Setoid (Fin d))
    (edgeRel : E(T) → Setoid (Fin d)) : (V(T) ⊕ E(T)) × Fin d → (V(T) ⊕ E(T)) × Fin d → Prop
  | (.inl v, i), (.inl w, j) => v = w ∧ vertexRel v i j
  | (.inr t, i), (.inr u, j) => t = u ∧ edgeRel t i j
  | (.inl v, i), (.inr t, j) => T.Inc t.val v.val ∧ i = j
  | (.inr t, i), (.inl v, j) => T.Inc t.val v.val ∧ i = j

/-- DV19, Def. 37. A *gluing datum* `(T, d, ∼)`: a finite tree `T`, a positive integer `d`, and,
for each vertex and each edge `x` of `T`, a gluing relation `∼_x` on `[d] = Fin d`, satisfying
refinement, connectedness and the Riemann–Hurwitz condition. -/
structure GluingDatum (T : Graph α β) (d : ℕ) where
  /-- The gluing relation `∼_v` above a vertex `v`. -/
  vertexRel : V(T) → Setoid (Fin d)
  /-- The gluing relation `∼_t` above an edge `t`. -/
  edgeRel : E(T) → Setoid (Fin d)
  isTree : T.IsTree
  finite_vertexSet : V(T).Finite
  finite_edgeSet : E(T).Finite
  pos : 0 < d
  /-- Refinement: `∼_t` refines `∼_v` when `t` is incident to `v`. -/
  refinement : ∀ (v : V(T)) (t : E(T)), T.Inc t.val v.val → edgeRel t ≤ vertexRel v
  /-- Connectedness. -/
  connectedness : ∀ p q, Relation.EqvGen (GluingStep T vertexRel edgeRel) p q
  /-- The Riemann–Hurwitz condition: for the class `A` of `i` under `∼_v`, the numbers `k_t` of
  classes of `∼_t` in `A`, over the edges `t` at `v`, satisfy `∑ k_t - 2 ≥ |A| · (val v - 2)`. -/
  rh : ∀ (v : V(T)) (i : Fin d),
    ((∑ᶠ (t : E(T)) (_ : T.Inc t.val v.val),
        (Quotient.mk (edgeRel t) '' {j | vertexRel v i j}).ncard : ℕ) : ℤ) - 2 ≥
      ({j | vertexRel v i j}.ncard : ℤ) * ((T.degree v.val : ℤ) - 2)

end DV19
