/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Gluing.Quotient
public import DV19.Morphism.Local
public import DV19.ForMathlib.Graph.Contract
public import DV19.ForMathlib.Setoid
public import DV19.Background.DanglingIso
import Mathlib.Tactic.LinearCombination

/-!
# Limits of gluing datums

DV19, §5.1. Def. 63: "The *limit* of `M` by contracting `t` is the gluing datum
`M₀ = (T₀, d, ∼₀)`: `T₀` is obtained by contracting `t` in `T`, the ends `u`, `v` of `t` get
identified with a vertex `w₀`; `∼_{0,w₀}` equals the finest common coarsening of `∼_u` and `∼_v`,
and `∼_{0,x}` equals `∼_x` for `x ≠ w₀`." In the lattice of setoids the finest common coarsening is
the supremum `∼_u ⊔ ∼_v`; we write `∼_{0,x}` as the supremum of the `∼_y` over the vertices `y` of
`T` that contract to `x`, one or two of them.

`M₀` satisfies the RH-condition when contracting the edges above `t` keeps the genus of `G` (the
paper proves RH through Prop. 64, which assumes this), and may fail it otherwise. So the limit is
a relation, `DV19.GluingDatum.IsLimit M₀ M t`, between `M` and a gluing datum `M₀` on `T / t`,
and its existence is a theorem under that assumption.

The paper's condition `g(H(M)) = g(H(M₀))` is stated here as `g(G₀) = g(G)` for the graphs `G`,
`G₀` of `M`, `M₀`: for connected graphs of genus at least 2 the two agree
(`DV19.genus_combinatorialType`), and the graph form avoids the degenerate combinatorial types of
genus 0 and 1.

"A class `[x, i]` of `G` contracts to `[x₀, j]` of `G₀` if and only if `[x, i] ⊆ [x₀, j]` and `x`
contracts to `x₀`" (L2420): `DV19.GluingDatum.ContractsTo`.

## Main definitions

* `DV19.GluingDatum.IsLimit` (Def. 63), `DV19.GluingDatum.ContractsTo`.

## Main statements

* `DV19.GluingDatum.exists_isLimit` (Def. 63 and the text after it).
* `DV19.GluingDatum.IsLimit.r_eq_finsum`, `.change_eq_add` (Prop. 64).
* `DV19.GluingDatum.IsLimit.isDanglingVertex_iff` (Lemma 65), `.danglingNoGlue` (Lemma 66),
  `.class_eq_iUnion` (Lemma 67).
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type*} {T : Graph α β} {d : ℕ}

/-- DV19, Def. 63. `M₀` is the *limit of `M` at `t`*: a gluing datum on `T / t` whose relation over
a vertex `x` is the finest common coarsening of the relations over the vertices of `T` that
contract to `x` (`∼_u ⊔ ∼_v` over `w₀`, and `∼_y` over the other vertices), and whose relation
over an edge is that of `M`. -/
structure IsLimit {t : E(T)} (M₀ : GluingDatum (T.contract {t.val}) d) (M : GluingDatum T d) :
    Prop where
  vertexRel_eq : ∀ x : V(T.contract {t.val}),
    M₀.vertexRel x = ⨆ (y : V(T)) (_ : contractVertex {t.val} y = x), M.vertexRel y
  edgeRel_eq : ∀ e : E(T.contract {t.val}), M₀.edgeRel e = M.edgeRel (ofContractEdge e)

/-- DV19, §5.1, L2420. The vertex `A = [x, i]` of `G` *contracts to* the vertex `A₀ = [x₀, j]` of
`G₀`: `x` contracts to `x₀` and `[x, i] ⊆ [x₀, j]`. -/
def ContractsTo {t : E(T)} (M₀ : GluingDatum (T.contract {t.val}) d) (M : GluingDatum T d)
    (A : V(M.graph)) (A₀ : V(M₀.graph)) : Prop :=
  contractVertex {t.val} A.val.1 = A₀.val.1 ∧
    ∀ i, Quotient.mk _ i = A.val.2 → Quotient.mk _ i = A₀.val.2

variable [T.Loopless]

/-- The edges of `G` above the edge `t` of `T`. -/
def edgesAbove (M : GluingDatum T d) (t : E(T)) : Set (Σ t : E(T), Quotient (M.edgeRel t)) :=
  {e | e.1 = t}

/-! ### The vertices over `w₀`

Contracting the edges of `G = W/∼` above the edge `t = uv` of `T` identifies `[u, i]` exactly with
the vertices `[u, j]` and `[v, j]` for `j` in the class of `i` under `∼_u ⊔ ∼_v`.
-/

/-- The vertices of `G` above `u` or `v` whose class meets the class of `i` under `∼_u ⊔ ∼_v` (it
is then contained in it). -/
def Above (M : GluingDatum T d) (u v : V(T)) (i : Fin d) :
    Set (Σ y : V(T), Quotient (M.vertexRel y)) :=
  {X | (X.1 = u ∨ X.1 = v) ∧ ∃ j, Quotient.mk _ j = X.2 ∧ (M.vertexRel u ⊔ M.vertexRel v) i j}

omit [T.Loopless] in
/-- A vertex `[u, k]` or `[v, k]` lies in `Above M u v i` exactly when `k ∼ i` under `∼_u ⊔ ∼_v`. -/
theorem mem_above_iff (M : GluingDatum T d) {u v : V(T)} {i k : Fin d}
    {Z : Σ y : V(T), Quotient (M.vertexRel y)} (hZ : Z.1 = u ∨ Z.1 = v)
    (hk : Quotient.mk _ k = Z.2) : Z ∈ M.Above u v i ↔ (M.vertexRel u ⊔ M.vertexRel v) i k := by
  refine ⟨fun ⟨_, j, hj, hij⟩ ↦ ?_, fun h ↦ ⟨hZ, k, hk, h⟩⟩
  have hjk : M.vertexRel Z.1 j k := Quotient.exact (hj.trans hk.symm)
  have hjk' : (M.vertexRel u ⊔ M.vertexRel v) j k := by
    rcases hZ with hZ | hZ <;> rw [hZ] at hjk
    · exact Setoid.le_def.mp le_sup_left hjk
    · exact Setoid.le_def.mp le_sup_right hjk
  exact (M.vertexRel u ⊔ M.vertexRel v).iseqv.trans hij hjk'

omit [T.Loopless] in
/-- Contracting the edges above `t = uv`: `[u, i]` is identified exactly with the vertices of
`Above M u v i`. -/
theorem mk_eq_mk_iff_mem_above (M : GluingDatum T d) {t : E(T)} {u v : V(T)}
    (huv : T.IsLink t.val u.val v.val) {i : Fin d} {X : Σ y : V(T), Quotient (M.vertexRel y)} :
    Quot.mk (M.graph.ContractLink (M.edgesAbove t)) X = Quot.mk _ ⟨u, Quotient.mk _ i⟩ ↔
      X ∈ M.Above u v i := by
  have hl : ∀ a : Fin d, Quot.mk (M.graph.ContractLink (M.edgesAbove t)) ⟨u, Quotient.mk _ a⟩ =
      Quot.mk _ ⟨v, Quotient.mk _ a⟩ := fun a ↦ Quot.sound ⟨⟨t, Quotient.mk _ a⟩, rfl,
    M.isLink_mk huv a⟩
  have hsup : ∀ {a b : Fin d}, (M.vertexRel u ⊔ M.vertexRel v) a b ↔
      Relation.EqvGen (fun x y ↦ M.vertexRel u x y ∨ M.vertexRel v x y) a b := by
    intro a b
    rw [Setoid.sup_eq_eqvGen]
    rfl
  constructor
  · intro hX
    -- membership in `Above` is invariant under the identifications
    have key : ∀ Y Z, Relation.EqvGen (M.graph.ContractLink (M.edgesAbove t)) Y Z →
        (Y ∈ M.Above u v i ↔ Z ∈ M.Above u v i) := by
      intro Y Z hYZ
      induction hYZ with
      | rel Y Z h =>
        obtain ⟨e, he, hl⟩ := h
        obtain ⟨hT, k, -, hkY, hkZ⟩ := M.graph_isLink.mp hl
        change e.1 = t at he
        rw [he] at hT
        have hY : Y.1 = u ∨ Y.1 = v := by
          rcases hT.left_eq_or_eq huv with h | h
          · exact .inl (Subtype.ext h)
          · exact .inr (Subtype.ext h)
        have hZ : Z.1 = u ∨ Z.1 = v := by
          rcases hT.right_eq_or_eq huv with h | h
          · exact .inl (Subtype.ext h)
          · exact .inr (Subtype.ext h)
        exact (M.mem_above_iff hY hkY).trans (M.mem_above_iff hZ hkZ).symm
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact (key _ _ (Quot.eqvGen_exact hX)).mpr
      ⟨.inl rfl, i, rfl, (M.vertexRel u ⊔ M.vertexRel v).iseqv.refl i⟩
  · rintro ⟨hX1, j, hj, hij⟩
    have hu : ∀ a b, Relation.EqvGen (fun x y ↦ M.vertexRel u x y ∨ M.vertexRel v x y) a b →
        Quot.mk (M.graph.ContractLink (M.edgesAbove t)) ⟨u, Quotient.mk _ a⟩ =
          Quot.mk _ ⟨u, Quotient.mk _ b⟩ := by
      intro a b hab
      induction hab with
      | rel a b h =>
        rcases h with h | h
        · rw [Quotient.sound h]
        · rw [hl a, hl b, Quotient.sound h]
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    obtain ⟨y, c⟩ := X
    change y = u ∨ y = v at hX1
    change Quotient.mk _ j = c at hj
    subst hj
    rcases hX1 with rfl | rfl
    · exact (hu i j (hsup.mp hij)).symm
    · exact (hl j).symm.trans (hu i j (hsup.mp hij)).symm

/-- DV19, §5.1, the count behind Prop. 64. If contracting the edges above `t = uv` keeps the genus,
then for each class `A₀` of `∼_u ⊔ ∼_v`, the classes of `∼_u` and of `∼_v` in `A₀`, joined by the
classes of `∼_t` in `A₀`, form a tree: `p + q = s + 1`. -/
theorem ncard_add_ncard_eq (M : GluingDatum T d) {t : E(T)} {u v : V(T)}
    (huv : T.IsLink t.val u.val v.val)
    (hg : (M.graph.contract (M.edgesAbove t)).genus = M.graph.genus) (i : Fin d) :
    (Quotient.mk (M.vertexRel u) '' {j | (M.vertexRel u ⊔ M.vertexRel v) i j}).ncard +
      (Quotient.mk (M.vertexRel v) '' {j | (M.vertexRel u ⊔ M.vertexRel v) i j}).ncard =
    (Quotient.mk (M.edgeRel t) '' {j | (M.vertexRel u ⊔ M.vertexRel v) i j}).ncard + 1 := by
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have : Finite E(T) := M.finite_edgeSet.to_subtype
  have huv' : u ≠ v := fun h ↦ huv.ne (congrArg Subtype.val h)
  have h := M.graph.ncard_fiber_eq hg (Y := Quot.mk _ ⟨u, Quotient.mk _ i⟩)
    ⟨_, Set.mem_univ _, rfl⟩
  -- the vertices over `[u, i]`
  have hV : {X | X ∈ V(M.graph) ∧ Quot.mk (M.graph.ContractLink (M.edgesAbove t)) X =
      Quot.mk _ ⟨u, Quotient.mk _ i⟩} =
      Sigma.mk u '' (Quotient.mk (M.vertexRel u) '' {j | (M.vertexRel u ⊔ M.vertexRel v) i j}) ∪
      Sigma.mk v '' (Quotient.mk (M.vertexRel v) '' {j | (M.vertexRel u ⊔ M.vertexRel v) i j}) := by
    ext ⟨y, c⟩
    simp only [vertexSet_graph, Set.mem_univ, true_and, Set.mem_ofPred_eq,
      M.mk_eq_mk_iff_mem_above huv]
    constructor
    · rintro ⟨hy, j, hj, hij⟩
      change y = u ∨ y = v at hy
      change Quotient.mk _ j = c at hj
      subst hj
      rcases hy with rfl | rfl
      · exact .inl ⟨_, ⟨j, hij, rfl⟩, rfl⟩
      · exact .inr ⟨_, ⟨j, hij, rfl⟩, rfl⟩
    · rintro (⟨_, ⟨j, hij, rfl⟩, hc⟩ | ⟨_, ⟨j, hij, rfl⟩, hc⟩) <;>
        obtain ⟨rfl, hc⟩ := Sigma.mk.inj_iff.mp hc
      · exact ⟨.inl rfl, j, eq_of_heq hc, hij⟩
      · exact ⟨.inr rfl, j, eq_of_heq hc, hij⟩
  -- the edges of `G` above `t` over `[u, i]`
  have hE : {e | e ∈ M.edgesAbove t ∧ ∃ x y, M.graph.IsLink e x y ∧
      Quot.mk (M.graph.ContractLink (M.edgesAbove t)) x = Quot.mk _ ⟨u, Quotient.mk _ i⟩} =
      Sigma.mk t '' (Quotient.mk (M.edgeRel t) '' {j | (M.vertexRel u ⊔ M.vertexRel v) i j}) := by
    ext ⟨t', c⟩
    constructor
    · rintro ⟨ht, x, y, hl, hx⟩
      change t' = t at ht
      subst ht
      obtain ⟨hT, k, hkc, hkx, -⟩ := M.graph_isLink.mp hl
      have hx1 : x.1 = u ∨ x.1 = v := by
        rcases hT.left_eq_or_eq huv with h | h
        · exact .inl (Subtype.ext h)
        · exact .inr (Subtype.ext h)
      have hik := (M.mem_above_iff hx1 hkx).mp ((M.mk_eq_mk_iff_mem_above huv).mp hx)
      exact ⟨_, ⟨k, hik, rfl⟩, congrArg (Sigma.mk t') hkc⟩
    · rintro ⟨_, ⟨k, hik, rfl⟩, hc⟩
      obtain ⟨rfl, hc⟩ := Sigma.mk.inj_iff.mp hc
      obtain rfl := eq_of_heq hc
      exact ⟨rfl, _, _, M.isLink_mk huv k,
        (M.mk_eq_mk_iff_mem_above huv).mpr ⟨.inl rfl, k, rfl, hik⟩⟩
  rw [hV, hE, Set.ncard_union_eq, Set.ncard_image_of_injective _ sigma_mk_injective,
    Set.ncard_image_of_injective _ sigma_mk_injective,
    Set.ncard_image_of_injective _ sigma_mk_injective] at h
  · exact h
  · refine Set.disjoint_left.mpr fun X hu hv ↦ huv' ?_
    obtain ⟨_, -, rfl⟩ := hu
    obtain ⟨_, -, hX⟩ := hv
    exact (congrArg Sigma.fst hX).symm

/-! ### The Riemann–Hurwitz condition of the limit

The RH-condition of `M₀` over `w₀` comes from that of `M` over `u` and `v` and the tree count:
the defect of `M₀` at a class `A₀` of `∼_u ⊔ ∼_v` is the sum of the defects of `M` at the classes
of `∼_u` and `∼_v` in `A₀` (`DV19.GluingDatum.rh_limit`).
-/

/-- The RH defect of `M` at a class `B` of `∼_u`: `∑_{t' ∋ u} k_{t'}(B) - 2 - |B| (val u - 2)`,
where `k_{t'}(B)` is the number of classes of `∼_{t'}` in `B`. It is `r_{φ_M}` of the vertex
`[u, B]` (`DV19.GluingDatum.rh_projection`), and nonnegative by the RH-condition. -/
noncomputable def rhDefect (M : GluingDatum T d) (u : V(T)) (B : Quotient (M.vertexRel u)) : ℤ :=
  ((∑ᶠ (e : E(T)) (_ : T.Inc e.val u.val),
      (Quotient.mk (M.edgeRel e) '' {j | Quotient.mk (M.vertexRel u) j = B}).ncard : ℕ) : ℤ) - 2 -
    ({j | Quotient.mk (M.vertexRel u) j = B}.ncard : ℤ) * ((T.degree u.val : ℤ) - 2)

omit [T.Loopless] in
theorem rhDefect_nonneg (M : GluingDatum T d) (u : V(T)) (B : Quotient (M.vertexRel u)) :
    0 ≤ M.rhDefect u B := by
  obtain ⟨i', rfl⟩ := Quotient.exists_rep B
  have hset :
      {j | Quotient.mk (M.vertexRel u) j = Quotient.mk _ i'} = {j | M.vertexRel u i' j} := by
    ext j
    exact ⟨fun h ↦ (M.vertexRel u).iseqv.symm (Quotient.exact h),
      fun h ↦ Quotient.sound ((M.vertexRel u).iseqv.symm h)⟩
  have := M.rh u i'
  rw [rhDefect, hset]
  omega

/-- The RH defect of `M` at a class `B` of `∼_u` is `r_{φ_M}` of the vertex `[u, B]`. -/
theorem rhDefect_eq_r (M : GluingDatum T d) (u : V(T)) (B : Quotient (M.vertexRel u)) :
    M.rhDefect u B = M.toDTMorphism.r ⟨⟨u, B⟩, M.mem_vertexSet_graph _⟩ := by
  obtain ⟨i, rfl⟩ := Quotient.exists_rep B
  rw [M.toDTMorphism_r_mk, rhDefect, Setoid.setOf_mk_eq_mk]

omit [T.Loopless] in
/-- At a vertex `u` of `T`, for a union `A` of classes of `∼_u`, the sum over the edges at `u` of
the number of their classes in `A` is the sum, over the classes `B` of `∼_u` in `A`, of
`rhDefect u B + 2 + |B| (val u - 2)`. -/
theorem finsum_inc_ncard_image (M : GluingDatum T d) (u : V(T)) {A : Set (Fin d)}
    (hA : ∀ i ∈ A, ∀ j, M.vertexRel u i j → j ∈ A) :
    ((∑ᶠ (e : E(T)) (_ : T.Inc e.val u.val), (Quotient.mk (M.edgeRel e) '' A).ncard : ℕ) : ℤ) =
      ∑ B ∈ (Set.toFinite (Quotient.mk (M.vertexRel u) '' A)).toFinset,
        (M.rhDefect u B + 2 +
          ({j | Quotient.mk (M.vertexRel u) j = B}.ncard : ℤ) * ((T.degree u.val : ℤ) - 2)) := by
  classical
  have := M.finite_edgeSet.fintype
  have hc : ∀ F : E(T) → ℕ, ∑ᶠ (e : E(T)) (_ : T.Inc e.val u.val), F e =
      ∑ e ∈ Finset.univ.filter fun e : E(T) ↦ T.Inc e.val u.val, F e :=
    fun F ↦ finsum_cond_eq_sum_of_cond_iff F fun {x} _ ↦ by simp
  have hB : ∀ B, M.rhDefect u B + 2 +
      ({j | Quotient.mk (M.vertexRel u) j = B}.ncard : ℤ) * ((T.degree u.val : ℤ) - 2) =
      ((∑ᶠ (e : E(T)) (_ : T.Inc e.val u.val),
        (Quotient.mk (M.edgeRel e) '' {j | Quotient.mk (M.vertexRel u) j = B}).ncard : ℕ) : ℤ) :=
    fun B ↦ by rw [rhDefect]; omega
  rw [Finset.sum_congr rfl fun B _ ↦ hB B, ← Nat.cast_sum]
  congr 1
  rw [hc, Finset.sum_congr rfl fun e he ↦ Setoid.ncard_image_eq_sum_ncard_image
    (M.refinement u e (Finset.mem_filter.mp he).2) hA, Finset.sum_comm]
  exact Finset.sum_congr rfl fun B _ ↦ (hc _).symm

/-- DV19, §5.1: the edges of `T / t` at `w₀` are the edges of `T` at `u` or `v` other than `t`. So
a sum over them, plus twice the term of `t`, is the sum over the edges at `u` and at `v`. -/
theorem finsum_inc_contractVertex_add (hT : T.IsForest) [Finite E(T)] {t : E(T)} {u v : V(T)}
    (huv : T.IsLink t.val u.val v.val) (f : E(T) → ℕ) :
    (∑ᶠ (e : E(T.contract {t.val}))
        (_ : (T.contract {t.val}).Inc e.val (contractVertex {t.val} u).val), f (ofContractEdge e)) +
      2 * f t = (∑ᶠ (e : E(T)) (_ : T.Inc e.val u.val), f e) +
        ∑ᶠ (e : E(T)) (_ : T.Inc e.val v.val), f e := by
  have huv' : u.val ≠ v.val := huv.ne
  have h1 : ∀ {w : V(T)}, T.Inc t.val w.val →
      ∑ᶠ (e : E(T)) (_ : T.Inc e.val w.val), f e =
        f t + ∑ᶠ e ∈ {e : E(T) | T.Inc e.val w.val} \ {t}, f e := by
    intro w hw
    change ∑ᶠ e ∈ {e : E(T) | T.Inc e.val w.val}, f e = _
    rw [← finsum_mem_insert f (by simp) (Set.toFinite _), Set.insert_sdiff_singleton,
      Set.insert_eq_of_mem (show t ∈ {e : E(T) | T.Inc e.val w.val} from hw)]
  have h2 : ∑ᶠ (e : E(T.contract {t.val}))
      (_ : (T.contract {t.val}).Inc e.val (contractVertex {t.val} u).val), f (ofContractEdge e) =
      ∑ᶠ e ∈ ({e : E(T) | T.Inc e.val u.val} \ {t}) ∪ ({e : E(T) | T.Inc e.val v.val} \ {t}),
        f e := by
    change ∑ᶠ e ∈ {e : E(T.contract {t.val}) |
      (T.contract {t.val}).Inc e.val (contractVertex {t.val} u).val}, f (ofContractEdge e) = _
    refine finsum_mem_eq_of_bijOn ofContractEdge ⟨?_, ?_, ?_⟩ fun _ _ ↦ rfl
    · rintro e ⟨z, ⟨a, b, hab, ha, -⟩, het⟩
      have hne : ofContractEdge e ≠ t := fun h ↦ het (congrArg Subtype.val h)
      rcases (Graph.mk_eq_mk_iff_of_isLink huv).mp ha with rfl | rfl
      · exact .inl ⟨hab.inc_left, hne⟩
      · exact .inr ⟨hab.inc_left, hne⟩
    · intro e _ e' _ h
      have h' := congrArg Subtype.val h
      exact Subtype.ext h'
    · rintro e (⟨⟨z, hz⟩, hne⟩ | ⟨⟨z, hz⟩, hne⟩)
      · have hne' : e.val ∉ ({t.val} : Set β) := fun h ↦ hne (Subtype.ext h)
        exact ⟨⟨e.val, e.prop, hne'⟩, ⟨Quot.mk _ z, ⟨u.val, z, hz, rfl, rfl⟩, hne'⟩, rfl⟩
      · have hne' : e.val ∉ ({t.val} : Set β) := fun h ↦ hne (Subtype.ext h)
        exact ⟨⟨e.val, e.prop, hne'⟩,
          ⟨Quot.mk _ z, ⟨v.val, z, hz, Quot.sound ⟨t.val, rfl, huv.symm⟩, rfl⟩, hne'⟩, rfl⟩
  have hdisj : Disjoint ({e : E(T) | T.Inc e.val u.val} \ {t})
      ({e : E(T) | T.Inc e.val v.val} \ {t}) := by
    refine Set.disjoint_left.mpr fun e ⟨⟨z, hz⟩, hne⟩ ⟨hv, _⟩ ↦ hne ?_
    rcases (show T.Inc e.val v.val from hv).eq_or_eq_of_isLink hz with h | h
    · exact absurd h.symm huv'
    · subst h
      exact Subtype.ext (hT.eq_of_isLink huv hz)
  rw [h2, finsum_mem_union hdisj (Set.toFinite _) (Set.toFinite _), h1 huv.inc_left,
    h1 huv.inc_right]
  omega

omit [T.Loopless] in
/-- Away from `t`, the edges of `T / t` at a vertex `y` are those of `T` at `y`. -/
theorem finsum_inc_contractVertex_of_ne {t : E(T)} {u v y : V(T)}
    (huv : T.IsLink t.val u.val v.val) (hyu : y ≠ u) (hyv : y ≠ v) (f : E(T) → ℕ) :
    ∑ᶠ (e : E(T.contract {t.val}))
        (_ : (T.contract {t.val}).Inc e.val (contractVertex {t.val} y).val), f (ofContractEdge e) =
      ∑ᶠ (e : E(T)) (_ : T.Inc e.val y.val), f e := by
  change ∑ᶠ e ∈ {e : E(T.contract {t.val}) |
    (T.contract {t.val}).Inc e.val (contractVertex {t.val} y).val}, f (ofContractEdge e) =
      ∑ᶠ e ∈ {e : E(T) | T.Inc e.val y.val}, f e
  refine finsum_mem_eq_of_bijOn ofContractEdge ⟨?_, ?_, ?_⟩ fun _ _ ↦ rfl
  · rintro e ⟨z, ⟨a, b, hab, ha, -⟩, -⟩
    have : a = y.val := by
      rcases (Graph.mk_eq_mk_iff_of_isLink' huv).mp ha with h | ⟨-, h⟩
      · exact h
      · rcases h with h | h
        exacts [absurd (Subtype.ext h) hyu, absurd (Subtype.ext h) hyv]
    subst this
    exact hab.inc_left
  · intro e _ e' _ h
    have h' := congrArg Subtype.val h
    exact Subtype.ext h'
  · rintro e ⟨z, hz⟩
    have hne : e.val ∉ ({t.val} : Set β) := by
      intro h
      rw [Set.mem_singleton_iff] at h
      rw [h] at hz
      rcases hz.left_eq_or_eq huv with h' | h'
      exacts [hyu (Subtype.ext h'), hyv (Subtype.ext h')]
    exact ⟨⟨e.val, e.prop, hne⟩, ⟨Quot.mk _ z, ⟨y.val, z, hz, rfl, rfl⟩, hne⟩, rfl⟩

/-- DV19, §5.1, Prop. 64 in the raw form of the RH-condition. If contracting the edges above
`t = uv` keeps the genus, the RH defect of the limit at the class `A₀` of `i` under `∼_u ⊔ ∼_v`,
over `w₀`, is the sum of the RH defects of `M` at the classes of `∼_u` and `∼_v` in `A₀`. -/
theorem rh_limit (M : GluingDatum T d) {t : E(T)} {u v : V(T)} (huv : T.IsLink t.val u.val v.val)
    (hg : (M.graph.contract (M.edgesAbove t)).genus = M.graph.genus) (i : Fin d) :
    ((∑ᶠ (e : E(T.contract {t.val}))
        (_ : (T.contract {t.val}).Inc e.val (contractVertex {t.val} u).val),
        (Quotient.mk (M.edgeRel (ofContractEdge e)) ''
          {j | (M.vertexRel u ⊔ M.vertexRel v) i j}).ncard : ℕ) : ℤ) - 2 -
      ({j | (M.vertexRel u ⊔ M.vertexRel v) i j}.ncard : ℤ) *
        (((T.contract {t.val}).degree (contractVertex {t.val} u).val : ℤ) - 2) =
      ∑ B ∈ (Set.toFinite (Quotient.mk (M.vertexRel u) ''
          {j | (M.vertexRel u ⊔ M.vertexRel v) i j})).toFinset, M.rhDefect u B +
        ∑ C ∈ (Set.toFinite (Quotient.mk (M.vertexRel v) ''
          {j | (M.vertexRel u ⊔ M.vertexRel v) i j})).toFinset, M.rhDefect v C := by
  have : Finite E(T) := M.finite_edgeSet.to_subtype
  set A₀ := {j | (M.vertexRel u ⊔ M.vertexRel v) i j} with hA₀
  have hsat : ∀ {w : V(T)}, M.vertexRel w ≤ M.vertexRel u ⊔ M.vertexRel v →
      ∀ a ∈ A₀, ∀ j, M.vertexRel w a j → j ∈ A₀ :=
    fun hw a ha j h ↦ (M.vertexRel u ⊔ M.vertexRel v).iseqv.trans ha (Setoid.le_def.mp hw h)
  -- the sizes of the classes in `A₀` add up to `|A₀|`
  have hcls : ∀ {w : V(T)}, M.vertexRel w ≤ M.vertexRel u ⊔ M.vertexRel v →
      (A₀.ncard : ℤ) = ∑ B ∈ (Set.toFinite (Quotient.mk (M.vertexRel w) '' A₀)).toFinset,
        ({j | Quotient.mk (M.vertexRel w) j = B}.ncard : ℤ) := by
    intro w hw
    rw [Setoid.ncard_eq_sum_ncard_class (M.vertexRel w) (A := A₀), Nat.cast_sum]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    obtain ⟨a, ha, rfl⟩ := (Set.toFinite _).mem_toFinset.mp hB
    congr 2
    exact Set.inter_eq_right.mpr fun j hj ↦
      hsat hw a ha j (Quotient.exact hj.symm)
  have hsplit := finsum_inc_contractVertex_add M.isTree.isForest huv
    (fun e ↦ (Quotient.mk (M.edgeRel e) '' A₀).ncard)
  have hU := M.finsum_inc_ncard_image u (hsat le_sup_left)
  have hV := M.finsum_inc_ncard_image v (hsat le_sup_right)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_mul,
    ← hcls le_sup_left, ← Set.ncard_eq_toFinset_card _ (Set.toFinite _)] at hU
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_mul,
    ← hcls le_sup_right, ← Set.ncard_eq_toFinset_card _ (Set.toFinite _)] at hV
  have hcount := M.ncard_add_ncard_eq huv hg i
  have hdeg := degree_contract_singleton huv huv.ne
  have hsplitZ : ((∑ᶠ (e : E(T.contract {t.val}))
      (_ : (T.contract {t.val}).Inc e.val (contractVertex {t.val} u).val),
        (Quotient.mk (M.edgeRel (ofContractEdge e)) '' A₀).ncard : ℕ) : ℤ) +
      2 * ((Quotient.mk (M.edgeRel t) '' A₀).ncard : ℤ) =
      ((∑ᶠ (e : E(T)) (_ : T.Inc e.val u.val), (Quotient.mk (M.edgeRel e) '' A₀).ncard : ℕ) : ℤ) +
      ((∑ᶠ (e : E(T)) (_ : T.Inc e.val v.val), (Quotient.mk (M.edgeRel e) '' A₀).ncard : ℕ) :
        ℤ) := by
    exact_mod_cast hsplit
  have hcountZ : ((Quotient.mk (M.vertexRel u) '' A₀).ncard : ℤ) +
      (Quotient.mk (M.vertexRel v) '' A₀).ncard = (Quotient.mk (M.edgeRel t) '' A₀).ncard + 1 := by
    rw [← hA₀] at hcount
    exact_mod_cast hcount
  have hdegZ : ((T.contract {t.val}).degree (contractVertex {t.val} u).val : ℤ) + 2 =
      T.degree u.val + T.degree v.val := by
    exact_mod_cast hdeg
  rw [nsmul_eq_mul] at hU hV
  linear_combination hsplitZ + hU + hV + 2 * hcountZ - (A₀.ncard : ℤ) * hdegZ

/-! ### The limit is a gluing datum -/

omit [T.Loopless] in
/-- Over `w₀`, the relation of the limit is `∼_u ⊔ ∼_v`. -/
theorem iSup_contractVertex_eq_sup (M : GluingDatum T d) {t : E(T)} {u v : V(T)}
    (huv : T.IsLink t.val u.val v.val) :
    ⨆ (y : V(T)) (_ : contractVertex {t.val} y = contractVertex {t.val} u), M.vertexRel y =
      M.vertexRel u ⊔ M.vertexRel v := by
  have key : ∀ y : V(T), contractVertex {t.val} y = contractVertex {t.val} u ↔ y = u ∨ y = v := by
    intro y
    rw [Subtype.ext_iff, contractVertex_val, contractVertex_val, mk_eq_mk_iff_of_isLink huv,
      Subtype.ext_iff, Subtype.ext_iff]
  refine le_antisymm (iSup₂_le fun y hy ↦ ?_) (sup_le (le_iSup₂_of_le u rfl le_rfl)
    (le_iSup₂_of_le v ((key v).mpr (.inr rfl)) le_rfl))
  rcases (key y).mp hy with rfl | rfl
  exacts [le_sup_left, le_sup_right]

omit [T.Loopless] in
/-- Away from `t`, the relation of the limit over `y` is `∼_y`. -/
theorem iSup_contractVertex_of_ne (M : GluingDatum T d) {t : E(T)} {u v y : V(T)}
    (huv : T.IsLink t.val u.val v.val) (hyu : y ≠ u) (hyv : y ≠ v) :
    ⨆ (y' : V(T)) (_ : contractVertex {t.val} y' = contractVertex {t.val} y), M.vertexRel y' =
      M.vertexRel y := by
  have key : ∀ y' : V(T), contractVertex {t.val} y' = contractVertex {t.val} y ↔ y' = y := by
    intro y'
    rw [Subtype.ext_iff, contractVertex_val, contractVertex_val, mk_eq_mk_iff_of_isLink' huv]
    refine ⟨fun h ↦ ?_, fun h ↦ .inl (congrArg Subtype.val h)⟩
    rcases h with h | ⟨-, h | h⟩
    · exact Subtype.ext h
    · exact absurd (Subtype.ext h) hyu
    · exact absurd (Subtype.ext h) hyv
  refine le_antisymm (iSup₂_le fun y' hy' ↦ ?_) (le_iSup₂_of_le y rfl le_rfl)
  rw [(key y').mp hy']

open Classical in
/-- The map `W → W₀` of the elements of the gluing data: `(y, i) ↦ (y / t, i)` on vertices,
`(t, i) ↦ (w₀, i)`, and `(e, i) ↦ (e, i)` on the other edges. -/
private noncomputable def limitProj (t : E(T)) (u : V(T)) :
    (V(T) ⊕ E(T)) × Fin d → (V(T.contract {t.val}) ⊕ E(T.contract {t.val})) × Fin d
  | (.inl y, i) => (.inl (contractVertex {t.val} y), i)
  | (.inr e, i) => if h : e.val = t.val then (.inl (contractVertex {t.val} u), i)
      else (.inr ⟨e.val, e.prop, h⟩, i)

omit [T.Loopless] in
private theorem limitProj_inr_of_eq {t : E(T)} {u : V(T)} {e : E(T)} {i : Fin d}
    (h : e.val = t.val) : limitProj t u (.inr e, i) = (.inl (contractVertex {t.val} u), i) := by
  simp [limitProj, h]

omit [T.Loopless] in
private theorem limitProj_inr_of_ne {t : E(T)} {u : V(T)} {e : E(T)} {i : Fin d}
    (h : e.val ≠ t.val) : limitProj t u (.inr e, i) = (.inr ⟨e.val, e.prop, h⟩, i) := by
  simp [limitProj, h]

omit [T.Loopless] in
private theorem limitProj_surjective (t : E(T)) (u : V(T)) :
    Function.Surjective (limitProj (d := d) t u) := by
  rintro ⟨x | e₀, i⟩
  · obtain ⟨y, hy, hyx⟩ := x.prop
    exact ⟨(.inl ⟨y, hy⟩, i), by rw [limitProj]; congr; exact Subtype.ext hyx⟩
  · have he : e₀.val ∈ E(T) := e₀.prop.1
    refine ⟨(.inr ⟨e₀.val, he⟩, i), ?_⟩
    rw [limitProj_inr_of_ne (e := ⟨e₀.val, he⟩) e₀.prop.2]

omit [T.Loopless] in
/-- DV19, §5.1: connectedness passes to the limit, since each step of `M` maps to a step of the
limit or to an equality. -/
theorem connectedness_limit (M : GluingDatum T d) {t : E(T)} {u v : V(T)}
    (huv : T.IsLink t.val u.val v.val) (p q : (V(T.contract {t.val}) ⊕ E(T.contract {t.val})) ×
      Fin d) :
    Relation.EqvGen (GluingStep (T.contract {t.val})
      (fun x ↦ ⨆ (y : V(T)) (_ : contractVertex {t.val} y = x), M.vertexRel y)
      (fun e ↦ M.edgeRel (ofContractEdge e))) p q := by
  set R₀ := GluingStep (T.contract {t.val})
    (fun x ↦ ⨆ (y : V(T)) (_ : contractVertex {t.val} y = x), M.vertexRel y)
    (fun e ↦ M.edgeRel (ofContractEdge e))
  have hle : ∀ y : V(T), ∀ {x}, contractVertex {t.val} y = x →
      M.vertexRel y ≤ ⨆ (y' : V(T)) (_ : contractVertex {t.val} y' = x), M.vertexRel y' :=
    fun y _ hx ↦ le_iSup₂_of_le y hx le_rfl
  have key : ∀ (y : V(T)) (e : E(T)) (i : Fin d), T.Inc e.val y.val →
      Relation.EqvGen R₀ (limitProj t u (.inl y, i)) (limitProj t u (.inr e, i)) := by
    intro y e i hinc
    by_cases het : e.val = t.val
    · have hy : contractVertex {t.val} y = contractVertex {t.val} u := by
        rw [het] at hinc
        exact Subtype.ext ((mk_eq_mk_iff_of_isLink huv).mpr (hinc.eq_or_eq_of_isLink huv))
      rw [limitProj, limitProj_inr_of_eq het, hy]
      exact .refl _
    · rw [limitProj, limitProj_inr_of_ne het]
      obtain ⟨z, hz⟩ := hinc
      exact .rel _ _ ⟨⟨Quot.mk _ z, ⟨y.val, z, hz, rfl, rfl⟩, het⟩, rfl⟩
  have hstep : ∀ a b, GluingStep T M.vertexRel M.edgeRel a b →
      Relation.EqvGen R₀ (limitProj t u a) (limitProj t u b) := by
    rintro ⟨y | e, i⟩ ⟨y' | e', j⟩ h
    · obtain ⟨rfl, h⟩ := h
      exact .rel _ _ ⟨rfl, Setoid.le_def.mp (hle y rfl) h⟩
    · obtain ⟨hinc, rfl⟩ := h
      exact key y e' i hinc
    · obtain ⟨hinc, rfl⟩ := h
      exact .symm _ _ (key y' e i hinc)
    · obtain ⟨rfl, h⟩ := h
      by_cases het : e.val = t.val
      · rw [limitProj_inr_of_eq het, limitProj_inr_of_eq het]
        have hinc : T.Inc e.val u.val := by rw [het]; exact huv.inc_left
        exact .rel _ _ ⟨rfl, Setoid.le_def.mp (hle u rfl)
          (Setoid.le_def.mp (M.refinement u e hinc) h)⟩
      · rw [limitProj_inr_of_ne het, limitProj_inr_of_ne het]
        exact .rel _ _ ⟨rfl, h⟩
  obtain ⟨p, rfl⟩ := limitProj_surjective t u p
  obtain ⟨q, rfl⟩ := limitProj_surjective t u q
  have h := M.connectedness p q
  induction h with
  | rel a b h => exact hstep a b h
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- DV19, §5.1 and Prop. 64: the RH-condition of the limit, at every vertex of `T / t`. Over `w₀`
it is `rh_limit`; away from `t` it is the RH-condition of `M`. -/
theorem rh_limitRel (M : GluingDatum T d) {t : E(T)} {u v : V(T)}
    (huv : T.IsLink t.val u.val v.val)
    (hg : (M.graph.contract (M.edgesAbove t)).genus = M.graph.genus)
    (x : V(T.contract {t.val})) (i : Fin d) :
    ((∑ᶠ (e : E(T.contract {t.val})) (_ : (T.contract {t.val}).Inc e.val x.val),
        (Quotient.mk (M.edgeRel (ofContractEdge e)) ''
          {j | (⨆ (y : V(T)) (_ : contractVertex {t.val} y = x), M.vertexRel y) i j}).ncard :
        ℕ) : ℤ) - 2 ≥
      ({j | (⨆ (y : V(T)) (_ : contractVertex {t.val} y = x), M.vertexRel y) i j}.ncard : ℤ) *
        (((T.contract {t.val}).degree x.val : ℤ) - 2) := by
  have : Finite E(T) := M.finite_edgeSet.to_subtype
  obtain ⟨y, rfl⟩ : ∃ y : V(T), contractVertex {t.val} y = x := by
    obtain ⟨y, hy, hyx⟩ := x.prop
    exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
  by_cases hy : y = u ∨ y = v
  · have hw : contractVertex {t.val} y = contractVertex {t.val} u :=
      Subtype.ext ((mk_eq_mk_iff_of_isLink huv).mpr
        (hy.imp (congrArg Subtype.val) (congrArg Subtype.val)))
    rw [hw, M.iSup_contractVertex_eq_sup huv, ge_iff_le, ← sub_nonneg, M.rh_limit huv hg i]
    exact add_nonneg (Finset.sum_nonneg fun B _ ↦ M.rhDefect_nonneg u B)
      (Finset.sum_nonneg fun C _ ↦ M.rhDefect_nonneg v C)
  · obtain ⟨hyu, hyv⟩ := not_or.mp hy
    have hf := finsum_inc_contractVertex_of_ne huv hyu hyv
      (fun e ↦ (Quotient.mk (M.edgeRel e) '' {j | M.vertexRel y i j}).ncard)
    beta_reduce at hf
    rw [M.iSup_contractVertex_of_ne huv hyu hyv, hf, contractVertex_val,
      degree_contract_singleton_of_ne huv (fun h ↦ hyu (Subtype.ext h))
        (fun h ↦ hyv (Subtype.ext h))]
    exact M.rh y i

/-- DV19, Def. 63: the limit of `M` at `t`, when contracting the edges above `t` keeps the
genus. -/
private noncomputable def limit (M : GluingDatum T d) (t : E(T))
    (hg : (M.graph.contract (M.edgesAbove t)).genus = M.graph.genus) :
    GluingDatum (T.contract {t.val}) d where
  vertexRel x := ⨆ (y : V(T)) (_ : contractVertex {t.val} y = x), M.vertexRel y
  edgeRel e := M.edgeRel (ofContractEdge e)
  isTree := by
    have := M.finite_vertexSet.to_subtype
    have := M.finite_edgeSet.to_subtype
    exact M.isTree.contract_singleton t.val
  finite_vertexSet := M.finite_vertexSet.image _
  finite_edgeSet := M.finite_edgeSet.subset Set.sdiff_subset
  pos := M.pos
  refinement x e he := by
    obtain ⟨z, ⟨a, b, hab, ha, -⟩, -⟩ := he
    exact (M.refinement ⟨a, hab.left_mem⟩ (ofContractEdge e) hab.inc_left).trans
      (le_iSup₂_of_le ⟨a, hab.left_mem⟩ (Subtype.ext ha) le_rfl)
  connectedness := by
    obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet t.prop
    exact M.connectedness_limit (u := ⟨u, huv.left_mem⟩) (v := ⟨v, huv.right_mem⟩) huv
  rh x i := by
    obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet t.prop
    exact M.rh_limitRel (u := ⟨u, huv.left_mem⟩) (v := ⟨v, huv.right_mem⟩) huv hg x i

/-- DV19, Def. 63 and §5.1 ("To prove that `M₀` is indeed a gluing datum ..."). If contracting
the edges of `G` above `t` keeps the genus, the limit of `M` at `t` exists: refinement and
connectedness are inherited, the RH-condition follows from Prop. 64, and `T / t` is a tree.
Without the assumption the RH-condition can fail. -/
theorem exists_isLimit (M : GluingDatum T d) (t : E(T))
    (hg : (M.graph.contract (M.edgesAbove t)).genus = M.graph.genus) :
    ∃ M₀ : GluingDatum (T.contract {t.val}) d, M₀.IsLimit M :=
  ⟨M.limit t hg, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩

theorem mem_edgeSet_graph' {α' β' : Type*} {T' : Graph α' β'} {d' : ℕ} (M : GluingDatum T' d')
    (e : Σ s : E(T'), Quotient (M.edgeRel s)) : e ∈ E(M.graph) := by
  rw [edgeSet_graph]
  exact Set.mem_univ _

namespace IsLimit

variable {t : E(T)} [(T.contract {t.val}).Loopless] {M₀ : GluingDatum (T.contract {t.val}) d}
  {M : GluingDatum T d}

/-! ### `G / F ≅ G₀`

Contracting the edges `F` of `G` above `t` gives the limit graph `G₀`, whatever the genus: the
vertex `[y, b]` of `G` goes to `[y / t, b]`, which depends only on its class in `G / F` and
determines it, and an edge `[e, c]` of `G₀` is the edge `[e, c]` of `G` not above `t`.
-/

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
theorem vertexRel_le (h : M₀.IsLimit M) (y : V(T)) :
    M.vertexRel y ≤ M₀.vertexRel (contractVertex {t.val} y) := by
  rw [h.vertexRel_eq]
  exact le_iSup₂_of_le y rfl le_rfl

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- The vertex `[y / t, b]` of `G₀` below the vertex `[y, b]` of `G`. -/
def below (h : M₀.IsLimit M) (A : Σ y : V(T), Quotient (M.vertexRel y)) :
    Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x) :=
  ⟨contractVertex {t.val} A.1, Quotient.lift (Quotient.mk _) (fun _ _ hab ↦
    Quotient.sound (Setoid.le_def.mp (h.vertexRel_le A.1) hab)) A.2⟩

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
@[simp]
theorem below_mk (h : M₀.IsLimit M) (y : V(T)) (i : Fin d) :
    h.below ⟨y, Quotient.mk _ i⟩ = ⟨contractVertex {t.val} y, Quotient.mk _ i⟩ := rfl

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- The vertex of `G₀` below a vertex of `G` depends only on its class in `G / F`. -/
theorem below_eq_of_contractLink (h : M₀.IsLimit M) {A B : Σ y : V(T), Quotient (M.vertexRel y)}
    (hAB : M.graph.ContractLink (M.edgesAbove t) A B) : h.below A = h.below B := by
  obtain ⟨y, ya⟩ := A
  obtain ⟨y', yb⟩ := B
  obtain ⟨e, he, hl⟩ := hAB
  obtain ⟨hT, i, -, hia, hib⟩ := (M.graph_isLink).mp hl
  have e₁ : Quotient.mk (M.vertexRel y) i = ya := hia
  have e₂ : Quotient.mk (M.vertexRel y') i = yb := hib
  subst e₁ e₂
  change e.1 = t at he
  rw [he] at hT
  exact Setoid.sigma_mk_eq_mk_iff.mpr
    ⟨Subtype.ext (mk_eq_mk_of_isLink rfl hT), (M₀.vertexRel _).iseqv.refl i⟩

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- The vertex map `G / F → G₀`. -/
def contractBelow (h : M₀.IsLimit M) :
    Quot (M.graph.ContractLink (M.edgesAbove t)) →
      Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x) :=
  Quot.lift h.below fun _ _ ↦ h.below_eq_of_contractLink

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
@[simp]
theorem contractBelow_mk (h : M₀.IsLimit M) (A : Σ y : V(T), Quotient (M.vertexRel y)) :
    h.contractBelow (Quot.mk _ A) = h.below A := rfl

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- The vertex of `G₀` below a vertex of `G` determines its class in `G / F`. -/
theorem contractBelow_injective (h : M₀.IsLimit M) : Function.Injective h.contractBelow := by
  obtain ⟨u, v, huv⟩ : ∃ u v : V(T), T.IsLink t.val u.val v.val := by
    obtain ⟨u, v, h⟩ := exists_isLink_of_mem_edgeSet t.prop
    exact ⟨⟨u, h.left_mem⟩, ⟨v, h.right_mem⟩, h⟩
  rintro ⟨y, a⟩ ⟨y', a'⟩ hab
  obtain ⟨i, rfl⟩ := Quotient.exists_rep a
  obtain ⟨i', rfl⟩ := Quotient.exists_rep a'
  change (⟨contractVertex {t.val} y, Quotient.mk _ i⟩ :
      Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) =
    ⟨contractVertex {t.val} y', Quotient.mk _ i'⟩ at hab
  obtain ⟨hc, hr⟩ := Setoid.sigma_mk_eq_mk_iff.mp hab
  by_cases hy : y = u ∨ y = v
  · have hyw : contractVertex {t.val} y = contractVertex {t.val} u :=
      Subtype.ext ((mk_eq_mk_iff_of_isLink huv).mpr
        (hy.imp (congrArg Subtype.val) (congrArg Subtype.val)))
    have hy' : y' = u ∨ y' = v :=
      ((mk_eq_mk_iff_of_isLink huv).mp (congrArg Subtype.val (hc.symm.trans hyw))).imp
        Subtype.ext Subtype.ext
    rw [hyw, h.vertexRel_eq, M.iSup_contractVertex_eq_sup huv] at hr
    refine ((M.mk_eq_mk_iff_mem_above huv).mpr ⟨hy, i, rfl, ?_⟩).trans
      ((M.mk_eq_mk_iff_mem_above huv).mpr ⟨hy', i', rfl, hr⟩).symm
    exact (M.vertexRel u ⊔ M.vertexRel v).iseqv.refl i
  · obtain ⟨hyu, hyv⟩ := not_or.mp hy
    have hyy : y = y' := by
      rcases (mk_eq_mk_iff_of_isLink' huv).mp (congrArg Subtype.val hc) with h' | ⟨h' | h', -⟩
      · exact Subtype.ext h'
      · exact absurd (Subtype.ext h') hyu
      · exact absurd (Subtype.ext h') hyv
    subst hyy
    rw [h.vertexRel_eq, M.iSup_contractVertex_of_ne huv hyu hyv] at hr
    exact congrArg (Quot.mk _) (Setoid.sigma_mk_eq_mk_iff.mpr ⟨rfl, hr⟩)

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
theorem contractBelow_surjective (h : M₀.IsLimit M) : Function.Surjective h.contractBelow := by
  rintro ⟨x₀, c⟩
  obtain ⟨y, hy, hx⟩ := x₀.prop
  obtain rfl : x₀ = contractVertex {t.val} ⟨y, hy⟩ := Subtype.ext hx.symm
  obtain ⟨j, rfl⟩ := Quotient.exists_rep c
  exact ⟨Quot.mk _ ⟨⟨y, hy⟩, Quotient.mk _ j⟩, rfl⟩

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- The edge `[e, c]` of `G` over the edge `[e, c]` of `G₀`. -/
def edgeOver (h : M₀.IsLimit M) (e₀ : Σ e : E(T.contract {t.val}), Quotient (M₀.edgeRel e)) :
    Σ t' : E(T), Quotient (M.edgeRel t') :=
  ⟨ofContractEdge e₀.1, Quotient.lift (Quotient.mk (M.edgeRel (ofContractEdge e₀.1)))
    (fun a b hab ↦ Quotient.sound (by rw [← h.edgeRel_eq]; exact hab)) e₀.2⟩

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
theorem edgeOver_mem (h : M₀.IsLimit M)
    (e₀ : Σ e : E(T.contract {t.val}), Quotient (M₀.edgeRel e)) :
    h.edgeOver e₀ ∈ E(M.graph.contract (M.edgesAbove t)) := by
  refine ⟨by simp [edgeSet_graph], fun hF ↦ e₀.1.prop.2 ?_⟩
  exact congrArg Subtype.val (show ofContractEdge e₀.1 = t from hF)

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
theorem edgeOver_injective (h : M₀.IsLimit M) : Function.Injective h.edgeOver := by
  rintro ⟨e, a⟩ ⟨e', a'⟩ hee
  obtain ⟨i, rfl⟩ := Quotient.exists_rep a
  obtain ⟨i', rfl⟩ := Quotient.exists_rep a'
  change (⟨ofContractEdge e, Quotient.mk _ i⟩ : Σ t', Quotient (M.edgeRel t')) =
    ⟨ofContractEdge e', Quotient.mk _ i'⟩ at hee
  obtain ⟨h₁, h₂⟩ := Setoid.sigma_mk_eq_mk_iff.mp hee
  have h₁' := congrArg Subtype.val h₁
  have he : e = e' := Subtype.ext h₁'
  subst he
  exact Setoid.sigma_mk_eq_mk_iff.mpr ⟨rfl, by rw [h.edgeRel_eq]; exact h₂⟩

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- Every edge of `G` not above `t` is over an edge of `G₀`. -/
theorem exists_edgeOver_eq (h : M₀.IsLimit M) {e : Σ t' : E(T), Quotient (M.edgeRel t')}
    (he : e ∈ E(M.graph.contract (M.edgesAbove t))) : ∃ e₀, h.edgeOver e₀ = e := by
  obtain ⟨⟨t', ht'⟩, c⟩ := e
  have hne : t' ≠ t.val := fun h' ↦ he.2 (Subtype.ext h')
  obtain ⟨j, rfl⟩ := Quotient.exists_rep c
  exact ⟨⟨⟨t', ht', hne⟩, Quotient.mk _ j⟩, rfl⟩

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- The edge `[e, c]` of `G₀` links the vertices below `X` and `Y` iff the edge `[e, c]` of `G`
links `X` and `Y` in `G / F`. -/
theorem isLink_contractBelow_iff (h : M₀.IsLimit M)
    (e₀ : Σ e : E(T.contract {t.val}), Quotient (M₀.edgeRel e))
    (X Y : Quot (M.graph.ContractLink (M.edgesAbove t))) :
    M₀.graph.IsLink e₀ (h.contractBelow X) (h.contractBelow Y) ↔
      (M.graph.contract (M.edgesAbove t)).IsLink (h.edgeOver e₀) X Y := by
  obtain ⟨e, c⟩ := e₀
  obtain ⟨k, rfl⟩ := Quotient.exists_rep c
  have hnF : h.edgeOver ⟨e, Quotient.mk _ k⟩ ∉ M.edgesAbove t := (h.edgeOver_mem _).2
  constructor
  · induction X using Quot.ind with | mk A => ?_
    induction Y using Quot.ind with | mk B => ?_
    obtain ⟨y, a⟩ := A
    obtain ⟨i, rfl⟩ := Quotient.exists_rep a
    obtain ⟨y', b⟩ := B
    obtain ⟨i', rfl⟩ := Quotient.exists_rep b
    rintro ⟨⟨⟨p, q, hpq, hp, hq⟩, -⟩, m, hm, hmi, hmi'⟩
    have hp' : contractVertex {t.val} ⟨p, hpq.left_mem⟩ = contractVertex {t.val} y :=
      Subtype.ext hp
    have hq' : contractVertex {t.val} ⟨q, hpq.right_mem⟩ = contractVertex {t.val} y' :=
      Subtype.ext hq
    refine ⟨⟨⟨⟨p, hpq.left_mem⟩, Quotient.mk _ m⟩, ⟨⟨q, hpq.right_mem⟩, Quotient.mk _ m⟩,
      ⟨hpq, m, Quotient.sound (show M.edgeRel (ofContractEdge e) m k by
        rw [← h.edgeRel_eq]; exact Quotient.exact hm), rfl, rfl⟩, ?_, ?_⟩, hnF⟩
    · refine h.contractBelow_injective (Setoid.sigma_mk_eq_mk_iff.mpr ⟨hp', ?_⟩)
      rw [hp']
      exact Quotient.exact hmi
    · refine h.contractBelow_injective (Setoid.sigma_mk_eq_mk_iff.mpr ⟨hq', ?_⟩)
      rw [hq']
      exact Quotient.exact hmi'
  · rintro ⟨⟨⟨p, pa⟩, ⟨q, qa⟩, ⟨hT, m, hm, hpa, hqa⟩, rfl, rfl⟩, -⟩
    have e₁ : Quotient.mk (M.vertexRel p) m = pa := hpa
    have e₂ : Quotient.mk (M.vertexRel q) m = qa := hqa
    subst e₁ e₂
    exact ⟨⟨⟨p.val, q.val, hT, rfl, rfl⟩, e.prop.2⟩, m, Quotient.sound (show M₀.edgeRel e m k by
      rw [h.edgeRel_eq]; exact Quotient.exact hm), rfl, rfl⟩

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- The vertices of `G / F` and of `G₀` correspond. -/
noncomputable def contractVertexEquiv (h : M₀.IsLimit M) :
    V(M.graph.contract (M.edgesAbove t)) ≃ V(M₀.graph) :=
  Equiv.ofBijective (fun X ↦ ⟨h.contractBelow X.val, M₀.mem_vertexSet_graph _⟩)
    ⟨fun X Y hXY ↦ Subtype.ext (h.contractBelow_injective (congrArg Subtype.val hXY)),
      fun A₀ ↦ by
        obtain ⟨X, hX⟩ := h.contractBelow_surjective A₀.val
        obtain ⟨A, rfl⟩ := Quot.exists_rep X
        exact ⟨⟨Quot.mk _ A, A, M.mem_vertexSet_graph _, rfl⟩, Subtype.ext hX⟩⟩

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
@[simp]
theorem contractVertexEquiv_val (h : M₀.IsLimit M) (X : V(M.graph.contract (M.edgesAbove t))) :
    (h.contractVertexEquiv X).val = h.contractBelow X.val := rfl

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- The edges of `G₀` and of `G / F` correspond. -/
noncomputable def contractEdgeEquiv (h : M₀.IsLimit M) :
    E(M₀.graph) ≃ E(M.graph.contract (M.edgesAbove t)) :=
  Equiv.ofBijective (fun e₀ ↦ ⟨h.edgeOver e₀.val, h.edgeOver_mem _⟩)
    ⟨fun _ _ he ↦ Subtype.ext (h.edgeOver_injective (congrArg Subtype.val he)),
      fun e ↦ by
        obtain ⟨e₀, he₀⟩ := h.exists_edgeOver_eq e.prop
        exact ⟨⟨e₀, by rw [edgeSet_graph]; exact Set.mem_univ _⟩, Subtype.ext he₀⟩⟩

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
@[simp]
theorem contractEdgeEquiv_val (h : M₀.IsLimit M) (e₀ : E(M₀.graph)) :
    (h.contractEdgeEquiv e₀).val = h.edgeOver e₀.val := rfl

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- `G / F ≅ G₀`, for `F` the edges of `G` above `t`. -/
noncomputable def contractIso (h : M₀.IsLimit M) :
    (M.graph.contract (M.edgesAbove t)).Iso M₀.graph where
  vertexEquiv := h.contractVertexEquiv
  edgeEquiv := h.contractEdgeEquiv.symm
  map_isLink_iff e X Y := by
    obtain ⟨e₀, rfl⟩ := h.contractEdgeEquiv.surjective e
    rw [Equiv.symm_apply_apply, contractVertexEquiv_val, contractVertexEquiv_val,
      contractEdgeEquiv_val]
    exact h.isLink_contractBelow_iff e₀.val X.val Y.val

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
@[simp]
theorem contractIso_vertexEquiv (h : M₀.IsLimit M) :
    h.contractIso.vertexEquiv = h.contractVertexEquiv := rfl

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
@[simp]
theorem contractIso_edgeEquiv (h : M₀.IsLimit M) :
    h.contractIso.edgeEquiv = h.contractEdgeEquiv.symm := rfl

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- `A` contracts to `A₀` exactly when `A₀` is the vertex of `G₀` below `A`. -/
theorem contractsTo_iff_below_eq (h : M₀.IsLimit M) (A : V(M.graph)) (A₀ : V(M₀.graph)) :
    ContractsTo M₀ M A A₀ ↔ h.below A.val = A₀.val := by
  obtain ⟨⟨y, a⟩, hA⟩ := A
  obtain ⟨i, rfl⟩ := Quotient.exists_rep a
  obtain ⟨⟨x, c⟩, hA₀⟩ := A₀
  constructor
  · rintro ⟨hx, hc⟩
    change contractVertex {t.val} y = x at hx
    subst hx
    have hic : Quotient.mk _ i = c := hc i rfl
    subst hic
    rfl
  · intro hb
    change (⟨contractVertex {t.val} y, Quotient.mk _ i⟩ :
      Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) = ⟨x, c⟩ at hb
    obtain ⟨rfl, hc⟩ := Sigma.mk.inj_iff.mp hb
    obtain rfl := eq_of_heq hc
    exact ⟨rfl, fun j hj ↦ Quotient.sound (Setoid.le_def.mp (h.vertexRel_le y) (Quotient.exact hj))⟩

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- Contracting the edges above `t` gives a loopless graph, since it is isomorphic to `G₀`. -/
theorem loopless_contract (h : M₀.IsLimit M) : (M.graph.contract (M.edgesAbove t)).Loopless :=
  h.contractIso.loopless

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- If `g(G₀) = g(G)`, contracting the edges `F` above `t` keeps the genus of `G`: `G / F ≅ G₀`. -/
theorem genus_contract_eq (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus) :
    (M.graph.contract (M.edgesAbove t)).genus = M.graph.genus := by
  rw [← h.contractIso.genus_eq, hg]

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
theorem cyclesLeave (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus) :
    M.graph.CyclesLeave (M.edgesAbove t) :=
  cyclesLeave_of_genus_contract_eq (h.genus_contract_eq hg)

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- The edge of `G` over a non-dangling edge of `G₀` is non-dangling, and conversely. -/
theorem isDanglingEdge_edgeOver_iff (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (e₀ : Σ e : E(T.contract {t.val}), Quotient (M₀.edgeRel e)) :
    M.graph.IsDanglingEdge (h.edgeOver e₀) ↔ M₀.graph.IsDanglingEdge e₀ := by
  have hG := M.connected_graph
  have := h.loopless_contract
  have hι := h.contractIso.isDanglingEdge_edgeEquiv_iff hG.contract
    (h.contractEdgeEquiv ⟨e₀, mem_edgeSet_graph' M₀ e₀⟩)
  rw [contractIso_edgeEquiv, Equiv.symm_apply_apply, contractEdgeEquiv_val] at hι
  rw [← isDanglingEdge_contract_iff hG (h.cyclesLeave hg) (h.edgeOver_mem e₀).2]
  exact hι.symm

/-- DV19, Prop. 64 (`r_φ` under contraction), first part. Let `t` have ends `u`, `v`, and let
`A₀` be above `w₀`. If `g(H(M)) = g(H(M₀))`, then `r₀(A₀) = r_φ(A₁) + ⋯ + r_φ(A_r)` over the
vertices `Aᵢ` of `G` that contract to `A₀`. -/
theorem r_eq_finsum (h : M₀.IsLimit M) {u v : V(T)} (huv : T.IsLink t.val u.val v.val)
    (hg : M₀.graph.genus = M.graph.genus) (A₀ : V(M₀.graph))
    (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u) :
    M₀.toDTMorphism.r A₀ = ∑ᶠ (A : V(M.graph)) (_ : ContractsTo M₀ M A A₀), M.toDTMorphism.r A := by
  have hg' := h.genus_contract_eq hg
  have huv' : u ≠ v := fun h' ↦ huv.ne (congrArg Subtype.val h')
  obtain ⟨⟨x, a⟩, hA⟩ := A₀
  obtain ⟨i, rfl⟩ := Quotient.exists_rep a
  change x = contractVertex {t.val} u at hA₀
  subst hA₀
  have hrel : M₀.vertexRel (contractVertex {t.val} u) = M.vertexRel u ⊔ M.vertexRel v := by
    rw [h.vertexRel_eq, M.iSup_contractVertex_eq_sup huv]
  -- `r₀(A₀)` is the RH defect of the limit, computed by `rh_limit`
  have hL : M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩, hA⟩ =
      ∑ B ∈ (Set.toFinite (Quotient.mk (M.vertexRel u) ''
          {j | (M.vertexRel u ⊔ M.vertexRel v) i j})).toFinset, M.rhDefect u B +
        ∑ C ∈ (Set.toFinite (Quotient.mk (M.vertexRel v) ''
          {j | (M.vertexRel u ⊔ M.vertexRel v) i j})).toFinset, M.rhDefect v C := by
    rw [M₀.toDTMorphism_r_mk, hrel,
      show M₀.edgeRel = fun e ↦ M.edgeRel (ofContractEdge e) from funext h.edgeRel_eq]
    exact M.rh_limit huv hg' i
  -- the vertices of `G` contracting to `A₀` are the classes of `∼_u` and `∼_v` in it
  have hP : ∀ (y : V(T)) (k : Fin d) (hy : ⟨y, Quotient.mk _ k⟩ ∈ V(M.graph)),
      ContractsTo M₀ M ⟨⟨y, Quotient.mk _ k⟩, hy⟩
        ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩, hA⟩ ↔
      (y = u ∨ y = v) ∧ (M.vertexRel u ⊔ M.vertexRel v) i k := by
    intro y k hy
    have key : contractVertex {t.val} y = contractVertex {t.val} u ↔ y = u ∨ y = v := by
      rw [Subtype.ext_iff, contractVertex_val, contractVertex_val, mk_eq_mk_iff_of_isLink huv,
        Subtype.ext_iff, Subtype.ext_iff]
    change (contractVertex {t.val} y = contractVertex {t.val} u ∧
      ∀ j, Quotient.mk _ j = Quotient.mk (M.vertexRel y) k →
        Quotient.mk (M₀.vertexRel (contractVertex {t.val} u)) j = Quotient.mk _ i) ↔ _
    rw [key]
    refine ⟨fun ⟨hyuv, hk⟩ ↦ ⟨hyuv, ?_⟩, fun ⟨hyuv, hk⟩ ↦ ⟨hyuv, fun j hj ↦ ?_⟩⟩
    · have := Quotient.exact (hk k rfl)
      rw [hrel] at this
      exact (M.vertexRel u ⊔ M.vertexRel v).iseqv.symm this
    · have hjk : (M.vertexRel u ⊔ M.vertexRel v) j k := by
        refine Setoid.le_def.mp ?_ (Quotient.exact hj)
        rcases hyuv with rfl | rfl
        exacts [le_sup_left, le_sup_right]
      refine Quotient.sound ?_
      rw [hrel]
      exact (M.vertexRel u ⊔ M.vertexRel v).iseqv.trans hjk
        ((M.vertexRel u ⊔ M.vertexRel v).iseqv.symm hk)
  have hside : ∀ w : V(T), (w = u ∨ w = v) →
      ∑ᶠ A ∈ {A : V(M.graph) | ContractsTo M₀ M A
          ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩, hA⟩ ∧ A.val.1 = w},
        M.toDTMorphism.r A =
      ∑ B ∈ (Set.toFinite (Quotient.mk (M.vertexRel w) ''
          {j | (M.vertexRel u ⊔ M.vertexRel v) i j})).toFinset,
        M.toDTMorphism.r ⟨⟨w, B⟩, M.mem_vertexSet_graph _⟩ := by
    intro w hw
    rw [← finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
    symm
    refine finsum_mem_eq_of_bijOn (fun B ↦ ⟨⟨w, B⟩, M.mem_vertexSet_graph _⟩) ⟨?_, ?_, ?_⟩
      fun _ _ ↦ rfl
    · rintro B ⟨k, hk, rfl⟩
      exact ⟨(hP w k _).mpr ⟨hw, hk⟩, rfl⟩
    · intro B _ B' _ hBB
      simp only [Subtype.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at hBB
      exact hBB
    · rintro ⟨⟨y, b⟩, hy⟩ ⟨hPA, rfl⟩
      obtain ⟨k, rfl⟩ := Quotient.exists_rep b
      exact ⟨Quotient.mk _ k, ⟨k, ((hP _ k hy).mp hPA).2, rfl⟩, rfl⟩
  have hS : {A : V(M.graph) | ContractsTo M₀ M A
      ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩, hA⟩} =
      {A | ContractsTo M₀ M A ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩, hA⟩ ∧
        A.val.1 = u} ∪
      {A | ContractsTo M₀ M A ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩, hA⟩ ∧
        A.val.1 = v} := by
    ext ⟨⟨y, b⟩, hy⟩
    obtain ⟨k, rfl⟩ := Quotient.exists_rep b
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    rw [← and_or_left]
    exact ⟨fun hp ↦ ⟨hp, ((hP y k hy).mp hp).1⟩, fun hp ↦ hp.1⟩
  have hdisj : Disjoint
      {A : V(M.graph) | ContractsTo M₀ M A
        ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩, hA⟩ ∧ A.val.1 = u}
      {A | ContractsTo M₀ M A ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩, hA⟩ ∧
        A.val.1 = v} :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ huv' (h₁.2.symm.trans h₂.2)
  change _ = ∑ᶠ A ∈ {A : V(M.graph) | ContractsTo M₀ M A
    ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩, hA⟩}, M.toDTMorphism.r A
  rw [hL, hS, finsum_mem_union hdisj (Set.toFinite _) (Set.toFinite _), hside u (.inl rfl),
    hside v (.inr rfl)]
  congr 1
  · exact Finset.sum_congr rfl fun B _ ↦ M.rhDefect_eq_r u B
  · exact Finset.sum_congr rfl fun C _ ↦ M.rhDefect_eq_r v C

/-- DV19, Prop. 64, second part: `ch_{M₀} w₀ = ch_M u + ch_M v`. -/
theorem change_eq_add (h : M₀.IsLimit M) {u v : V(T)} (huv : T.IsLink t.val u.val v.val)
    (hg : M₀.graph.genus = M.graph.genus) :
    M₀.toDTMorphism.change (contractVertex {t.val} u) =
      M.toDTMorphism.change u + M.toDTMorphism.change v := by
  have huv' : u ≠ v := fun h' ↦ huv.ne (congrArg Subtype.val h')
  have key : ∀ y : V(T), contractVertex {t.val} y = contractVertex {t.val} u ↔ y = u ∨ y = v := by
    intro y
    rw [Subtype.ext_iff, contractVertex_val, contractVertex_val, mk_eq_mk_iff_of_isLink huv,
      Subtype.ext_iff, Subtype.ext_iff]
  have hle : ∀ y : V(T), M.vertexRel y ≤ M₀.vertexRel (contractVertex {t.val} y) := fun y ↦ by
    rw [h.vertexRel_eq]
    exact le_iSup₂_of_le y rfl le_rfl
  -- each vertex of `G` over `u` or `v` contracts to exactly one vertex of `G₀` over `w₀`
  have hpd :
      {A₀ : V(M₀.graph) | M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u}.PairwiseDisjoint
      fun A₀ ↦ {A : V(M.graph) | ContractsTo M₀ M A A₀} := by
    rintro ⟨⟨x, a⟩, hx⟩ - ⟨⟨x', a'⟩, hx'⟩ - hne
    refine Set.disjoint_left.mpr fun A h₁ h₂ ↦ hne ?_
    obtain ⟨⟨y, b⟩, hy⟩ := A
    obtain ⟨k, rfl⟩ := Quotient.exists_rep b
    obtain ⟨rfl, h₁'⟩ := h₁
    obtain ⟨rfl, h₂'⟩ := h₂
    have e₁ : Quotient.mk (M₀.vertexRel (contractVertex {t.val} y)) k = a := h₁' k rfl
    have e₂ : Quotient.mk (M₀.vertexRel (contractVertex {t.val} y)) k = a' := h₂' k rfl
    subst e₁ e₂
    rfl
  have hU : {A : V(M.graph) | M.toDTMorphism.vertexMap A = u} ∪
      {A | M.toDTMorphism.vertexMap A = v} =
      ⋃ A₀ ∈ {A₀ : V(M₀.graph) | M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u},
        {A | ContractsTo M₀ M A A₀} := by
    ext ⟨⟨y, b⟩, hy⟩
    obtain ⟨k, rfl⟩ := Quotient.exists_rep b
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion₂]
    change y = u ∨ y = v ↔ _
    constructor
    · intro hyuv
      refine ⟨⟨⟨contractVertex {t.val} y, Quotient.mk _ k⟩, M₀.mem_vertexSet_graph _⟩,
        (key y).mpr hyuv,
        rfl, fun j hj ↦ Quotient.sound (Setoid.le_def.mp (hle y) (Quotient.exact hj))⟩
    · rintro ⟨A₀, hA₀, hc, -⟩
      exact (key y).mp (hc.trans hA₀)
  unfold DTMorphism.change
  change ∑ᶠ A₀ ∈ {A₀ : V(M₀.graph) | M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u},
      M₀.toDTMorphism.r A₀ =
    ∑ᶠ A ∈ {A : V(M.graph) | M.toDTMorphism.vertexMap A = u}, M.toDTMorphism.r A +
      ∑ᶠ A ∈ {A : V(M.graph) | M.toDTMorphism.vertexMap A = v}, M.toDTMorphism.r A
  calc ∑ᶠ A₀ ∈ {A₀ : V(M₀.graph) | M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u},
        M₀.toDTMorphism.r A₀
      = ∑ᶠ A₀ ∈ {A₀ : V(M₀.graph) | M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u},
          ∑ᶠ A ∈ {A : V(M.graph) | ContractsTo M₀ M A A₀}, M.toDTMorphism.r A :=
        finsum_mem_congr rfl fun A₀ hA₀ ↦ h.r_eq_finsum huv hg A₀ hA₀
    _ = ∑ᶠ A ∈ ⋃ A₀ ∈ {A₀ : V(M₀.graph) |
          M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u},
          {A : V(M.graph) | ContractsTo M₀ M A A₀}, M.toDTMorphism.r A :=
        (finsum_mem_biUnion hpd (Set.toFinite _) fun _ _ ↦ Set.toFinite _).symm
    _ = ∑ᶠ A ∈ {A : V(M.graph) | M.toDTMorphism.vertexMap A = u} ∪
          {A | M.toDTMorphism.vertexMap A = v}, M.toDTMorphism.r A := by rw [hU]
    _ = _ := finsum_mem_union (Set.disjoint_left.mpr fun _ h₁ h₂ ↦ huv' (h₁.symm.trans h₂))
        (Set.toFinite _) (Set.toFinite _)

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- DV19, Lemma 65 (dangling in the limit). If `g(H(M)) = g(H(M₀))`, a vertex `A₀` of `G₀` is
dangling if and only if all the vertices of `G` that contract to `A₀` are dangling. The paper states
it for `A₀` above `w₀`; it holds for every `A₀`, and the hypotheses `T.IsLink t u v` and `φ₀(A₀) =
w₀` were dropped as unused. The lemma comes from `G / F ≅ G₀` (`contractIso`) and
`Graph.isDanglingVertex_contract_iff`, since every cycle of `G` leaves `F` when `g(G / F) = g(G)`.
-/
theorem isDanglingVertex_iff (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (A₀ : V(M₀.graph)) :
    M₀.graph.IsDanglingVertex A₀.val ↔
      ∀ A : V(M.graph), ContractsTo M₀ M A A₀ → M.graph.IsDanglingVertex A.val := by
  have hG := M.connected_graph
  have hS := cyclesLeave_of_genus_contract_eq (h.genus_contract_eq hg)
  have hGF : (M.graph.contract (M.edgesAbove t)).Connected := hG.contract
  obtain ⟨X, rfl⟩ := h.contractIso.vertexEquiv.surjective A₀
  rw [h.contractIso.isDanglingVertex_vertexEquiv_iff hGF X]
  obtain ⟨_, A, hAV, rfl⟩ := X
  rw [isDanglingVertex_contract_iff hG hS hAV]
  have key : ∀ B : V(M.graph), ContractsTo M₀ M B (h.contractIso.vertexEquiv ⟨Quot.mk _ A, A, hAV,
      rfl⟩) ↔ Quot.mk (M.graph.ContractLink (M.edgesAbove t)) B.val = Quot.mk _ A := fun B ↦ by
    rw [h.contractsTo_iff_below_eq]
    exact ⟨fun hb ↦ h.contractBelow_injective hb, fun hb ↦ congrArg h.contractBelow hb⟩
  exact ⟨fun hd B hB ↦ hd B.val (M.mem_vertexSet_graph _) ((key B).mp hB),
    fun hd y hy hyA ↦ hd ⟨y, hy⟩ ((key ⟨y, hy⟩).mpr hyA)⟩

/-- Under dangling-no-glue, the class of `j` over `y` is `{j}` when `[y, j]` is dangling. -/
theorem _root_.DV19.GluingDatum.eq_of_vertexRel_of_isDanglingVertex (M : GluingDatum T d)
    (hM : M.toDTMorphism.DanglingNoGlue) {y : V(T)}
    {j k : Fin d} (hd : M.graph.IsDanglingVertex ⟨y, Quotient.mk _ j⟩) (hjk : M.vertexRel y j k) :
    k = j := by
  have h1 := hM.1 ⟨_, M.mem_vertexSet_graph _⟩ hd
  change M.vertexIndex ⟨⟨y, Quotient.mk _ j⟩, _⟩ = 1 at h1
  rw [vertexIndex_mk] at h1
  obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp h1
  have hj' : j ∈ {k | M.vertexRel y j k} := (M.vertexRel y).iseqv.refl j
  have hk' : k ∈ {k | M.vertexRel y j k} := hjk
  rw [hc] at hj' hk'
  exact hk'.trans hj'.symm

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- The relation of `G₀` over `x₀` relates `i` only to itself when every vertex `[y, j]` of `G`
over `x₀` with `j` related to `i` has the class `{j}`. -/
theorem eq_of_vertexRel_of_forall (h : M₀.IsLimit M) {x₀ : V(T.contract {t.val})} {i k : Fin d}
    (hC : ∀ y : V(T), contractVertex {t.val} y = x₀ → ∀ j l, M₀.vertexRel x₀ i j →
      M.vertexRel y j l → l = j)
    (hik : M₀.vertexRel x₀ i k) : k = i := by
  have hik' := hik
  rw [h.vertexRel_eq] at hik'
  exact Setoid.eq_of_iSup_rel (C := {j | M₀.vertexRel x₀ i j})
    (fun y a b ha hab ↦ Setoid.eq_of_iSup_rel (C := {j | M₀.vertexRel x₀ i j})
      (fun hy a b ha hab ↦ hC y hy a b ha hab) ha hab)
    ((M₀.vertexRel x₀).iseqv.refl i) hik'

/-- DV19, Lemma 66. If `g(H(M)) = g(H(M₀))` and `M` satisfies the dangling-no-glue condition, so
does `M₀`. Over a dangling `A₀`, every vertex of `G` that contracts to it is dangling (Lemma 65), so
of index `1`, and the class of `A₀` is a single point (`Setoid.eq_of_iSup_rel`). A dangling edge
of `G₀` is a dangling edge of `G / F`, hence of `G`, with the same class. -/
theorem danglingNoGlue (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hM : M.toDTMorphism.DanglingNoGlue) : M₀.toDTMorphism.DanglingNoGlue := by
  refine ⟨fun A₀ hA₀ ↦ ?_, fun e₀ he₀ ↦ ?_⟩
  · have hall := (h.isDanglingVertex_iff hg A₀).mp hA₀
    obtain ⟨⟨x₀, c⟩, hA⟩ := A₀
    obtain ⟨i, rfl⟩ := Quotient.exists_rep c
    change M₀.vertexIndex ⟨⟨x₀, Quotient.mk _ i⟩, hA⟩ = 1
    rw [vertexIndex_mk]
    have hC : ∀ y : V(T), contractVertex {t.val} y = x₀ → ∀ j l, M₀.vertexRel x₀ i j →
        M.vertexRel y j l → l = j := by
      intro y hy j l hj hjl
      refine M.eq_of_vertexRel_of_isDanglingVertex hM (hall ⟨_, M.mem_vertexSet_graph _⟩ ?_) hjl
      rw [h.contractsTo_iff_below_eq]
      subst hy
      exact Setoid.sigma_mk_eq_mk_iff.mpr ⟨rfl, (M₀.vertexRel _).iseqv.symm hj⟩
    have hset : {j | M₀.vertexRel x₀ i j} = {i} := by
      ext j
      exact ⟨fun hj ↦ h.eq_of_vertexRel_of_forall hC hj,
        fun hj ↦ by rw [Set.mem_singleton_iff.mp hj]; exact (M₀.vertexRel x₀).iseqv.refl i⟩
    rw [hset, Set.ncard_singleton]
  · have hG := M.connected_graph
    have hS := cyclesLeave_of_genus_contract_eq (h.genus_contract_eq hg)
    have hGF : (M.graph.contract (M.edgesAbove t)).Connected := hG.contract
    have hd : (M.graph.contract (M.edgesAbove t)).IsDanglingEdge (h.edgeOver e₀.val) := by
      have := (h.contractIso.isDanglingEdge_edgeEquiv_iff hGF (h.contractEdgeEquiv e₀)).mp
      simp only [contractIso_edgeEquiv, Equiv.symm_apply_apply, contractEdgeEquiv_val] at this
      exact this he₀
    have hd' : M.graph.IsDanglingEdge (h.edgeOver e₀.val) :=
      (isDanglingEdge_contract_iff hG hS (h.edgeOver_mem _).2).mp hd
    have h1 := hM.2 ⟨_, (h.edgeOver_mem _).1⟩ hd'
    obtain ⟨⟨e, c⟩, he⟩ := e₀
    obtain ⟨k, rfl⟩ := Quotient.exists_rep c
    change M.edgeIndex ⟨⟨ofContractEdge e, Quotient.mk _ k⟩, _⟩ = 1 at h1
    change M₀.edgeIndex ⟨⟨e, Quotient.mk _ k⟩, he⟩ = 1
    unfold edgeIndex at h1 ⊢
    rw [← h1]
    congr 1
    ext j
    change Quotient.mk (M₀.edgeRel e) j = Quotient.mk _ k ↔
      Quotient.mk (M.edgeRel (ofContractEdge e)) j = Quotient.mk _ k
    rw [h.edgeRel_eq]

omit [(T.contract {t.val}).Loopless] in
/-- DV19, Lemma 67 (non-dangling union). Assume `g(H(M)) = g(H(M₀))` and that `M` satisfies the
dangling-no-glue condition. A non-dangling vertex `A₀` of `G₀` is the union, as a subset of `[d]`,
of the non-dangling vertices of `G` that contract to it. The paper states it for `A₀` above `w₀`;
it holds for every `A₀`, and the hypotheses `T.IsLink t u v` and `φ₀(A₀) = w₀` were dropped as
unused. If `k ∈ A₀` lay in no non-dangling vertex, every `[y, k]` over `A₀` would be dangling, so
of class `{k}`; then `A₀ = {k}`, all the vertices contracting to it would be dangling, and `A₀`
would be dangling by Lemma 65. -/
theorem class_eq_iUnion (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hM : M.toDTMorphism.DanglingNoGlue) (A₀ : V(M₀.graph))
    (hnd : ¬ M₀.graph.IsDanglingVertex A₀.val) :
    {i | Quotient.mk _ i = A₀.val.2} = ⋃ (A : V(M.graph))
      (_ : ContractsTo M₀ M A A₀ ∧ ¬ M.graph.IsDanglingVertex A.val),
        {i | Quotient.mk _ i = A.val.2} := by
  ext k
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · intro hk
    by_contra! hall
    apply hnd
    rw [h.isDanglingVertex_iff hg]
    obtain ⟨⟨x₀, c⟩, hA⟩ := A₀
    have hck : Quotient.mk _ k = c := hk
    subst hck
    -- every vertex `[y, k]` over `x₀` is dangling
    have hyk : ∀ y : V(T), contractVertex {t.val} y = x₀ →
        M.graph.IsDanglingVertex ⟨y, Quotient.mk _ k⟩ := fun y hy ↦ by
      by_contra hnd'
      refine hall ⟨⟨y, Quotient.mk _ k⟩, M.mem_vertexSet_graph _⟩ ⟨?_, hnd'⟩ rfl
      rw [h.contractsTo_iff_below_eq]
      subst hy
      rfl
    -- so the class of `k` over `x₀` is `{k}`
    have hk₀ : ∀ j, M₀.vertexRel x₀ k j → j = k := fun j hj ↦ by
      rw [h.vertexRel_eq] at hj
      exact Setoid.eq_of_iSup_rel (C := {k})
        (fun y a b ha hab ↦ Setoid.eq_of_iSup_rel (C := {k})
          (fun hy a b ha hab ↦ by
            rw [Set.mem_singleton_iff.mp ha] at hab ⊢
            exact M.eq_of_vertexRel_of_isDanglingVertex hM (hyk y hy) hab) ha hab)
        (Set.mem_singleton k) hj
    rintro ⟨⟨y, b⟩, hB⟩ hc
    obtain ⟨j, rfl⟩ := Quotient.exists_rep b
    obtain ⟨hy, hb⟩ := hc
    have hjk : j = k := hk₀ j ((M₀.vertexRel x₀).iseqv.symm (Quotient.exact (hb j rfl)))
    subst hjk
    exact hyk y hy
  · rintro ⟨A, ⟨hc, -⟩, hk⟩
    exact hc.2 k hk

end IsLimit

end GluingDatum

end DV19
