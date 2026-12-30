/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.PictureCount
public import DV19.PartII.SplitPicture
public import DV19.PartII.PictureUnique
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Part II, Case {v2-nd4}: valency-2 limits (Var26, §5.4)

Var26, §5.4 (L1638–1941). Let the limit `M₀` of `M ∈ 𝔽𝔻_g` at `t = uv` lose one edge of `H`, with
`val w₀ = 2`, so `r₀(A) = 2` (Lemma 5.1). Let `t₂, t₃` be the two edges of `T₀` at `w₀`, and
`e 0, …, e 3` the four non-dangling edges of `G₀` at the 4-valent vertex `A` (the paper's
`e₂, …, e₅`, sizes `k₂, …, k₅`), labelled as at L1646: `e 1, e 2` lie above `t₂`, `e 3` above
`t₃`, and `k₂ ≤ k₃ ≤ k₄ ≤ k₅` (`exists_labelling`). Then `e 0` lies above `t₃`
(Configuration A, {v2-nd4-t3}, namespace `T3`) or above `t₂` (Configuration B, {v2-nd4-t2},
namespace `T2`).

A member has base tree `T_∅` (Base I: `u` a leaf, `v` trivalent) or `T₂` (Base II: `val u = val v =
2`, `t₂` at `u`). From the local properties (Var26 Prop. 2.21 = DV19 Prop. 57) and the non-dangling
`r`-formula:
* **Base I.** The vertex `C` above the leaf `u` has `r = 2`, `|C| = 2` and two edges of size 1
  above `t₁`, to the two ends `A₁, A₂` of `h₁` (both above `v`, with `r = 0`). So `A₁` carries one
  edge above `t₂` and one above `t₃` of the same size `|A₁|`: a pairing
  `[e_α, e_β; e_γ, e_δ]` with `k_α = k_β`, `k_γ = k_δ`. Picture `A₁ – C – A₂`.
* **Base II.** `A_u` above `u` and `A_v` above `v` have `r = 1` (so no dangling edges and the
  largest size is the sum of the other two), and every other vertex contracting to `A` is a
  pass-through vertex with `r = 0` that carries one edge of `G₀` across `t₁` with its size. At `u`
  either two edges above `t₂` merge into `e₁` or one splits into `e₁` and the continuation of an
  edge above `t₃`; likewise at `v`. The picture is a path of length 1, 2 or 3.

Configuration A has five shapes (`T3.Shape`), of which three occur in each subcase
(`T3.listed`); Configuration B has three, all of which occur (`T2.Shape`). The namespaces follow
the paper's case labels: `T2` is Configuration B, not the base tree `T₂` of Base II.

## Design

* The subcases of Configuration A (k₂ = k₄, k₂ = k₃ < k₄, k₂ < k₃) are not separate E/C rows:
  `T3.listed k` lists the shapes by their existence conditions (equal sizes in each pair for Base I,
  `k₂ < k_a` for a split), and `T3.listed_eq_of_k2_eq_k4`, `…_k2_eq_k3`, `…_k2_lt_k3` are the
  paper's three subcases. The last assumes only `k₂ < k₃`, so it also covers `k₂ < k₃ = k₄ < k₅`.
* Labels. The edge `e₁` of a picture, and the edges of `h₁` in Base I, carry `L.source h₁`, `h₁`
  the edge of `H(M)` above `t`, as in Constructions/V4. A pass-through edge carries the label of
  the edge of `H` through the edge of `G₀` it continues: `ℓ i`, the label in `L` of the edge of
  `H(M)` through the lift of `e i` (hypothesis `hℓ`, as in DV19's W2 rows); the compatible
  identification carries it to the member.
* Types are `Shape.type : Fin 3`, read as in `DV19.GluingDatum.CompatibleMember.HasSplitVia`: the
  member puts `e 0` and `e (type + 1)` at one end. `e₃` splitting gives Type I, `e₄` splitting Type
  II, as the figures say.

## Main definitions

* `DV19.GluingDatum.V2.T3.Shape`, `.T3.picture`, `.T3.listed`: Configuration A.
* `DV19.GluingDatum.V2.T2.Shape`, `.T2.picture`: Configuration B.

## Main statements

* `DV19.GluingDatum.V2.exists_labelling`: the labelling of L1646 and the two configurations.
* `T3.sizes`, `T2.sizes`: `k₃ + k₄ = k₂ + k₅ = |A|`, resp. `|A| = k₅ = k₂ + k₃ + k₄`.
* `T3.exists_member_of_listed` (E, PartII/V2Slot), `T3.members_complete` (C, PartII/V2Rows),
  `T3.hasSplitVia` (Type),
  `T3.card_filter_listed` (N), and the subcases `T3.listed_eq_of_k2_eq_k4`, `…_k2_eq_k3`,
  `…_k2_lt_k3`.
* `T2.exists_member_of_shape` (E, PartII/V2Slot), `T2.members_complete` (C, PartII/V2Rows),
  `T2.hasSplitVia` (Type),
  `T2.card_filter_type` (N).
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

namespace V2

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {A : V(M₀.graph)}

/-! ### Numbering four edges by size (L1646)

The combinatorial core of `exists_labelling`. Mathlib sorts (`Tuple.sort`, `Tuple.monotone_sort`)
but has nothing that controls how ties are broken, and only the two-element
`Matrix.injective_pair_iff_ne`. -/

/-- Four distinct elements of a type with four elements number it: `![p, q, r, s]` is a
bijection `Fin 4 → X`. (Mathlib has the two-element `Matrix.injective_pair_iff_ne`.) -/
theorem bijective_vecCons_four {X : Type*} [Fintype X] (hX : Fintype.card X = 4) {p q r s : X}
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
    Function.Bijective ![p, q, r, s] := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦ ?_, by simp [hX]⟩
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

/-- A numbering of a four-element type by increasing size `k` puts a strictly largest element
`y` last. It is `Tuple.sort`, read through any numbering of `X`. -/
theorem exists_equiv_fin_four_of_lt {X : Type*} [Fintype X] (hX : Fintype.card X = 4)
    (k : X → ℕ) {y : X} (hy : ∀ x, x ≠ y → k x < k y) :
    ∃ e : Fin 4 ≃ X, Monotone (k ∘ e) ∧ e 3 = y := by
  set E : Fin 4 ≃ X := (Fintype.equivFinOfCardEq hX).symm
  refine ⟨(Tuple.sort (k ∘ E)).trans E, Tuple.monotone_sort (k ∘ E), ?_⟩
  by_contra hne
  have hj := ((Tuple.sort (k ∘ E)).trans E).apply_symm_apply y
  have hle := Tuple.monotone_sort (k ∘ E) (Fin.le_last (((Tuple.sort (k ∘ E)).trans E).symm y))
  have hlt := hy _ hne
  simp only [Function.comp_apply, Equiv.trans_apply] at hle hlt hj
  rw [hj] at hle
  exact absurd hle (not_le.mpr hlt)

/-- `exists_equiv_fin_four` with one element `y` alone over `b`, larger than all the others:
numbered by size, `y` comes last and `e 1, e 2` lie over `a`. -/
theorem exists_equiv_fin_four_of_unique {X Y : Type*} [Fintype X] (hX : Fintype.card X = 4)
    (k : X → ℕ) (c : X → Y) {a b : Y} (hc : ∀ x, c x = a ∨ c x = b) {y : X}
    (hy : ∀ x, c x = b → x = y) (hcy : c y = b) (hlt : ∀ x, x ≠ y → k x < k y) :
    ∃ e : Fin 4 ≃ X, Monotone (k ∘ e) ∧ c (e 1) = a ∧ c (e 2) = a ∧ c (e 3) = b := by
  obtain ⟨e, he, he3⟩ := exists_equiv_fin_four_of_lt hX k hlt
  have hi (i : Fin 4) (hi : i ≠ 3) : c (e i) = a :=
    (hc (e i)).resolve_right fun h ↦ hi (e.injective ((hy _ h).trans he3.symm))
  exact ⟨e, he, hi 1 (by decide), hi 2 (by decide), he3 ▸ hcy⟩

/-- `exists_equiv_fin_four` with two elements `x₁, x₂` over `a` and two `y₁, y₂` over `b`, with
`k x₁ + k x₂ = k y₁ + k y₂`. The side holding a smallest element is `t₃`: if
`k y₁ ≤ k y₂`, `k x₁ ≤ k x₂` and `k y₁ ≤ k x₁`, then `y₁, x₁, x₂, y₂` is sorted. Sorting alone
does not do it, since with ties it may interleave the two sides. -/
theorem exists_equiv_fin_four_of_pairs {X Y : Type*} [Fintype X] (hX : Fintype.card X = 4)
    (k : X → ℕ) (c : X → Y) {a b : Y} (hab : a ≠ b) {x₁ x₂ y₁ y₂ : X} (hx : x₁ ≠ x₂)
    (hy : y₁ ≠ y₂) (hx₁ : c x₁ = a) (hx₂ : c x₂ = a) (hy₁ : c y₁ = b) (hy₂ : c y₂ = b)
    (hs : k x₁ + k x₂ = k y₁ + k y₂) :
    ∃ (e : Fin 4 ≃ X) (t₂ t₃ : Y), (t₂ = a ∧ t₃ = b ∨ t₂ = b ∧ t₃ = a) ∧ Monotone (k ∘ e) ∧
      c (e 1) = t₂ ∧ c (e 2) = t₂ ∧ c (e 3) = t₃ := by
  wlog h₁ : k x₁ ≤ k x₂ generalizing x₁ x₂
  · exact this hx.symm hx₂ hx₁ (by omega) (by omega)
  wlog h₂ : k y₁ ≤ k y₂ generalizing y₁ y₂
  · exact this hy.symm hy₂ hy₁ (by omega) (by omega)
  wlog h₃ : k y₁ ≤ k x₁ generalizing a b x₁ x₂ y₁ y₂
  · obtain ⟨e, t₂, t₃, ht, he⟩ := this hab.symm hy hy₁ hy₂ h₂ hx hx₁ hx₂ hs.symm h₁ (by omega)
    exact ⟨e, t₂, t₃, ht.symm, he⟩
  have hne : ∀ {x y}, c x = a → c y = b → x ≠ y := fun hx hy hxy ↦ hab (hx.symm.trans (hxy ▸ hy))
  refine ⟨Equiv.ofBijective _ (bijective_vecCons_four hX (hne hx₁ hy₁).symm (hne hx₂ hy₁).symm hy
    hx (hne hx₁ hy₂) (hne hx₂ hy₂)), a, b, .inl ⟨rfl, rfl⟩, ?_, by simpa, by simpa, by simpa⟩
  refine Fin.monotone_iff_le_succ.mpr fun i ↦ ?_
  fin_cases i <;> simp <;> omega

/-- Var26, §5.4 (L1646), the combinatorial core of `exists_labelling`. Let the four elements of
`X` have positive sizes `k`, each lying over `a` or over `b` (`a ≠ b`), with the sizes over `a`
and over `b` adding up to at most `N` each and to `2N` in all. Then they can be numbered
`0, …, 3` by increasing size with `1, 2` over one of `a, b` (`t₂`) and `3` over the other (`t₃`).
Both sums are `N`, so each side has one to three elements: with two on each side the side of a
smallest element is `t₃` (`exists_equiv_fin_four_of_pairs`); with one alone, it is the largest
and its side is `t₃` (`exists_equiv_fin_four_of_unique`). -/
theorem exists_equiv_fin_four {X Y : Type*} [Fintype X] [DecidableEq Y]
    (hX : Fintype.card X = 4) (k : X → ℕ) (hk : ∀ x, 0 < k x) (c : X → Y) {a b : Y}
    (hab : a ≠ b) (hc : ∀ x, c x = a ∨ c x = b) {N : ℕ} (ha : ∑ x with c x = a, k x ≤ N)
    (hb : ∑ x with c x = b, k x ≤ N) (hN : ∑ x, k x = 2 * N) :
    ∃ (e : Fin 4 ≃ X) (t₂ t₃ : Y), (t₂ = a ∧ t₃ = b ∨ t₂ = b ∧ t₃ = a) ∧ Monotone (k ∘ e) ∧
      c (e 1) = t₂ ∧ c (e 2) = t₂ ∧ c (e 3) = t₃ := by
  classical
  have hSb : (Finset.univ.filter fun x ↦ c x = b) = Finset.univ.filter fun x ↦ ¬ c x = a := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hc x with h | h <;> simp [h, hab, hab.symm]
  have hsum := Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ c x = a) k
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x ↦ c x = a)
  rw [← hSb] at hsum hcard
  rw [Finset.card_univ, hX] at hcard
  set Sa := Finset.univ.filter fun x ↦ c x = a
  set Sb := Finset.univ.filter fun x ↦ c x = b
  have hmA (x : X) : x ∈ Sa ↔ c x = a := by simp [Sa]
  have hmB (x : X) : x ∈ Sb ↔ c x = b := by simp [Sb]
  have hsa : ∑ x ∈ Sa, k x = N := by omega
  have hsb : ∑ x ∈ Sb, k x = N := by omega
  have hla : Sa.card ≤ ∑ x ∈ Sa, k x := by
    simpa using Finset.card_nsmul_le_sum Sa k 1 fun x _ ↦ hk x
  have hlb : Sb.card ≤ ∑ x ∈ Sb, k x := by
    simpa using Finset.card_nsmul_le_sum Sb k 1 fun x _ ↦ hk x
  have hA0 : Sa.card ≠ 0 := fun h0 ↦ by
    rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hsa
    omega
  have hB0 : Sb.card ≠ 0 := fun h0 ↦ by
    rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hsb
    omega
  rcases (by omega : Sa.card = 1 ∨ Sa.card = 2 ∨ Sa.card = 3) with h1 | h2 | h3
  · -- one over `a`, the largest; three over `b`
    obtain ⟨y, hSa⟩ := Finset.card_eq_one.mp h1
    obtain ⟨x₁, x₂, x₃, h12, h13, h23, hSb'⟩ := Finset.card_eq_three.mp (by omega : Sb.card = 3)
    rw [hSa, Finset.sum_singleton] at hsa
    rw [hSb', Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at hsb
    have hy (x : X) (hx : c x = a) : x = y := by
      rw [← hmA, hSa] at hx; simpa using hx
    have hlt (x : X) (hx : x ≠ y) : k x < k y := by
      have hxb : x ∈ Sb := (hmB x).mpr ((hc x).resolve_left fun h ↦ hx (hy x h))
      rw [hSb'] at hxb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxb
      have := hk x₁; have := hk x₂; have := hk x₃
      rcases hxb with rfl | rfl | rfl <;> omega
    obtain ⟨e, he, h1', h2', h3'⟩ := exists_equiv_fin_four_of_unique hX k c (a := b) (b := a)
      (fun x ↦ (hc x).symm) hy ((hmA y).mp (hSa ▸ Finset.mem_singleton_self y)) hlt
    exact ⟨e, b, a, .inr ⟨rfl, rfl⟩, he, h1', h2', h3'⟩
  · -- two over each
    obtain ⟨x₁, x₂, hx, hSa⟩ := Finset.card_eq_two.mp h2
    obtain ⟨y₁, y₂, hy, hSb'⟩ := Finset.card_eq_two.mp (by omega : Sb.card = 2)
    rw [hSa, Finset.sum_pair hx] at hsa
    rw [hSb', Finset.sum_pair hy] at hsb
    have hA (x : X) (hx : x ∈ ({x₁, x₂} : Finset X)) : c x = a := (hmA x).mp (hSa ▸ hx)
    have hB (x : X) (hx : x ∈ ({y₁, y₂} : Finset X)) : c x = b := (hmB x).mp (hSb' ▸ hx)
    exact exists_equiv_fin_four_of_pairs hX k c hab hx hy (hA _ (by simp)) (hA _ (by simp))
      (hB _ (by simp)) (hB _ (by simp)) (by omega)
  · -- three over `a`; one over `b`, the largest
    obtain ⟨y, hSb'⟩ := Finset.card_eq_one.mp (by omega : Sb.card = 1)
    obtain ⟨x₁, x₂, x₃, h12, h13, h23, hSa⟩ := Finset.card_eq_three.mp h3
    rw [hSb', Finset.sum_singleton] at hsb
    rw [hSa, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at hsa
    have hy (x : X) (hx : c x = b) : x = y := by
      rw [← hmB, hSb'] at hx; simpa using hx
    have hlt (x : X) (hx : x ≠ y) : k x < k y := by
      have hxa : x ∈ Sa := (hmA x).mpr ((hc x).resolve_right fun h ↦ hx (hy x h))
      rw [hSa] at hxa
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxa
      have := hk x₁; have := hk x₂; have := hk x₃
      rcases hxa with rfl | rfl | rfl <;> omega
    obtain ⟨e, he, h1', h2', h3'⟩ := exists_equiv_fin_four_of_unique hX k c hc hy
      ((hmB y).mp (hSb' ▸ Finset.mem_singleton_self y)) hlt
    exact ⟨e, a, b, .inl ⟨rfl, rfl⟩, he, h1', h2', h3'⟩

/-- Degenerate check: all four sizes equal, two on each side, read off as `t₃, t₂, t₂, t₃`. -/
example : ∃ (e : Fin 4 ≃ Fin 4) (t₂ t₃ : Bool), (t₂ = true ∧ t₃ = false ∨
    t₂ = false ∧ t₃ = true) ∧ Monotone ((fun _ ↦ 1) ∘ e) ∧ ![true, true, false, false] (e 1) = t₂ ∧
    ![true, true, false, false] (e 2) = t₂ ∧ ![true, true, false, false] (e 3) = t₃ :=
  exists_equiv_fin_four (by simp) (fun _ ↦ 1) (fun _ ↦ Nat.one_pos) ![true, true, false, false]
    (by decide) (fun i ↦ by fin_cases i <;> simp) (N := 2) (by decide) (by decide)
    (by decide)

/-! ### The vertex `A` and the `r`-formula -/

/-- Var26, §5.4 (L1641), from Lemma 5.1: if the limit loses one edge of `H`, the vertex `A` with
`nd(A) = 4` lies above `w₀` (it is the unique 4-valent vertex of
`DV19.GluingDatum.IsLimit.nontrivalent_vertex`). -/
theorem vertexMap_eq_of_ndDegree_eq_four {u v : V(T)} (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hA : M₀.graph.ndDegree A.val = 4) :
    M₀.toDTMorphism.vertexMap A = contractVertex {t.val} u := by
  obtain ⟨A', hA'w, -, -, hB⟩ := h.nontrivalent_vertex huv hM hg hH
  obtain rfl : A = A' := by_contra fun hne ↦ by have := (hB A hne).1; omega
  exact hA'w

/-- Var26, §5.4 (L1648–1650, L1866–1868). If `val w₀ = 2`, then `r₀(A) = 4 - val w₀ = 2` at the
4-valent vertex `A` (Lemma 5.1, `DV19.GluingDatum.IsLimit.nontrivalent_vertex`), so the
non-dangling `r`-formula (Var26 Lemma 2.20 = DV19 Lemma 54,
`DV19.DTMorphism.DanglingNoGlue.r_eq`) gives `k₂ + k₃ + k₄ + k₅ = 2|A|`, for any numbering `e` of
the non-dangling edges at `A`. -/
theorem sum_edgeIndex_eq {u v : V(T)} (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g)
    (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val) :
    ∑ i, M₀.edgeIndex (e i).val = 2 * M₀.vertexIndex A := by
  classical
  have hr : M₀.toDTMorphism.r A = 2 := by
    obtain ⟨A', -, -, hr, hB⟩ := h.nontrivalent_vertex huv hM hg hH
    obtain rfl : A = A' := by_contra fun hne ↦ by have := (hB A hne).1; omega
    rw [hr, hw]
    norm_num
  have hdng : M₀.toDTMorphism.DanglingNoGlue :=
    h.danglingNoGlue hg (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.2.1
  have hreq := DTMorphism.DanglingNoGlue.r_eq M₀.toDTMorphism hdng A
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have := Fintype.ofFinite (M₀.graph.ndEdges A.val)
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype,
    ← Fintype.sum_equiv e (fun i ↦ (M₀.toDTMorphism.edgeIndex (e i).val : ℤ)) _ fun _ ↦ rfl, hr,
    hA] at hreq
  change (2 : ℤ) = ((4 : ℕ) : ℤ) - 2 + 2 * (M₀.vertexIndex A : ℤ) -
    ∑ i, (M₀.edgeIndex (e i).val : ℤ) at hreq
  have : ((∑ i, M₀.edgeIndex (e i).val : ℕ) : ℤ) = 2 * M₀.vertexIndex A := by
    push_cast at hreq ⊢
    linarith
  exact_mod_cast this

/-- Var26, §5.4 (L1641–1646). If `val w₀ = 2`, the four non-dangling edges of `G₀` at the 4-valent
vertex `A` lie above the two edges `t₂ ≠ t₃` of `T₀` at `w₀` (no-return), and they can be labelled
as the paper does: `e 1, e 2` above `t₂`, `e 3` above `t₃`, and `k₂ ≤ k₃ ≤ k₄ ≤ k₅`. Then `e 0`
lies above `t₃` (Configuration A, two edges above each) or above `t₂` (Configuration B, three
above `t₂`). In A, `e 0` is a smallest edge and `t₃` the edge below it; in B, `e 3` is the edge
alone above `t₃`, the largest (`T2.sizes`). -/
theorem exists_labelling {u v : V(T)} (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g)
    (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (hA : M₀.graph.ndDegree A.val = 4) :
    ∃ (e : Fin 4 ≃ M₀.graph.ndEdges A.val) (t₂ t₃ : E(T.contract {t.val})),
      W4.edgesAt t u = {t₂, t₃} ∧ t₂ ≠ t₃ ∧ (Monotone fun i ↦ M₀.edgeIndex (e i).val) ∧
      (e 1).val.val.1 = t₂ ∧ (e 2).val.val.1 = t₂ ∧ (e 3).val.val.1 = t₃ ∧
      ((e 0).val.val.1 = t₃ ∨ (e 0).val.val.1 = t₂) := by
  classical
  have hAw := vertexMap_eq_of_ndDegree_eq_four huv hM h hg hH hA
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have := Fintype.ofFinite (M₀.graph.ndEdges A.val)
  have hX : Fintype.card (M₀.graph.ndEdges A.val) = 4 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← ndDegree_eq_ncard_ndEdges, hA]
  -- the two edges `a ≠ b` of `T₀` at `w₀`
  have h2 : (W4.edgesAt t u).ncard = 2 := by
    rw [← hw, degree_eq_incidenceCount, incidenceCount_def]
    have : Subtype.val '' W4.edgesAt t u =
        (T.contract {t.val}).incidenceSet (contractVertex {t.val} u).val := by
      ext s
      exact ⟨fun ⟨s', hs', hss'⟩ ↦ hss' ▸ hs', fun hs ↦ ⟨⟨s, hs.edge_mem⟩, hs, rfl⟩⟩
    rw [← this, Set.ncard_image_of_injective _ Subtype.val_injective]
  obtain ⟨a, b, hab, hE⟩ := Set.ncard_eq_two.mp h2
  -- every non-dangling edge at `A` lies above `a` or `b`
  set k : M₀.graph.ndEdges A.val → ℕ := fun x ↦ M₀.edgeIndex x.val
  set c : M₀.graph.ndEdges A.val → E(T.contract {t.val}) := fun x ↦ x.val.val.1
  have hcE (x : M₀.graph.ndEdges A.val) : c x ∈ W4.edgesAt t u := by
    have := M₀.toDTMorphism.map_inc x.prop.1
    rw [hAw] at this
    exact this
  have hc (x : M₀.graph.ndEdges A.val) : c x = a ∨ c x = b := by
    have := hcE x
    rwa [hE, Set.mem_insert_iff, Set.mem_singleton_iff] at this
  -- balancing: the sizes above each edge at `w₀` add up to at most `|A|`
  have hside (s : E(T.contract {t.val})) (hs : s ∈ W4.edgesAt t u) :
      ∑ x with c x = s, k x ≤ M₀.vertexIndex A := by
    have := M₀.toDTMorphism.sum_edgeIndex_le_vertexIndex (A := A) (t := s) (by rw [hAw]; exact hs)
      ((Finset.univ.filter fun x ↦ c x = s).map (Function.Embedding.subtype _)) fun y hy ↦ by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
        exact ⟨x.prop.1, (Finset.mem_filter.mp hx).2⟩
    rwa [Finset.sum_map] at this
  -- the `r`-formula: the sizes add up to `2|A|`
  have hN : ∑ x, k x = 2 * M₀.vertexIndex A := by
    set E := (Fintype.equivFinOfCardEq hX).symm
    rw [← Fintype.sum_equiv E (fun i ↦ k (E i)) k fun _ ↦ rfl]
    exact sum_edgeIndex_eq huv hM h hg hH hw hA E
  obtain ⟨e, t₂, t₃, ht, hmono, h1, h2, h3⟩ := exists_equiv_fin_four hX k
    (fun x ↦ M₀.edgeIndex_pos _) c hab hc (hside a (hE ▸ Set.mem_insert _ _))
    (hside b (hE ▸ Set.mem_insert_of_mem _ rfl)) hN
  refine ⟨e, t₂, t₃, ?_, ?_, hmono, h1, h2, h3, ?_⟩
  · rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hE
    · rw [hE, Set.pair_comm]
  · rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hab, hab.symm]
  · rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hc (e 0)).symm
    · exact hc (e 0)

/-! ### Configuration A: {v2-nd4-t3} -/

namespace T3

/-- Var26, §5.4, Configuration A (L1663–1864). The shapes of the members when `e₂, e₅` lie above
`t₃` and `e₃, e₄` above `t₂`. Each is one figure of the paper. -/
inductive Shape where
  /-- Base I, the pairing `[e₃, e₂; e₄, e₅]` (Type I): needs `k₂ = k₃` and `k₄ = k₅`
  (L1664, L1737; Figs. 204, 141). -/
  | pair23
  /-- Base I, the pairing `[e₃, e₅; e₄, e₂]` (Type II): needs `k₂ = k₄` and `k₃ = k₅` (L1664;
  Fig. 143). -/
  | pair24
  /-- Base II: `e₃` splits above `u` into `e₁` and the continuation of `e₂`, and `e₁` and the
  continuation of `e₄` merge into `e₅` above `v` (Type I): needs `k₂ < k₃` (L1803; Fig. 130). -/
  | split3
  /-- Base II: `e₄` splits above `u` into `e₁` and the continuation of `e₂`, and `e₁` and the
  continuation of `e₃` merge into `e₅` above `v` (Type II): needs `k₂ < k₄` (L1737, L1803; Figs.
  140, 132). -/
  | split4
  /-- Base II: `e₃, e₄` merge into `e₁` above `u` and `e₁` splits into `e₂, e₅` above `v`
  (Type III): always (L1664, L1737, L1803; Figs. 144, 139, 133). -/
  | merge
  deriving DecidableEq, Fintype

/-- Var26, §5.1 (L1229–1234) and §5.4 (L1663–1864). The Type of a shape, as `s : Fin 3`: the
member puts `e 0` and `e (s + 1)` at one end of its contracted edge of `H` (Type I, II, III for
`s = 0, 1, 2`). -/
def Shape.type : Shape → Fin 3
  | .pair23 => 0
  | .split3 => 0
  | .pair24 => 1
  | .split4 => 1
  | .merge => 2

/-- Var26, §5.4 (L1639). The edges of `T₀` at `w₀` that a member of shape `σ` puts at the end `u`
of its contracted edge, given the edge `t₂`: none on Base I (`u` is the leaf of `T_∅`), `t₂` on
Base II (`T₂`). -/
def Shape.sideAtU {γ : Type*} (t₂ : γ) : Shape → Set γ
  | .pair23 => ∅
  | .pair24 => ∅
  | .split3 => {t₂}
  | .split4 => {t₂}
  | .merge => {t₂}

/-- Var26, §5.4, Configuration A (L1663–1864). The condition on the sizes `k i = |e i|` under
which a member of shape `σ` exists: equal sizes in each pair for Base I, `k₂ < k_a` for the split
of `e_a` (so `k₁ = k_a - k₂ ≥ 1`), none for the double merge. -/
def Shape.Occurs (k : Fin 4 → ℕ) : Shape → Prop
  | .pair23 => k 0 = k 1 ∧ k 2 = k 3
  | .pair24 => k 0 = k 2 ∧ k 1 = k 3
  | .split3 => k 0 < k 1
  | .split4 => k 0 < k 2
  | .merge => True

instance (k : Fin 4 → ℕ) : DecidablePred (Shape.Occurs k)
  | .pair23 => inferInstanceAs (Decidable (k 0 = k 1 ∧ k 2 = k 3))
  | .pair24 => inferInstanceAs (Decidable (k 0 = k 2 ∧ k 1 = k 3))
  | .split3 => inferInstanceAs (Decidable (k 0 < k 1))
  | .split4 => inferInstanceAs (Decidable (k 0 < k 2))
  | .merge => inferInstanceAs (Decidable True)

/-- Var26, §5.4, Configuration A (L1663–1864). The shapes of the members, for the sizes
`k i = |e i|`: those whose condition `DV19.GluingDatum.V2.T3.Shape.Occurs` holds. -/
def listed (k : Fin 4 → ℕ) : Finset Shape :=
  Finset.univ.filter (Shape.Occurs k)

/-- Subcase {v2-nd4-t3-k2=k4} with all sizes 2, `|A| = 4` (Figs. 142, 204, 143, 144). -/
example : listed ![2, 2, 2, 2] = {.pair23, .pair24, .merge} := by
  decide

/-- Subcase {v2-nd4-t3-k2=k3}: `k = (1, 1, 2, 2)`, `|A| = 3`. -/
example : listed ![1, 1, 2, 2] = {.pair23, .split4, .merge} := by
  decide

/-- Subcase {v2-nd4-t3-k2<k3}: `k = (1, 2, 3, 4)`, `|A| = 5`. -/
example : listed ![1, 2, 3, 4] = {.split3, .split4, .merge} := by
  decide

/-- The subcase `k₂ < k₃ = k₄ < k₅`: `k = (1, 2, 2, 3)`, `|A| = 4`. The two splits and the merge, as
in {v2-nd4-t3-k2<k3}. -/
example : listed ![1, 2, 2, 3] = {.split3, .split4, .merge} := by
  decide

/-- Degenerate: all sizes `0` (no such edges exist). -/
example : listed ![0, 0, 0, 0] = {.pair23, .pair24, .merge} := by
  decide

/-- Sizes violating `k₃ + k₄ = k₂ + k₅` (not a Configuration A wall): Type I and II have no
listed shape, so the count `T3.card_filter_listed` needs that hypothesis. -/
example : listed ![1, 1, 1, 2] = {.merge} := by
  decide

/-- One shape of each Type at the wall of this subcase. -/
example : ∀ s : Fin 3, ((listed ![1, 2, 2, 3]).filter fun σ ↦ σ.type = s).card = 1 := by
  decide

/-- Var26, §5.4, Configuration A (L1663–1864). The picture at `A` of the member of shape `σ`, with
`k i = |e i|`, the labels `ℓ i` of the edges of `H` through the `e i`, and the label `ℓ₁` of the
contracted edge of `H`:
* `pair23`, `pair24` (Base I): `A₁ –e– C –e'– A₂` with sizes `k₂, 2, k₅`, edges of size 1 in `h₁`,
  the pair with `e₂` at `A₁`;
* `split3`: `B –e'– A_u –e₁– A_v –e''– B'`, sizes `k₂, k₃, k₅, k₄`, edges `k₂, k₃ - k₂, k₄` with
  labels `ℓ₂, ℓ₁, ℓ₄`; `e₂` at `B` (above `v`), `e₃` at `A_u`, `e₅` at `A_v`, `e₄` at `B'`;
* `split4`: the same with `e₃` and `e₄` exchanged;
* `merge`: `A_u –e₁– A_v`, sizes `|A|, |A|`, `e₁` of size `|A|`; `e₃, e₄` at `A_u`.
(`ℕ` subtraction: `k₂ ≤ k₃ ≤ k₄`, and `k₂ < k_a` for a listed split.) -/
noncomputable def picture (e : Fin 4 ≃ M₀.graph.ndEdges A.val) (ℓ : Fin 4 → Fin m) (ℓ₁ : Fin m)
    (σ : Shape) : LocalPicture M₀ A m :=
  let k : Fin 4 → ℕ := fun i ↦ M₀.edgeIndex (e i).val
  match σ with
  | .pair23 =>
    { length := 2, vertexSize := ![k 0, 2, k 3], edgeSize := ![1, 1], edgeLabel := ![ℓ₁, ℓ₁],
      attach := fun x ↦ ![0, 0, 2, 2] (e.symm x) }
  | .pair24 =>
    { length := 2, vertexSize := ![k 0, 2, k 3], edgeSize := ![1, 1], edgeLabel := ![ℓ₁, ℓ₁],
      attach := fun x ↦ ![0, 2, 0, 2] (e.symm x) }
  | .split3 =>
    { length := 3, vertexSize := ![k 0, k 1, k 3, k 2], edgeSize := ![k 0, k 1 - k 0, k 2],
      edgeLabel := ![ℓ 0, ℓ₁, ℓ 2], attach := fun x ↦ ![0, 1, 3, 2] (e.symm x) }
  | .split4 =>
    { length := 3, vertexSize := ![k 0, k 2, k 3, k 1], edgeSize := ![k 0, k 2 - k 0, k 1],
      edgeLabel := ![ℓ 0, ℓ₁, ℓ 1], attach := fun x ↦ ![0, 3, 1, 2] (e.symm x) }
  | .merge =>
    { length := 1, vertexSize := ![M₀.vertexIndex A, M₀.vertexIndex A],
      edgeSize := ![M₀.vertexIndex A], edgeLabel := ![ℓ₁],
      attach := fun x ↦ ![1, 0, 0, 1] (e.symm x) }

/-- Var26, §5.4 (L1663–1864), N row: for sizes with `k₂ ≤ k₃ ≤ k₄` and `k₃ + k₄ = k₂ + k₅`
(`DV19.GluingDatum.V2.T3.sizes`), each Type has exactly one listed shape: Type I is `pair23` if
`k₂ = k₃` and `split3` if `k₂ < k₃`, Type II is `pair24` if `k₂ = k₄` and `split4` if `k₂ < k₄`,
Type III is `merge`. -/
theorem card_filter_listed (k : Fin 4 → ℕ) (hk : Monotone k) (hs : k 1 + k 2 = k 0 + k 3)
    (s : Fin 3) : ((listed k).filter fun σ ↦ σ.type = s).card = 1 := by
  have h01 : k 0 ≤ k 1 := hk (by decide)
  have h12 : k 1 ≤ k 2 := hk (by decide)
  rw [Finset.card_eq_one]
  -- the filter is `{σ₀}`, where `σ₀` is read off the sizes
  have key : ∀ σ₀ : Shape, σ₀.type = s → σ₀.Occurs k →
      (∀ σ : Shape, σ.type = s → σ.Occurs k → σ = σ₀) →
      ∃ a, (listed k).filter (fun σ ↦ σ.type = s) = {a} := by
    intro σ₀ h₀ hσ₀ huniq
    refine ⟨σ₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun σ hσ ↦ ?_⟩⟩
    · simpa [listed] using ⟨hσ₀, h₀⟩
    · simp only [listed, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      exact huniq σ hσ.2 hσ.1
  fin_cases s
  · rcases h01.eq_or_lt with h | h
    · refine key .pair23 rfl ⟨h, by omega⟩ fun σ hσ hO ↦ ?_
      cases σ <;> simp_all [Shape.Occurs, Shape.type]
    · refine key .split3 rfl h fun σ hσ hO ↦ ?_
      cases σ <;> simp_all [Shape.Occurs, Shape.type]
  · rcases (h01.trans h12).eq_or_lt with h | h
    · refine key .pair24 rfl ⟨h, by omega⟩ fun σ hσ hO ↦ ?_
      cases σ <;> simp_all [Shape.Occurs, Shape.type]
    · refine key .split4 rfl h fun σ hσ hO ↦ ?_
      cases σ <;> simp_all [Shape.Occurs, Shape.type]
  · refine key .merge rfl trivial fun σ hσ hO ↦ ?_
    cases σ <;> simp_all [Shape.Occurs, Shape.type]

/-- Var26, §5.4, Subcase {v2-nd4-t3-k2=k4} (L1663–1734): if `k₂ = k₄` (so all four sizes are
`|A|/2`), the members are the two Base I pairings (Types I and II) and the double merge
(Type III). -/
theorem listed_eq_of_k2_eq_k4 (k : Fin 4 → ℕ) (hk : Monotone k) (hs : k 1 + k 2 = k 0 + k 3)
    (h : k 0 = k 2) : listed k = {.pair23, .pair24, .merge} := by
  have h01 : k 0 ≤ k 1 := hk (by decide)
  have h12 : k 1 ≤ k 2 := hk (by decide)
  ext σ
  cases σ <;> simp [listed, Shape.Occurs] <;> omega

/-- Var26, §5.4, Subcase {v2-nd4-t3-k2=k3} (L1736–1800): if `k₂ = k₃ < k₄` (so `k₄ = k₅`), the
members are the Base I pairing `[e₃, e₂; e₄, e₅]` (Type I), the split of `e₄` (Type II) and the
double merge (Type III). -/
theorem listed_eq_of_k2_eq_k3 (k : Fin 4 → ℕ) (hs : k 1 + k 2 = k 0 + k 3)
    (h : k 0 = k 1) (h' : k 1 < k 2) : listed k = {.pair23, .split4, .merge} := by
  ext σ
  cases σ <;> simp [listed, Shape.Occurs] <;> omega

/-- Var26, §5.4, Subcase {v2-nd4-t3-k2<k3} (L1802–1864), with `k₂ < k₃ = k₄ < k₅` included: if `k₂ <
k₃`, there is no Base I member, and the members are the splits of `e₃` (Type I) and `e₄` (Type II)
and the double merge (Type III). -/
theorem listed_eq_of_k2_lt_k3 (k : Fin 4 → ℕ) (hk : Monotone k) (h : k 0 < k 1) :
    listed k = {.split3, .split4, .merge} := by
  have h12 : k 1 ≤ k 2 := hk (by decide)
  ext σ
  cases σ <;> simp [listed, Shape.Occurs] <;> omega

section Statements

variable {u v : V(T)}

/-- Var26, §5.4, Configuration A (L1648–1661). If `e₃, e₄` lie above `t₂` and `e₂, e₅` above
`t₃`, the non-dangling `r`-formula at `A` (`r₀(A) = 2`) gives `k₂ + k₃ + k₄ + k₅ = 2|A|`, and the
two sums over `t₂` and `t₃` are at most `|A|`, so `k₃ + k₄ = k₂ + k₅ = |A|`. (`t₂ ≠ t₃` follows:
otherwise `2|A| ≤ |A|`.) -/
theorem sizes (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val)
    {t₂ t₃ : E(T.contract {t.val})} (he₂ : (e 1).val.val.1 = t₂ ∧ (e 2).val.val.1 = t₂)
    (he₃ : (e 0).val.val.1 = t₃ ∧ (e 3).val.val.1 = t₃) :
    M₀.edgeIndex (e 1).val + M₀.edgeIndex (e 2).val = M₀.vertexIndex A ∧
      M₀.edgeIndex (e 0).val + M₀.edgeIndex (e 3).val = M₀.vertexIndex A := by
  have hsum := sum_edgeIndex_eq huv hM h hg hH hw hA e
  rw [Fin.sum_univ_four] at hsum
  have hne {i j : Fin 4} (hij : i ≠ j) : (e i).val ≠ (e j).val := fun h' ↦
    hij (e.injective (Subtype.ext h'))
  have h12 : M₀.edgeIndex (e 1).val + M₀.edgeIndex (e 2).val ≤ M₀.vertexIndex A :=
    M₀.toDTMorphism.edgeIndex_add_le_vertexIndex (e 1).prop.1 (e 2).prop.1 (hne (by decide))
      (he₂.1.trans he₂.2.symm)
  have h03 : M₀.edgeIndex (e 0).val + M₀.edgeIndex (e 3).val ≤ M₀.vertexIndex A :=
    M₀.toDTMorphism.edgeIndex_add_le_vertexIndex (e 0).prop.1 (e 3).prop.1 (hne (by decide))
      (he₃.1.trans he₃.2.symm)
  omega

omit [(T.contract {t.val}).Loopless] in
/-- Var26, §5.4, Configuration A (L1663–1864): the member with the picture
`DV19.GluingDatum.V2.T3.picture e ℓ ℓ₁ σ` has the Type of `σ`. The vertices of the picture with
three non-dangling edges (picture edges and attached edges of `G₀`) are the ends of the contracted
edge of `H`, which is the edge `A₁ – C – A₂` on Base I and `e₁` on Base II; without it, the
picture falls into the two components named by the Type. -/
theorem hasSplitVia (L : M.Labelling m m) (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (e : Fin 4 ≃ M₀.graph.ndEdges A.val)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit) (σ : Shape)
    (ℓ : Fin 4 → Fin m) (ℓ₁ : Fin m) (hP : N.HasPictureVia f A (picture e ℓ ℓ₁ σ)) :
    N.HasSplitVia f A {e 0, e σ.type.succ} := by
  cases σ
  · -- pair23: `A₁ = B₀` (`e₂`, `e₃`) and `A₂ = B₂` (`e₄`, `e₅`), joined through `C`.
    have hB₀ : Multiset.card ((picture e ℓ ℓ₁ .pair23).edgesAt 0) +
        Nat.card {x // (picture e ℓ ℓ₁ .pair23).attach x = 0} = 3 := by
      rw [LocalPicture.card_edgesAt]
      change (Finset.univ.filter fun j : Fin 2 ↦ j.castSucc = (0 : Fin 3) ∨ j.succ = 0).card +
        Nat.card {x // (![0, 0, 2, 2] : Fin 4 → Fin 3) (e.symm x) = 0} = 3
      rw [LocalPicture.natCard_attach_eq e (![0, 0, 2, 2] : Fin 4 → Fin 3)]
      decide
    have hB₂ : Multiset.card ((picture e ℓ ℓ₁ .pair23).edgesAt 2) +
        Nat.card {x // (picture e ℓ ℓ₁ .pair23).attach x = 2} = 3 := by
      rw [LocalPicture.card_edgesAt]
      change (Finset.univ.filter fun j : Fin 2 ↦ j.castSucc = (2 : Fin 3) ∨ j.succ = 2).card +
        Nat.card {x // (![0, 0, 2, 2] : Fin 4 → Fin 3) (e.symm x) = 2} = 3
      rw [LocalPicture.natCard_attach_eq e (![0, 0, 2, 2] : Fin 4 → Fin 3)]
      decide
    have key := CompatibleMember.hasSplitVia_of_hasPictureVia (P := picture e ℓ ℓ₁ .pair23) hM hg
      N hN f hP 0 2 (show (0 : Fin 3) < 2 by decide) hB₀ hB₂ fun x ↦ by
        change (![0, 0, 2, 2] : Fin 4 → Fin 3) (e.symm x) ≤ 0 ∨
          (2 : Fin 3) ≤ (![0, 0, 2, 2] : Fin 4 → Fin 3) (e.symm x)
        generalize e.symm x = j
        revert j
        decide
    convert key using 1
    ext x
    obtain ⟨j, rfl⟩ := e.surjective x
    change e j ∈ ({e 0, e 1} : Set (M₀.graph.ndEdges A.val)) ↔
      (![0, 0, 2, 2] : Fin 4 → Fin 3) (e.symm (e j)) ≤ 0
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
      EmbeddingLike.apply_eq_iff_eq, Equiv.symm_apply_apply]
    revert j
    decide
  · -- pair24: `A₁ = B₀` (`e₂`, `e₄`) and `A₂ = B₂` (`e₃`, `e₅`), joined through `C`.
    have hB₀ : Multiset.card ((picture e ℓ ℓ₁ .pair24).edgesAt 0) +
        Nat.card {x // (picture e ℓ ℓ₁ .pair24).attach x = 0} = 3 := by
      rw [LocalPicture.card_edgesAt]
      change (Finset.univ.filter fun j : Fin 2 ↦ j.castSucc = (0 : Fin 3) ∨ j.succ = 0).card +
        Nat.card {x // (![0, 2, 0, 2] : Fin 4 → Fin 3) (e.symm x) = 0} = 3
      rw [LocalPicture.natCard_attach_eq e (![0, 2, 0, 2] : Fin 4 → Fin 3)]
      decide
    have hB₂ : Multiset.card ((picture e ℓ ℓ₁ .pair24).edgesAt 2) +
        Nat.card {x // (picture e ℓ ℓ₁ .pair24).attach x = 2} = 3 := by
      rw [LocalPicture.card_edgesAt]
      change (Finset.univ.filter fun j : Fin 2 ↦ j.castSucc = (2 : Fin 3) ∨ j.succ = 2).card +
        Nat.card {x // (![0, 2, 0, 2] : Fin 4 → Fin 3) (e.symm x) = 2} = 3
      rw [LocalPicture.natCard_attach_eq e (![0, 2, 0, 2] : Fin 4 → Fin 3)]
      decide
    have key := CompatibleMember.hasSplitVia_of_hasPictureVia (P := picture e ℓ ℓ₁ .pair24) hM hg
      N hN f hP 0 2 (show (0 : Fin 3) < 2 by decide) hB₀ hB₂ fun x ↦ by
        change (![0, 2, 0, 2] : Fin 4 → Fin 3) (e.symm x) ≤ 0 ∨
          (2 : Fin 3) ≤ (![0, 2, 0, 2] : Fin 4 → Fin 3) (e.symm x)
        generalize e.symm x = j
        revert j
        decide
    convert key using 1
    ext x
    obtain ⟨j, rfl⟩ := e.surjective x
    change e j ∈ ({e 0, e 2} : Set (M₀.graph.ndEdges A.val)) ↔
      (![0, 2, 0, 2] : Fin 4 → Fin 3) (e.symm (e j)) ≤ 0
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
      EmbeddingLike.apply_eq_iff_eq, Equiv.symm_apply_apply]
    revert j
    decide
  · -- split3: `A_u = B₁` (`e₃`; `e₂` beyond) and `A_v = B₂` (`e₅`; `e₄` beyond).
    have hB₁ : Multiset.card ((picture e ℓ ℓ₁ .split3).edgesAt 1) +
        Nat.card {x // (picture e ℓ ℓ₁ .split3).attach x = 1} = 3 := by
      rw [LocalPicture.card_edgesAt]
      change (Finset.univ.filter fun j : Fin 3 ↦ j.castSucc = (1 : Fin 4) ∨ j.succ = 1).card +
        Nat.card {x // (![0, 1, 3, 2] : Fin 4 → Fin 4) (e.symm x) = 1} = 3
      rw [LocalPicture.natCard_attach_eq e (![0, 1, 3, 2] : Fin 4 → Fin 4)]
      decide
    have hB₂ : Multiset.card ((picture e ℓ ℓ₁ .split3).edgesAt 2) +
        Nat.card {x // (picture e ℓ ℓ₁ .split3).attach x = 2} = 3 := by
      rw [LocalPicture.card_edgesAt]
      change (Finset.univ.filter fun j : Fin 3 ↦ j.castSucc = (2 : Fin 4) ∨ j.succ = 2).card +
        Nat.card {x // (![0, 1, 3, 2] : Fin 4 → Fin 4) (e.symm x) = 2} = 3
      rw [LocalPicture.natCard_attach_eq e (![0, 1, 3, 2] : Fin 4 → Fin 4)]
      decide
    have key := CompatibleMember.hasSplitVia_of_hasPictureVia (P := picture e ℓ ℓ₁ .split3) hM hg
      N hN f hP 1 2 (show (1 : Fin 4) < 2 by decide) hB₁ hB₂ fun x ↦ by
        change (![0, 1, 3, 2] : Fin 4 → Fin 4) (e.symm x) ≤ 1 ∨
          (2 : Fin 4) ≤ (![0, 1, 3, 2] : Fin 4 → Fin 4) (e.symm x)
        generalize e.symm x = j
        revert j
        decide
    convert key using 1
    ext x
    obtain ⟨j, rfl⟩ := e.surjective x
    change e j ∈ ({e 0, e 1} : Set (M₀.graph.ndEdges A.val)) ↔
      (![0, 1, 3, 2] : Fin 4 → Fin 4) (e.symm (e j)) ≤ 1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
      EmbeddingLike.apply_eq_iff_eq, Equiv.symm_apply_apply]
    revert j
    decide
  · -- split4: `A_u = B₁` (`e₄`; `e₂` beyond) and `A_v = B₂` (`e₅`; `e₃` beyond).
    have hB₁ : Multiset.card ((picture e ℓ ℓ₁ .split4).edgesAt 1) +
        Nat.card {x // (picture e ℓ ℓ₁ .split4).attach x = 1} = 3 := by
      rw [LocalPicture.card_edgesAt]
      change (Finset.univ.filter fun j : Fin 3 ↦ j.castSucc = (1 : Fin 4) ∨ j.succ = 1).card +
        Nat.card {x // (![0, 3, 1, 2] : Fin 4 → Fin 4) (e.symm x) = 1} = 3
      rw [LocalPicture.natCard_attach_eq e (![0, 3, 1, 2] : Fin 4 → Fin 4)]
      decide
    have hB₂ : Multiset.card ((picture e ℓ ℓ₁ .split4).edgesAt 2) +
        Nat.card {x // (picture e ℓ ℓ₁ .split4).attach x = 2} = 3 := by
      rw [LocalPicture.card_edgesAt]
      change (Finset.univ.filter fun j : Fin 3 ↦ j.castSucc = (2 : Fin 4) ∨ j.succ = 2).card +
        Nat.card {x // (![0, 3, 1, 2] : Fin 4 → Fin 4) (e.symm x) = 2} = 3
      rw [LocalPicture.natCard_attach_eq e (![0, 3, 1, 2] : Fin 4 → Fin 4)]
      decide
    have key := CompatibleMember.hasSplitVia_of_hasPictureVia (P := picture e ℓ ℓ₁ .split4) hM hg
      N hN f hP 1 2 (show (1 : Fin 4) < 2 by decide) hB₁ hB₂ fun x ↦ by
        change (![0, 3, 1, 2] : Fin 4 → Fin 4) (e.symm x) ≤ 1 ∨
          (2 : Fin 4) ≤ (![0, 3, 1, 2] : Fin 4 → Fin 4) (e.symm x)
        generalize e.symm x = j
        revert j
        decide
    convert key using 1
    ext x
    obtain ⟨j, rfl⟩ := e.surjective x
    change e j ∈ ({e 0, e 2} : Set (M₀.graph.ndEdges A.val)) ↔
      (![0, 3, 1, 2] : Fin 4 → Fin 4) (e.symm (e j)) ≤ 1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
      EmbeddingLike.apply_eq_iff_eq, Equiv.symm_apply_apply]
    revert j
    decide
  · -- merge: `A_u = B₀` (`e₃`, `e₄`) and `A_v = B₁` (`e₂`, `e₅`); the complement.
    have hB₀ : Multiset.card ((picture e ℓ ℓ₁ .merge).edgesAt 0) +
        Nat.card {x // (picture e ℓ ℓ₁ .merge).attach x = 0} = 3 := by
      rw [LocalPicture.card_edgesAt]
      change (Finset.univ.filter fun j : Fin 1 ↦ j.castSucc = (0 : Fin 2) ∨ j.succ = 0).card +
        Nat.card {x // (![1, 0, 0, 1] : Fin 4 → Fin 2) (e.symm x) = 0} = 3
      rw [LocalPicture.natCard_attach_eq e (![1, 0, 0, 1] : Fin 4 → Fin 2)]
      decide
    have hB₁ : Multiset.card ((picture e ℓ ℓ₁ .merge).edgesAt 1) +
        Nat.card {x // (picture e ℓ ℓ₁ .merge).attach x = 1} = 3 := by
      rw [LocalPicture.card_edgesAt]
      change (Finset.univ.filter fun j : Fin 1 ↦ j.castSucc = (1 : Fin 2) ∨ j.succ = 1).card +
        Nat.card {x // (![1, 0, 0, 1] : Fin 4 → Fin 2) (e.symm x) = 1} = 3
      rw [LocalPicture.natCard_attach_eq e (![1, 0, 0, 1] : Fin 4 → Fin 2)]
      decide
    have key := CompatibleMember.hasSplitVia_of_hasPictureVia (P := picture e ℓ ℓ₁ .merge) hM hg
      N hN f hP 0 1 (show (0 : Fin 2) < 1 by decide) hB₀ hB₁ fun x ↦ by
        change (![1, 0, 0, 1] : Fin 4 → Fin 2) (e.symm x) ≤ 0 ∨
          (1 : Fin 2) ≤ (![1, 0, 0, 1] : Fin 4 → Fin 2) (e.symm x)
        generalize e.symm x = j
        revert j
        decide
    rw [← N.hasSplitVia_compl_iff]
    convert key using 1
    ext x
    obtain ⟨j, rfl⟩ := e.surjective x
    change e j ∈ ({e 0, e 3} : Set (M₀.graph.ndEdges A.val))ᶜ ↔
      (![1, 0, 0, 1] : Fin 4 → Fin 2) (e.symm (e j)) ≤ 0
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      EmbeddingLike.apply_eq_iff_eq, Equiv.symm_apply_apply]
    revert j
    decide


omit [Fintype E(T)] [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- The shapes are told apart by their pictures, even read backwards: the lengths separate the
merge, the folds and the splits, and within each length the attachment patterns of the four
edges, and of their reverses, are distinct. With
`DV19.GluingDatum.CompatibleMember.HasPictureVia.eq_or_eq_reverse`, members of distinct shapes
are distinct branches. -/
theorem eq_of_picture_eq_or_eq_reverse (e : Fin 4 ≃ M₀.graph.ndEdges A.val) (ℓ : Fin 4 → Fin m)
    (ℓ₁ : Fin m) {σ σ' : Shape}
    (h : picture e ℓ ℓ₁ σ' = picture e ℓ ℓ₁ σ ∨ picture e ℓ ℓ₁ σ' = (picture e ℓ ℓ₁ σ).reverse) :
    σ' = σ := by
  -- Compare the lengths and the positions of the four edges (reversed: `length - position`).
  have key : ∀ P P' : LocalPicture M₀ A m, (P' = P ∨ P' = P.reverse) →
      P'.length = P.length ∧ ((fun j ↦ (P'.attach (e j) : ℕ)) = (fun j ↦ (P.attach (e j) : ℕ)) ∨
        (fun j ↦ (P'.attach (e j) : ℕ)) = fun j ↦ P.length - (P.attach (e j) : ℕ)) := by
    rintro P P' (rfl | rfl)
    · exact ⟨rfl, .inl rfl⟩
    · refine ⟨rfl, .inr (funext fun j ↦ ?_)⟩
      simp only [LocalPicture.reverse, Fin.val_rev]
      omega
  obtain ⟨hl, hv⟩ := key _ _ h
  cases σ <;> cases σ' <;> first
    | rfl
    | (exfalso
       simp only [picture] at hl hv
       revert hl hv
       simp only [Equiv.symm_apply_apply]
       decide)
end Statements

end T3

/-! ### Configuration B: {v2-nd4-t2} -/

namespace T2

/-- Var26, §5.4, Configuration B (L1866–1939). The shapes of the members when `e₂, e₃, e₄` lie
above `t₂` and `e₅` above `t₃`: all on Base II (the tree `T₂`, not this namespace), as no pairing
has an edge above `t₃` in each pair (L1874). Two of `e₂, e₃, e₄` merge into `e₁` above `u`, and
`e₁` and the continuation of the third merge into `e₅` above `v`. -/
inductive Shape where
  /-- `e₂, e₃` merge above `u`, `e₄` crosses `t₁` (Type I; Fig. 136). -/
  | merge23
  /-- `e₂, e₄` merge above `u`, `e₃` crosses `t₁` (Type II; Fig. 137). -/
  | merge24
  /-- `e₃, e₄` merge above `u`, `e₂` crosses `t₁` (Type III; Fig. 135). -/
  | merge34
  deriving DecidableEq, Fintype

/-- Var26, §5.1 (L1229–1234) and §5.4 (L1874–1879). The Type of a shape, as `s : Fin 3`: the
member puts `e 0` and `e (s + 1)` at one end of its contracted edge of `H`. -/
def Shape.type : Shape → Fin 3
  | .merge23 => 0
  | .merge24 => 1
  | .merge34 => 2

/-- Var26, §5.4, Configuration B (L1866–1939). The picture at `A` of the member of shape `σ`:
`A_u –e₁– A_v –e''– B'`, where the two edges `e_a, e_b` that merge meet `A_u` (size
`k_a + k_b`), `e₅` meets `A_v` (size `k₅`), and the third edge `e_c` meets `B'` (above `u`, size
`k_c`); `e₁` has size `k_a + k_b` and label `ℓ₁`, `e''` size `k_c` and label `ℓ c`. -/
noncomputable def picture (e : Fin 4 ≃ M₀.graph.ndEdges A.val) (ℓ : Fin 4 → Fin m) (ℓ₁ : Fin m)
    (σ : Shape) : LocalPicture M₀ A m :=
  let k : Fin 4 → ℕ := fun i ↦ M₀.edgeIndex (e i).val
  match σ with
  | .merge23 =>
    { length := 2, vertexSize := ![k 0 + k 1, k 3, k 2], edgeSize := ![k 0 + k 1, k 2],
      edgeLabel := ![ℓ₁, ℓ 2], attach := fun x ↦ ![0, 0, 2, 1] (e.symm x) }
  | .merge24 =>
    { length := 2, vertexSize := ![k 0 + k 2, k 3, k 1], edgeSize := ![k 0 + k 2, k 1],
      edgeLabel := ![ℓ₁, ℓ 1], attach := fun x ↦ ![0, 2, 0, 1] (e.symm x) }
  | .merge34 =>
    { length := 2, vertexSize := ![k 1 + k 2, k 3, k 0], edgeSize := ![k 1 + k 2, k 0],
      edgeLabel := ![ℓ₁, ℓ 0], attach := fun x ↦ ![2, 0, 0, 1] (e.symm x) }

/-- Var26, §5.4, Configuration B (L1874–1879, L1941), N row: each Type has exactly one shape. -/
theorem card_filter_type (s : Fin 3) :
    (Finset.univ.filter fun σ : Shape ↦ σ.type = s).card = 1 := by
  decide +revert

/-- Degenerate check: there are exactly three shapes, one per Type. -/
example : Fintype.card Shape = 3 ∧ Function.Bijective Shape.type := by
  decide

section Statements

variable {u v : V(T)}

/-- Var26, §5.4, Configuration B (L1866–1872). If `e₂, e₃, e₄` lie above `t₂` (and so `e₅` above
the other edge `t₃` at `w₀`, by no-return; no hypothesis needed), the non-dangling `r`-formula at
`A` gives `k₂ + k₃ + k₄ + k₅ = 2|A|`, and the sums over `t₂` and `t₃` are at most `|A|`, so
`|A| = k₅ = k₂ + k₃ + k₄`. (The paper reads `|A| = k₅` off "`e₅` is the unique edge above `t₃`",
which leaves out dangling edges above `t₃`; the formula excludes them.) -/
theorem sizes (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val)
    {t₂ : E(T.contract {t.val})}
    (he₂ : (e 0).val.val.1 = t₂ ∧ (e 1).val.val.1 = t₂ ∧ (e 2).val.val.1 = t₂) :
    M₀.edgeIndex (e 3).val = M₀.vertexIndex A ∧
      M₀.edgeIndex (e 0).val + M₀.edgeIndex (e 1).val + M₀.edgeIndex (e 2).val =
        M₀.vertexIndex A := by
  classical
  have hsum := sum_edgeIndex_eq huv hM h hg hH hw hA e
  rw [Fin.sum_univ_four] at hsum
  have hne {i j : Fin 4} (hij : i ≠ j) : (e i).val ≠ (e j).val := fun h' ↦
    hij (e.injective (Subtype.ext h'))
  -- the three edges above `t₂`, and `e 3` alone
  have h012 := M₀.toDTMorphism.sum_edgeIndex_le_vertexIndex (M₀.toDTMorphism.map_inc (e 0).prop.1)
    {(e 0).val, (e 1).val, (e 2).val} fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      exacts [⟨(e 0).prop.1, rfl⟩, ⟨(e 1).prop.1, he₂.2.1.trans he₂.1.symm⟩,
        ⟨(e 2).prop.1, he₂.2.2.trans he₂.1.symm⟩]
  rw [Finset.sum_insert (by
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact fun h' ↦ h'.elim (hne (by decide)) (hne (by decide))),
    Finset.sum_pair (hne (by decide))] at h012
  have h3 := M₀.toDTMorphism.sum_edgeIndex_le_vertexIndex (M₀.toDTMorphism.map_inc (e 3).prop.1)
    {(e 3).val} fun x hx ↦ by
      rw [Finset.mem_singleton] at hx
      subst hx
      exact ⟨(e 3).prop.1, rfl⟩
  rw [Finset.sum_singleton] at h3
  change M₀.edgeIndex _ + (M₀.edgeIndex _ + M₀.edgeIndex _) ≤ M₀.vertexIndex A at h012
  change M₀.edgeIndex _ ≤ M₀.vertexIndex A at h3
  omega

omit [(T.contract {t.val}).Loopless] in
/-- Var26, §5.4, Configuration B (L1874–1879): the member with the picture
`DV19.GluingDatum.V2.T2.picture e ℓ ℓ₁ σ` has the Type of `σ`: the contracted edge of `H` is `e₁`
(between the two vertices of the picture with three non-dangling edges), and without it `A_u`
keeps the two merged edges. -/
theorem hasSplitVia (L : M.Labelling m m) (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (e : Fin 4 ≃ M₀.graph.ndEdges A.val)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit) (σ : Shape)
    (ℓ : Fin 4 → Fin m) (ℓ₁ : Fin m) (hP : N.HasPictureVia f A (picture e ℓ ℓ₁ σ)) :
    N.HasSplitVia f A {e 0, e σ.type.succ} := by
  cases σ
  · -- merge23: `A_u = B₀` (`e₂`, `e₃`) and `A_v = B₁` (`e₅`; `e₄` beyond).
    have hB₀ : Multiset.card ((picture e ℓ ℓ₁ .merge23).edgesAt 0) +
        Nat.card {x // (picture e ℓ ℓ₁ .merge23).attach x = 0} = 3 := by
      rw [LocalPicture.card_edgesAt]
      change (Finset.univ.filter fun j : Fin 2 ↦ j.castSucc = (0 : Fin 3) ∨ j.succ = 0).card +
        Nat.card {x // (![0, 0, 2, 1] : Fin 4 → Fin 3) (e.symm x) = 0} = 3
      rw [LocalPicture.natCard_attach_eq e (![0, 0, 2, 1] : Fin 4 → Fin 3)]
      decide
    have hB₁ : Multiset.card ((picture e ℓ ℓ₁ .merge23).edgesAt 1) +
        Nat.card {x // (picture e ℓ ℓ₁ .merge23).attach x = 1} = 3 := by
      rw [LocalPicture.card_edgesAt]
      change (Finset.univ.filter fun j : Fin 2 ↦ j.castSucc = (1 : Fin 3) ∨ j.succ = 1).card +
        Nat.card {x // (![0, 0, 2, 1] : Fin 4 → Fin 3) (e.symm x) = 1} = 3
      rw [LocalPicture.natCard_attach_eq e (![0, 0, 2, 1] : Fin 4 → Fin 3)]
      decide
    have key := CompatibleMember.hasSplitVia_of_hasPictureVia (P := picture e ℓ ℓ₁ .merge23) hM hg
      N hN f hP 0 1 (show (0 : Fin 3) < 1 by decide) hB₀ hB₁ fun x ↦ by
        change (![0, 0, 2, 1] : Fin 4 → Fin 3) (e.symm x) ≤ 0 ∨
          (1 : Fin 3) ≤ (![0, 0, 2, 1] : Fin 4 → Fin 3) (e.symm x)
        generalize e.symm x = j
        revert j
        decide
    convert key using 1
    ext x
    obtain ⟨j, rfl⟩ := e.surjective x
    change e j ∈ ({e 0, e 1} : Set (M₀.graph.ndEdges A.val)) ↔
      (![0, 0, 2, 1] : Fin 4 → Fin 3) (e.symm (e j)) ≤ 0
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
      EmbeddingLike.apply_eq_iff_eq, Equiv.symm_apply_apply]
    revert j
    decide
  · -- merge24: `A_u = B₀` (`e₂`, `e₄`) and `A_v = B₁` (`e₅`; `e₃` beyond).
    have hB₀ : Multiset.card ((picture e ℓ ℓ₁ .merge24).edgesAt 0) +
        Nat.card {x // (picture e ℓ ℓ₁ .merge24).attach x = 0} = 3 := by
      rw [LocalPicture.card_edgesAt]
      change (Finset.univ.filter fun j : Fin 2 ↦ j.castSucc = (0 : Fin 3) ∨ j.succ = 0).card +
        Nat.card {x // (![0, 2, 0, 1] : Fin 4 → Fin 3) (e.symm x) = 0} = 3
      rw [LocalPicture.natCard_attach_eq e (![0, 2, 0, 1] : Fin 4 → Fin 3)]
      decide
    have hB₁ : Multiset.card ((picture e ℓ ℓ₁ .merge24).edgesAt 1) +
        Nat.card {x // (picture e ℓ ℓ₁ .merge24).attach x = 1} = 3 := by
      rw [LocalPicture.card_edgesAt]
      change (Finset.univ.filter fun j : Fin 2 ↦ j.castSucc = (1 : Fin 3) ∨ j.succ = 1).card +
        Nat.card {x // (![0, 2, 0, 1] : Fin 4 → Fin 3) (e.symm x) = 1} = 3
      rw [LocalPicture.natCard_attach_eq e (![0, 2, 0, 1] : Fin 4 → Fin 3)]
      decide
    have key := CompatibleMember.hasSplitVia_of_hasPictureVia (P := picture e ℓ ℓ₁ .merge24) hM hg
      N hN f hP 0 1 (show (0 : Fin 3) < 1 by decide) hB₀ hB₁ fun x ↦ by
        change (![0, 2, 0, 1] : Fin 4 → Fin 3) (e.symm x) ≤ 0 ∨
          (1 : Fin 3) ≤ (![0, 2, 0, 1] : Fin 4 → Fin 3) (e.symm x)
        generalize e.symm x = j
        revert j
        decide
    convert key using 1
    ext x
    obtain ⟨j, rfl⟩ := e.surjective x
    change e j ∈ ({e 0, e 2} : Set (M₀.graph.ndEdges A.val)) ↔
      (![0, 2, 0, 1] : Fin 4 → Fin 3) (e.symm (e j)) ≤ 0
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
      EmbeddingLike.apply_eq_iff_eq, Equiv.symm_apply_apply]
    revert j
    decide
  · -- merge34: `A_u = B₀` (`e₃`, `e₄`) and `A_v = B₁` (`e₅`; `e₂` beyond); the complement.
    have hB₀ : Multiset.card ((picture e ℓ ℓ₁ .merge34).edgesAt 0) +
        Nat.card {x // (picture e ℓ ℓ₁ .merge34).attach x = 0} = 3 := by
      rw [LocalPicture.card_edgesAt]
      change (Finset.univ.filter fun j : Fin 2 ↦ j.castSucc = (0 : Fin 3) ∨ j.succ = 0).card +
        Nat.card {x // (![2, 0, 0, 1] : Fin 4 → Fin 3) (e.symm x) = 0} = 3
      rw [LocalPicture.natCard_attach_eq e (![2, 0, 0, 1] : Fin 4 → Fin 3)]
      decide
    have hB₁ : Multiset.card ((picture e ℓ ℓ₁ .merge34).edgesAt 1) +
        Nat.card {x // (picture e ℓ ℓ₁ .merge34).attach x = 1} = 3 := by
      rw [LocalPicture.card_edgesAt]
      change (Finset.univ.filter fun j : Fin 2 ↦ j.castSucc = (1 : Fin 3) ∨ j.succ = 1).card +
        Nat.card {x // (![2, 0, 0, 1] : Fin 4 → Fin 3) (e.symm x) = 1} = 3
      rw [LocalPicture.natCard_attach_eq e (![2, 0, 0, 1] : Fin 4 → Fin 3)]
      decide
    have key := CompatibleMember.hasSplitVia_of_hasPictureVia (P := picture e ℓ ℓ₁ .merge34) hM hg
      N hN f hP 0 1 (show (0 : Fin 3) < 1 by decide) hB₀ hB₁ fun x ↦ by
        change (![2, 0, 0, 1] : Fin 4 → Fin 3) (e.symm x) ≤ 0 ∨
          (1 : Fin 3) ≤ (![2, 0, 0, 1] : Fin 4 → Fin 3) (e.symm x)
        generalize e.symm x = j
        revert j
        decide
    rw [← N.hasSplitVia_compl_iff]
    convert key using 1
    ext x
    obtain ⟨j, rfl⟩ := e.surjective x
    change e j ∈ ({e 0, e 3} : Set (M₀.graph.ndEdges A.val))ᶜ ↔
      (![2, 0, 0, 1] : Fin 4 → Fin 3) (e.symm (e j)) ≤ 0
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      EmbeddingLike.apply_eq_iff_eq, Equiv.symm_apply_apply]
    revert j
    decide


omit [Fintype E(T)] [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- The shapes are told apart by their pictures, even read backwards: the attachment patterns of
the four edges, and of their reverses, are distinct. With
`DV19.GluingDatum.CompatibleMember.HasPictureVia.eq_or_eq_reverse`, members of distinct shapes
are distinct branches. -/
theorem eq_of_picture_eq_or_eq_reverse (e : Fin 4 ≃ M₀.graph.ndEdges A.val) (ℓ : Fin 4 → Fin m)
    (ℓ₁ : Fin m) {σ σ' : Shape}
    (h : picture e ℓ ℓ₁ σ' = picture e ℓ ℓ₁ σ ∨ picture e ℓ ℓ₁ σ' = (picture e ℓ ℓ₁ σ).reverse) :
    σ' = σ := by
  -- Compare the lengths and the positions of the four edges (reversed: `length - position`).
  have key : ∀ P P' : LocalPicture M₀ A m, (P' = P ∨ P' = P.reverse) →
      P'.length = P.length ∧ ((fun j ↦ (P'.attach (e j) : ℕ)) = (fun j ↦ (P.attach (e j) : ℕ)) ∨
        (fun j ↦ (P'.attach (e j) : ℕ)) = fun j ↦ P.length - (P.attach (e j) : ℕ)) := by
    rintro P P' (rfl | rfl)
    · exact ⟨rfl, .inl rfl⟩
    · refine ⟨rfl, .inr (funext fun j ↦ ?_)⟩
      simp only [LocalPicture.reverse, Fin.val_rev]
      omega
  obtain ⟨hl, hv⟩ := key _ _ h
  cases σ <;> cases σ' <;> first
    | rfl
    | (exfalso
       simp only [picture] at hl hv
       revert hl hv
       simp only [Equiv.symm_apply_apply]
       decide)
end Statements

end T2

end V2

end GluingDatum

end DV19
