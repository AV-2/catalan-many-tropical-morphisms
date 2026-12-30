/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Morphism.Cone
public import DV19.Morphism.TypeExists
public import Mathlib.Tactic.LinearCombination

/-!
# Total change and the dimension formula

DV19, §2.5. Lemma 28 (total change): `∑_{v ∈ V(G')} ch v = 2g(G) - 2g(G') · d + 2d - 2`.
Proposition 29 (dimension formula):
`|E(G')| + ∑_{v ∈ V(G')} (ch v + val v - 3) = 2g(G) - g(G') · (2d - 3) + 2d - 5`.
Corollary 30: `dim C_φ ≤ 2g(G) - g(G') · (2d - 3) + 2d - 5`.

All quantities are in `ℤ`. The paper's DT-morphisms are between finite connected graphs; the
statements below need only finiteness and that `φ` has degree `d`.
-/

@[expose] public section

open Graph

namespace DV19

namespace DTMorphism

variable {α β α' β' : Type*} {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless]
  (φ : DTMorphism G T) [Finite V(G)] [Finite E(G)] [Finite V(T)] [Finite E(T)]

/-- DV19, Lemma 28 (total change). -/
theorem sum_change {d : ℕ} (hd : φ.HasDegree d) :
    ∑ᶠ v : V(T), φ.change v = 2 * G.genus - 2 * T.genus * d + 2 * d - 2 := by
  classical
  have := Fintype.ofFinite V(G)
  have := Fintype.ofFinite V(T)
  have hc : ∑ᶠ v : V(T), φ.change v = ∑ᶠ A : V(G), φ.r A := by
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := φ.vertexMap) fun _ _ ↦ Finset.mem_univ _]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [change, finsum_cond_eq_sum_of_cond_iff _ (t := {A : V(G) | φ.vertexMap A = v})
      (by simp)]
  rw [hc]
  linear_combination (-1 : ℤ) * φ.riemann_hurwitz hd

/-- DV19, Proposition 29 (dimension formula). -/
theorem dimension_formula {d : ℕ} (hd : φ.HasDegree d) :
    (E(T).ncard : ℤ) + ∑ᶠ v : V(T), (φ.change v + T.degree v.val - 3) =
      2 * G.genus - T.genus * (2 * d - 3) + 2 * d - 5 := by
  classical
  have := Fintype.ofFinite V(T)
  have := Fintype.ofFinite E(T)
  have hs := φ.sum_change hd
  rw [finsum_eq_sum_of_fintype] at hs ⊢
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hs, ← Nat.cast_sum,
    T.sum_degree_eq_two_mul_card_edgeSet, Finset.sum_const, Finset.card_univ, genus_def,
    genus_def]
  simp only [Set.ncard_eq_toFinset_card', Set.toFinset_card, nsmul_eq_mul]
  push_cast
  ring

/-- DV19, Corollary 30, for a tree target. `dim C_φ ≤ 2g(G) - g(G') (2d - 3) + 2d - 5`, here
`2g(G) + 2d - 5`, for `G` connected with `g(G) ≥ 2` and `G'` a tree. Every use is for trees (Thm.
33, §2.5). -/
theorem dimCone_le [Fintype E(T)] {d : ℕ} (hd : φ.HasDegree d) (hG : G.Connected)
    (hT : T.IsTree) (hg : 2 ≤ G.genus) :
    (φ.dimCone : ℤ) ≤ 2 * G.genus - T.genus * (2 * d - 3) + 2 * d - 5 := by
  -- The paper's proof: pass to a combinatorial type `φ₀ : G₀ → T₀` of degree `k ≤ d`, with the
  -- same cone and genus and a tree target; then `dim C_φ₀ = rk A_φ₀ ≤ |E(T₀)| ≤ 2g + 2k - 5`
  -- (Prop. 29 with `g(T₀) = 0` and Lemma 27).
  obtain ⟨α₁, β₁, α₁', β₁', G₀, T₀, _, _, φ₀, _, _, _, hG₀, hφ₀, hT₀, hgen, hdim, k, hkd, hk⟩ :=
    φ.exists_isCombinatorialType hG hT hd hg
  have : Finite V(T₀) := (φ₀.finite_vertexSet_of_hasDegree hG₀.nonempty hk).to_subtype
  have hT0 : T.genus = 0 := ((isTree_iff_connected_and_genus_eq_zero T).mp hT).2
  have hT₀0 : T₀.genus = 0 := ((isTree_iff_connected_and_genus_eq_zero T₀).mp hT₀).2
  have hrT : φ₀.edgeLengthMatrix.rank ≤ Fintype.card E(T₀) := Matrix.rank_le_card_width _
  have hdf := φ₀.dimension_formula hk
  have hsum : 0 ≤ ∑ᶠ v : V(T₀), (φ₀.change v + T₀.degree v.val - 3) :=
    finsum_nonneg fun v ↦ by
      have := IsCombinatorialType.three_le_change_add_degree φ₀ hG₀ hφ₀ v
      omega
  rw [hT₀0, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hdf
  rw [hT0, ← hdim, φ₀.finrank_span_cone_eq_rank]
  omega

end DTMorphism

end DV19
