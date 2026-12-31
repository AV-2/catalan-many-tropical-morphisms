/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartIII.Volume

/-!
# A list of chambers is complete exactly if its weights add up to the Catalan number

Var26, Section 6, after Lemma 6.1.
-/

@[expose] public section

open Graph

namespace DV19

/-- Var26, Section 6, after Lemma 6.1. For a set `S` of chambers of type `H`, up to
isomorphism, the sum of the `|Mult c| · n_c · |det A_c| / ∏_j s_j(A_c)` over `S` is at most `C_n`,
with equality if and only if `S` contains every chamber of type `H`. -/
theorem sum_chamber_le_catalan {α β : Type} (H : Graph α β) [Finite V(H)] [Finite E(H)] {n : ℕ}
    (hH : H.Connected) (h3 : ∀ x ∈ V(H), H.degree x = 3) (hn : 1 ≤ n) (hg : H.genus = 2 * n)
    (lam : E(H) ≃ Fin (6 * n - 3)) (S : Set (Chamber H n)) :
    ∑ᶠ c ∈ S, c.absMult lam * ((Nat.card H.edgeAut : ℝ) / c.cardEdgeAut) * c.weight lam ≤
        catalan n ∧
      (∑ᶠ c ∈ S, c.absMult lam * ((Nat.card H.edgeAut : ℝ) / c.cardEdgeAut) * c.weight lam =
        catalan n ↔ S = Set.univ) := by
  classical
  have : Fintype (MarkedClass H n) := Fintype.ofFinite _
  have : Finite (Chamber H n) := Quotient.finite _
  have : Fintype (Chamber H n) := Fintype.ofFinite _
  have hA : 0 < Nat.card H.edgeAut := Nat.card_pos
  set f : Chamber H n → ℝ :=
    fun c ↦ c.absMult lam * ((Nat.card H.edgeAut : ℝ) / c.cardEdgeAut) * c.weight lam with hf
  have hpos : ∀ c, 0 < f c := by
    intro c
    have hc : 0 < c.cardEdgeAut := Nat.pos_of_ne_zero fun h0 ↦ by
      have hcard := Chamber.card_markedClass_mul_card_edgeAut H c
      rw [h0, mul_zero] at hcard
      omega
    have h1 : 0 < c.absMult lam := by
      obtain ⟨P, rfl⟩ := Quot.exists_rep c
      change 0 < |(P.labelling lam).signedMult|
      refine abs_pos.mpr ?_
      rw [GluingDatum.Labelling.signedMult]
      refine mul_ne_zero (div_ne_zero ?_ (pow_ne_zero _ two_ne_zero))
        ((P.labelling lam).det_matrix_ne_zero P.isFD)
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr
        ((P.labelling lam).rowDen_pos i).ne'
    have h2 : 0 < c.weight lam := by
      obtain ⟨P, rfl⟩ := Quot.exists_rep c
      exact P.weight_pos lam
    exact mul_pos (mul_pos h1 (div_pos (Nat.cast_pos.mpr hA) (Nat.cast_pos.mpr hc))) h2
  have htot : ∑ c, f c = catalan n := by
    rw [← finsum_eq_sum_of_fintype]
    exact sum_chamber_eq_catalan H hH h3 hn hg lam
  have hS : ∑ᶠ c ∈ S, f c = ∑ c ∈ (Set.toFinite S).toFinset, f c :=
    finsum_mem_eq_finite_toFinset_sum f (Set.toFinite S)
  change ∑ᶠ c ∈ S, f c ≤ catalan n ∧ (∑ᶠ c ∈ S, f c = catalan n ↔ S = Set.univ)
  rw [hS, ← htot]
  refine ⟨Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun c _ _ ↦ (hpos c).le, ⟨fun heq ↦ ?_, fun h ↦ ?_⟩⟩
  · by_contra hne
    obtain ⟨c, hc⟩ := (Set.ne_univ_iff_exists_notMem S).mp hne
    have hlt := Finset.sum_lt_sum_of_subset (f := f) (Finset.subset_univ (Set.toFinite S).toFinset)
      (Finset.mem_univ c) (by simpa using hc) (hpos c) fun d _ _ ↦ (hpos d).le
    exact absurd heq hlt.ne
  · subst h
    simp

end DV19
