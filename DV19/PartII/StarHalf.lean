/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.Mult
public import DV19.Deformation.Walk
public import DV19.Constructions.Balancing
public import DV19.ForMathlib.SumSign

/-!
# A star carries half of its `|Mult|` on each side of a wall (D2–D3)

Var26, Prop. 4.9 (wall crossing). At a facet point `y₀` of the cone of `M ∈ 𝔽𝔻_g`, the compatible
full-dimensional members `N_q` whose signed multiplicities sum to `0` (a star,
`DV19.GluingDatum.star_trivalent`) carry, near `y₀` and off the wall, half of their total
`|Mult|` on each side: `∑_q [ŷ ∈ C(N_q)] |Mult N_q| = ½ ∑_q |Mult N_q|`
(`DV19.GluingDatum.exists_sum_ite_mem_cone_eq_half`). The side of `N_q` is the sign of `det A_q`
(Lemma 77, `DV19.GluingDatum.exists_mem_cone_iff_sign`), which is the sign of `Mult N_q`
(`DV19.GluingDatum.Labelling.sign_signedMult`), and the terms of one sign carry half of the total
(`Finset.sum_ite_sign_eq_half`). This form needs no orientation of the wall.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

namespace Labelling

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] {M : GluingDatum T d} {m n : ℕ}
  (L : M.Labelling m n)

/-- The least common denominator `d_i` of a row is positive. -/
theorem rowDen_pos (i : Fin m) : 0 < L.rowDen i := by
  refine Nat.pos_of_ne_zero fun h ↦ ?_
  obtain ⟨j, -, hj⟩ := Finset.lcm_eq_zero_iff.mp h
  exact (L.matrixRat i j).den_nz hj

/-- Var26, Rem. 4.4: `Mult M` has the sign of `det A_M`, since `D_M / 2^{l(T)} > 0`. -/
theorem sign_signedMult (L : M.Labelling m m) :
    SignType.sign L.signedMult = SignType.sign L.matrix.det := by
  have hc : 0 < (∏ i, (L.rowDen i : ℝ)) / 2 ^ {x | T.degree x = 1}.ncard :=
    div_pos (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (L.rowDen_pos i)) (by positivity)
  rw [signedMult, sign_mul, sign_pos hc, one_mul]

end Labelling

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d}

omit [(T.contract {t.val}).Loopless] in
open scoped Classical in
/-- Var26, Prop. 4.9, the balance at a wall of the first kind. Let `y₀` lie on the facet of
`C_M` at `t` (`M ∈ 𝔽𝔻_g`, the limit `M₀` keeping the genus), and let `N_q` be full-dimensional
members compatible with `M` at `t`, with `∑_q Mult N_q = 0`. Near `y₀`, at positive points off
the facet, the `N_q` whose cone contains the point carry half of `∑_q |Mult N_q|`. By Lemma 77
(`DV19.GluingDatum.exists_mem_cone_iff_sign`), `N_q` is on the side of `M` exactly when
`det A_q` has the sign of `det A_M`; on that side the members of that sign carry half, on the
other side the members of the opposite sign (`Finset.sum_ite_sign_eq_half`). -/
theorem exists_sum_ite_mem_cone_eq_half (L : M.Labelling m m) (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus) {y₀ : Fin m → ℝ} (hy₀ : y₀ ∈ L.face (L.tree t))
    {r : ℕ} (N : Fin r → CompatibleMember L M₀) (hN : ∀ q, (N q).datum.IsFD g)
    (hsum : ∑ q, (N q).labelling.signedMult = 0) :
    ∃ ε > 0, ∀ ŷ : Fin m → ℝ, (∀ i, 0 < ŷ i) → ŷ ∉ L.face (L.tree t) → dist y₀ ŷ < ε →
      ∑ q, (if ŷ ∈ (N q).labelling.cone then |(N q).labelling.signedMult| else 0) =
        (∑ q, |(N q).labelling.signedMult|) / 2 := by
  classical
  obtain ⟨ε, hε, hU⟩ := exists_mem_cone_iff_sign L hM hg hy₀
  refine ⟨ε, hε, fun ŷ hpos hface hd ↦ ?_⟩
  have hσ : SignType.sign L.matrix.det ≠ 0 := sign_ne_zero.mpr (L.det_matrix_ne_zero hM)
  have key : ∀ q, _ := fun q ↦ hU _ _ _ (N q).datum (N q).labelling (N q).edge (N q).limit
    (hN q) (N q).compatibleAt ŷ hpos hface hd
  have hsq : ∀ q, SignType.sign (N q).labelling.matrix.det ≠ 0 := fun q ↦
    sign_ne_zero.mpr ((N q).labelling.det_matrix_ne_zero (hN q))
  by_cases hc : ŷ ∈ L.cone
  · rw [← Finset.sum_ite_sign_eq_half _ _ hsum hσ]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Labelling.sign_signedMult]
    by_cases hq : SignType.sign (N q).labelling.matrix.det = SignType.sign L.matrix.det
    · rw [ite_eq_left (((key q).1 hq).mpr hc), ite_eq_left hq]
    · rw [ite_eq_right (fun h ↦ ((key q).2 hq).mp h hc), ite_eq_right hq]
  · rw [← Finset.sum_ite_sign_eq_half _ _ hsum (fun h ↦ hσ (SignType.neg_eq_zero_iff.mp h))]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Labelling.sign_signedMult]
    by_cases hq : SignType.sign (N q).labelling.matrix.det = SignType.sign L.matrix.det
    · rw [ite_eq_right (fun h ↦ hc (((key q).1 hq).mp h)), ite_eq_right fun h ↦ hσ ?_]
      rw [hq] at h
      exact SignType.neg_eq_self_iff.mp h.symm
    · rw [ite_eq_left (((key q).2 hq).mpr hc),
        ite_eq_left (SignType.eq_neg_of_ne (hsq q) hσ hq)]

end GluingDatum

end DV19
