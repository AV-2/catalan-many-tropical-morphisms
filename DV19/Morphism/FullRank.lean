/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Morphism.Local
public import DV19.Morphism.Dimension

/-!
# Full rank and full dimension

DV19, §2.4 and §2.5. A DT-morphism of full rank is a combinatorial type (Lemma 26), and a
combinatorial type of degree `d` to a tree is full-dimensional exactly when `2d = g + 2` and its
edge-length matrix is a nonsingular `(3g - 3) × (3g - 3)` matrix (Lemma 35). The statements are
those of Morphism/Cone; the proofs use Lemma 25 (Morphism/Local) and the dimension formula
(Morphism/Dimension), which import Morphism/Cone.

## Main statements

* `DV19.DTMorphism.HasFullRank.isCombinatorialType` (Lemma 26).
* `DV19.DTMorphism.isFullDimensional_iff` (Lemma 35).
-/

@[expose] public section

open Graph

namespace DV19

namespace DTMorphism

variable {α β α' β' : Type*} {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless]
  (φ : DTMorphism G T)

variable [Fintype E(T)]

/-- DV19, Lemma 26. A DT-morphism of full rank is a combinatorial type. The paper's target has an
edge, since its source has genus at least 2; for a one-vertex target every rank is full while
the vertices of the source are dangling. -/
theorem HasFullRank.isCombinatorialType [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    (hT : T.Connected) (hE : E(T).Nonempty) (hφ : φ.HasFullRank) : φ.IsCombinatorialType := by
  -- The paper's proof: a dangling edge fibre gives a zero column of `A_φ`; a dangling vertex
  -- fibre over `v` makes the fibres of the edges at `v` dangling; and at a divalent `v` with
  -- `ch v = 0` the two columns agree (Lemma 25).
  classical
  have hli := hφ.linearIndependent
  have hedge : ∀ t, ¬ φ.IsDanglingEdgeFibre t := by
    intro t ht
    apply hli.ne_zero t
    funext h
    simp only [Matrix.col_apply, Pi.zero_apply]
    rw [edgeLengthMatrix]
    refine finsum_eq_zero_of_forall_eq_zero fun e ↦ ?_
    have hnot : ¬ (e.val ∈ h.val ∧ φ.edgeMap e = t) := fun hc ↦
      not_isDanglingEdge_of_mem (mem_edgeSet_deleteDangling_of_mem hc.1) (ht e hc.2)
    have := isEmpty_Prop.mpr hnot
    exact finsum_of_isEmpty _
  refine ⟨fun v hv ↦ ?_, hedge, fun v hv2 ↦ ?_⟩
  · -- `v` has an edge `t`: `T` is connected and has an edge, whose ends are distinct.
    obtain ⟨t, ht⟩ : ∃ t : E(T), T.Inc t.val v.val := by
      obtain ⟨t₀, ht₀⟩ := hE
      obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet ht₀
      obtain ⟨u, hu, huv⟩ : ∃ u ∈ V(T), u ≠ v.val := by
        by_cases hav : a = v.val
        · exact ⟨b, hab.right_mem, fun h ↦ hab.ne (hav.trans h.symm)⟩
        · exact ⟨a, hab.left_mem, hav⟩
      obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp
        ((connected_iff_forall_reachable.mp hT).2 v.prop hu)
      cases p with
      | nil => exact absurd rfl huv
      | cons s hs _ => exact ⟨⟨s, hs.edge_mem⟩, hs.inc_left⟩
    refine hedge t fun e he ↦ ?_
    obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet e.prop
    have hT' := φ.map_isLink (x := ⟨x, hxy.left_mem⟩) (y := ⟨y, hxy.right_mem⟩) hxy
    rw [he] at hT'
    rcases ht.eq_or_eq_of_isLink hT' with h | h
    · exact (hv ⟨x, hxy.left_mem⟩ (Subtype.ext h.symm)).2 e.val hxy.inc_left
    · exact (hv ⟨y, hxy.right_mem⟩ (Subtype.ext h.symm)).2 e.val hxy.inc_right
  · by_contra hlt
    have hch0 : φ.change v = 0 := by
      have : 0 ≤ φ.change v := finsum_nonneg fun A ↦ finsum_nonneg fun _ ↦ φ.r_nonneg A
      omega
    obtain ⟨t, t', htt', hinc⟩ := exists_inc_iff_of_degree_eq_two hv2
    have hcol := φ.edgeLengthMatrix_apply_eq_of_change_eq_zero hG hv2 ((hinc t).mpr (.inl rfl))
      ((hinc t').mpr (.inr rfl)) htt' hch0
    exact htt' (hli.injective (funext fun h ↦ by simp only [Matrix.col_apply]; exact hcol h))

/-- DV19, Lemma 35. Let `φ` be a combinatorial type of degree `d` to a tree, with `G` connected of
genus at least 2, and `g = g(H(φ))`. Then `φ` is full-dimensional if and only if `2d = g + 2` and
`A_φ` is a nonsingular `(3g - 3) × (3g - 3)` matrix.

The degree and the essential model belong to the setting of the paper. -/
theorem isFullDimensional_iff [Finite V(G)] [Finite E(G)] [Finite V(T)] {d : ℕ}
    (hd : φ.HasDegree d) (hφ : φ.IsCombinatorialType) (hG : G.Connected) (hg : 2 ≤ G.genus)
    (hT : T.IsTree) :
    φ.IsFullDimensional ↔ 2 * (d : ℤ) = (combinatorialType G).genus + 2 ∧
      (Nat.card E(combinatorialType G) : ℤ) = 3 * (combinatorialType G).genus - 3 ∧
      (Fintype.card E(T) : ℤ) = 3 * (combinatorialType G).genus - 3 ∧
      (φ.edgeLengthMatrix.rank : ℤ) = 3 * (combinatorialType G).genus - 3 := by
  -- The paper's proof, with the bounds it uses: `rk A_φ ≤ |E(H)| ≤ 3g - 3` (the valencies of `H`
  -- are at least 3) and `rk A_φ ≤ |E(T)| ≤ 2g + 2d - 5` (Prop. 29 with Lemma 27, `T` a tree).
  classical
  have := Fintype.ofFinite E(combinatorialType G)
  have hgH := genus_combinatorialType hG (by omega)
  have hrank := φ.finrank_span_cone_eq_rank
  constructor
  · rintro ⟨d', hd', hdim, hdeg⟩
    obtain ⟨v, hv⟩ := hT.connected.nonempty
    have hdd : d' = d := (hd' ⟨v, hv⟩).symm.trans (hd ⟨v, hv⟩)
    subst hdd
    have hrk : (φ.edgeLengthMatrix.rank : ℤ) = 3 * (combinatorialType G).genus - 3 := by
      rw [← hrank]; exact hdim
    -- `|E(H)| ≤ 3g - 3`, by the handshake lemma.
    have hEH : (Nat.card E(combinatorialType G) : ℤ) ≤ 3 * (combinatorialType G).genus - 3 := by
      have hs := (combinatorialType G).sum_toFinset_degree
      have h3 := Finset.card_nsmul_le_sum (Set.toFinite V(combinatorialType G)).toFinset
        (combinatorialType G).degree 3 fun x hx ↦
          three_le_degree_combinatorialType hG hg ((Set.Finite.mem_toFinset _).mp hx)
      rw [smul_eq_mul, ← Set.ncard_eq_toFinset_card _ (Set.toFinite _)] at h3
      have h3' : V(combinatorialType G).ncard * 3 ≤ 2 * E(combinatorialType G).ncard := by
        rw [← hs]; exact h3
      rw [genus_def, Nat.card_coe_set_eq]
      omega
    have hrH : φ.edgeLengthMatrix.rank ≤ Nat.card E(combinatorialType G) := by
      rw [Nat.card_eq_fintype_card]; exact Matrix.rank_le_card_height _
    -- `|E(T)| ≤ 2g + 2d - 5`: Prop. 29, with `g(T) = 0` and `ch v + val v ≥ 3` (Lemma 27).
    have hET : (Fintype.card E(T) : ℤ) ≤ 2 * (combinatorialType G).genus + 2 * d' - 5 := by
      have hdf := φ.dimension_formula hd'
      have hT0 : T.genus = 0 := ((isTree_iff_connected_and_genus_eq_zero T).mp hT).2
      have hsum : 0 ≤ ∑ᶠ v : V(T), (φ.change v + T.degree v.val - 3) :=
        finsum_nonneg fun v ↦ by
          have := IsCombinatorialType.three_le_change_add_degree φ hG hφ v
          omega
      rw [hT0, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hdf
      rw [hgH]
      omega
    have hrT : φ.edgeLengthMatrix.rank ≤ Fintype.card E(T) := Matrix.rank_le_card_width _
    refine ⟨by omega, by omega, by omega, hrk⟩
  · rintro ⟨h2d, -, -, hrk⟩
    exact ⟨d, hd, by rw [hrank]; exact hrk, by omega⟩

end DTMorphism

end DV19
