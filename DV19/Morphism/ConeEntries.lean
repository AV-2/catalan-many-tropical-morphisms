/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Morphism.Cone
public import DV19.Morphism.Tropical

/-!
# The entries of the edge-length matrix

DV19, §2.4. The entries of `A_φ` lie in a finite set that depends only on a bound `d` for the
degree (`DV19.DTMorphism.edgeLengthMatrix_mem_range`): the entry at `(h, t)` is `∑ 1/m(e)` over
the edges `e` of the chain `h` above `t`, whose indices add up to at most the degree. And the
value of `A_φ y` at a chain is the sum over its edges `e` of `y(φ(e)) / m_φ(e)`
(`DV19.DTMorphism.mulVec_edgeLengthMatrix`), so the length of a chain in the source metric graph
of a tropical morphism is the value at the chain of `A_φ ℓ_T`
(`DV19.TropicalMorphism.chainLength_sourceLength`). These serve the step from [CD18] to DV19,
Thm 33 (`DV19.CoolsDraisma.exists_dimCone_eq_of_isOpen`), and the boundary points of the closed
cone `C̄_φ` (Deformation/ClosedCone).

## Main statements

* `DV19.DTMorphism.edgeLengthMatrix_mem_range`, `DV19.DTMorphism.mulVec_edgeLengthMatrix`,
  `DV19.TropicalMorphism.chainLength_sourceLength`.
-/

@[expose] public section

open Graph

namespace DV19

namespace DTMorphism

variable {α β α' β' : Type*} {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless]
  (φ : DTMorphism G T)

open scoped Classical in
/-- DV19, §2.4. The entries of `A_φ` lie in a finite set that depends only on a bound `d` for the
degree: the entry at `(h, t)` is `∑ 1/m(e)` over edges `e` above `t`, whose indices add up to at
most the degree; grouping by index, it is `∑_{m ≤ d} c_m / m` with counts `c_m ≤ d`. -/
theorem edgeLengthMatrix_mem_range [Finite V(G)] [Finite E(G)] {k : ℕ}
    (hk : φ.HasDegree k) {d : ℕ} (hkd : k ≤ d) (h : E(combinatorialType G)) (t : E(T)) :
    φ.edgeLengthMatrix h t ∈
      Set.range fun c : Fin (d + 1) → Fin (d + 1) ↦ ∑ m : Fin (d + 1), (c m : ℝ) / (m : ℕ) := by
  have : Fintype E(G) := Fintype.ofFinite _
  -- the edges above `t`, and those of them in `h`
  set S : Finset E(G) := Finset.univ.filter fun e ↦ e.val ∈ h.val ∧ φ.edgeMap e = t with hS
  set F : Finset E(G) := Finset.univ.filter fun e ↦ φ.edgeMap e = t with hF
  have hSF : S ⊆ F := fun e he ↦ by
    simp only [hS, hF, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact he.2
  obtain ⟨v, w, hvw⟩ := exists_isLink_of_mem_edgeSet t.prop
  have hsumF : ∑ e ∈ F, φ.edgeIndex e = k := by
    have h1 := φ.degreeAt_eq_finsum_edgeIndex (v := ⟨v, hvw.left_mem⟩) (w := ⟨w, hvw.right_mem⟩)
      (e' := t) hvw
    rw [hk] at h1
    rw [h1, finsum_eq_sum_of_fintype, hF, Finset.sum_filter]
    exact Finset.sum_congr rfl fun e _ ↦ finsum_eq_if.symm
  have hsumS : ∑ e ∈ S, φ.edgeIndex e ≤ d :=
    (Finset.sum_le_sum_of_subset hSF).trans (hsumF.trans_le hkd)
  have hle : ∀ e ∈ S, φ.edgeIndex e ≤ d := fun e he ↦
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) he).trans hsumS
  have hcard : S.card ≤ d := by
    calc S.card = ∑ e ∈ S, 1 := by rw [Finset.card_eq_sum_ones]
      _ ≤ ∑ e ∈ S, φ.edgeIndex e := Finset.sum_le_sum fun e _ ↦ φ.edgeIndex_pos e
      _ ≤ d := hsumS
  let g : E(G) → Fin (d + 1) := fun e ↦
    if he : e ∈ S then ⟨φ.edgeIndex e, Nat.lt_succ_of_le (hle e he)⟩ else 0
  have hgS : ∀ e ∈ S, ((g e : Fin (d + 1)) : ℕ) = φ.edgeIndex e := fun e he ↦ by
    simp only [g, he, ↓reduceDIte]
  refine ⟨fun m ↦ ⟨(S.filter fun e ↦ g e = m).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans hcard)⟩, ?_⟩
  simp only
  have hA : φ.edgeLengthMatrix h t = ∑ e ∈ S, (1 : ℝ) / φ.edgeIndex e := by
    rw [edgeLengthMatrix, finsum_eq_sum_of_fintype, hS, Finset.sum_filter]
    exact Finset.sum_congr rfl fun e _ ↦ finsum_eq_if
  rw [hA, ← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.univ) (g := g)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm : ∀ e ∈ S.filter (fun e ↦ g e = m), (1 : ℝ) / φ.edgeIndex e = 1 / ((m : ℕ) : ℝ) := by
    intro e he
    rw [Finset.mem_filter] at he
    rw [← hgS e he.1, he.2]
  rw [Finset.sum_congr rfl hm, Finset.sum_const, nsmul_eq_mul, div_eq_mul_one_div]

open scoped Classical in
/-- DV19, §2.4. The value of `A_φ y` at a chain `h` is the sum over its edges `e` of
`y(φ(e)) / m_φ(e)`. (`DV19.TropicalMorphism.chainLength_sourceLength` is the case of
`y = ℓ_T`.) -/
theorem mulVec_edgeLengthMatrix [Finite E(G)] [Fintype E(T)] (y : E(T) → ℝ)
    (h : E(combinatorialType G)) :
    φ.edgeLengthMatrix.mulVec y h =
      ∑ᶠ e ∈ h.val, if he : e ∈ E(G) then y (φ.edgeMap ⟨e, he⟩) / φ.edgeIndex ⟨e, he⟩ else 0 := by
  have : Fintype E(G) := Fintype.ofFinite _
  have hhE : h.val ⊆ E(G) := by
    obtain ⟨e, -, he⟩ := exists_eq_chain_of_mem_edgeSet h.prop
    rw [he]
    exact chain_subset_edgeSet e
  have hbij : Set.BijOn (Subtype.val : E(G) → β) {e | e.val ∈ h.val} h.val :=
    ⟨fun e he ↦ he, Subtype.val_injective.injOn, fun x hx ↦ ⟨⟨x, hhE hx⟩, hx, rfl⟩⟩
  have hset : {e : E(G) | e.val ∈ h.val} =
      ↑(Finset.univ.filter fun e : E(G) ↦ e.val ∈ h.val) := by
    ext e
    simp
  rw [← finsum_mem_eq_of_bijOn (f := fun e : E(G) ↦ y (φ.edgeMap e) / φ.edgeIndex e)
    Subtype.val hbij (fun e _ ↦ by simp only [e.prop, ↓reduceDIte]), hset,
    finsum_mem_coe_finset]
  simp only [Matrix.mulVec, dotProduct, DTMorphism.edgeLengthMatrix]
  have hrow : ∀ t : E(T), (∑ᶠ (e : E(G)) (_ : e.val ∈ h.val ∧ φ.edgeMap e = t),
      (1 : ℝ) / φ.edgeIndex e) * y t =
        ∑ e ∈ (Finset.univ.filter fun e : E(G) ↦ e.val ∈ h.val).filter
          (fun e ↦ φ.edgeMap e = t), y (φ.edgeMap e) / φ.edgeIndex e := by
    intro t
    rw [finsum_eq_sum_of_fintype, Finset.sum_mul, Finset.filter_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [finsum_eq_if]
    split_ifs with he
    · rw [he.2, div_mul_eq_mul_div, one_mul]
    · exact zero_mul _
  simp only [hrow]
  exact Finset.sum_fiberwise (Finset.univ.filter fun e : E(G) ↦ e.val ∈ h.val) φ.edgeMap
    fun e ↦ y (φ.edgeMap e) / φ.edgeIndex e

end DTMorphism

namespace TropicalMorphism

variable {α β α' β' : Type} {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless]
  (τ : TropicalMorphism G T)

open scoped Classical in
/-- DV19, §2.4. The length of a chain of `G̃` in the source metric graph of `τ` is the value at
the chain of `A_φ ℓ_T`. -/
theorem chainLength_sourceLength [Finite E(G)] [Fintype E(T)] (h : E(combinatorialType G)) :
    chainLength τ.sourceLength h.val =
      τ.toDTMorphism.edgeLengthMatrix.mulVec (fun t ↦ τ.targetLength t.val) h := by
  rw [τ.toDTMorphism.mulVec_edgeLengthMatrix, chainLength]
  rfl

end TropicalMorphism

end DV19
