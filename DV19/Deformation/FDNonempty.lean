/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.GenusTwoCount
public import DV19.Gluing.Iso
public import DV19.Morphism.IsoCone
public import DV19.Morphism.TypeExistsIso
public import DV19.Deformation.Walk
public import TauCeti.Combinatorics.Enumerative.Catalan

/-!
# `FD_H` is not empty

Var26, Theorem 1 and Corollary 2: the projection is surjective and, as in DV19, §5.4, every metric
graph has a tropical morphism of the wanted degree. Both need one full-dimensional datum over each
trivalent `H` of even genus. Here it comes from Theorem 1: at general lengths the count is `C_n`,
so there is a marked branch (`DV19.exists_isFD_of_trivalent`). DV19 gets it from its Theorem 33,
which this repository does not contain.
-/

@[expose] public section

open Graph

namespace DV19

/-- A graph isomorphism induces an isomorphism of the combinatorial types. -/
theorem nonempty_iso_combinatorialType_of_iso {α β α' β' : Type*} {G : Graph α β}
    {G' : Graph α' β'} [Finite V(G)] [Finite E(G)] [Finite V(G')] [Finite E(G')]
    (f : G.Iso G') (hG : G.Connected) (hg : 2 ≤ G.genus) :
    Nonempty ((combinatorialType G).Iso (combinatorialType G')) := by
  obtain ⟨ι, -⟩ := IsLengthIso.combinatorialType (ℓ₁ := fun _ ↦ (0 : ℝ)) (ℓ₂ := fun _ ↦ 0)
    ⟨f, fun _ ↦ rfl⟩ hG hg
  exact ⟨ι⟩

/-- For a connected trivalent `H` of even genus `g ≥ 2` there is a full-dimensional gluing datum
of degree `g/2 + 1` with combinatorial type `H`: by Theorem 1 the count at general lengths is
`C_n ≠ 0`, so there is a marked branch over `H`. -/
theorem exists_isFD_of_trivalent {α β : Type} (H : Graph α β) [Finite V(H)] [Finite E(H)]
    (hH : H.Connected) (h3 : ∀ x ∈ V(H), H.degree x = 3) (hg : 2 ≤ H.genus)
    (he : Even H.genus) :
    ∃ (α' β' : Type) (T : Graph α' β') (_ : T.Loopless) (_ : Fintype E(T))
      (M : GluingDatum T (H.genus.toNat / 2 + 1)), M.IsFD H.genus ∧
        Nonempty (H.Iso (combinatorialType M.graph)) := by
  classical
  obtain ⟨m, hm⟩ := he
  obtain ⟨n, hn⟩ : ∃ n : ℕ, H.genus = 2 * n := ⟨m.toNat, by omega⟩
  have hn1 : 1 ≤ n := by omega
  have hE : Nat.card E(H) = 6 * n - 3 := by
    let _ : Fintype V(H) := Fintype.ofFinite _
    let _ : Fintype E(H) := Fintype.ofFinite _
    have hsum := sum_degree_eq_two_mul_card_edgeSet' (G := H)
    rw [Finset.sum_congr rfl fun x _ ↦ h3 x.val x.prop] at hsum
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    have h1 : V(H).ncard = Fintype.card V(H) := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    have h2 : E(H).ncard = Fintype.card E(H) := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    have hg' := H.genus_def
    rw [Nat.card_eq_fintype_card]
    omega
  let lam : E(H) ≃ Fin (6 * n - 3) := Finite.equivFinOfCardEq hE
  obtain ⟨y, hy⟩ := exists_isGeneral (H := H) (n := n) lam
  have hcount := markedCount_eq_catalan_of_one_le H hH h3 hn1 hn lam hy
  have : Nonempty (MarkedRep H n) := by
    by_contra h
    have : IsEmpty (MarkedClass H n) := ⟨fun c ↦ Quotient.inductionOn c fun P ↦ h ⟨P⟩⟩
    rw [markedCount, finsum_of_isEmpty] at hcount
    exact (Nat.cast_ne_zero.mpr (Nat.catalan_pos n).ne') hcount.symm
  obtain ⟨P⟩ := this
  have hd : H.genus.toNat / 2 + 1 = n + 1 := by omega
  have hgn : H.genus = ((2 * n : ℕ) : ℤ) := by rw [hn]; push_cast; rfl
  rw [hd, hgn]
  exact ⟨_, _, P.tree, P.loopless, P.fintypeEdge, P.datum, P.isFD, ⟨P.marking⟩⟩

end DV19
