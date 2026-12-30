/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.MarkedBase
public import DV19.ForMathlib.Graph.WhiteheadConnect
public import DV19.PartII.MarkedMove

/-!
# Var26, Theorem 1 (marked form): the assembly

Var26, Theorem 1, in the marked form: for a connected trivalent graph `H` of genus `2n ≥ 4` with
labels `λ` and a general point `y`, the number of marked branches over `(H, y)`, counted with
`|Mult|`, is the Catalan number `C_n`. The proof (4i):
* the count does not change along an isomorphism of graphs (`DV19.markedCount_iso`);
* it is `C_n` at every positive point over the caterpillar of loops `H^CL_{2n}` (4h,
  `DV19.markedCount_caterpillar`);
* Every `H` is joined to `H^CL_{2n}` by Whitehead moves
  (`Graph.exists_reflTransGen_isWhiteheadMove_iso`);
* a Whitehead move keeps the property "the count is `C_n` at every general point" (4e, 4d, 4f).

This file proves Theorem 1 from the last item (`DV19.markedCount_eq_catalan_of_move`), and then
Theorem 1 itself (`DV19.markedCount_eq_catalan`) with the move step of 4f
(`DV19.markedCount_eq_catalan_of_isWhiteheadMove`, PartII/MarkedMove).
-/

@[expose] public section

open Graph

namespace DV19

variable {α β α' β' : Type*} {H : Graph α β} {K : Graph α' β'} {n : ℕ}

namespace MarkedRep

/-- A marked branch over `H`, marked over `K` through an isomorphism `φ : H ≅ K`: the marking
`K ≅ H ≅ H(M)`. -/
abbrev mapIso (φ : H.Iso K) (P : MarkedRep H n) : MarkedRep K n where
  tree := P.tree
  loopless := P.loopless
  fintypeEdge := P.fintypeEdge
  datum := P.datum
  isFD := P.isFD
  marking := φ.symm.trans P.marking

/-- Sanity check: the gluing datum is unchanged, only the marking moves. -/
example (φ : H.Iso K) (P : MarkedRep H n) : (P.mapIso φ).datum = P.datum := rfl

/-- The labelling does not change: the labels `λ'` of `E(K)` read through `φ`. -/
theorem labelling_mapIso (φ : H.Iso K) (P : MarkedRep H n) (lam' : E(K) ≃ Fin (6 * n - 3)) :
    (P.mapIso φ).labelling lam' = P.labelling (φ.edgeEquiv.trans lam') := by
  simp only [labelling, mapIso]
  congr 1
  ext h
  simp [Graph.Iso.trans_edgeEquiv, Graph.Iso.symm_edgeEquiv]

theorem Equiv.mapIso (φ : H.Iso K) {P Q : MarkedRep H n} (h : P.Equiv Q) :
    (P.mapIso φ).Equiv (Q.mapIso φ) := by
  obtain ⟨ψ, hψ⟩ := h
  refine ⟨ψ, fun x ↦ ?_⟩
  simp only [MarkedRep.mapIso, Graph.Iso.trans_edgeEquiv, Graph.Iso.symm_edgeEquiv,
    Equiv.trans_apply]
  exact hψ _

theorem mapIso_symm_mapIso_equiv (φ : H.Iso K) (P : MarkedRep H n) :
    ((P.mapIso φ).mapIso φ.symm).Equiv P :=
  ⟨GluingDatum.Iso.refl _, fun x ↦ by
    rw [GluingDatum.Iso.typeEdgeEquiv_refl]
    simp [MarkedRep.mapIso, Graph.Iso.trans_edgeEquiv, Graph.Iso.symm_edgeEquiv]⟩

theorem mapIso_mapIso_symm_equiv (φ : H.Iso K) (Q : MarkedRep K n) :
    ((Q.mapIso φ.symm).mapIso φ).Equiv Q :=
  ⟨GluingDatum.Iso.refl _, fun x ↦ by
    rw [GluingDatum.Iso.typeEdgeEquiv_refl]
    simp [MarkedRep.mapIso, Graph.Iso.trans_edgeEquiv, Graph.Iso.symm_edgeEquiv]⟩

end MarkedRep

namespace MarkedClass

/-- Marked classes over isomorphic graphs correspond. -/
def isoEquiv (φ : H.Iso K) : MarkedClass H n ≃ MarkedClass K n where
  toFun := Quotient.map (MarkedRep.mapIso φ) fun _ _ h ↦ MarkedRep.Equiv.mapIso φ h
  invFun := Quotient.map (MarkedRep.mapIso φ.symm) fun _ _ h ↦ MarkedRep.Equiv.mapIso φ.symm h
  left_inv c := by
    induction c using Quotient.inductionOn with
    | h P => exact Quotient.sound (MarkedRep.mapIso_symm_mapIso_equiv φ P)
  right_inv c := by
    induction c using Quotient.inductionOn with
    | h Q => exact Quotient.sound (MarkedRep.mapIso_mapIso_symm_equiv φ Q)

/-- Sanity check: the class of `P` goes to the class of `P` marked through `φ`. -/
example (φ : H.Iso K) (P : MarkedRep H n) :
    isoEquiv φ (⟦P⟧ : MarkedClass H n) = (⟦P.mapIso φ⟧ : MarkedClass K n) := rfl

end MarkedClass

/-- The marked count does not change along an isomorphism `φ : H ≅ K` of graphs, the labels of
`E(K)` read through `φ`. -/
theorem markedCount_iso (φ : H.Iso K) (lam' : E(K) ≃ Fin (6 * n - 3))
    (y : Fin (6 * n - 3) → ℝ) :
    markedCount K n lam' y = markedCount H n (φ.edgeEquiv.trans lam') y := by
  classical
  rw [markedCount, ← finsum_comp_equiv (MarkedClass.isoEquiv φ), markedCount]
  refine finsum_congr fun c ↦ ?_
  induction c using Quotient.inductionOn with
  | h P =>
    have hc : MarkedClass.cone lam' (MarkedClass.isoEquiv φ ⟦P⟧) =
        MarkedClass.cone (φ.edgeEquiv.trans lam') ⟦P⟧ := by
      change ((P.mapIso φ).labelling lam').cone = (P.labelling _).cone
      rw [MarkedRep.labelling_mapIso]
    have ha : MarkedClass.absMult lam' (MarkedClass.isoEquiv φ ⟦P⟧) =
        MarkedClass.absMult (φ.edgeEquiv.trans lam') ⟦P⟧ := by
      change |((P.mapIso φ).labelling lam').signedMult| = |(P.labelling _).signedMult|
      rw [MarkedRep.labelling_mapIso]
    rw [hc, ha]

/-- The caterpillar of loops of genus `2n ≥ 4` is connected: it is `H(M)` for a marked
caterpillar (there are `C_n ≥ 1` of them, `DV19.MarkedClass.nat_card_caterpillar`). -/
theorem caterpillarOfLoops_connected (hn : 2 ≤ n) : (caterpillarOfLoops (2 * n)).Connected := by
  have hpos : 0 < Nat.card (MarkedClass (caterpillarOfLoops (2 * n)) n) := by
    rw [MarkedClass.nat_card_caterpillar hn]
    have := succ_mul_catalan_eq_centralBinom n
    have := Nat.centralBinom_pos n
    rcases Nat.eq_zero_or_pos (catalan n) with h | h
    · simp_all
    · exact h
  obtain ⟨c⟩ := (Nat.card_pos_iff.mp hpos).1
  induction c using Quotient.inductionOn with
  | h P =>
    exact (Graph.Iso.connected_iff P.marking).mp
      (connected_combinatorialType P.datum.connected_graph P.isFD.two_le_genus)

/-- **Var26, Theorem 1 (marked form), from the move step.** If a Whitehead move between connected
trivalent graphs of genus `2n` keeps the property "the marked count is `C_n` at every general
point" (`hmove`; 4d and 4f), then the marked count of every connected trivalent `H` of genus `2n
≥ 4` is `C_n` at every general point. Join `H` to the caterpillar of loops by Whitehead moves,
where the count is `C_n` at every positive point (4h), and walk back. -/
theorem markedCount_eq_catalan_of_move (H : Graph α β) [Finite V(H)] [Finite E(H)]
    (hH : H.Connected) (h3 : ∀ x ∈ V(H), H.degree x = 3) (hn : 2 ≤ n) (hg : H.genus = 2 * n)
    (hmove : ∀ K K' : Graph α β, Finite V(K) → Finite E(K) → K.Connected →
      (∀ x ∈ V(K), K.degree x = 3) → K.genus = 2 * n → IsWhiteheadMove K K' →
      (∀ lam y, IsGeneral K n lam y → markedCount K n lam y = catalan n) →
      ∀ lam y, IsGeneral K' n lam y → markedCount K' n lam y = catalan n)
    (lam : E(H) ≃ Fin (6 * n - 3)) {y : Fin (6 * n - 3) → ℝ} (hy : IsGeneral H n lam y) :
    markedCount H n lam y = catalan n := by
  have hCL := caterpillarOfLoops_connected hn
  obtain ⟨K, hHK, ⟨φ⟩⟩ := exists_reflTransGen_isWhiteheadMove_iso hH h3 hCL
    (fun x hx ↦ caterpillarOfLoops_degree (by omega) hx)
    (hg.trans (by rw [caterpillarOfLoops_genus (by omega)]; push_cast; ring))
  -- the count over `K ≅ H^CL` is `C_n` at every positive point
  have hK : ∀ lam y, IsGeneral K n lam y → markedCount K n lam y = catalan n := by
    intro lam y hy
    rw [markedCount_iso φ.symm lam y]
    exact_mod_cast markedCount_caterpillar hn _ hy.1
  -- walk back from `K` to `H`
  have hKH : Relation.ReflTransGen IsWhiteheadMove K H :=
    reflTransGen_isWhiteheadMove_symm hHK
  have hprop : ∀ K' : Graph α β, Relation.ReflTransGen IsWhiteheadMove H K' →
      Finite V(K') ∧ Finite E(K') ∧ K'.Connected ∧ (∀ x ∈ V(K'), K'.degree x = 3) ∧
        K'.genus = 2 * n := by
    intro K' hm
    obtain ⟨hV, hE⟩ := reflTransGen_isWhiteheadMove_sets hm
    refine ⟨hV ▸ inferInstance, hE ▸ inferInstance, reflTransGen_isWhiteheadMove_connected hm hH,
      fun x hx ↦ ?_, (reflTransGen_isWhiteheadMove_genus hm).trans hg⟩
    rw [reflTransGen_isWhiteheadMove_degree hm]
    exact h3 x (hV ▸ hx)
  have key : ∀ K' : Graph α β, Relation.ReflTransGen IsWhiteheadMove K K' →
      Relation.ReflTransGen IsWhiteheadMove H K' →
      ∀ lam y, IsGeneral K' n lam y → markedCount K' n lam y = catalan n := by
    intro K' hm
    induction hm with
    | refl => exact fun _ ↦ hK
    | tail hm₁ hm ih =>
      rename_i K₁ K₂
      intro hHK₂
      have hHK₁ : Relation.ReflTransGen IsWhiteheadMove H K₁ := hHK₂.tail hm.symm
      obtain ⟨i1, i2, hc, hd, hgn⟩ := hprop K₁ hHK₁
      exact hmove K₁ K₂ i1 i2 hc hd hgn hm (ih hHK₁)
  exact key H hKH .refl lam y hy

/-- **Var26, Theorem 1, marked form**. For a connected trivalent graph `H` of genus `2n ≥ 4`,
labels `λ` of its edges and a general point `y`, the marked branches over `(H, y)`, counted with
`|Mult|`, number the Catalan number `C_n`. From the caterpillar of loops (4h) along Whitehead
moves, each move keeping the count (4f, with 4e and 4d): `DV19.markedCount_eq_catalan_of_move`
with `DV19.markedCount_eq_catalan_of_isWhiteheadMove`. -/
theorem markedCount_eq_catalan (H : Graph α β) [Finite V(H)] [Finite E(H)]
    (hH : H.Connected) (h3 : ∀ x ∈ V(H), H.degree x = 3) (hn : 2 ≤ n)
    (hg : H.genus = 2 * n) (lam : E(H) ≃ Fin (6 * n - 3)) {y : Fin (6 * n - 3) → ℝ}
    (hy : IsGeneral H n lam y) : markedCount H n lam y = catalan n :=
  markedCount_eq_catalan_of_move H hH h3 hn hg
    (fun _ _ _ _ hK h3K hgK hm hP lam' _ hy' ↦
      markedCount_eq_catalan_of_isWhiteheadMove hn hK h3K hgK hm hP lam' hy') lam hy

end DV19
