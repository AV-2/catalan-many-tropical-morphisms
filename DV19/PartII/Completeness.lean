/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.Star
public import DV19.PartIII.Loops
public import DV19.Constructions.MembersComplete

/-!
# Parts I and II are complete: the limits of a full-dimensional morphism

The completeness statement : every limit `M₀` of `M ∈ 𝔽𝔻_g` at an edge `t` of its
base tree is one of three kinds.

* **The genus drops.** Then `t` is a leaf edge with a loop of `H(M)` over it (
  `DV19.GluingDatum.IsFD.genus_lt_iff`, PartIII/Loops).
* **Part I** (DV19, L2919–2922). The genus is kept and `H(M₀) ≅ H(M)` (`|E(H₀)| = m`). Lemma 83
  (`DV19.GluingDatum.balancing`): finitely many members, every member of `P*(M₀)` isomorphic to
  one of them, and `∑_q K_q det A^(q) = 0`.
* **Part II** (Var26, §5). The genus is kept and one edge of `H(M)` contracts (`|E(H₀)| + 1 = m`,
  Var26 §5.1). Then `H(M₀)` has a vertex `A` with four non-dangling edges, and the star of `M₀`
  (`DV19.GluingDatum.star_nontrivalent`, Var26 Prop. 4.8(2)) lists its branches by Type, `N(M₀)`
  of each, all with the signed multiplicity of `M`.

No other case occurs: the genus cannot grow under contraction, and a genus-keeping limit loses at
most one edge of `H` (Var26, claim (0), `IsLimit.card_edgeSet_combinatorialType_eq_or_add_one_eq`).

## Main statements

* `DV19.GluingDatum.deformation_cases`.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d}

/-- The completeness statement , from DV19 L2919–2922 and Var26 §5. Let
`M ∈ 𝔽𝔻_g`, with labelling `L`, and let `M₀` be its limit at the edge `t = uv` of its base tree.
Then one of the following holds (they exclude each other, by the genus and by `|E(H₀)|`):
1. the genus drops, `t` is a leaf edge, and a loop of `H(M)` lies wholly above `t`;
2. (Part I) the genus is kept and `H(M₀)` has as many edges as `H(M)`, and DV19's Lemma 83 holds
   at `M₀` (`DV19.GluingDatum.balancing`);
3. (Part II) the genus is kept, `H(M₀)` has one edge fewer, and `G₀` has a vertex `A` with four
   non-dangling edges `e 0, …, e 3` (in increasing index) at which the star of `M₀` is as in
   Var26, Prop. 4.8(2) (`DV19.GluingDatum.star_nontrivalent`). -/
theorem deformation_cases (L : M.Labelling m m) {u v : V(T)} (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (h : M₀.IsLimit M) :
    (M₀.graph.genus < M.graph.genus ∧ (∃ w : V(T), T.Inc t.val w.val ∧ T.degree w.val = 1) ∧
      ∃ (h' : E(combinatorialType M.graph)) (x₀ : Σ v : V(T), Quotient (M.vertexRel v)),
        (combinatorialType M.graph).IsLoopAt h'.val x₀ ∧ h'.val ⊆ M.edgesAbove t) ∨
    (M₀.graph.genus = M.graph.genus ∧ Nat.card E(combinatorialType M₀.graph) = m ∧
      ∃ (r : ℕ) (N : Fin r → CompatibleMember L M₀) (K : Fin r → ℕ),
        (∀ q, 0 < K q) ∧ (∀ q, (N q).datum.InPStar g M₀) ∧
        (∀ (α' β' : Type) (T' : Graph α' β') [T'.Loopless] [Fintype E(T')]
          (M' : GluingDatum T' d), M'.InPStar g M₀ → ∃ q, Nonempty ((N q).datum.Iso M')) ∧
        ∑ q, (K q : ℝ) * (N q).labelling.matrix.det = 0) ∨
    (M₀.graph.genus = M.graph.genus ∧ Nat.card E(combinatorialType M₀.graph) + 1 = m ∧
      ∃ (A : V(M₀.graph)) (e : Fin 4 ≃ M₀.graph.ndEdges A.val), M₀.graph.ndDegree A.val = 4 ∧
        Monotone (fun i ↦ M₀.edgeIndex (e i).val) ∧
        ∃ (n : ℕ) (N : Fin 3 → Fin n → CompatibleMember L M₀)
          (f : ∀ s q, M₀.Iso (N s q).limit),
          IsStarList g L M₀ (fun p : Fin (3 * n) ↦
              N (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
            (fun p ↦ f (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) ∧
          n = (if (T.contract {t.val}).degree (contractVertex {t.val} u).val = 4 then
            min (M₀.edgeIndex (e 0).val - 1) (M₀.vertexIndex A - M₀.edgeIndex (e 3).val) + 1
            else 1) ∧
          (∀ s q, (N s q).HasSplitVia (f s q) A {e 0, e s.succ}) ∧
          ∀ s q s' q', (N s q).labelling.signedMult = (N s' q').labelling.signedMult) := by
  classical
  have hHm : Nat.card E(combinatorialType M.graph) = m := by
    simpa using Nat.card_congr L.source
  -- The genus cannot grow: `G₀ ≅ G / F`.
  have hle : M₀.graph.genus ≤ M.graph.genus :=
    h.contractIso.genus_eq.trans_le genus_contract_le
  rcases hle.lt_or_eq with hlt | hg
  · exact .inl ⟨hlt, (hM.genus_lt_iff h).mp hlt⟩
  right
  rcases IsLimit.card_edgeSet_combinatorialType_eq_or_add_one_eq h hM hg with hH | hH
  · exact .inl ⟨hg, hH.trans hHm, balancing L hM h hg (hH.trans hHm)⟩
  right
  refine ⟨hg, hH.trans hHm, ?_⟩
  -- The 4-valent vertex `A` (Var26, Lemma 5.1) and its four edges in increasing index.
  obtain ⟨A, -, hA, -⟩ := IsLimit.nontrivalent_vertex h huv hM hg hH
  have hcard : Nat.card (M₀.graph.ndEdges A.val) = 4 := by
    rw [Nat.card_coe_set_eq, ← ndDegree_eq_ncard_ndEdges, hA]
  have : Finite (M₀.graph.ndEdges A.val) := Nat.finite_of_card_ne_zero (by omega)
  set e₀ : Fin 4 ≃ M₀.graph.ndEdges A.val := (Finite.equivFinOfCardEq hcard).symm
  set σ := Tuple.sort fun i ↦ M₀.edgeIndex (e₀ i).val
  have he : Monotone fun i ↦ M₀.edgeIndex ((σ.trans e₀) i).val :=
    Tuple.monotone_sort fun i ↦ M₀.edgeIndex (e₀ i).val
  exact ⟨A, σ.trans e₀, hA, he, star_nontrivalent L huv hM h hg hH A hA _ he⟩

end GluingDatum

end DV19
