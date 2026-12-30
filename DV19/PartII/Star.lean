/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.StarV2
public import DV19.PartII.StarV3

/-!
# The star at a non-trivalent limit (Var26, Prop. 4.8(2) with §5)

Var26, Prop. 4.8(2) (L1065), the counts of §5 (L1943–1950) and Lemma 5.2: at a limit `M₀` of
`M ∈ 𝔽𝔻_g` that loses one edge of `H`, the full-dimensional morphisms specialising to `M₀`,
counted as branches (`DV19.GluingDatum.CompatibleMember.SameBranchVia`), fall into the three Types
in equal numbers, `N(M₀)` each, and all have the same signed multiplicity. By valency of the
vertex `w₀` (2, 3 or 4, `DV19.GluingDatum.IsLimit.degree_mem_of_card_add_one`) this is
`DV19.GluingDatum.star_v2`, `star_v3` or `star_v4`.

## Main statements

* `DV19.GluingDatum.star_nontrivalent`.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d}

/-- Var26, Prop. 4.8(2) (L1065) with §5 (L1943–1950) and Lemma 5.2: the star at a non-trivalent
limit. With the four non-dangling edges `e 0, …, e 3` of `G₀` at the 4-valent vertex `A`, in
increasing index (`k₂ ≤ k₃ ≤ k₄ ≤ k₅`), `Star(M₀)` is listed, each branch once, as the members
`N s q` with the identifications `f s q`, for `s ∈ Fin 3` and `q ∈ Fin n`. Read through `f s q`,
the member `N s q` puts `e 0` and `e (s + 1)` at one end (Type I, II, III for `s = 0, 1, 2`); there
are `n = min (k₂ - 1, |A| - k₅) + 1` of each Type if `val w₀ = 4` and `n = 1` otherwise; and all
have the same signed multiplicity. (`ℕ` subtraction: `k₂ ≥ 1` and `|A| ≥ k₅`, since `|A|` is the
sum of the indices of the edges at `A` above each edge of `T₀`.)

Branches carry their identifications (`DV19.GluingDatum.CompatibleMember.SameBranchVia`). When two
of the `e i` form a loop of `H₀` over a leaf edge (common),
a sheet swap of `M₀` fixing every label exchanges the two Types that split the loop, and their
members carry the same labelled datum; they are still two branches. -/
theorem star_nontrivalent (L : M.Labelling m m) {u v : V(T)} (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (A : V(M₀.graph)) (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val)
    (he : Monotone fun i ↦ M₀.edgeIndex (e i).val) :
    ∃ (n : ℕ) (N : Fin 3 → Fin n → CompatibleMember L M₀)
      (f : ∀ s q, M₀.Iso (N s q).limit),
      IsStarList g L M₀ (fun p : Fin (3 * n) ↦
          N (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
        (fun p ↦ f (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) ∧
      n = (if (T.contract {t.val}).degree (contractVertex {t.val} u).val = 4 then
        min (M₀.edgeIndex (e 0).val - 1) (M₀.vertexIndex A - M₀.edgeIndex (e 3).val) + 1
        else 1) ∧
      (∀ s q, (N s q).HasSplitVia (f s q) A {e 0, e s.succ}) ∧
      ∀ s q s' q', (N s q).labelling.signedMult = (N s' q').labelling.signedMult := by
  have hval := IsLimit.degree_mem_of_card_add_one h huv hM hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hval
  rcases hval with h2 | h3 | h4
  · obtain ⟨N, f, hstar, hsplit, hmult⟩ := star_v2 L huv hM h hg hH h2 A hA e
    exact ⟨1, N, f, hstar, by split_ifs <;> omega, hsplit, hmult⟩
  · obtain ⟨N, f, hstar, hsplit, hmult⟩ := star_v3 L huv hM h hg hH h3 A hA e
    exact ⟨1, N, f, hstar, by split_ifs <;> omega, hsplit, hmult⟩
  · obtain ⟨N, f, hstar, hsplit, hmult⟩ := star_v4 L huv hM h hg hH h4 A hA e he
    exact ⟨_, N, f, hstar, by split_ifs; omega, hsplit, hmult⟩

end GluingDatum

end DV19
