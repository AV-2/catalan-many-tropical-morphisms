/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.W2
public import DV19.Constructions.RegrowDatum

/-!
# Lemma 83 case by case, with `M` in its own slot

DV19, §6.7. For each value of `val w₀` (Eq. (C)), a finite list of members of `P*(M₀)` with
positive weights whose determinants balance, with `M` itself among them. This is the form
`DV19.GluingDatum.balancing_self` (Constructions/Lemma83) needs: `M` fills its own slot
(`DV19.GluingDatum.CompatibleMember.self`), the existence rows fill the others, and the balance
rows give `∑_q K_q det A^(q) = 0`. No uniqueness row is needed.

The trees are in `Type`, since a `CompatibleMember`'s tree is.

## Main results

* `DV19.GluingDatum.W4.exists_members_self`: Case {w4}, the three splits of the edges at `w₀`
  through one edge, with `K = (1, 1, 1)` (Eq. (1)).
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u v : V(T)} {m : ℕ}

namespace W4

/-- DV19, §6.7, Case {w4} (L2955, Eq. (1)): with `val w₀ = 4`, `M` splits the four edges at `w₀`
as `{a, b} | {c₁, c₂}` at the end `u` of `t`. The members for the splits `{a, b}` (that is `M`),
`{a, c₁}` and `{a, c₂}` balance with `K = (1, 1, 1)`. -/
theorem exists_members_self (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (huv : T.IsLink t.val u.val v.val) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 4) :
    ∃ (r : ℕ) (N : Fin r → CompatibleMember L M₀) (K : Fin r → ℕ),
      (∀ q, 0 < K q) ∧ (∀ q, (N q).datum.InPStar g M₀) ∧ (∃ q, Nonempty ((N q).datum.Iso M)) ∧
      ∑ q, (K q : ℝ) * (N q).labelling.matrix.det = 0 := by
  classical
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have hm : m ≤ Nat.card E(combinatorialType M₀.graph) + 1 := by omega
  set N₀ := CompatibleMember.self L h hm
  have hN₀ : N₀.datum.InPStar g M₀ := InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩
  -- `M`'s split at `u`: two of the four edges at `w₀`
  obtain ⟨a, b, hab, hS⟩ := Set.ncard_eq_two.mp
    (members_complete hw N₀ hN₀ (Iso.refl M₀) u huv.inc_left)
  have hE4 : (edgesAt t u).ncard = 4 := W3.ncard_edgesAt.trans hw
  have haE : a ∈ edgesAt t u := by
    have : a ∈ N₀.side (Iso.refl M₀) u ∩ edgesAt t u := by rw [hS]; exact Set.mem_insert _ _
    exact this.2
  have hbE : b ∈ edgesAt t u := by
    have : b ∈ N₀.side (Iso.refl M₀) u ∩ edgesAt t u := by
      rw [hS]; exact Set.mem_insert_of_mem _ rfl
    exact this.2
  have hpair : ({a, b} : Set E(T.contract {t.val})) ⊆ edgesAt t u := by
    rintro _ (rfl | rfl)
    exacts [haE, hbE]
  obtain ⟨c₁, c₂, hc12, hC⟩ := Set.ncard_eq_two.mp (show (edgesAt t u \ {a, b}).ncard = 2 by
    rw [Set.ncard_sdiff hpair (Set.toFinite _), Set.ncard_pair hab, hE4])
  have hc₁ : c₁ ∈ edgesAt t u \ {a, b} := hC ▸ Set.mem_insert _ _
  have hc₂ : c₂ ∈ edgesAt t u \ {a, b} := hC ▸ Set.mem_insert_of_mem _ rfl
  have hsplit : ∀ c ∈ edgesAt t u \ {a, b}, ({a, c} : Set _) ⊆ edgesAt t u ∧
      ({a, c} : Set E(T.contract {t.val})).ncard = 2 := fun c hc ↦
    ⟨by rintro _ (rfl | rfl); exacts [haE, hc.1],
      Set.ncard_pair fun h' ↦ hc.2 (.inl h'.symm)⟩
  -- the members for the splits `{a, c₁}` and `{a, c₂}`
  obtain ⟨N₁, f₁, x₁, hN₁, hf₁, hx₁, hS₁⟩ :=
    members_exist h huv hM hg hH hw L {a, c₁} (hsplit c₁ hc₁).1 (hsplit c₁ hc₁).2
  obtain ⟨N₂, f₂, x₂, hN₂, hf₂, hx₂, hS₂⟩ :=
    members_exist h huv hM hg hH hw L {a, c₂} (hsplit c₂ hc₂).1 (hsplit c₂ hc₂).2
  let F : Fin 3 → Σ N : CompatibleMember L M₀, M₀.Iso N.limit :=
    ![⟨N₀, Iso.refl M₀⟩, ⟨N₁, f₁⟩, ⟨N₂, f₂⟩]
  let s : Fin 3 → E(T.contract {t.val}) := ![b, c₁, c₂]
  have hb1 : b ≠ c₁ := fun h' ↦ hc₁.2 (.inr h'.symm)
  have hb2 : b ≠ c₂ := fun h' ↦ hc₂.2 (.inr h'.symm)
  have hs : Function.Injective s := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp only [edgeSet_contract, Fin.isValue, Fin.mk_one, Fin.reduceEq, Fin.reduceFinMk,
        Fin.zero_eta, Matrix.cons_val, one_ne_zero, zero_ne_one, s] at hij ⊢
    all_goals first
      | exact hb1 hij | exact hb2 hij | exact hc12 hij
      | exact hb1 hij.symm | exact hb2 hij.symm | exact hc12 hij.symm
  have hs' : ∀ q, s q ∈ edgesAt t u ∧ s q ≠ a := by
    intro q
    fin_cases q
    · exact ⟨hbE, Ne.symm hab⟩
    · exact ⟨hc₁.1, fun h' ↦ hc₁.2 (.inl h')⟩
    · exact ⟨hc₂.1, fun h' ↦ hc₂.2 (.inl h')⟩
  have hbal := balance h huv hM hg hH hw a haE s hs hs' (fun q ↦ (F q).1)
    (fun q ↦ by fin_cases q; exacts [hN₀, hN₁, hN₂]) (fun q ↦ (F q).2)
    (fun q ↦ by fin_cases q; exacts [CompatibleVia.refl L, hf₁, hf₂])
    (fun q ↦ by
      fin_cases q
      · exact ⟨u, huv.inc_left, hS⟩
      · exact ⟨x₁, hx₁, hS₁⟩
      · exact ⟨x₂, hx₂, hS₂⟩)
  refine ⟨3, fun q ↦ (F q).1, fun _ ↦ 1, fun _ ↦ one_pos,
    fun q ↦ by fin_cases q; exacts [hN₀, hN₁, hN₂], ⟨0, ⟨Iso.refl M⟩⟩, ?_⟩
  simpa using hbal

end W4

end GluingDatum

end DV19
