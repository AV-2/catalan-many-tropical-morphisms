/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Equiv.Set

/-!
# The three splits of four edges (Var26, §5.1)

Var26, §5.1 (L1229–1234): a member at a non-trivalent limit splits the four non-dangling edges
`e 0, …, e 3` at the 4-valent vertex into two pairs, and its Type is the edge `e (s + 1)` paired
with `e 0`. The cases of §5.2–§5.4 number the four edges in different ways (the paper's labelling
changes from case to case), so the Type of a split must be read in any numbering. This file gives
the index `DV19.splitIdx S : Fin 3` of the split `{S, Sᶜ}` of `Fin 4`, and its transport along a
numbering `e : Fin 4 ≃ X`.

## Main definitions

* `DV19.splitIdx`: the `s` such that `S` or `Sᶜ` is `{0, s + 1}`.

## Main statements

* `DV19.eq_or_compl_eq_of_card_eq_two`, `DV19.splitIdx_compl`.
* `DV19.image_eq_or_compl_eq_of_card_eq_two`: in a numbering `e`, a pair of edges `e '' S` is
  `{e 0, e (s + 1)}` or its complement, for `s = splitIdx S`.
* `DV19.eq_or_disjoint_of_splitIdx_eq`, `DV19.splitIdx_map_injective`,
  `DV19.card_filter_splitIdx_map`: renumbering permutes the three Types.
-/

@[expose] public section

namespace DV19

/-- Var26, §5.1 (L1229–1234). The Type of the split `{S, Sᶜ}` of `Fin 4`: the `s : Fin 3` such that
`0` and `s + 1` lie on the same side. -/
def splitIdx (S : Finset (Fin 4)) : Fin 3 :=
  if (1 ∈ S ↔ 0 ∈ S) then 0 else if (2 ∈ S ↔ 0 ∈ S) then 1 else 2

/-- `{0, 2}` has Type II (`s = 1`), as has its complement `{1, 3}`. -/
example : splitIdx {0, 2} = 1 ∧ splitIdx {1, 3} = 1 := by decide

/-- Degenerate: the empty set has `0` and `1` on the same side (both out). -/
example : splitIdx ∅ = 0 := by decide

/-- A pair `S` of `Fin 4` is `{0, s + 1}` or its complement is, for `s = splitIdx S`. -/
theorem eq_or_compl_eq_of_card_eq_two (S : Finset (Fin 4)) (hS : S.card = 2) :
    S = {0, (splitIdx S).succ} ∨ Sᶜ = {0, (splitIdx S).succ} := by
  revert S
  decide

/-- A split and its complement have the same Type. -/
theorem splitIdx_compl (S : Finset (Fin 4)) : splitIdx Sᶜ = splitIdx S := by
  revert S
  decide

/-- The Type of `{0, s + 1}` is `s`. -/
theorem splitIdx_pair (s : Fin 3) : splitIdx {0, s.succ} = s := by
  revert s
  decide

/-- In a numbering `e` of four objects, the image of a pair `S` is `{e 0, e (s + 1)}` or its
complement is, for `s = splitIdx S`. -/
theorem image_eq_or_compl_eq_of_card_eq_two {X : Type*} (e : Fin 4 ≃ X) (S : Finset (Fin 4))
    (hS : S.card = 2) :
    e '' ↑S = {e 0, e (splitIdx S).succ} ∨ (e '' ↑S)ᶜ = {e 0, e (splitIdx S).succ} := by
  set s := splitIdx S
  rcases eq_or_compl_eq_of_card_eq_two S hS with h | h
  · left
    rw [h, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
  · right
    rw [← e.image_compl, ← Finset.coe_compl, h, Finset.coe_insert, Finset.coe_singleton,
      Set.image_insert_eq, Set.image_singleton]

/-- Two pairs of `Fin 4` with the same Type (`DV19.splitIdx`) are equal or complementary, so equal
or disjoint. -/
theorem eq_or_disjoint_of_splitIdx_eq {S S' : Finset (Fin 4)} (hS : S.card = 2)
    (hS' : S'.card = 2) (h : splitIdx S = splitIdx S') : S = S' ∨ Disjoint S S' := by
  rcases eq_or_compl_eq_of_card_eq_two S hS with h₁ | h₁ <;>
    rcases eq_or_compl_eq_of_card_eq_two S' hS' with h₂ | h₂ <;> rw [h] at h₁
  · exact .inl (h₁.trans h₂.symm)
  · exact .inr (h₁.trans h₂.symm ▸ disjoint_compl_left)
  · exact .inr ((h₂.trans h₁.symm).symm ▸ disjoint_compl_right)
  · exact .inl (compl_injective (h₁.trans h₂.symm))

/-- Degenerate: `{0, 1}` and `{2, 3}` are disjoint and have the same Type I. -/
example : splitIdx {0, 1} = splitIdx {2, 3} ∧ Disjoint ({0, 1} : Finset (Fin 4)) {2, 3} := by
  decide

/-- Renumbering the four edges by a permutation `π` permutes the three Types: the Type of the
split `π {0, s + 1}` determines `s`. Two pairs with one Type are equal or complementary, and
`π {0, s + 1}` and `π {0, s' + 1}` share `π 0`. -/
theorem splitIdx_map_injective (π : Equiv.Perm (Fin 4)) :
    Function.Injective fun s : Fin 3 ↦
      splitIdx (({0, s.succ} : Finset (Fin 4)).map π.toEmbedding) := by
  intro s₁ s₂ hs
  simp only at hs
  set S₁ := ({0, s₁.succ} : Finset (Fin 4)).map π.toEmbedding
  set S₂ := ({0, s₂.succ} : Finset (Fin 4)).map π.toEmbedding
  have hc (s : Fin 3) : (({0, s.succ} : Finset (Fin 4)).map π.toEmbedding).card = 2 := by
    rw [Finset.card_map]
    exact Finset.card_pair (Fin.succ_ne_zero s).symm
  have h0 (s : Fin 3) : π 0 ∈ ({0, s.succ} : Finset (Fin 4)).map π.toEmbedding :=
    Finset.mem_map_of_mem π.toEmbedding (Finset.mem_insert_self _ _)
  have h01 : π 0 ∈ S₁ := h0 s₁
  have h02 : π 0 ∈ S₂ := h0 s₂
  -- `S₁` and `S₂` are both `{0, s + 1}` or its complement, for their common Type `s`.
  have key : S₁ = S₂ := by
    rcases eq_or_compl_eq_of_card_eq_two S₁ (hc s₁) with h1 | h1 <;>
      rcases eq_or_compl_eq_of_card_eq_two S₂ (hc s₂) with h2 | h2 <;> rw [hs] at h1
    · exact h1.trans h2.symm
    · rw [show S₁ = S₂ᶜ by rw [h1, ← h2], Finset.mem_compl] at h01
      exact absurd h02 h01
    · rw [show S₂ = S₁ᶜ by rw [h2, ← h1], Finset.mem_compl] at h02
      exact absurd h01 h02
    · exact compl_injective (h1.trans h2.symm)
  rw [← splitIdx_pair s₁, ← splitIdx_pair s₂, Finset.map_injective _ key]

/-- Counting after a renumbering: if a finite set of data has one datum of each Type `ty d`, it
has one datum of each renumbered Type `splitIdx (π {0, ty d + 1})`. -/
theorem card_filter_splitIdx_map {Δ : Type*} (D : Finset Δ) (ty : Δ → Fin 3)
    (hD : ∀ s, (D.filter fun d ↦ ty d = s).card = 1) (π : Equiv.Perm (Fin 4)) (s : Fin 3) :
    (D.filter fun d ↦
      splitIdx (({0, (ty d).succ} : Finset (Fin 4)).map π.toEmbedding) = s).card = 1 := by
  obtain ⟨s', rfl⟩ := Finite.surjective_of_injective (splitIdx_map_injective π) s
  refine Eq.trans ?_ (hD s')
  congr 1
  exact Finset.filter_congr fun d _ ↦ (splitIdx_map_injective π).eq_iff

end DV19
