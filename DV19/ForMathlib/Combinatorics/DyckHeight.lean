/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import Mathlib.Combinatorics.Enumerative.DyckWord
public import TauCeti.Combinatorics.Enumerative.DyckWord
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.IntervalCases

/-!
# The heights of a Dyck word

The height of a Dyck word `p` after `i` steps, `p.height i`, is the number of up steps minus the
number of down steps among its first `i` steps: the `i`-th partial sum of the ballot sequence of
`p` (`U = +1`, `D = -1`). A Dyck word is determined by its heights, and the height sequences of
the Dyck words of semilength `n` are exactly the functions `h : ℕ → ℕ` with `h 0 = 0`, `h i = 0`
for `i ≥ 2 * n`, and `h (i + 1) = h i ± 1` for `i < 2 * n` (Dyck paths as lattice paths).

## Main definitions

* `DyckWord.height p i`: the height of `p` after `i` steps.
* `DyckWord.IsHeightSeq n h`: `h` is the height sequence of a Dyck path of semilength `n`.
* `DyckWord.ofHeight`: the Dyck word with given heights.

## Main results

* `DyckWord.height_succ_of_getElem_eq_U`, `DyckWord.height_succ_of_getElem_eq_D`: an up step
  raises the height by one, a down step lowers it by one.
* `DyckWord.heightEquiv n`: the Dyck words of semilength `n` are in bijection with the height
  sequences of semilength `n`.
* `DyckWord.nat_card_isHeightSeq`: there are `catalan n` of them.

Used for Var26, Prop. 3.10 and Lemma 3.11: the slope sequences of the caterpillar of loops are
the heights plus one of Dyck words (`DV19/PartII/SlopeDyck.lean`).
-/

@[expose] public section

open List DyckStep

namespace DyckWord

variable (p : DyckWord) {i n : ℕ}

/-- The height of the Dyck word `p` after its first `i` steps: the number of up steps minus the
number of down steps among them, i.e. the `i`-th partial sum of the ballot sequence of `p`. The
subtraction of natural numbers is exact, since every prefix of a Dyck word has at least as many up
steps as down steps (`DyckWord.height_add_count_D`). -/
def height (i : ℕ) : ℕ := (p.toList.take i).count U - (p.toList.take i).count D

/-- The height after `i` steps plus the number of down steps among them is the number of up
steps among them. -/
theorem height_add_count_D (i : ℕ) :
    p.height i + (p.toList.take i).count D = (p.toList.take i).count U :=
  Nat.sub_add_cancel (p.count_D_le_count_U i)

@[simp] theorem height_zero : p.height 0 = 0 := by simp [height]

/-- After the end of the word the height is zero. -/
theorem height_of_length_le (h : p.toList.length ≤ i) : p.height i = 0 := by
  rw [height, take_of_length_le h, p.count_U_eq_count_D, Nat.sub_self]

/-- An up step raises the height by one. -/
theorem height_succ_of_getElem_eq_U (hi : i < p.toList.length) (h : p.toList[i] = U) :
    p.height (i + 1) = p.height i + 1 := by
  have h₁ := p.height_add_count_D i
  have h₂ := p.height_add_count_D (i + 1)
  rw [take_add_one, getElem?_eq_getElem hi, h] at h₂
  simp at h₂
  omega

/-- A down step lowers the height by one. -/
theorem height_succ_of_getElem_eq_D (hi : i < p.toList.length) (h : p.toList[i] = D) :
    p.height (i + 1) + 1 = p.height i := by
  have h₁ := p.height_add_count_D i
  have h₂ := p.height_add_count_D (i + 1)
  rw [take_add_one, getElem?_eq_getElem hi, h] at h₂
  simp at h₂
  omega

/-- `h` is the height sequence of a Dyck path of semilength `n`: it starts at `0`, it is `0` from
`2 * n` on, and consecutive values below `2 * n` differ by one. These are exactly the heights of
the Dyck words of semilength `n` (`DyckWord.heightEquiv`). -/
def IsHeightSeq (n : ℕ) (h : ℕ → ℕ) : Prop :=
  h 0 = 0 ∧ (∀ i, 2 * n ≤ i → h i = 0) ∧ ∀ i < 2 * n, h (i + 1) = h i + 1 ∨ h i = h (i + 1) + 1

/-- The heights of a Dyck word form a height sequence of its semilength. -/
theorem isHeightSeq_height : IsHeightSeq p.semilength p.height := by
  rw [IsHeightSeq, two_mul_semilength_eq_length]
  refine ⟨p.height_zero, fun i hi ↦ p.height_of_length_le hi, fun i hi ↦ ?_⟩
  rcases (p.toList[i]).dichotomy with h | h
  · exact .inl (p.height_succ_of_getElem_eq_U hi h)
  · exact .inr (p.height_succ_of_getElem_eq_D hi h).symm

/-- The step that goes from height `h i` to height `h (i + 1)`: up if the height grows, down
otherwise. An auxiliary for `DyckWord.ofHeight`. -/
def stepOfHeight (h : ℕ → ℕ) (i : ℕ) : DyckStep := if h i < h (i + 1) then U else D

/-- Along a height sequence, the up steps among the first `i ≤ 2 * n` steps outnumber the down
steps by `h i`. -/
theorem count_D_add_eq_count_U {h : ℕ → ℕ} (hh : IsHeightSeq n h) (hi : i ≤ 2 * n) :
    ((range i).map (stepOfHeight h)).count D + h i =
      ((range i).map (stepOfHeight h)).count U := by
  induction i with
  | zero => simp [hh.1]
  | succ i ih =>
    have ih := ih (by omega)
    rcases hh.2.2 i (by omega) with h' | h' <;>
      simp only [range_succ, map_append, map_cons, map_nil, count_append, stepOfHeight] <;>
      split_ifs <;> simp <;> omega

/-- The Dyck word whose heights are the height sequence `h` (`DyckWord.height_ofHeight`). -/
def ofHeight (h : ℕ → ℕ) (hh : IsHeightSeq n h) : DyckWord where
  toList := (range (2 * n)).map (stepOfHeight h)
  count_U_eq_count_D := by
    have := count_D_add_eq_count_U hh le_rfl
    rw [hh.2.1 _ le_rfl] at this
    omega
  count_D_le_count_U i := by
    rw [← map_take, take_range]
    have := count_D_add_eq_count_U hh (i := min i (2 * n)) (Nat.min_le_right _ _)
    omega

theorem length_ofHeight {h : ℕ → ℕ} (hh : IsHeightSeq n h) :
    (ofHeight h hh).toList.length = 2 * n := by
  simp [ofHeight]

@[simp] theorem semilength_ofHeight {h : ℕ → ℕ} (hh : IsHeightSeq n h) :
    (ofHeight h hh).semilength = n := by
  have h₁ := two_mul_semilength_eq_length (p := ofHeight h hh)
  rw [length_ofHeight] at h₁
  omega

/-- The heights of `ofHeight h` are `h`. -/
@[simp] theorem height_ofHeight {h : ℕ → ℕ} (hh : IsHeightSeq n h) :
    (ofHeight h hh).height = h := by
  funext i
  rcases le_or_gt i (2 * n) with hi | hi
  · have := count_D_add_eq_count_U hh hi
    simp only [height, ofHeight, ← map_take, take_range, Nat.min_eq_left hi]
    omega
  · rw [height_of_length_le _ (by rw [length_ofHeight]; omega), hh.2.1 i hi.le]

/-- A Dyck word is the Dyck word of its heights. -/
theorem ofHeight_height {p : DyckWord} (hp : p.semilength = n) :
    ofHeight p.height (hp ▸ p.isHeightSeq_height) = p := by
  ext1
  have hl : p.toList.length = 2 * n := by rw [← two_mul_semilength_eq_length, hp]
  apply List.ext_getElem (by rw [length_ofHeight, hl])
  intro i hi _
  simp only [ofHeight, getElem_map, getElem_range, stepOfHeight]
  have hi' : i < p.toList.length := by rw [hl]; simpa [ofHeight] using hi
  rcases (p.toList[i]).dichotomy with h | h
  · have := p.height_succ_of_getElem_eq_U hi' h
    rw [h]; split_ifs <;> first | rfl | omega
  · have := p.height_succ_of_getElem_eq_D hi' h
    rw [h]; split_ifs <;> first | rfl | omega

/-- The Dyck words of semilength `n` are in bijection with the height sequences of semilength
`n`, by taking heights. -/
def heightEquiv (n : ℕ) : {p : DyckWord // p.semilength = n} ≃ {h : ℕ → ℕ // IsHeightSeq n h}
    where
  toFun p := ⟨p.val.height, by
    have := p.val.isHeightSeq_height; rwa [p.prop] at this⟩
  invFun h := ⟨ofHeight h.val h.prop, semilength_ofHeight h.prop⟩
  left_inv p := Subtype.ext (ofHeight_height p.prop)
  right_inv h := Subtype.ext (height_ofHeight h.prop)

/-- Two Dyck words with the same heights are equal. -/
theorem eq_of_height_eq {p q : DyckWord} (h : p.height = q.height) : p = q := by
  have hpq : p.semilength = q.semilength := by
    have h₁ := two_mul_semilength_eq_length (p := p)
    have h₂ := two_mul_semilength_eq_length (p := q)
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · -- `q` has a step after the end of `p`, where `p`'s height stays `0`.
      obtain ⟨-, -, hq⟩ := q.isHeightSeq_height
      have := hq (2 * p.semilength) (by omega)
      rw [← h, p.height_of_length_le (by omega), p.height_of_length_le (by omega)] at this
      omega
    · obtain ⟨-, -, hp⟩ := p.isHeightSeq_height
      have := hp (2 * q.semilength) (by omega)
      rw [h, q.height_of_length_le (by omega), q.height_of_length_le (by omega)] at this
      omega
  have := (heightEquiv q.semilength).injective
    (a₁ := ⟨p, hpq⟩) (a₂ := ⟨q, rfl⟩) (Subtype.ext (by exact h))
  exact congrArg Subtype.val this

/-- There are `catalan n` height sequences of semilength `n`. -/
theorem nat_card_isHeightSeq (n : ℕ) : Nat.card {h : ℕ → ℕ // IsHeightSeq n h} = catalan n := by
  rw [← Nat.card_congr (heightEquiv n), Nat.card_eq_fintype_card,
    card_dyckWord_semilength_eq_catalan]

/-! ### Sanity examples -/

/-- The word `U D` (`0.nest`) goes up to height one and comes back. -/
example : (0 : DyckWord).nest.height 1 = 1 ∧ (0 : DyckWord).nest.height 2 = 0 := by
  decide

/-- Degenerate: the empty Dyck word stays at height zero. -/
example (i : ℕ) : (0 : DyckWord).height i = 0 :=
  height_of_length_le _ (by rw [toList_eq_nil.mpr rfl]; simp)

/-- The heights `0, 1, 0` of `U D` form a height sequence of semilength one. -/
example : IsHeightSeq 1 (fun i ↦ if i = 1 then 1 else 0) := by
  refine ⟨rfl, fun i hi ↦ by simp; omega, fun i hi ↦ ?_⟩
  interval_cases i <;> simp

/-- A sequence that does not start at height zero is not a height sequence. -/
example : ¬ IsHeightSeq 1 (fun _ ↦ 1) := fun h ↦ by simp [IsHeightSeq] at h

end DyckWord
