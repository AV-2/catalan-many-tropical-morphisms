/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Combinatorics.DyckHeight

/-!
# Slope sequences and Dyck words (Var26, §3.2: Prop. 3.10 and Lemma 3.11)

Var26, Prop. 3.10(1) (proved as `DV19.IsFD.caterpillar_slopes` in
`DV19/PartII/CaterpillarStructure.lean`): over the caterpillar of loops of genus `g`, the slopes
`s i` on the path edges `h_i` (`i = 1, …, g − 1`) satisfy `s 1 = s (g − 1) = 2`, `s i ≥ 1` and
`s i − s (i − 1) = ±1`. Such an `s` is a *slope sequence* (`DV19.IsSlopeSeq g s`). After
Prop. 3.10 the paper sets `b_1 = 1`, `b_i = s_i − s_{i−1}` (`2 ≤ i ≤ g − 1`), `b_g = −1`: a ballot
sequence of length `g` whose partial sums are `s_i − 1`, and Lemma 3.11 ([Stanley, Thm 1.5.1])
counts them, `C_{g/2}`.

In Lean the ballot sequence is a Mathlib `DyckWord` and its partial sums are
`DyckWord.height` (`DV19/ForMathlib/Combinatorics/DyckHeight.lean`): the slope sequences of genus
`2 * n` are the functions `p.height · + 1` of the Dyck words `p` of semilength `n`, restricted to
`1, …, 2 * n − 1`.

## Main definitions

* `DV19.IsSlopeSeq g s`: Var26, Prop. 3.10(1), the conditions on the slopes.

## Main results

* `DV19.IsSlopeSeq.even`: slope sequences exist only in even genus (so a caterpillar of loops of
  odd genus `≥ 4` carries no full-dimensional type, by `DV19.IsFD.caterpillar_slopes`).
* `DV19.isSlopeSeq_height_add_one`: the heights plus one of a Dyck word of semilength `n ≥ 1`
  form a slope sequence of genus `2 * n`.
* `DV19.IsSlopeSeq.existsUnique_dyckWord`: every slope sequence of genus `2 * n` agrees on
  `1, …, 2 * n − 1` with `height + 1` of exactly one Dyck word of semilength `n`.
* `DV19.slopeSeqEquiv`, `DV19.nat_card_slopeSeq`: Var26, Lemma 3.11 in slope form. The slope
  sequences of genus `2 * n`, normalised to `1` outside `1, …, 2 * n − 1`, are in bijection with
  the Dyck words of semilength `n`, so there are `catalan n` of them.
-/

@[expose] public section

namespace DV19

open DyckWord DyckStep

/-- Var26, Prop. 3.10(1): `s` is a *slope sequence* of genus `g`: `s 1 = s (g − 1) = 2`,
`s i ≥ 1` for `1 ≤ i ≤ g − 1`, and `s i − s (i − 1) = ±1` for `2 ≤ i ≤ g − 1`. These are the
conditions in the conclusion of `DV19.IsFD.caterpillar_slopes`. Only the values `s 1, …,
s (g − 1)` matter (`DV19.IsSlopeSeq.congr`). The natural-number subtractions `g − 1` and `i − 1`
are the paper's indices; for `g ≤ 1` the definition is not meant to be used. -/
def IsSlopeSeq (g : ℕ) (s : ℕ → ℕ) : Prop :=
  s 1 = 2 ∧ s (g - 1) = 2 ∧ (∀ i, 1 ≤ i → i ≤ g - 1 → 1 ≤ s i) ∧
    ∀ i, 2 ≤ i → i ≤ g - 1 → s i = s (i - 1) + 1 ∨ s (i - 1) = s i + 1

variable {g n : ℕ} {s t : ℕ → ℕ}

/-- A slope sequence depends only on its values at `1, …, g − 1`. -/
theorem IsSlopeSeq.congr (hg : 2 ≤ g) (hs : IsSlopeSeq g s)
    (h : ∀ i, 1 ≤ i → i ≤ g - 1 → s i = t i) : IsSlopeSeq g t := by
  obtain ⟨h₁, h₂, hpos, hstep⟩ := hs
  refine ⟨by rw [← h 1 le_rfl (by omega), h₁], by rw [← h (g - 1) (by omega) le_rfl, h₂],
    fun i hi hi' ↦ h i hi hi' ▸ hpos i hi hi', fun i hi hi' ↦ ?_⟩
  rw [← h i (by omega) hi', ← h (i - 1) (by omega) (by omega)]
  exact hstep i hi hi'

/-- Slope sequences exist only in even genus: `s i + i` is odd for `1 ≤ i ≤ g − 1`, and
`s (g − 1) = 2`. -/
theorem IsSlopeSeq.even (hg : 2 ≤ g) (hs : IsSlopeSeq g s) : Even g := by
  obtain ⟨h₁, h₂, -, hstep⟩ := hs
  have key : ∀ i, 1 ≤ i → i ≤ g - 1 → (s i + i) % 2 = 1 := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; rw [h₁]
    | succ i hi ih =>
      intro hi'
      have := ih (by omega)
      rcases hstep (i + 1) (by omega) hi' with h | h <;> simp only [Nat.add_sub_cancel] at h <;>
        omega
  have := key (g - 1) (by omega) le_rfl
  rw [h₂] at this
  exact Nat.even_iff.mpr (by omega)

/-- The heights plus one of a Dyck word of semilength `n ≥ 1` form a slope sequence of genus
`2 * n`: the word starts with an up step (`s 1 = 2`), ends with a down step (`s (2n − 1) = 2`),
and its heights are non-negative and move by one. -/
theorem isSlopeSeq_height_add_one (p : DyckWord) (hp : 1 ≤ p.semilength) :
    IsSlopeSeq (2 * p.semilength) (p.height · + 1) := by
  have hl : p.toList.length = 2 * p.semilength := two_mul_semilength_eq_length.symm
  have hne : p.toList ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hU : p.toList[0]'(by omega) = U := by
    rw [← List.head_eq_getElem hne]; exact p.head_eq_U hne
  have hD : p.toList[p.toList.length - 1]'(by omega) = D := by
    rw [← p.getLast_eq_D hne, List.getLast_eq_getElem]
  obtain ⟨-, hend, hstep⟩ := p.isHeightSeq_height
  refine ⟨?_, ?_, fun i _ _ ↦ Nat.le_add_left 1 _, fun i hi hi' ↦ ?_⟩ <;> dsimp only
  · have := p.height_succ_of_getElem_eq_U (i := 0) (by omega) hU
    simp only [zero_add, height_zero] at this
    rw [this]
  · have := p.height_succ_of_getElem_eq_D (i := p.toList.length - 1) (by omega) hD
    rw [show p.toList.length - 1 + 1 = p.toList.length by omega,
      p.height_of_length_le le_rfl] at this
    rw [← hl]
    omega
  · rcases hstep (i - 1) (by omega) with h | h <;>
      rw [show i - 1 + 1 = i by omega] at h <;> omega

/-- A slope sequence of genus `2 * n` that is `1` at `0` and from `2 * n` on is one plus a height
sequence of semilength `n`. -/
theorem IsSlopeSeq.isHeightSeq_sub_one (hn : 1 ≤ n) (hs : IsSlopeSeq (2 * n) s) (h₀ : s 0 = 1)
    (hend : ∀ i, 2 * n ≤ i → s i = 1) : IsHeightSeq n (s · - 1) := by
  obtain ⟨h₁, h₂, hpos, hstep⟩ := hs
  refine ⟨by simp [h₀], fun i hi ↦ by simp [hend i hi], fun i hi ↦ ?_⟩
  dsimp only
  rcases Nat.eq_zero_or_pos i with rfl | hi₀
  · left; simp [h₀, h₁]
  · rcases (show i = 2 * n - 1 ∨ i < 2 * n - 1 by omega) with rfl | hlt
    · right
      rw [show 2 * n - 1 + 1 = 2 * n by omega, hend _ le_rfl, h₂]
    · have := hpos i (by omega) (by omega)
      have := hpos (i + 1) (by omega) (by omega)
      rcases hstep (i + 1) (by omega) (by omega) with h | h <;>
        simp only [Nat.add_sub_cancel] at h <;> omega

/-- Var26, Lemma 3.11 in slope form: the Dyck words of semilength `n ≥ 1` are in bijection with
the slope sequences of genus `2 * n` that are `1` outside `1, …, 2 * n − 1`, by
`p ↦ p.height · + 1`. -/
def slopeSeqEquiv (hn : 1 ≤ n) :
    {p : DyckWord // p.semilength = n} ≃
      {s : ℕ → ℕ // IsSlopeSeq (2 * n) s ∧ s 0 = 1 ∧ ∀ i, 2 * n ≤ i → s i = 1} where
  toFun p := ⟨(p.val.height · + 1), by
    obtain ⟨p, rfl⟩ := p
    refine ⟨isSlopeSeq_height_add_one p hn, by simp, fun i hi ↦ ?_⟩
    change p.height i + 1 = 1
    rw [p.height_of_length_le (by rw [← two_mul_semilength_eq_length]; exact hi)]⟩
  invFun s := ⟨ofHeight (s.val · - 1) (s.prop.1.isHeightSeq_sub_one hn s.prop.2.1 s.prop.2.2),
    semilength_ofHeight _⟩
  left_inv p := Subtype.ext (eq_of_height_eq (by rw [height_ofHeight]; funext i; simp))
  right_inv s := by
    obtain ⟨s, hs, h₀, hend⟩ := s
    apply Subtype.ext
    funext i
    change (ofHeight (s · - 1) (hs.isHeightSeq_sub_one hn h₀ hend)).height i + 1 = s i
    rw [height_ofHeight]
    have : 1 ≤ s i := by
      rcases (show i = 0 ∨ (1 ≤ i ∧ i ≤ 2 * n - 1) ∨ 2 * n ≤ i by omega) with rfl | h | h
      · rw [h₀]
      · exact hs.2.2.1 i h.1 h.2
      · rw [hend i h]
    omega

/-- The value of `slopeSeqEquiv` at `p` is `p.height · + 1`. -/
@[simp] theorem slopeSeqEquiv_apply (hn : 1 ≤ n) (p : {p : DyckWord // p.semilength = n}) :
    (slopeSeqEquiv hn p).val = (p.val.height · + 1) :=
  rfl

/-- Var26, Lemma 3.11: there are `catalan n` slope sequences of genus `2 * n` (normalised to `1`
outside `1, …, 2 * n − 1`). -/
theorem nat_card_slopeSeq (hn : 1 ≤ n) :
    Nat.card {s : ℕ → ℕ // IsSlopeSeq (2 * n) s ∧ s 0 = 1 ∧ ∀ i, 2 * n ≤ i → s i = 1} =
      catalan n := by
  rw [← Nat.card_congr (slopeSeqEquiv hn), Nat.card_eq_fintype_card,
    card_dyckWord_semilength_eq_catalan]

/-- Every slope sequence of genus `2 * n` agrees on `1, …, 2 * n − 1` with `height + 1` of exactly
one Dyck word of semilength `n` (the ballot sequence of the paragraph after Var26, Prop. 3.10). -/
theorem IsSlopeSeq.existsUnique_dyckWord (hn : 1 ≤ n) (hs : IsSlopeSeq (2 * n) s) :
    ∃! p : {p : DyckWord // p.semilength = n},
      ∀ i, 1 ≤ i → i ≤ 2 * n - 1 → s i = p.val.height i + 1 := by
  classical
  set s' : ℕ → ℕ := fun i ↦ if 1 ≤ i ∧ i ≤ 2 * n - 1 then s i else 1 with hs'_def
  have hs' : IsSlopeSeq (2 * n) s' ∧ s' 0 = 1 ∧ ∀ i, 2 * n ≤ i → s' i = 1 :=
    ⟨hs.congr (by omega) fun i hi hi' ↦ by simp [s', hi, hi'], by simp [s'],
      fun i hi ↦ by simp only [s']; split_ifs <;> first | rfl | omega⟩
  refine ⟨(slopeSeqEquiv hn).symm ⟨s', hs'⟩, fun i hi hi' ↦ ?_, fun q hq ↦ ?_⟩
  · change s i = ((slopeSeqEquiv hn) ((slopeSeqEquiv hn).symm ⟨s', hs'⟩)).val i
    rw [Equiv.apply_symm_apply]
    simp [s', hi, hi']
  · rw [Equiv.eq_symm_apply]
    refine Subtype.ext (funext fun i ↦ ?_)
    change q.val.height i + 1 = s' i
    rcases (show i = 0 ∨ (1 ≤ i ∧ i ≤ 2 * n - 1) ∨ 2 * n ≤ i by omega) with rfl | h | h
    · simp [s']
    · simp only [s', h, and_self, ↓reduceIte]
      exact (hq i h.1 h.2).symm
    · have hl : q.val.toList.length ≤ i := by
        rw [← two_mul_semilength_eq_length, q.prop]; exact h
      simp only [s', q.val.height_of_length_le hl]
      split_ifs <;> first | rfl | omega

/-! ### Sanity examples -/

/-- Genus 4, the Dyck word `U U D D`: slopes `2, 3, 2`. -/
example : IsSlopeSeq 4 (fun i ↦ if i = 2 then 3 else 2) := by
  refine ⟨rfl, rfl, fun i _ _ ↦ by dsimp only; split_ifs <;> omega, fun i hi hi' ↦ ?_⟩
  interval_cases i <;> simp

/-- Degenerate: genus 2 (the dumbbell), one path edge, of slope 2. -/
example : IsSlopeSeq 2 (fun _ ↦ 2) :=
  ⟨rfl, rfl, fun _ _ _ ↦ Nat.le_succ 1, fun i hi hi' ↦ by omega⟩

/-- Constant slopes are not a slope sequence in genus 4: consecutive slopes must differ. -/
example : ¬ IsSlopeSeq 4 (fun _ ↦ 2) := fun h ↦ by
  rcases h.2.2.2 2 le_rfl (by omega) with h | h <;> simp at h

/-- Odd genus has no slope sequence. -/
example : ¬ IsSlopeSeq 5 s := fun h ↦ by
  have := h.even (by omega)
  contradiction

/-- Genus 4 has `catalan 2 = 2` slope sequences (`2, 1, 2` and `2, 3, 2`). -/
example : Nat.card {s : ℕ → ℕ // IsSlopeSeq (2 * 2) s ∧ s 0 = 1 ∧ ∀ i, 2 * 2 ≤ i → s i = 1} =
    2 := by
  rw [nat_card_slopeSeq (by omega), catalan_two]

end DV19
