/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Combinatorics.DyckHeight

/-!
# The label stack of a Dyck word

Read a Dyck word `p` from left to right with a stack of natural numbers that starts as `[0]`: at
an up step push a fresh label, the number of up steps read so far, and at a down step pop the top.
`p.stack i` is the stack after `i` steps, top first. Its entries are the label `0` and the labels
of the up steps among the first `i` whose matching down step comes later: the arcs of the planar
matching of `p` (Tau Ceti's `TauCeti.PlanarMatching.dyckWordEquiv`) open across position `i`.

## Main definitions

* `DyckWord.stack p i`: the stack after `i` steps.
* `DyckWord.alive p i`: its entries, as a `Finset ℕ`.
* `DyckWord.top p i`: the label pushed (up step) or popped (down step) at step `i`.

## Main results

* `DyckWord.card_alive`: `p.alive i` has `p.height i + 1` elements.
* `DyckWord.zero_mem_alive`, `DyckWord.le_semilength_of_mem_alive`: the labels lie in
  `0, …, p.semilength` and `0` is always among them.
* `DyckWord.alive_succ_of_getElem_eq_U`, `DyckWord.alive_of_getElem_eq_D`,
  `DyckWord.top_ne_zero`: consecutive label sets differ by the single non-zero label `p.top i`.
* `DyckWord.exists_mem_alive`: every label `0, …, p.semilength` is alive at some position strictly
  inside the word.
* `DyckWord.alive_one`, `DyckWord.alive_two_mul_semilength_sub_one`, `DyckWord.alive_of_length_le`:
  the labels alive next to the ends of the word.

Used for Var26, Prop. 3.10(2): the alive labels at position `i` are the sheets of the gluing
datum glued together over the `i`-th spine edge of the caterpillar of loops
(`DV19/PartII/CaterpillarSheets.lean`).
-/

@[expose] public section

open List DyckStep

namespace DyckWord

variable (p : DyckWord) {i k : ℕ}

/-- The stack of labels after reading the first `i` steps of the Dyck word `p`, top first. It
starts as `[0]`; an up step pushes the number of up steps read so far (a fresh label), a down step
pops the top, and past the end of the word the stack stays as it is. -/
def stack : ℕ → List ℕ
  | 0 => [0]
  | i + 1 =>
    match p.toList[i]? with
    | some U => (p.toList.take (i + 1)).count U :: stack i
    | some D => (stack i).tail
    | none => stack i

@[simp] theorem stack_zero : p.stack 0 = [0] := rfl

/-- An up step pushes the number of up steps read so far. -/
theorem stack_succ_of_getElem_eq_U (hi : i < p.toList.length) (h : p.toList[i] = U) :
    p.stack (i + 1) = (p.toList.take (i + 1)).count U :: p.stack i := by
  rw [stack, getElem?_eq_getElem hi, h]

/-- A down step pops the top of the stack. -/
theorem stack_succ_of_getElem_eq_D (hi : i < p.toList.length) (h : p.toList[i] = D) :
    p.stack (i + 1) = (p.stack i).tail := by
  rw [stack, getElem?_eq_getElem hi, h]

/-- Past the end of the word the stack does not change. -/
theorem stack_succ_of_length_le (hi : p.toList.length ≤ i) : p.stack (i + 1) = p.stack i := by
  rw [stack, getElem?_eq_none hi]

/-- An up step adds one to the number of up steps read. -/
theorem count_U_take_succ_of_getElem_eq_U (hi : i < p.toList.length) (h : p.toList[i] = U) :
    (p.toList.take (i + 1)).count U = (p.toList.take i).count U + 1 := by
  rw [take_add_one, getElem?_eq_getElem hi, h]
  simp

/-- A down step leaves the number of up steps read unchanged. -/
theorem count_U_take_succ_of_getElem_eq_D (hi : i < p.toList.length) (h : p.toList[i] = D) :
    (p.toList.take (i + 1)).count U = (p.toList.take i).count U := by
  rw [take_add_one, getElem?_eq_getElem hi, h]
  simp

/-- The stack after `i` steps has `p.height i + 1` entries. -/
theorem length_stack (i : ℕ) : (p.stack i).length = p.height i + 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rcases lt_or_ge i p.toList.length with hi | hi
    · rcases (p.toList[i]).dichotomy with h | h
      · rw [p.stack_succ_of_getElem_eq_U hi h, length_cons, ih,
          p.height_succ_of_getElem_eq_U hi h]
      · rw [p.stack_succ_of_getElem_eq_D hi h, length_tail, ih,
          ← p.height_succ_of_getElem_eq_D hi h]
        rfl
    · rw [p.stack_succ_of_length_le hi, ih, p.height_of_length_le hi,
        p.height_of_length_le (by omega)]

/-- Every label on the stack after `i` steps is at most the number of up steps among them. -/
theorem le_count_U_of_mem_stack (h : k ∈ p.stack i) : k ≤ (p.toList.take i).count U := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rcases lt_or_ge i p.toList.length with hi | hi
    · rcases (p.toList[i]).dichotomy with hU | hD
      · rw [p.stack_succ_of_getElem_eq_U hi hU, mem_cons] at h
        rw [p.count_U_take_succ_of_getElem_eq_U hi hU]
        rcases h with rfl | h
        · rw [p.count_U_take_succ_of_getElem_eq_U hi hU]
        · exact (ih h).trans (Nat.le_succ _)
      · rw [p.stack_succ_of_getElem_eq_D hi hD] at h
        rw [p.count_U_take_succ_of_getElem_eq_D hi hD]
        exact ih (mem_of_mem_tail h)
    · rw [p.stack_succ_of_length_le hi] at h
      rw [take_of_length_le (by omega)]
      rw [take_of_length_le hi] at ih
      exact ih h

/-- The stack is strictly decreasing from the top: a pushed label is larger than every label
below it. -/
theorem pairwise_stack (i : ℕ) : (p.stack i).Pairwise (· > ·) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rcases lt_or_ge i p.toList.length with hi | hi
    · rcases (p.toList[i]).dichotomy with hU | hD
      · rw [p.stack_succ_of_getElem_eq_U hi hU, pairwise_cons,
          p.count_U_take_succ_of_getElem_eq_U hi hU]
        exact ⟨fun k hk ↦ Nat.lt_succ_of_le (p.le_count_U_of_mem_stack hk), ih⟩
      · rw [p.stack_succ_of_getElem_eq_D hi hD]
        exact ih.tail
    · rwa [p.stack_succ_of_length_le hi]

/-- The stack has no repeated labels. -/
theorem nodup_stack (i : ℕ) : (p.stack i).Nodup := (p.pairwise_stack i).nodup

/-- The label `0` stays at the bottom of the stack. -/
theorem zero_mem_stack (i : ℕ) : 0 ∈ p.stack i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rcases lt_or_ge i p.toList.length with hi | hi
    · rcases (p.toList[i]).dichotomy with hU | hD
      · rw [p.stack_succ_of_getElem_eq_U hi hU]
        exact mem_cons_of_mem _ ih
      · rw [p.stack_succ_of_getElem_eq_D hi hD]
        have hl := p.length_stack i
        rw [← p.height_succ_of_getElem_eq_D hi hD] at hl
        have hp := p.pairwise_stack i
        obtain ⟨a, b, l, hs⟩ : ∃ a b l, p.stack i = a :: b :: l := by
          match h : p.stack i, hl with
          | a :: b :: l, _ => exact ⟨a, b, l, rfl⟩
        rw [hs] at ih hp ⊢
        rcases mem_cons.mp ih with h0 | h0
        · have := rel_of_pairwise_cons hp mem_cons_self
          omega
        · exact h0
    · rwa [p.stack_succ_of_length_le hi]

/-- The labels alive after `i` steps: the entries of `p.stack i`. -/
def alive (i : ℕ) : Finset ℕ := (p.stack i).toFinset

theorem mem_alive : k ∈ p.alive i ↔ k ∈ p.stack i := mem_toFinset

@[simp] theorem alive_zero : p.alive 0 = {0} := rfl

/-- After `i` steps, `p.height i + 1` labels are alive. -/
theorem card_alive (i : ℕ) : (p.alive i).card = p.height i + 1 := by
  rw [alive, toFinset_card_of_nodup (p.nodup_stack i), length_stack]

/-- The label `0` is always alive. -/
theorem zero_mem_alive (i : ℕ) : 0 ∈ p.alive i := p.mem_alive.mpr (p.zero_mem_stack i)

/-- Every alive label is at most the semilength. -/
theorem le_semilength_of_mem_alive (h : k ∈ p.alive i) : k ≤ p.semilength :=
  (p.le_count_U_of_mem_stack (p.mem_alive.mp h)).trans ((take_sublist _ _).count_le _)

/-- The label pushed at step `i` if it is an up step, popped if it is a down step: the top of the
longer of the stacks before and after the step. -/
def top (i : ℕ) : ℕ :=
  if p.toList[i]? = some U then (p.stack (i + 1)).headI else (p.stack i).headI

/-- At an up step, the label pushed is the number of up steps read, the step included. -/
theorem top_of_getElem_eq_U (hi : i < p.toList.length) (h : p.toList[i] = U) :
    p.top i = (p.toList.take (i + 1)).count U := by
  rw [top, getElem?_eq_getElem hi, h, p.stack_succ_of_getElem_eq_U hi h]
  simp only [↓reduceIte, headI_cons]

/-- At a down step, the stack before it is the label popped on top of the stack after it. -/
theorem stack_eq_top_cons_of_getElem_eq_D (hi : i < p.toList.length) (h : p.toList[i] = D) :
    p.stack i = p.top i :: p.stack (i + 1) := by
  have hl := p.length_stack i
  rw [← p.height_succ_of_getElem_eq_D hi h] at hl
  rw [top, getElem?_eq_getElem hi, h, p.stack_succ_of_getElem_eq_D hi h]
  simp only [reduceCtorEq, Option.some.injEq, ↓reduceIte]
  match hs : p.stack i, hl with
  | a :: l, _ => rfl

/-- An up step adds the fresh label `p.top i` to the alive labels. -/
theorem alive_succ_of_getElem_eq_U (hi : i < p.toList.length) (h : p.toList[i] = U) :
    p.alive (i + 1) = insert (p.top i) (p.alive i) := by
  rw [alive, alive, p.stack_succ_of_getElem_eq_U hi h, toFinset_cons,
    p.top_of_getElem_eq_U hi h]

/-- The label pushed at an up step was not alive before it. -/
theorem top_notMem_alive_of_getElem_eq_U (hi : i < p.toList.length) (h : p.toList[i] = U) :
    p.top i ∉ p.alive i := fun hk ↦ by
  have := p.le_count_U_of_mem_stack (p.mem_alive.mp hk)
  rw [p.top_of_getElem_eq_U hi h, p.count_U_take_succ_of_getElem_eq_U hi h] at this
  omega

/-- A down step removes the label `p.top i` from the alive labels. -/
theorem alive_of_getElem_eq_D (hi : i < p.toList.length) (h : p.toList[i] = D) :
    p.alive i = insert (p.top i) (p.alive (i + 1)) := by
  rw [alive, alive, p.stack_eq_top_cons_of_getElem_eq_D hi h, toFinset_cons]

/-- The label popped at a down step is not alive after it. -/
theorem top_notMem_alive_succ_of_getElem_eq_D (hi : i < p.toList.length) (h : p.toList[i] = D) :
    p.top i ∉ p.alive (i + 1) := fun hk ↦ by
  have hn := p.nodup_stack i
  rw [p.stack_eq_top_cons_of_getElem_eq_D hi h, nodup_cons] at hn
  exact hn.1 (p.mem_alive.mp hk)

/-- The label pushed or popped at a step of the word is never `0`. -/
theorem top_ne_zero (hi : i < p.toList.length) : p.top i ≠ 0 := by
  rcases (p.toList[i]).dichotomy with h | h
  · rw [p.top_of_getElem_eq_U hi h, p.count_U_take_succ_of_getElem_eq_U hi h]
    exact Nat.succ_ne_zero _
  · intro h0
    have := p.top_notMem_alive_succ_of_getElem_eq_D hi h
    rw [h0] at this
    exact this (p.zero_mem_alive _)

/-- The top of the stack is on the stack: the stack is never empty. -/
theorem headI_mem_stack (i : ℕ) : (p.stack i).headI ∈ p.stack i := by
  have hl := p.length_stack i
  match hs : p.stack i, hl with
  | a :: l, _ => exact mem_cons_self

/-- The label pushed or popped at step `i` is alive before or after the step. -/
theorem top_mem_alive_or (i : ℕ) : p.top i ∈ p.alive i ∨ p.top i ∈ p.alive (i + 1) := by
  unfold top
  split_ifs
  · exact .inr (p.mem_alive.mpr (p.headI_mem_stack _))
  · exact .inl (p.mem_alive.mpr (p.headI_mem_stack _))

/-- The label pushed or popped at a step is at most the semilength. -/
theorem top_le_semilength (i : ℕ) : p.top i ≤ p.semilength :=
  (p.top_mem_alive_or i).elim p.le_semilength_of_mem_alive p.le_semilength_of_mem_alive

/-- From the end of the word on, only the label `0` is alive. -/
theorem alive_of_length_le (h : p.toList.length ≤ i) : p.alive i = {0} := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by rw [card_alive, p.height_of_length_le h])
  have h0 := p.zero_mem_alive i
  rw [ha, Finset.mem_singleton] at h0
  rw [ha, h0]

/-- After the first step of a non-empty word, an up step, the labels `p.top 0` and `0` are
alive. -/
theorem alive_one (hp : 1 ≤ p.semilength) : p.alive 1 = {p.top 0, 0} := by
  have hlen := p.two_mul_semilength_eq_length
  have h0 : 0 < p.toList.length := by omega
  have hU := p.head_eq_U (ne_nil_of_length_pos h0)
  rw [head_eq_getElem] at hU
  rw [p.alive_succ_of_getElem_eq_U h0 hU, alive_zero]

/-- Before the last step of a non-empty word, a down step, the labels `p.top (2n - 1)` and `0`
are alive. -/
theorem alive_two_mul_semilength_sub_one (hp : 1 ≤ p.semilength) :
    p.alive (2 * p.semilength - 1) = {p.top (2 * p.semilength - 1), 0} := by
  have hlen := p.two_mul_semilength_eq_length
  have hi : 2 * p.semilength - 1 < p.toList.length := by omega
  have hD := p.getLast_eq_D (ne_nil_of_length_pos (by omega))
  rw [getLast_eq_getElem] at hD
  simp only [← hlen] at hD
  rw [p.alive_of_getElem_eq_D hi hD, p.alive_of_length_le (by omega)]

/-- Every label `k ≤ p.semilength` of a non-empty Dyck word is alive at some position `i` strictly
inside the word, `1 ≤ i < 2 · semilength`. -/
theorem exists_mem_alive (hp : 1 ≤ p.semilength) (hk : k ≤ p.semilength) :
    ∃ i, 1 ≤ i ∧ i < p.toList.length ∧ k ∈ p.alive i := by
  have hlen := p.two_mul_semilength_eq_length
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact ⟨1, le_rfl, by omega, p.zero_mem_alive 1⟩
  have hex : ∃ j, k ≤ (p.toList.take j).count U :=
    ⟨p.toList.length, by rwa [take_length]⟩
  obtain ⟨j, hjk, hjl, hmin⟩ : ∃ j, k ≤ (p.toList.take j).count U ∧ j ≤ p.toList.length ∧
      ∀ m < j, ¬ k ≤ (p.toList.take m).count U :=
    ⟨Nat.find hex, Nat.find_spec hex, Nat.find_min' hex (by rwa [take_length]),
      fun _ hm ↦ Nat.find_min hex hm⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := Nat.exists_eq_add_one.mpr (by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    rw [h0, take_zero, count_nil] at hjk
    omega)
  have hik : (p.toList.take i).count U < k :=
    Nat.lt_of_not_le (hmin i (by omega))
  have hi : i < p.toList.length := by omega
  rcases (p.toList[i]).dichotomy with hU | hD
  · refine ⟨i + 1, by omega, ?_, ?_⟩
    · refine lt_of_le_of_ne hjl fun he ↦ ?_
      have hlast := p.getLast_eq_D (ne_nil_of_length_pos (by omega))
      rw [getLast_eq_getElem] at hlast
      simp only [← he, Nat.add_sub_cancel] at hlast
      rw [hU] at hlast
      exact DyckStep.noConfusion hlast
    · rw [p.mem_alive, p.stack_succ_of_getElem_eq_U hi hU]
      rw [p.count_U_take_succ_of_getElem_eq_U hi hU] at hjk ⊢
      rw [show k = (p.toList.take i).count U + 1 by omega]
      exact mem_cons_self
  · rw [p.count_U_take_succ_of_getElem_eq_D hi hD] at hjk
    omega

/-! ### Sanity examples -/

/-- `U U D D` (`0.nest.nest`): after two steps the labels `2, 1, 0` are alive, the top first. -/
example : (0 : DyckWord).nest.nest.stack 2 = [2, 1, 0] := by decide

/-- `U D U D`: the second up step pushes the fresh label `2`, not the popped label `1` again. -/
example : ((0 : DyckWord).nest + (0 : DyckWord).nest).stack 3 = [2, 0] := by decide

/-- Degenerate: the empty Dyck word keeps only the label `0`. -/
example (i : ℕ) : (0 : DyckWord).stack i = [0] := by
  induction i with
  | zero => rfl
  | succ i ih => rw [stack_succ_of_length_le _ (by rw [toList_eq_nil.mpr rfl]; simp), ih]

/-- The label popped at the second step of `U U D D` is `2`, the last label pushed. -/
example : (0 : DyckWord).nest.nest.top 2 = 2 := by decide

end DyckWord
