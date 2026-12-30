/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import Mathlib.Logic.Equiv.Set

/-!
# `insert none (some '' s)` as `Option s`

`Set.insertNoneEquiv`: the subset `insert none (some '' s)` of `Option α` is equivalent to
`Option s`. Used for the vertex and edge sets of a regrown graph (ForMathlib/Graph/Regrow). Mathlib
has `Finset.insertNone` (an embedding of finsets), not this equivalence of sets.
-/

@[expose] public section

/-- The set `insert none (some '' s)` of `Option α` is `Option s`. -/
def Set.insertNoneEquiv {α : Type*} (s : Set α) :
    ↥(insert none (some '' s) : Set (Option α)) ≃ Option ↥s where
  toFun a := match a with
    | ⟨none, _⟩ => none
    | ⟨some x, hx⟩ => some ⟨x, by simpa using hx⟩
  invFun o := match o with
    | none => ⟨none, Set.mem_insert _ _⟩
    | some x => ⟨some x.val, Set.mem_insert_of_mem _ ⟨x.val, x.prop, rfl⟩⟩
  left_inv := by rintro ⟨_ | x, h⟩ <;> rfl
  right_inv := by rintro (_ | ⟨x, h⟩) <;> rfl
