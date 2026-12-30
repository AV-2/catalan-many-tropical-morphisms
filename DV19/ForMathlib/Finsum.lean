/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Set.Card

/-!
# Conditional `finsum`s over subsets

Helpers for moving a conditional `finsum` between a set and a superset, for comparing
conditional `finsum`s of non-negative terms, and for counting the elements of a finite set with a
property as a `Finset` of the subtype or with `Set.ncard`.
-/

@[expose] public section

/-- A `finsum` over the elements of a set `s` that satisfy `p` is the `finsum` over all `b`
satisfying `p`, when these lie in `s`. -/
theorem finsum_coe_cond_eq {β M : Type*} [AddCommMonoid M] {s : Set β} {p : β → Prop}
    (f : β → M) (hp : ∀ b, p b → b ∈ s) :
    ∑ᶠ (e : s) (_ : p e.val), f e.val = ∑ᶠ (b : β) (_ : p b), f b := by
  rw [finsum_set_coe_eq_finsum_mem s (f := fun b ↦ ∑ᶠ (_ : p b), f b)]
  refine finsum_congr fun b ↦ ?_
  by_cases hb : p b
  · simp [hb, hp b hb]
  · simp [hb]

/-- Monotonicity of a conditional `finsum` of non-negative terms in the condition. -/
theorem finsum_cond_le_finsum_cond {β M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] {p q : β → Prop} (f : β → M) (hpq : ∀ b, p b → q b)
    (hf : ∀ b, q b → 0 ≤ f b) (hq : {b | q b}.Finite) :
    ∑ᶠ (b : β) (_ : p b), f b ≤ ∑ᶠ (b : β) (_ : q b), f b := by
  refine finsum_le_finsum ((hq.subset fun b hb ↦ ?_)) (hq.subset fun b hb ↦ ?_) fun b ↦ ?_
  · by_contra h
    exact hb (by simp [show ¬ p b from fun h' ↦ h (hpq b h')])
  · by_contra h
    exact hb (by simp [show ¬ q b from h])
  · by_cases hb : p b
    · simp [hb, hpq b hb]
    · by_cases hb' : q b
      · simp [hb, hb', hf b hb']
      · simp [hb, hb']

/-- A conditional `finsum` over a subset `s ⊆ t` is the one over `t`, when the condition forces
membership in `s`. -/
theorem finsum_subtype_cond_eq_of_subset {β M : Type*} [AddCommMonoid M] {s t : Set β}
    (hst : s ⊆ t) (P : β → Prop) (hP : ∀ b ∈ t, P b → b ∈ s) (f : t → M) :
    ∑ᶠ (e : s) (_ : P e.val), f (Set.inclusion hst e) = ∑ᶠ (e : t) (_ : P e.val), f e := by
  classical
  let g : β → M := fun b ↦ if h : b ∈ t then f ⟨b, h⟩ else 0
  have h₁ : ∀ e : s, (∑ᶠ (_ : P e.val), f (Set.inclusion hst e)) =
      ∑ᶠ (_ : P e.val ∧ e.val ∈ t), g e.val := fun e ↦ by
    simp [g, hst e.prop, Set.inclusion]
  have h₂ : ∀ e : t, (∑ᶠ (_ : P e.val), f e) = ∑ᶠ (_ : P e.val ∧ e.val ∈ t), g e.val :=
    fun e ↦ by simp [g, e.prop]
  rw [finsum_congr h₁, finsum_congr h₂]
  exact (finsum_coe_cond_eq (p := fun b ↦ P b ∧ b ∈ t) g fun b hb ↦ hP b hb.2 hb.1).trans
    (finsum_coe_cond_eq (p := fun b ↦ P b ∧ b ∈ t) g fun b hb ↦ hb.2).symm

open Finset in
/-- Counting the elements of a finite set satisfying `P`, as a `Finset` of the subtype or with
`Set.ncard`. -/
theorem Set.card_filter_subtype_eq_ncard {α : Type*} (s : Set α) [Fintype s] (P : α → Prop)
    [DecidablePred fun x : s ↦ P x.val] :
    #{x : s | P x.val} = {a | a ∈ s ∧ P a}.ncard := by
  have : {a | a ∈ s ∧ P a} = Subtype.val '' (↑({x : s | P x.val} : Finset s) : Set s) := by
    ext a
    simp [and_comm]
  rw [this, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
