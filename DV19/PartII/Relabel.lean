/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Label-preserving permutations

Two labellings `ℓ₁` on the elements satisfying `p` and `ℓ₂` on those satisfying `q`, with the same
number of elements of each label, are matched by a permutation: it sends each `a` with `p a` to an
element with `q` and the same label. With `p = q` the permutation can be chosen to fix everything
outside `p`. These give the sheet permutations of the uniqueness of members (Var26, §5): sheets
are labelled by the cell of the picture they lie in.

## Main statements

* `DV19.exists_perm_label`, `DV19.exists_perm_label_of_subtype`.
-/

@[expose] public section

namespace DV19

variable {α κ : Type*} [Finite α]

/-- Two labellings with the same number of elements of each label on `{a | p a}` and `{a | q a}`
are matched by a permutation that sends `p` onto `q` and keeps the label. -/
theorem exists_perm_label {p q : α → Prop} {ℓ₁ ℓ₂ : α → κ}
    (h : ∀ c, Nat.card {a // p a ∧ ℓ₁ a = c} = Nat.card {a // q a ∧ ℓ₂ a = c}) :
    ∃ π : Equiv.Perm α, (∀ a, p a ↔ q (π a)) ∧ ∀ a, p a → ℓ₂ (π a) = ℓ₁ a := by
  classical
  have he : ∀ c, Nonempty ({x : {a // p a} // ℓ₁ x.val = c} ≃
      {y : {a // q a} // ℓ₂ y.val = c}) := fun c ↦ by
    refine Finite.card_eq.mp ?_
    rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p (fun a ↦ ℓ₁ a = c)),
      Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter q (fun a ↦ ℓ₂ a = c))]
    exact h c
  let e : {a // p a} ≃ {a // q a} :=
    Equiv.ofFiberEquiv (f := fun x ↦ ℓ₁ x.val) (g := fun y ↦ ℓ₂ y.val) fun c ↦ (he c).some
  refine ⟨e.extendSubtype, fun a ↦ ⟨e.extendSubtype_mem a, fun hq ↦ by_contra fun hp ↦
    e.extendSubtype_not_mem a hp hq⟩, fun a ha ↦ ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e a ha]
  exact Equiv.ofFiberEquiv_map (f := fun x : {a // p a} ↦ ℓ₁ x.val)
    (g := fun y : {a // q a} ↦ ℓ₂ y.val) (fun c ↦ (he c).some) ⟨a, ha⟩

/-- Two labellings of `{a | p a}` with the same number of elements of each label are matched by a
permutation that moves only elements of `p`, keeps `p` and turns the first label into the second.
-/
theorem exists_perm_label_of_subtype {p : α → Prop} {ℓ₁ ℓ₂ : α → κ}
    (h : ∀ c, Nat.card {a // p a ∧ ℓ₁ a = c} = Nat.card {a // p a ∧ ℓ₂ a = c}) :
    ∃ τ : Equiv.Perm α, (∀ a, τ a ≠ a → p a) ∧ ∀ a, p a → p (τ a) ∧ ℓ₂ (τ a) = ℓ₁ a := by
  classical
  have he : ∀ c, Nonempty ({x : {a // p a} // ℓ₁ x.val = c} ≃
      {y : {a // p a} // ℓ₂ y.val = c}) := fun c ↦ by
    refine Finite.card_eq.mp ?_
    rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p (fun a ↦ ℓ₁ a = c)),
      Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p (fun a ↦ ℓ₂ a = c))]
    exact h c
  let e : Equiv.Perm {a // p a} :=
    Equiv.ofFiberEquiv (f := fun x ↦ ℓ₁ x.val) (g := fun y ↦ ℓ₂ y.val) fun c ↦ (he c).some
  refine ⟨Equiv.Perm.ofSubtype e, fun a ha ↦ by_contra fun hp ↦ ha
    (Equiv.Perm.ofSubtype_apply_of_not_mem e hp), fun a ha ↦ ?_⟩
  rw [Equiv.Perm.ofSubtype_apply_of_mem e ha]
  exact ⟨(e ⟨a, ha⟩).prop, Equiv.ofFiberEquiv_map (f := fun x : {a // p a} ↦ ℓ₁ x.val)
    (g := fun y : {a // p a} ↦ ℓ₂ y.val) (fun c ↦ (he c).some) ⟨a, ha⟩⟩

/-- `p = q`, `ℓ₁ = ℓ₂`: a small check of `exists_perm_label`. -/
example : ∃ π : Equiv.Perm (Fin 3), ∀ a, a ≠ 0 → π a ≠ 0 ∧ (a : ℕ) % 2 = (π a : ℕ) % 2 := by
  obtain ⟨π, hπ⟩ := exists_perm_label (α := Fin 3) (p := fun a ↦ a ≠ 0) (q := fun a ↦ a ≠ 0)
    (ℓ₁ := fun a ↦ (a : ℕ) % 2) (ℓ₂ := fun a ↦ (a : ℕ) % 2) fun _ ↦ rfl
  exact ⟨π, fun a ha ↦ ⟨(hπ.1 a).mp ha, (hπ.2 a ha).symm⟩⟩

end DV19
