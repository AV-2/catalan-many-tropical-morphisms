/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Card

/-!
# Counting classes of a setoid inside a saturated set; suprema trivial on a set

For a setoid `r` on a finite type and a set `A` that is a union of `r`-classes, `|A|` is the sum
of the sizes of the `r`-classes in `A`, and for `r' ≤ r` the number of `r'`-classes in `A` is the
sum, over the `r`-classes `B` in `A`, of the number of `r'`-classes in `B`. Used for the limit of a
gluing datum (DV19, Def. 63 and Prop. 64), where `A` is a class of `∼_u ⊔ ∼_v`.
-/

@[expose] public section

open Finset

namespace Setoid

section General

variable {ι κ : Type*}

/-- The class of `i`, as a set. -/
theorem setOf_mk_eq_mk (r : Setoid ι) (i : ι) :
    {j | Quotient.mk r j = Quotient.mk r i} = {j | r i j} := by
  ext j
  exact ⟨fun h ↦ r.iseqv.symm (Quotient.exact h), fun h ↦ Quotient.sound (r.iseqv.symm h)⟩

/-- In the disjoint union of the quotients by a family of setoids, `[x, i] = [x', i']` if and
only if `x = x'` and `i ∼_x i'`. -/
theorem sigma_mk_eq_mk_iff {r : κ → Setoid ι} {x x' : κ} {i i' : ι} :
    (⟨x, Quotient.mk (r x) i⟩ : Σ y, Quotient (r y)) = ⟨x', Quotient.mk (r x') i'⟩ ↔
      x = x' ∧ r x i i' := by
  constructor
  · intro h
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.mp h
    exact ⟨rfl, Quotient.exact (eq_of_heq h')⟩
  · rintro ⟨rfl, h⟩
    rw [Quotient.sound h]

/-- If each relation `r k` relates a point of `C` only to itself, so does their supremum: it lies
below the setoid that is trivial on `C` and identifies the points outside `C`. Used in DV19,
Lemmas 66 and 67, where the relation over `w₀` is `∼_u ⊔ ∼_v`. -/
theorem eq_of_iSup_rel {κ : Sort*} {r : κ → Setoid ι} {C : Set ι}
    (hC : ∀ k a b, a ∈ C → r k a b → b = a) {a b : ι} (ha : a ∈ C) (hab : (⨆ k, r k) a b) :
    b = a := by
  classical
  let g : ι → Option ι := fun x ↦ if x ∈ C then some x else none
  have hle : (⨆ k, r k) ≤ Setoid.ker g := iSup_le fun k ↦ Setoid.le_def.mpr fun {x y} hxy ↦ by
    rw [Setoid.ker_def]
    by_cases hx : x ∈ C
    · obtain rfl := hC k x y hx hxy
      rfl
    · by_cases hy : y ∈ C
      · exact absurd ((hC k y x hy ((r k).iseqv.symm hxy)) ▸ hy) hx
      · simp [g, hx, hy]
  have hg := Setoid.ker_def.mp (Setoid.le_def.mp hle hab)
  simp only [g, ha, ↓reduceIte] at hg
  split_ifs at hg with hb
  exact (Option.some_injective _ hg).symm

end General

variable {ι : Type*} [Finite ι]

/-- A set that is a union of `r`-classes has as many elements as its `r`-classes together. -/
theorem ncard_eq_sum_ncard_class (r : Setoid ι) {A : Set ι} :
    A.ncard = ∑ B ∈ (Set.toFinite (Quotient.mk r '' A)).toFinset,
      (A ∩ {j | Quotient.mk r j = B}).ncard := by
  classical
  have hA := Set.toFinite A
  rw [Set.ncard_eq_toFinset_card _ hA, card_eq_sum_card_fiberwise (f := Quotient.mk r)
    (t := (Set.toFinite (Quotient.mk r '' A)).toFinset) fun a ha ↦
      (Set.toFinite _).mem_toFinset.mpr ⟨a, hA.mem_toFinset.mp ha, rfl⟩]
  refine sum_congr rfl fun B _ ↦ ?_
  rw [← Set.ncard_coe_finset]
  congr 1
  ext j
  simp

/-- For `r' ≤ r` and a set `A` that is a union of `r`-classes, the `r'`-classes in `A` are those
in the `r`-classes in `A`. -/
theorem ncard_image_eq_sum_ncard_image {r r' : Setoid ι} (h : r' ≤ r) {A : Set ι}
    (hA : ∀ i ∈ A, ∀ j, r i j → j ∈ A) :
    (Quotient.mk r' '' A).ncard = ∑ B ∈ (Set.toFinite (Quotient.mk r '' A)).toFinset,
      (Quotient.mk r' '' {j | Quotient.mk r j = B}).ncard := by
  classical
  let f : Quotient r' → Quotient r :=
    Quotient.lift (Quotient.mk r) fun _ _ hab ↦ Quotient.sound (h hab)
  have hs := Set.toFinite (Quotient.mk r' '' A)
  rw [Set.ncard_eq_toFinset_card _ hs, card_eq_sum_card_fiberwise (f := f)
    (t := (Set.toFinite (Quotient.mk r '' A)).toFinset) fun c hc ↦ by
      obtain ⟨a, ha, rfl⟩ := hs.mem_toFinset.mp hc
      exact (Set.toFinite _).mem_toFinset.mpr ⟨a, ha, rfl⟩]
  refine sum_congr rfl fun B hB ↦ ?_
  obtain ⟨a', ha', rfl⟩ := (Set.toFinite _).mem_toFinset.mp hB
  rw [← Set.ncard_coe_finset]
  congr 1
  ext c
  simp only [coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hfa⟩
    exact ⟨a, hfa, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hA a' ha' j (Quotient.exact hj.symm), rfl⟩, hj⟩

section Finite

/-- There are finitely many setoids on a finite type: a setoid is determined by its relation
(`Setoid.ext`), a function into `Prop`. Used for the finiteness of the marked classes of Theorem
1 (Var26), whose gluing datums are families of setoids on `Fin d`. -/
instance instFinite {ι : Type*} [Finite ι] : Finite (Setoid ι) :=
  Finite.of_injective (fun r : Setoid ι ↦ (r.r : ι → ι → Prop)) fun r s h ↦
    Setoid.ext fun a b ↦ by rw [show r.r = s.r from h]

end Finite

end Setoid
