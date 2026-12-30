/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import Mathlib.Data.Multiset.ZeroCons
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Multiset.Filter

/-!
# Equal pairs in a multiset

`{a, b} = {c, d}` as multisets means `a = c, b = d` or `a = d, b = c`
(`Multiset.eq_and_eq_or_eq_and_eq_of_pair_eq_pair`). DV19 uses it to read off the ends of a chain
(Background/Subdivide). Conversely, two pairs each of whose elements lies in the other are equal
(`Multiset.pair_eq_pair_of_mem`; Background/ContractType).

Two families on a finite type with the same multiset of values differ by a permutation
(`Multiset.exists_equiv_of_map_univ_eq`); DV19 uses it to compare graphs given by lists of edge
ends (ForMathlib/Graph/OfEnds).
-/

@[expose] public section

namespace Multiset

/-- Equal pairs have the same elements, in one order or the other. -/
theorem eq_and_eq_or_eq_and_eq_of_pair_eq_pair {α : Type*} {a b c d : α}
    (h : ({a, b} : Multiset α) = {c, d}) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a ∈ ({c, d} : Multiset α) := h ▸ Multiset.mem_cons_self a _
  rcases Multiset.mem_cons.mp ha with rfl | ha
  · exact Or.inl ⟨rfl, by simpa using (Multiset.cons_inj_right a).mp h⟩
  · rw [Multiset.mem_singleton] at ha
    subst ha
    rw [Multiset.pair_comm c a] at h
    exact Or.inr ⟨rfl, by simpa using (Multiset.cons_inj_right a).mp h⟩

/-- Two pairs each of whose elements is an element of the other are equal. -/
theorem pair_eq_pair_of_mem {α : Type*} {a b c d : α} (ha : a = c ∨ a = d) (hb : b = c ∨ b = d)
    (hc : c = a ∨ c = b) (hd : d = a ∨ d = b) : ({a, b} : Multiset α) = {c, d} := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with h | h <;>
    rcases hd with h' | h' <;> subst_vars <;> first | rfl | exact Multiset.pair_comm _ _

/-- Two families on a finite type with the same multiset of values differ by a permutation. -/
theorem exists_equiv_of_map_univ_eq {ι γ : Type*} [Fintype ι] {u v : ι → γ}
    (h : Multiset.map u Finset.univ.val = Multiset.map v Finset.univ.val) :
    ∃ τ : ι ≃ ι, ∀ i, v (τ i) = u i := by
  classical
  have hc : ∀ c, Fintype.card {i // u i = c} = Fintype.card {i // v i = c} := by
    intro c
    have h' := congrArg (Multiset.count c) h
    rw [Multiset.count_map, Multiset.count_map] at h'
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa only [Finset.card, Finset.filter_val, eq_comm] using h'
  exact ⟨Equiv.ofFiberEquiv fun c ↦ Fintype.equivOfCardEq (hc c), Equiv.ofFiberEquiv_map _⟩

end Multiset
