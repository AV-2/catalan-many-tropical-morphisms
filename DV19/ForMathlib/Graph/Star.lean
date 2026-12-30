/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.Genus
public import DV19.ForMathlib.Graph.Degree

/-!
# Star graphs

`Graph.star S` has a centre `none` and a leaf `some e` for each `e ∈ S`, the edge `e` joining the
centre to the leaf `some e`. For finite `S` it is a tree (`Graph.isTree_star`); the centre has
valency `|S|` and each leaf valency `1`.

DV19 uses it in [CD18]'s base case `g = 2` (CoolsDraisma/GenusTwo): the subdivided theta graph
maps onto the star with three leaves.
-/

@[expose] public section

namespace Graph

variable {β : Type*} (S : Set β)

/-- The star with centre `none` and one leaf `some e` for each `e ∈ S`, the edge `e` joining the
centre to `some e`. -/
def star : Graph (Option β) β where
  vertexSet := insert none (some '' S)
  IsLink e x y := e ∈ S ∧ ((x = none ∧ y = some e) ∨ (x = some e ∧ y = none))
  isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ by tauto⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ ⟨-, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ <;> simp_all
  left_mem_of_isLink := by
    rintro e x y ⟨h, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨e, h, rfl⟩

variable {S}

theorem star_isLink {e : β} {x y : Option β} :
    (star S).IsLink e x y ↔ e ∈ S ∧ ((x = none ∧ y = some e) ∨ (x = some e ∧ y = none)) :=
  Iff.rfl

@[simp]
theorem vertexSet_star : V(star S) = insert none (some '' S) := rfl

@[simp]
theorem edgeSet_star : E(star S) = S := by
  ext e
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet h
    exact h.1
  · exact (star S).edge_mem_iff_exists_isLink _ |>.mpr ⟨none, some e, h, Or.inl ⟨rfl, rfl⟩⟩

theorem star_inc_none {e : β} : (star S).Inc e none ↔ e ∈ S := by
  refine ⟨fun ⟨y, h⟩ ↦ h.1, fun h ↦ ⟨some e, h, Or.inl ⟨rfl, rfl⟩⟩⟩

theorem star_inc_some {e f : β} : (star S).Inc e (some f) ↔ e = f ∧ e ∈ S := by
  constructor
  · rintro ⟨y, h, ⟨h₁, -⟩ | ⟨h₁, -⟩⟩
    · exact (Option.some_ne_none _ h₁).elim
    · exact ⟨(Option.some_injective _ h₁).symm, h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨none, h, Or.inr ⟨rfl, rfl⟩⟩

instance : (star S).Loopless where
  not_isLoopAt e x h := by
    rcases h.2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Option.some_ne_none _ (h₂.symm.trans h₁)
    · exact Option.some_ne_none _ (h₁.symm.trans h₂)

instance [Finite S] : Finite V(star S) := by
  rw [vertexSet_star]
  exact ((Set.toFinite S).image _ |>.insert none).to_subtype

instance [Finite S] : Finite E(star S) := by
  rw [edgeSet_star]
  infer_instance

/-- The centre of the star has valency `|S|`. -/
theorem degree_star_none : (star S).degree none = S.ncard := by
  rw [degree_eq_incidenceCount, incidenceCount_def]
  congr 1
  ext e
  exact star_inc_none

/-- A leaf of the star has valency 1. -/
theorem degree_star_some {e : β} (he : e ∈ S) : (star S).degree (some e) = 1 := by
  rw [degree_eq_incidenceCount, incidenceCount_def]
  have : (star S).incidenceSet (some e) = {e} := by
    ext f
    rw [mem_incidenceSet, star_inc_some, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ he⟩⟩
  rw [this, Set.ncard_singleton]

/-- A finite star is a tree. -/
theorem isTree_star [Finite S] : (star S).IsTree := by
  rw [isTree_iff_connected_and_genus_eq_zero]
  refine ⟨connected_iff_forall_reachable.mpr ⟨⟨none, Set.mem_insert _ _⟩, ?_⟩, ?_⟩
  · have h0 : ∀ x ∈ V(star S), (star S).Reachable none x := by
      rintro x (rfl | ⟨e, he, rfl⟩)
      · exact Reachable.refl (Set.mem_insert _ _)
      · exact IsLink.reachable (e := e) (show (star S).IsLink e none (some e) from
          ⟨he, Or.inl ⟨rfl, rfl⟩⟩)
    exact fun x y hx hy ↦ (h0 x hx).symm.trans (h0 y hy)
  · rw [genus_def, edgeSet_star, vertexSet_star,
      Set.ncard_insert_of_notMem (by simp) ((Set.toFinite S).image _),
      Set.ncard_image_of_injective _ (Option.some_injective _)]
    push_cast
    omega

end Graph

/-! ### Sanity examples -/

open Graph

/-- Degenerate: the star on no edges is a single vertex. -/
example : V(star (∅ : Set ℕ)) = {none} := by simp

/-- The star with three leaves (the tripod) has a trivalent centre. -/
example : (star (Set.univ : Set (Fin 3))).degree none = 3 := by
  rw [degree_star_none, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
