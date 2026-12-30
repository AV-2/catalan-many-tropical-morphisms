/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.IncMult
public import DV19.ForMathlib.Graph.Subdivide
public import Mathlib.Data.Set.Finite.Range
public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic

/-!
# A lollipop on an edge

`K.addLollipop c a₁ a₂` is `K` with the edge `c` from `a₁` to `a₂` split at a new vertex
`p = inr false`, and a lollipop at `p`: a bridge `inr (some false)` from `p` to a new vertex
`q = inr true` with a loop `inr (some true)` at `q`. The half of `c` at `a₁` is `inl c`, the half
at `a₂` is `inr none`. For `c` not a loop, every old vertex keeps its valency and `p`, `q` have
valency 3, so a trivalent `K` gives a trivalent graph, of genus one more. DV19, §5.4, the
lollipop trick in the proof of Theorem 2 for odd genus.

## Main statements

* `Graph.addLollipop`, its links, vertices and edges.
* `Graph.degree_addLollipop_inl`, `Graph.degree_addLollipop_p`, `Graph.degree_addLollipop_q`.
* `Graph.Connected.addLollipop`, `Graph.genus_addLollipop`, `Graph.isBridge_addLollipop`.
* `Graph.incMult_addLollipop_bridge`, `Graph.incMult_addLollipop_loop`, and those of the halves
  and of the old edges.
-/

@[expose] public section

open Graph

namespace Graph

variable {α β : Type*} (K : Graph α β) (c : β) (a₁ a₂ : α)

/-- `K` with the edge `c` from `a₁` to `a₂` split at `p = inr false` and a lollipop at `p`: the
half `inl c` from `a₁` to `p`, the half `inr none` from `p` to `a₂`, the bridge `inr (some false)`
from `p` to `q = inr true` and the loop `inr (some true)` at `q`. -/
def addLollipop : Graph (α ⊕ Bool) (β ⊕ Option Bool) where
  vertexSet := {.inr false, .inr true} ∪ Sum.inl '' V(K)
  IsLink e x y := match e with
    | .inl e => (e ≠ c ∧ ∃ u v, K.IsLink e u v ∧ x = .inl u ∧ y = .inl v) ∨
        (e = c ∧ K.IsLink c a₁ a₂ ∧
          ((x = .inl a₁ ∧ y = .inr false) ∨ (x = .inr false ∧ y = .inl a₁)))
    | .inr none => K.IsLink c a₁ a₂ ∧
        ((x = .inr false ∧ y = .inl a₂) ∨ (x = .inl a₂ ∧ y = .inr false))
    | .inr (some false) => K.IsLink c a₁ a₂ ∧
        ((x = .inr false ∧ y = .inr true) ∨ (x = .inr true ∧ y = .inr false))
    | .inr (some true) => K.IsLink c a₁ a₂ ∧ x = .inr true ∧ y = .inr true
  isLink_symm := by
    rintro (e | _ | _ | _) - <;> refine ⟨fun x y h ↦ ?_⟩
    · rcases h with ⟨hne, u, v, h, rfl, rfl⟩ | ⟨rfl, hc, h⟩
      · exact Or.inl ⟨hne, v, u, h.symm, rfl, rfl⟩
      · exact Or.inr ⟨rfl, hc, by tauto⟩
    · exact ⟨h.1, by tauto⟩
    · exact ⟨h.1, by tauto⟩
    · exact ⟨h.1, h.2.2, h.2.1⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro (e | _ | _ | _) x y v w h h'
    · rcases h with ⟨hne, u, u', h, rfl, rfl⟩ | ⟨rfl, -, h⟩
      · rcases h' with ⟨-, z, z', h', rfl, rfl⟩ | ⟨rfl, -⟩
        · rcases h.left_eq_or_eq h' with rfl | rfl
          exacts [Or.inl rfl, Or.inr rfl]
        · exact absurd rfl hne
      · rcases h' with ⟨hne, -⟩ | ⟨-, -, h'⟩
        · exact absurd rfl hne
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · obtain ⟨-, h⟩ := h
      obtain ⟨-, h'⟩ := h'
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · obtain ⟨-, h⟩ := h
      obtain ⟨-, h'⟩ := h'
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · obtain ⟨-, rfl, rfl⟩ := h
      obtain ⟨-, rfl, rfl⟩ := h'
      exact Or.inl rfl
  left_mem_of_isLink := by
    rintro (e | _ | _ | _) x y h
    · rcases h with ⟨-, u, v, h, rfl, -⟩ | ⟨rfl, hc, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
      · exact Or.inr ⟨u, h.left_mem, rfl⟩
      · exact Or.inr ⟨a₁, hc.left_mem, rfl⟩
      · exact Or.inl (Or.inl rfl)
    · obtain ⟨hc, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := h
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨a₂, hc.right_mem, rfl⟩
    · obtain ⟨-, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := h
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
    · obtain ⟨-, rfl, -⟩ := h
      exact Or.inl (Or.inr rfl)

variable {K c a₁ a₂}

/-- The vertices: the two new ones and the old ones. -/
theorem vertexSet_addLollipop :
    V(K.addLollipop c a₁ a₂) = {.inr false, .inr true} ∪ Sum.inl '' V(K) := rfl

/-- The links of an old edge. -/
theorem addLollipop_isLink_inl {e : β} {x y : α ⊕ Bool} :
    (K.addLollipop c a₁ a₂).IsLink (.inl e) x y ↔
      (e ≠ c ∧ ∃ u v, K.IsLink e u v ∧ x = .inl u ∧ y = .inl v) ∨
        (e = c ∧ K.IsLink c a₁ a₂ ∧
          ((x = .inl a₁ ∧ y = .inr false) ∨ (x = .inr false ∧ y = .inl a₁))) :=
  Iff.rfl

/-- An old edge other than `c` links what it linked. -/
theorem addLollipop_isLink_inl_of_ne {e : β} (hne : e ≠ c) {u v : α} :
    (K.addLollipop c a₁ a₂).IsLink (.inl e) (.inl u) (.inl v) ↔ K.IsLink e u v := by
  rw [addLollipop_isLink_inl]
  constructor
  · rintro (⟨-, u', v', h, hu, hv⟩ | ⟨rfl, -⟩)
    · rwa [Sum.inl_injective hu, Sum.inl_injective hv]
    · exact absurd rfl hne
  · exact fun h ↦ Or.inl ⟨hne, u, v, h, rfl, rfl⟩

/-- The half `inl c` links `a₁` to `p`. -/
theorem addLollipop_isLink_inl_self (hc : K.IsLink c a₁ a₂) :
    (K.addLollipop c a₁ a₂).IsLink (.inl c) (.inl a₁) (.inr false) :=
  Or.inr ⟨rfl, hc, Or.inl ⟨rfl, rfl⟩⟩

/-- The half `inr none` links `p` to `a₂`. -/
theorem addLollipop_isLink_half (hc : K.IsLink c a₁ a₂) :
    (K.addLollipop c a₁ a₂).IsLink (.inr none) (.inr false) (.inl a₂) :=
  ⟨hc, Or.inl ⟨rfl, rfl⟩⟩

/-- The bridge links `p` to `q`. -/
theorem addLollipop_isLink_bridge (hc : K.IsLink c a₁ a₂) :
    (K.addLollipop c a₁ a₂).IsLink (.inr (some false)) (.inr false) (.inr true) :=
  ⟨hc, Or.inl ⟨rfl, rfl⟩⟩

/-- The loop at `q`. -/
theorem addLollipop_isLink_loop (hc : K.IsLink c a₁ a₂) :
    (K.addLollipop c a₁ a₂).IsLink (.inr (some true)) (.inr true) (.inr true) :=
  ⟨hc, rfl, rfl⟩

/-- The edges, when `c` is an edge: the old ones and the three new ones. -/
theorem edgeSet_addLollipop (hc : K.IsLink c a₁ a₂) :
    E(K.addLollipop c a₁ a₂) = Sum.inl '' E(K) ∪ Set.range Sum.inr := by
  ext (e | b)
  · simp only [Set.mem_union, Set.mem_image, Sum.inl.injEq, exists_eq_right, Set.mem_range,
      reduceCtorEq, exists_false, or_false]
    constructor
    · intro he
      obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet he
      rcases h with ⟨-, u, v, h, -, -⟩ | ⟨rfl, hc, -⟩
      exacts [h.edge_mem, hc.edge_mem]
    · intro he
      by_cases hec : e = c
      · subst hec
        exact (addLollipop_isLink_inl_self hc).edge_mem
      · obtain ⟨u, v, h⟩ := exists_isLink_of_mem_edgeSet he
        exact ((addLollipop_isLink_inl_of_ne hec).mpr h).edge_mem
  · simp only [Set.mem_union, Set.mem_image, reduceCtorEq, and_false, exists_false,
      Set.mem_range, Sum.inr.injEq, exists_eq, or_true, iff_true]
    rcases b with _ | _ | _
    exacts [(addLollipop_isLink_half hc).edge_mem, (addLollipop_isLink_bridge hc).edge_mem,
      (addLollipop_isLink_loop hc).edge_mem]

/-- The lollipop graph has finitely many vertices if `K` has. -/
instance [Finite V(K)] : Finite V(K.addLollipop c a₁ a₂) := by
  rw [vertexSet_addLollipop]
  exact ((Set.toFinite _).union ((Set.toFinite V(K)).image _)).to_subtype

/-- The lollipop graph has finitely many edges if `K` has. -/
instance [Finite E(K)] : Finite E(K.addLollipop c a₁ a₂) := by
  have : E(K.addLollipop c a₁ a₂) ⊆ Sum.inl '' E(K) ∪ Set.range Sum.inr := by
    rintro (e | b) h
    · obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet h
      rcases h with ⟨-, u, v, h, -, -⟩ | ⟨rfl, hc, -⟩
      exacts [Or.inl ⟨e, h.edge_mem, rfl⟩, Or.inl ⟨_, hc.edge_mem, rfl⟩]
    · exact Or.inr ⟨b, rfl⟩
  exact (((Set.toFinite E(K)).image _).union (Set.finite_range _)).subset this |>.to_subtype

section Degree

variable (hc : K.IsLink c a₁ a₂)
include hc

/-- An old edge meets an old vertex `v` as in `K`, except that `c` no longer meets `a₂`. -/
theorem addLollipop_inc_inl_inl {e : β} {v : α} :
    (K.addLollipop c a₁ a₂).Inc (.inl e) (.inl v) ↔ K.Inc e v ∧ (e = c → v = a₁) := by
  constructor
  · rintro ⟨y, (⟨hne, u, w, h, hu, rfl⟩ | ⟨rfl, -, ⟨hv, -⟩ | ⟨hv, -⟩⟩)⟩
    · rw [Sum.inl_injective hu]
      exact ⟨h.inc_left, fun h' ↦ absurd h' hne⟩
    · rw [Sum.inl_injective hv]
      exact ⟨hc.inc_left, fun _ ↦ rfl⟩
    · exact absurd hv Sum.inl_ne_inr
  · rintro ⟨⟨w, h⟩, hv⟩
    by_cases hec : e = c
    · subst hec
      rw [hv rfl]
      exact (addLollipop_isLink_inl_self hc).inc_left
    · exact ((addLollipop_isLink_inl_of_ne hec).mpr h).inc_left

/-- The half `inr none` meets the old vertex `a₂` only. -/
theorem addLollipop_inc_half_inl {v : α} :
    (K.addLollipop c a₁ a₂).Inc (.inr none) (.inl v) ↔ v = a₂ := by
  constructor
  · rintro ⟨y, -, ⟨hv, -⟩ | ⟨hv, -⟩⟩
    · exact absurd hv Sum.inl_ne_inr
    · exact Sum.inl_injective hv
  · rintro rfl
    exact (addLollipop_isLink_half hc).inc_right

omit hc in
/-- The bridge and the loop meet no old vertex. -/
theorem not_addLollipop_inc_some_inl (b : Bool) (v : α) :
    ¬ (K.addLollipop c a₁ a₂).Inc (.inr (some b)) (.inl v) := by
  rintro ⟨y, h⟩
  cases b
  · obtain ⟨-, ⟨hv, -⟩ | ⟨hv, -⟩⟩ := h <;> exact Sum.inl_ne_inr hv
  · obtain ⟨-, hv, -⟩ := h
    exact Sum.inl_ne_inr hv

/-- An old vertex keeps its valency. A loop `c` at `v` counts 2 in `K`, and its two halves count
1 each; finiteness is needed for that case (with infinitely many edges at `v` the incidence counts
are junk). -/
theorem degree_addLollipop_inl [Finite E(K)] (v : α) :
    (K.addLollipop c a₁ a₂).degree (.inl v) = K.degree v := by
  classical
  by_cases hl : v = a₁ ∧ a₁ = a₂
  · obtain ⟨rfl, rfl⟩ := hl
    have hinc : (K.addLollipop c v v).incidenceSet (.inl v) =
        insert (.inr none) (Sum.inl '' K.incidenceSet v) := by
      ext (e | b)
      · simp only [mem_incidenceSet, Set.mem_insert_iff, reduceCtorEq, false_or, Set.mem_image,
          Sum.inl.injEq, exists_eq_right]
        rw [addLollipop_inc_inl_inl hc]
        exact and_iff_left fun _ ↦ rfl
      · rcases b with _ | b
        · simpa using (addLollipop_isLink_half hc).inc_right
        · simp [not_addLollipop_inc_some_inl]
    have hlp : (K.addLollipop c v v).loopSet (.inl v) = Sum.inl '' (K.loopSet v \ {c}) := by
      ext (e | b)
      · simp only [mem_loopSet, Set.mem_image, Sum.inl.injEq, exists_eq_right, Set.mem_sdiff,
          Set.mem_singleton_iff]
        change (K.addLollipop c v v).IsLink (.inl e) (.inl v) (.inl v) ↔ K.IsLink e v v ∧ ¬ e = c
        by_cases hec : e = c
        · subst hec
          simp only [not_true_eq_false, and_false, iff_false]
          rintro (⟨hne', -⟩ | ⟨-, -, ⟨-, h⟩ | ⟨h, -⟩⟩)
          · exact hne' rfl
          · exact Sum.inl_ne_inr h
          · exact Sum.inl_ne_inr h
        · rw [addLollipop_isLink_inl_of_ne hec]
          exact (and_iff_left hec).symm
      · simp only [mem_loopSet, Set.mem_image, reduceCtorEq, and_false, exists_false, iff_false]
        intro h
        rcases b with _ | _ | _
        · obtain ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩ := h <;> exact absurd h (by simp)
        · obtain ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ := h <;> exact absurd h (by simp)
        · obtain ⟨-, h, -⟩ := h
          exact absurd h (by simp)
    have hfin := K.finite_incidenceSet v
    have hcl : c ∈ K.loopSet v := hc
    have hpos := (Set.ncard_pos (hfin.subset fun e he ↦ IsLoopAt.inc he)).mpr ⟨c, hcl⟩
    rw [degree_def, incidenceCount_def, hinc, hlp, Set.ncard_insert_of_notMem (by simp)
      (hfin.image _), Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_sdiff_singleton_of_mem hcl,
      degree_def, incidenceCount_def]
    omega
  set g : β → β ⊕ Option Bool := fun e ↦ if e = c ∧ v = a₂ then .inr none else .inl e with hg
  have hinj : Set.InjOn g (K.incidenceSet v) := by
    intro e _ e' _ h
    simp only [hg] at h
    split_ifs at h with h1 h2 h2 <;>
      first
        | exact h1.1.trans h2.1.symm
        | exact Sum.inl_injective h
  have hinc : (K.addLollipop c a₁ a₂).incidenceSet (.inl v) = g '' K.incidenceSet v := by
    ext (e | b)
    · simp only [mem_incidenceSet, Set.mem_image]
      rw [addLollipop_inc_inl_inl hc]
      constructor
      · rintro ⟨he, hv⟩
        refine ⟨e, he, ?_⟩
        have : ¬ (e = c ∧ v = a₂) := fun ⟨h1, h2⟩ ↦ hl ⟨hv h1, (hv h1).symm.trans h2⟩
        simp [hg, this]
      · rintro ⟨e', he', h⟩
        by_cases h1 : e' = c ∧ v = a₂
        · simp [hg, h1] at h
        · simp only [hg, h1, ↓reduceIte, Sum.inl.injEq] at h
          subst h
          refine ⟨he', fun hec ↦ ?_⟩
          rcases he'.eq_or_eq_of_isLink (hec ▸ hc) with h' | h'
          · exact h'
          · exact absurd ⟨hec, h'⟩ h1
    · simp only [mem_incidenceSet, Set.mem_image]
      rcases b with _ | b
      · rw [addLollipop_inc_half_inl hc]
        constructor
        · rintro rfl
          exact ⟨c, hc.inc_right, by simp [hg]⟩
        · rintro ⟨e', -, h⟩
          by_cases h1 : e' = c ∧ v = a₂
          · exact h1.2
          · simp [hg, h1] at h
      · simp only [not_addLollipop_inc_some_inl, false_iff, not_exists, not_and]
        intro e' _ h
        by_cases h1 : e' = c ∧ v = a₂ <;> simp [hg, h1] at h
  have hloop : (K.addLollipop c a₁ a₂).loopSet (.inl v) = Sum.inl '' K.loopSet v := by
    ext (e | b)
    · simp only [mem_loopSet, Set.mem_image, Sum.inl.injEq, exists_eq_right]
      change (K.addLollipop c a₁ a₂).IsLink (.inl e) (.inl v) (.inl v) ↔ K.IsLink e v v
      by_cases hec : e = c
      · subst hec
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases h with ⟨hne', -⟩ | ⟨-, -, ⟨-, h⟩ | ⟨h, -⟩⟩
          · exact absurd rfl hne'
          · exact absurd h Sum.inl_ne_inr
          · exact absurd h Sum.inl_ne_inr
        · obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := hc.eq_and_eq_or_eq_and_eq h <;>
            exact absurd ⟨h1.symm, h1.trans h2.symm⟩ hl
      · exact addLollipop_isLink_inl_of_ne hec
    · simp only [mem_loopSet, Set.mem_image, reduceCtorEq, and_false, exists_false, iff_false]
      intro h
      rcases b with _ | _ | _
      · obtain ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩ := h <;> exact absurd h (by simp)
      · obtain ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ := h <;> exact absurd h (by simp)
      · obtain ⟨-, h, -⟩ := h
        exact absurd h (by simp)
  rw [degree_def, incidenceCount_def, hinc, hloop, hinj.ncard_image,
    Set.ncard_image_of_injective _ Sum.inl_injective, degree_def, incidenceCount_def]

/-- The split vertex `p` has valency 3: the two halves and the bridge. -/
theorem degree_addLollipop_p :
    (K.addLollipop c a₁ a₂).degree (.inr false) = 3 := by
  have hinc : (K.addLollipop c a₁ a₂).incidenceSet (.inr false) =
      {.inl c, .inr none, .inr (some false)} := by
    ext (e | b)
    · simp only [mem_incidenceSet, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq,
        reduceCtorEq, or_false]
      constructor
      · rintro ⟨y, (⟨-, u, w, -, h, -⟩ | ⟨rfl, -⟩)⟩
        · exact absurd h.symm Sum.inl_ne_inr
        · rfl
      · rintro rfl
        exact (addLollipop_isLink_inl_self hc).inc_right
    · simp only [mem_incidenceSet, Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq,
        Sum.inr.injEq, false_or]
      rcases b with _ | _ | _
      · simp only [true_or, iff_true]
        exact (addLollipop_isLink_half hc).inc_left
      · simp only [reduceCtorEq, or_true, iff_true]
        exact (addLollipop_isLink_bridge hc).inc_left
      · simp only [reduceCtorEq, Option.some.injEq, Bool.true_eq_false, or_self, iff_false]
        rintro ⟨y, -, h, -⟩
        exact absurd h (by simp)
  have hloop : (K.addLollipop c a₁ a₂).loopSet (.inr false) = ∅ := by
    ext (e | b)
    · simp only [mem_loopSet, Set.mem_empty_iff_false, iff_false]
      rintro (⟨-, u, w, -, h, -⟩ | ⟨-, -, ⟨h, -⟩ | ⟨-, h⟩⟩)
      · exact absurd h.symm Sum.inl_ne_inr
      · exact absurd h.symm Sum.inl_ne_inr
      · exact absurd h Sum.inr_ne_inl
    · simp only [mem_loopSet, Set.mem_empty_iff_false, iff_false]
      rcases b with _ | _ | _
      · rintro ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩ <;> exact absurd h (by simp)
      · rintro ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩ <;> exact absurd h (by simp)
      · rintro ⟨-, h, -⟩
        exact absurd h (by simp)
  rw [degree_def, incidenceCount_def, hinc, hloop, Set.ncard_empty, add_zero,
    Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by simp)]

/-- The vertex `q` of the loop has valency 3: the bridge once and the loop twice. -/
theorem degree_addLollipop_q :
    (K.addLollipop c a₁ a₂).degree (.inr true) = 3 := by
  have hinc : (K.addLollipop c a₁ a₂).incidenceSet (.inr true) =
      {.inr (some false), .inr (some true)} := by
    ext (e | b)
    · simp only [mem_incidenceSet, Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq,
        or_self, iff_false]
      rintro ⟨y, (⟨-, u, w, -, h, -⟩ | ⟨-, -, ⟨h, -⟩ | ⟨h, -⟩⟩)⟩
      · exact absurd h.symm Sum.inl_ne_inr
      · exact absurd h.symm Sum.inl_ne_inr
      · exact absurd h (by simp)
    · simp only [mem_incidenceSet, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inr.injEq]
      rcases b with _ | _ | _
      · simp only [reduceCtorEq, or_self, iff_false]
        rintro ⟨y, -, ⟨h, -⟩ | ⟨h, -⟩⟩
        · exact absurd h (by simp)
        · exact absurd h Sum.inr_ne_inl
      · simp only [true_or, iff_true]
        exact (addLollipop_isLink_bridge hc).inc_right
      · simp only [Option.some.injEq, Bool.true_eq_false, or_true, iff_true]
        exact (addLollipop_isLink_loop hc).inc_left
  have hloop : (K.addLollipop c a₁ a₂).loopSet (.inr true) = {.inr (some true)} := by
    ext (e | b)
    · simp only [mem_loopSet, Set.mem_singleton_iff, reduceCtorEq, iff_false]
      rintro (⟨-, u, w, -, h, -⟩ | ⟨-, -, ⟨h, -⟩ | ⟨h, -⟩⟩)
      · exact absurd h.symm Sum.inl_ne_inr
      · exact absurd h.symm Sum.inl_ne_inr
      · exact absurd h (by simp)
    · simp only [mem_loopSet, Set.mem_singleton_iff, Sum.inr.injEq]
      rcases b with _ | _ | _
      · simp only [reduceCtorEq, iff_false]
        rintro ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩
        · exact absurd h (by simp)
        · exact absurd h Sum.inr_ne_inl
      · simp only [Option.some.injEq, Bool.false_eq_true, iff_false]
        rintro ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩ <;> exact absurd h (by simp)
      · simp only [iff_true]
        exact addLollipop_isLink_loop hc
  rw [degree_def, incidenceCount_def, hinc, hloop, Set.ncard_singleton,
    Set.ncard_pair (by simp)]

/-- The lollipop graph of a connected graph is connected. -/
theorem Connected.addLollipop (hK : K.Connected) : (K.addLollipop c a₁ a₂).Connected := by
  rw [connected_iff_forall_reachable]
  have hold : ∀ u w, K.Reachable u w →
      (K.addLollipop c a₁ a₂).Reachable (.inl u) (.inl w) := fun u w h ↦
    h.of_forall_isLink Sum.inl (fun e x y hxy ↦ by
      by_cases hec : e = c
      · subst hec
        have hp := (addLollipop_isLink_inl_self hc).reachable.trans
          (addLollipop_isLink_half hc).reachable
        rcases hc.eq_and_eq_or_eq_and_eq hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hp, hp.symm]
      · exact ((addLollipop_isLink_inl_of_ne hec).mpr hxy).reachable)
      (Or.inr ⟨u, h.left_mem, rfl⟩)
  have hp : (K.addLollipop c a₁ a₂).Reachable (.inl a₁) (.inr false) :=
    (addLollipop_isLink_inl_self hc).reachable
  have hq : (K.addLollipop c a₁ a₂).Reachable (.inl a₁) (.inr true) :=
    hp.trans (addLollipop_isLink_bridge hc).reachable
  have hall : ∀ x ∈ V(K.addLollipop c a₁ a₂), (K.addLollipop c a₁ a₂).Reachable (.inl a₁) x := by
    rintro x ((rfl | rfl) | ⟨u, hu, rfl⟩)
    · exact hp
    · exact hq
    · exact hold _ _ (hK.reachable hc.left_mem hu)
  exact ⟨⟨_, Or.inr ⟨a₁, hc.left_mem, rfl⟩⟩, fun x y hx hy ↦ (hall x hx).symm.trans (hall y hy)⟩

/-- The lollipop graph has genus one more. -/
theorem genus_addLollipop [Finite V(K)] [Finite E(K)] :
    (K.addLollipop c a₁ a₂).genus = K.genus + 1 := by
  have hdV : Disjoint ({.inr false, .inr true} : Set (α ⊕ Bool)) (Sum.inl '' V(K)) := by
    rw [Set.disjoint_left]
    rintro _ (rfl | rfl) ⟨u, -, h⟩ <;> exact Sum.inl_ne_inr h
  have hV : V(K.addLollipop c a₁ a₂).ncard = V(K).ncard + 2 := by
    rw [vertexSet_addLollipop, Set.ncard_union_eq hdV (Set.toFinite _) ((Set.toFinite _).image _),
      Set.ncard_pair (by simp), Set.ncard_image_of_injective _ Sum.inl_injective]
    omega
  have hdE : Disjoint (Sum.inl '' E(K)) (Set.range (Sum.inr : Option Bool → β ⊕ Option Bool)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, -, rfl⟩ ⟨b, h⟩
    exact Sum.inr_ne_inl h
  have hE : E(K.addLollipop c a₁ a₂).ncard = E(K).ncard + 3 := by
    rw [edgeSet_addLollipop hc, Set.ncard_union_eq hdE ((Set.toFinite _).image _)
      (Set.finite_range _), Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card]
    rfl
  rw [genus_def, genus_def, hV, hE]
  push_cast
  omega

end Degree


open scoped Classical in
/-- The bridge meets `p` and `q` once each. -/
theorem incMult_addLollipop_bridge (hc : K.IsLink c a₁ a₂) (x : α ⊕ Bool) :
    (K.addLollipop c a₁ a₂).incMult (.inr (some false)) x =
      ({.inr false, .inr true} : Multiset (α ⊕ Bool)).count x :=
  (addLollipop_isLink_bridge hc).incMult_eq_count

open scoped Classical in
/-- The loop meets `q` twice. -/
theorem incMult_addLollipop_loop (hc : K.IsLink c a₁ a₂) (x : α ⊕ Bool) :
    (K.addLollipop c a₁ a₂).incMult (.inr (some true)) x =
      ({.inr true, .inr true} : Multiset (α ⊕ Bool)).count x :=
  (addLollipop_isLink_loop hc).incMult_eq_count

open scoped Classical in
/-- The half `inl c` meets `a₁` and `p` once each. -/
theorem incMult_addLollipop_inl_self (hc : K.IsLink c a₁ a₂) (x : α ⊕ Bool) :
    (K.addLollipop c a₁ a₂).incMult (.inl c) x =
      ({.inl a₁, .inr false} : Multiset (α ⊕ Bool)).count x :=
  (addLollipop_isLink_inl_self hc).incMult_eq_count

open scoped Classical in
/-- The half `inr none` meets `p` and `a₂` once each. -/
theorem incMult_addLollipop_half (hc : K.IsLink c a₁ a₂) (x : α ⊕ Bool) :
    (K.addLollipop c a₁ a₂).incMult (.inr none) x =
      ({.inr false, .inl a₂} : Multiset (α ⊕ Bool)).count x :=
  (addLollipop_isLink_half hc).incMult_eq_count

open scoped Classical in
/-- An old edge other than `c` meets the old vertices as in `K`, and not `p` or `q`. -/
theorem incMult_addLollipop_inl_of_ne {e : β} (hne : e ≠ c) (he : e ∈ E(K)) (x : α ⊕ Bool) :
    (K.addLollipop c a₁ a₂).incMult (.inl e) x =
      Sum.elim (K.incMult e) (fun _ ↦ 0) x := by
  obtain ⟨u, w, h⟩ := exists_isLink_of_mem_edgeSet he
  rw [((addLollipop_isLink_inl_of_ne hne).mpr h).incMult_eq_count]
  rcases x with x | b
  · rw [Sum.elim_inl, h.incMult_eq_count]
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
      Sum.inl.injEq]
  · simp

end Graph

/-! ### The bridge -/

namespace Graph

variable {α β : Type*} {K : Graph α β} {c : β} {a₁ a₂ : α}

/-- The bridge of the lollipop is a bridge: once it is deleted, only the loop meets `q`. -/
theorem isBridge_addLollipop (hc : K.IsLink c a₁ a₂) :
    (K.addLollipop c a₁ a₂).IsBridge (.inr (some false)) := by
  refine isBridge_iff_exists_not_reachable_deleteEdges.mpr
    ⟨.inr false, .inr true, addLollipop_isLink_bridge hc, fun h ↦ ?_⟩
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp h
  have key : ∀ x z, ((K.addLollipop c a₁ a₂).deleteEdges {.inr (some false)}).Walk x z →
      (x = .inr true ↔ z = .inr true) := by
    intro x z p
    induction p with
    | nil => exact Iff.rfl
    | cons e he p ih =>
      refine Iff.trans ?_ ih
      rw [deleteEdges_isLink] at he
      obtain ⟨he, hne⟩ := he
      rcases e with e | (_ | b)
      · rcases he with ⟨-, u, w, -, rfl, rfl⟩ | ⟨-, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp
      · obtain ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := he <;> simp
      · cases b
        · exact absurd rfl hne
        · obtain ⟨-, rfl, rfl⟩ := he
          exact Iff.rfl
  exact absurd ((key _ _ p).mpr rfl) (by simp)

end Graph

/-! ### Sanity examples -/

section Examples

open Graph

/-- A lollipop on the single edge of a banana with one edge: `q` has valency 3, the half
`inr none` ends at `1`. -/
example : ((banana (0 : ℕ) 1 ({0} : Set ℕ)).addLollipop 0 0 1).degree (.inr true) = 3 ∧
    ((banana (0 : ℕ) 1 ({0} : Set ℕ)).addLollipop 0 0 1).IsLink (.inr none) (.inr false)
      (.inl 1) :=
  ⟨degree_addLollipop_q (by simp), addLollipop_isLink_half (by simp)⟩

/-- Degenerate: if `c` is not an edge, nothing new is linked. -/
example : ¬ ((noEdge ({0} : Set ℕ) ℕ).addLollipop 0 0 0).IsLink (.inr (some true))
    (.inr true) (.inr true) := by
  rintro ⟨h, -⟩
  simp at h

end Examples
