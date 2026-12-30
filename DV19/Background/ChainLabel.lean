/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Background.CombinatorialType
public import DV19.ForMathlib.Multiset

/-!
# The combinatorial type from a labelling of the edges

DV19, §1.3, by a certificate. Label the edges of `G̃` by the edges of a graph `K`, so that the
labels are constant across the divalent vertices of `G̃` and each label class is one chain, and
let `σ` be a bijection from `V(K)` onto the essential vertices such that, at `σ a`, the edges of
the class of `e` meet `σ a` as often as `e` meets `a`. Then `K` is the combinatorial type of `G`
(`DV19.isoCombinatorialTypeOfLab`). Every check is local; the constructions of [CD18]
(CoolsDraisma/) use it to identify the combinatorial types of the graphs they build.

## Main statements

* `DV19.chain_eq_setOf_lab`, `DV19.chainEnds_setOf_lab`.
* `DV19.isoCombinatorialTypeOfLab : K.Iso (combinatorialType G)`.
-/

@[expose] public section

open Graph

namespace DV19

variable {α β α₀ β₀ : Type*} {G : Graph α β} {K : Graph α₀ β₀} {σ : α₀ → α} {lab : β → β₀}

section Label

variable (hlab : ∀ f ∈ E(G.deleteDangling), lab f ∈ E(K))
  (hstep : ∀ f g, ChainStep G f g → lab f = lab g)
  (hconn : ∀ f ∈ E(G.deleteDangling), ∀ g ∈ E(G.deleteDangling), lab f = lab g →
    Relation.EqvGen (ChainStep G) f g)

include hstep hconn in
/-- The chain of an edge of `G̃` is its label class. -/
theorem chain_eq_setOf_lab {f : β} (hf : f ∈ E(G.deleteDangling)) :
    chain G f = {g | g ∈ E(G.deleteDangling) ∧ lab g = lab f} := by
  apply subset_antisymm
  · refine chain_subset_of_forall_chainStep (fun g g' hgg' hg ↦ ?_) ⟨hf, rfl⟩
    have hl := hstep g g' hgg'
    obtain ⟨x, -, -, hx'⟩ := hgg'
    exact ⟨hx'.edge_mem, hl.symm.trans hg.2⟩
  · rintro g ⟨hg, hfg⟩
    exact ⟨hg, hconn f hf g hg hfg.symm⟩

variable [Finite V(G)] [Finite E(G)] (hσ : Set.BijOn σ V(K) (essentialVertices G))
  (hmult : ∀ e ∈ E(K), ∀ a ∈ V(K),
    ∑ᶠ f ∈ {f | f ∈ E(G.deleteDangling) ∧ lab f = e}, G.deleteDangling.incMult f (σ a) =
      K.incMult e a)

include hσ hmult in
open scoped Classical in
/-- The ends of a label class are the images of the ends of the label. -/
theorem chainEnds_setOf_lab {e : β₀} {a b : α₀} (hab : K.IsLink e a b) :
    chainEnds G {f | f ∈ E(G.deleteDangling) ∧ lab f = e} = {σ a, σ b} := by
  have hfin : {f | f ∈ E(G.deleteDangling) ∧ lab f = e}.Finite :=
    (Set.toFinite E(G)).subset fun f hf ↦ edgeSet_deleteDangling_subset hf.1
  have hess : (essentialVertices G).Finite :=
    (Set.toFinite V(G)).subset fun x hx ↦ vertexSet_deleteDangling_subset hx.1
  ext x
  by_cases hx : x ∈ essentialVertices G
  · obtain ⟨c, hc, rfl⟩ := hσ.surjOn hx
    rw [count_chainEnds hfin hess hx, ← finsum_mem_eq_finite_toFinset_sum _ hfin,
      hmult e hab.edge_mem c hc, hab.incMult_eq_count]
    have ha := hab.left_mem
    have hb := hab.right_mem
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
    rw [hσ.injOn.eq_iff hc ha, hσ.injOn.eq_iff hc hb]
  · rw [Multiset.count_eq_zero.mpr fun h ↦ hx (mem_essentialVertices_of_mem_chainEnds h),
      eq_comm, Multiset.count_eq_zero]
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, not_or]
    exact ⟨fun h ↦ hx (h ▸ hσ.mapsTo hab.left_mem), fun h ↦ hx (h ▸ hσ.mapsTo hab.right_mem)⟩

omit [Finite V(G)] [Finite E(G)] in
include hmult in
/-- Every edge of `K` labels some edge of `G̃`: its ends see it. -/
theorem exists_lab_eq {e : β₀} (he : e ∈ E(K)) :
    ∃ f ∈ E(G.deleteDangling), lab f = e := by
  obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet he
  by_contra hno
  have hempty : {f | f ∈ E(G.deleteDangling) ∧ lab f = e} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun f hf ↦ hno ⟨f, hf⟩
  have h := hmult e he a hab.left_mem
  rw [hempty, finsum_mem_empty] at h
  exact absurd h.symm (Nat.one_le_iff_ne_zero.mp (K.one_le_incMult hab.inc_left))

include hstep hconn hσ hmult in
theorem combinatorialType_isLink_setOf_lab {e : β₀} (he : e ∈ E(K)) {a b : α₀} (ha : a ∈ V(K))
    (hb : b ∈ V(K)) :
    (combinatorialType G).IsLink {f | f ∈ E(G.deleteDangling) ∧ lab f = e} (σ a) (σ b) ↔
      K.IsLink e a b := by
  obtain ⟨a', b', hab'⟩ := exists_isLink_of_mem_edgeSet he
  rw [combinatorialType_isLink, chainEnds_setOf_lab hσ hmult hab', hab'.isLink_iff]
  constructor
  · rintro ⟨-, -, -, h⟩
    rcases Multiset.eq_and_eq_or_eq_and_eq_of_pair_eq_pair h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨hσ.injOn hab'.left_mem ha h₁, hσ.injOn hab'.right_mem hb h₂⟩
    · exact Or.inr ⟨hσ.injOn hab'.left_mem hb h₁, hσ.injOn hab'.right_mem ha h₂⟩
  · intro h
    obtain ⟨f, hf, hfe⟩ := exists_lab_eq hmult he
    refine ⟨⟨f, hf, ?_⟩, hσ.mapsTo ha, hσ.mapsTo hb, ?_⟩
    · rw [chain_eq_setOf_lab hstep hconn hf, hfe]
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, Multiset.pair_comm _ _]

include hstep hconn hσ hmult in
theorem setOf_lab_mem_edgeSet_combinatorialType {e : β₀} (he : e ∈ E(K)) :
    {f | f ∈ E(G.deleteDangling) ∧ lab f = e} ∈ E(combinatorialType G) := by
  obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet he
  exact ((combinatorialType_isLink_setOf_lab hstep hconn hσ hmult he hab.left_mem
    hab.right_mem).mpr hab).edge_mem

/-- DV19, §1.3, by a certificate: if the edges of `G̃` carry labels in `E(K)` that are constant
across the divalent vertices of `G̃`, with one chain for each label, and `σ` is a bijection from
`V(K)` to the essential vertices under which the multiplicities of each label class at `σ a` are
those of the label at `a`, then `K` is the combinatorial type of `G`: the vertex `a` goes to
`σ a` and the edge `e` to its label class. -/
noncomputable def isoCombinatorialTypeOfLab : K.Iso (combinatorialType G) where
  vertexEquiv := hσ.equiv σ
  edgeEquiv := Equiv.ofBijective
    (fun e ↦ ⟨{f | f ∈ E(G.deleteDangling) ∧ lab f = e.val},
      setOf_lab_mem_edgeSet_combinatorialType hstep hconn hσ hmult e.prop⟩)
    ⟨fun e e' h ↦ by
      obtain ⟨f, hf, hfe⟩ := exists_lab_eq hmult e.prop
      have h' : {f | f ∈ E(G.deleteDangling) ∧ lab f = e.val} =
          {f | f ∈ E(G.deleteDangling) ∧ lab f = e'.val} := congrArg Subtype.val h
      have hmem : f ∈ {f | f ∈ E(G.deleteDangling) ∧ lab f = e'.val} := h' ▸ ⟨hf, hfe⟩
      exact Subtype.ext (hfe.symm.trans hmem.2), fun h ↦ by
      obtain ⟨h, hh⟩ := h
      obtain ⟨f, hf, rfl⟩ := exists_eq_chain_of_mem_edgeSet hh
      exact ⟨⟨lab f, hlab f hf⟩, Subtype.ext (chain_eq_setOf_lab hstep hconn hf).symm⟩⟩
  map_isLink_iff e x y :=
    combinatorialType_isLink_setOf_lab hstep hconn hσ hmult e.prop x.prop y.prop

end Label

end DV19
