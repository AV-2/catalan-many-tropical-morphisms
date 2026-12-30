/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.CaterpillarCore
public import DV19.Background.ChainCert

/-!
# The combinatorial type of the caterpillar datum (Var26, Prop. 3.10(2))

The combinatorial type of the source of the gluing datum `caterpillarDatum p hp` of a Dyck word
is the caterpillar of loops, by a chain-label certificate (`DV19.IsChainLabel`, DV19 §1.3). An
edge of `G̃` (the core, `DV19.deleteDangling_caterpillarDatum`) is labelled by the edge of
`T^CL_g` below it, which has the name of a caterpillar edge; the vertex `A_i` goes to the core
vertex over `u_i` and `B_i` to the core vertex over `w_i` (`DV19.catSigma`). The two halves of
the loop at `A_i` meet at the divalent core vertex over the leaf `v_i`; every other label class
is one edge.

## Main definitions

* `DV19.catSigma`, `DV19.caterpillarIso : H^CL_g ≅ H(G)`.

## Main statements

* `DV19.isChainLabel_caterpillarDatum`.
* `DV19.mem_caterpillarIso_edgeEquiv`: the chain of a caterpillar edge `e` consists of the core
  edges over the edge `e` of `T^CL_g`.
-/

@[expose] public section

open Graph Finset

namespace DV19

open CatVertex CatEdge CoolsDraisma

variable (p : DyckWord) (hp : 1 ≤ p.semilength)

open scoped Classical in
/-- The vertex of `G̃` for a vertex of the caterpillar: the core vertex over `u_i` for `A_i`, over
`w_i` for `B_i` (and a fixed core vertex for names that are not vertices). -/
noncomputable def catSigma (a : CatVertex) : Σ v : V(caterpillarTree (2 * p.semilength)),
    Quotient ((caterpillarDatum p hp).vertexRel v) :=
  if h : a.IsIn (2 * p.semilength) then coreVertex p hp ⟨a.toTree, isIn_toTree.mpr h⟩
  else coreVertex p hp ⟨.u 1, le_rfl, by omega⟩

theorem catSigma_of_isIn {a : CatVertex} (h : a.IsIn (2 * p.semilength)) :
    catSigma p hp a = coreVertex p hp ⟨a.toTree, isIn_toTree.mpr h⟩ :=
  dite_eq_left h

theorem catSigma_of_not_isIn {a : CatVertex} (h : ¬ a.IsIn (2 * p.semilength)) :
    catSigma p hp a = coreVertex p hp ⟨.u 1, le_rfl, by omega⟩ :=
  dite_eq_right h

/-- A core vertex of valency `2` lies over a leaf `v_i`. -/
theorem exists_eq_v_of_degree_eq_two {y : V(caterpillarTree (2 * p.semilength))}
    (h : (caterpillarCore p hp).degree (coreVertex p hp y) = 2) : ∃ i, y.val = .v i := by
  obtain ⟨y, hy⟩ := y
  rcases y with i | i | i
  · rw [degree_caterpillarCore_u p hp hy.1 hy.2] at h
    omega
  · exact ⟨i, rfl⟩
  · rw [degree_caterpillarCore_w p hp hy.1 hy.2] at h
    omega

/-- Var26, proof of Lemma 3.9 and Prop. 3.10(2): the labelling of the edges of `G̃` by the edges
of `T^CL_g` below them, with `DV19.catSigma` on the vertices, is a chain-label certificate for
the caterpillar of loops. -/
theorem isChainLabel_caterpillarDatum :
    IsChainLabel (caterpillarDatum p hp).graph (caterpillarOfLoops (2 * p.semilength))
      (catSigma p hp) (fun f ↦ f.1.val) where
  mem f _ := f.1.prop
  step f g h := by
    obtain ⟨x, hx2, hf, hg⟩ := h
    rw [deleteDangling_caterpillarDatum] at hx2 hf hg
    obtain ⟨y, rfl⟩ := (mem_vertexSet_caterpillarCore p hp).mp hf.vertex_mem
    obtain ⟨i, hi⟩ := exists_eq_v_of_degree_eq_two p hp hx2
    have hf' := ((caterpillarCore_inc_coreVertex p hp).mp hf).2
    have hg' := ((caterpillarCore_inc_coreVertex p hp).mp hg).2
    rw [hi, caterpillarTree_inc_v] at hf' hg'
    exact hf'.2.2.trans hg'.2.2.symm
  conn f hf g hg hfg := by
    rw [deleteDangling_caterpillarDatum, mem_edgeSet_caterpillarCore] at hf hg
    obtain ⟨⟨t, ht⟩, c⟩ := f
    obtain ⟨⟨t', ht'⟩, c'⟩ := g
    dsimp only at hfg
    subst hfg
    rcases t with i | i | i
    · -- the two halves of the loop meet at the divalent core vertex over `v_i`
      have hv : CatTVertex.v i ∈ V(caterpillarTree (2 * p.semilength)) := ht
      have hinc : (caterpillarTree (2 * p.semilength)).Inc (loop i) (CatTVertex.v i) :=
        caterpillarTree_inc_v.mpr ⟨ht.1, ht.2, rfl⟩
      refine .rel _ _ ⟨coreVertex p hp ⟨.v i, hv⟩, ?_, ?_, ?_⟩ <;>
        rw [deleteDangling_caterpillarDatum]
      · exact degree_caterpillarCore_v p hp ht.1 ht.2 hv
      · exact (caterpillarCore_inc_coreVertex p hp).mpr ⟨hf, hinc⟩
      · exact (caterpillarCore_inc_coreVertex p hp).mpr ⟨hg, hinc⟩
    all_goals
      dsimp only [IsCoreEdge] at hf hg
      obtain ⟨a, ha, rfl⟩ := hf
      obtain ⟨b, hb, rfl⟩ := hg
      change a ∈ ({0} : Finset _) at ha
      change b ∈ ({0} : Finset _) at hb
      rw [mem_singleton.mp ha, mem_singleton.mp hb]
      exact .refl _
  bijOn := by
    refine ⟨fun a ha ↦ ?_, fun a ha b hb hab ↦ ?_, fun x hx ↦ ?_⟩
    · rw [catSigma_of_isIn p hp ha]
      refine ⟨by rw [deleteDangling_caterpillarDatum]; exact ⟨_, rfl⟩, fun h2 ↦ ?_⟩
      rw [deleteDangling_caterpillarDatum] at h2
      obtain ⟨i, hi⟩ := exists_eq_v_of_degree_eq_two p hp h2
      exact toTree_ne_v hi
    · rw [catSigma_of_isIn p hp ha, catSigma_of_isIn p hp hb] at hab
      exact toTree_injective (congrArg Subtype.val (coreVertex_injective p hp hab))
    · obtain ⟨hxV, hx2⟩ := hx
      rw [deleteDangling_caterpillarDatum] at hxV hx2
      obtain ⟨⟨y, hy⟩, rfl⟩ := hxV
      rcases y with i | i | i
      · exact ⟨A i, hy, catSigma_of_isIn p hp (a := A i) hy⟩
      · exact absurd (degree_caterpillarCore_v p hp hy.1 hy.2 hy) hx2
      · exact ⟨B i, hy, catSigma_of_isIn p hp (a := B i) hy⟩
  mult e he a ha := by
    classical
    rw [deleteDangling_caterpillarDatum, catSigma_of_isIn p hp ha]
    have hS : {f | f ∈ E(caterpillarCore p hp) ∧ f.1.val = e} =
        (fun c ↦ (⟨⟨e, he⟩, Quotient.mk _ c⟩ : Σ t : E(caterpillarTree (2 * p.semilength)),
          Quotient ((caterpillarDatum p hp).edgeRel t))) '' ↑(edgeCore p e) := by
      ext ⟨⟨t, ht⟩, c⟩
      simp only [Set.mem_ofPred_eq, mem_edgeSet_caterpillarCore, IsCoreEdge, Set.mem_image,
        mem_coe]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, rfl⟩
        exact ⟨a, ha, rfl⟩
      · rintro ⟨a, ha, h⟩
        cases h
        exact ⟨⟨a, ha, rfl⟩, rfl⟩
    have hinj : Set.InjOn (fun c ↦ (⟨⟨e, he⟩, Quotient.mk _ c⟩ :
        Σ t : E(caterpillarTree (2 * p.semilength)),
          Quotient ((caterpillarDatum p hp).edgeRel t))) ↑(edgeCore p e) := fun a ha b hb h ↦
      injOn_mk_edgeCore p hp ⟨e, he⟩ ha hb (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    rw [hS, finsum_mem_image hinj, finsum_mem_coe_finset]
    have hterm : ∀ c ∈ edgeCore p e,
        (caterpillarCore p hp).incMult ⟨⟨e, he⟩, Quotient.mk _ c⟩
          (coreVertex p hp ⟨a.toTree, isIn_toTree.mpr ha⟩) =
        if (caterpillarOfLoops (2 * p.semilength)).Inc e a then 1 else 0 := by
      intro c hc
      split_ifs with hinc
      · exact incMult_of_not_isLoopAt _ ((caterpillarCore_inc_coreVertex p hp).mpr
          ⟨⟨c, hc, rfl⟩, caterpillarTree_inc_toTree.mpr hinc⟩) (not_isLoopAt _ _ _)
      · exact incMult_eq_zero _ fun h ↦
          hinc (caterpillarTree_inc_toTree.mp ((caterpillarCore_inc_coreVertex p hp).mp h).2)
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul]
    rcases e with i | i | i
    · change #(legSheets p i) * _ = _
      rw [card_legSheets p he.1 he.2]
      split_ifs with hinc
      · obtain ⟨y, hy⟩ := hinc
        obtain ⟨-, -, rfl, rfl⟩ : 1 ≤ i ∧ i ≤ 2 * p.semilength ∧ a = A i ∧ y = A i := hy
        rw [incMult_of_isLoopAt _ (caterpillarOfLoops_isLoopAt_iff.mpr ⟨i, he.1, he.2, rfl, rfl⟩)]
      · rw [incMult_eq_zero _ hinc]
    all_goals
      change #({0} : Finset _) * _ = _
      rw [card_singleton, one_mul]
      split_ifs with hinc
      · refine (incMult_of_not_isLoopAt _ hinc fun h ↦ ?_).symm
        obtain ⟨j, -, -, h, -⟩ := caterpillarOfLoops_isLoopAt_iff.mp h
        cases h
      · rw [incMult_eq_zero _ hinc]

/-- Var26, Prop. 3.10(2): the identification `H^CL_g ≅ H(G)` of the caterpillar of loops with the
combinatorial type of the caterpillar datum. -/
noncomputable def caterpillarIso :
    (caterpillarOfLoops (2 * p.semilength)).Iso
      (combinatorialType (caterpillarDatum p hp).graph) :=
  (isChainLabel_caterpillarDatum p hp).iso

/-- The chain of the caterpillar edge `e`: the core edges over the edge `e` of `T^CL_g`. -/
theorem mem_caterpillarIso_edgeEquiv (e : E(caterpillarOfLoops (2 * p.semilength)))
    {f : Σ t : E(caterpillarTree (2 * p.semilength)),
      Quotient ((caterpillarDatum p hp).edgeRel t)} :
    f ∈ ((caterpillarIso p hp).edgeEquiv e).val ↔ IsCoreEdge p hp f ∧ f.1.val = e.val := by
  rw [caterpillarIso, IsChainLabel.iso_edgeEquiv, deleteDangling_caterpillarDatum,
    Set.mem_ofPred_eq, mem_edgeSet_caterpillarCore]

/-! ### Sanity examples -/

/-- Genus 4, `U U D D`: `A_1` goes to the core vertex over `u_1`. -/
example (hp : 1 ≤ (0 : DyckWord).nest.nest.semilength) :
    catSigma _ hp (A 1) = coreVertex _ hp ⟨.u 1, by decide, by decide⟩ :=
  catSigma_of_isIn _ _ (a := A 1) ⟨by decide, by decide⟩

/-- Degenerate: a name outside the caterpillar goes to the fixed core vertex over `u_1`. -/
example (hp : 1 ≤ (0 : DyckWord).nest.nest.semilength) :
    catSigma _ hp (B 7) = coreVertex _ hp ⟨.u 1, by decide, by decide⟩ :=
  catSigma_of_not_isIn _ _ fun h ↦ absurd h.2 (by decide)

/-- The class of the sheet `0` over the leaf edge at `u_1` is in the chain of the loop `loop 1`
(genus 4, `U U D D`). -/
example (hp : 1 ≤ (0 : DyckWord).nest.nest.semilength) :
    (⟨⟨loop 1, by decide, by decide⟩, Quotient.mk _ 0⟩ :
      Σ t : E(caterpillarTree (2 * (0 : DyckWord).nest.nest.semilength)),
        Quotient ((caterpillarDatum _ hp).edgeRel t)) ∈
      ((caterpillarIso _ hp).edgeEquiv ⟨loop 1, by decide, by decide⟩).val :=
  (mem_caterpillarIso_edgeEquiv _ _ _).mpr ⟨⟨0, mem_insert_self _ _, rfl⟩, rfl⟩

end DV19
