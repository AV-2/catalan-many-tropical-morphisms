/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.CaterpillarGenus
public import DV19.Background.DanglingCount

/-!
# The non-dangling part of the caterpillar datum (Var26, Prop. 3.10(2))

In the source `G = W/∼` of the gluing datum `caterpillarDatum p hp` of a Dyck word, the *core* is
the class of the sheet `0` over every vertex of `T^CL_g` (`DV19.coreVertex`), with the class of
`0` over every path and bridge edge and the two classes `P_i = {0, top_{i-1}}` over each leaf
edge `loop i` (`DV19.IsCoreEdge`, `DV19.edgeCore`): the subdivided caterpillar of loops,
`γ^CL_g`'s source in Var26, Figure 280. Its vertices over `u_i` and `w_i` are trivalent, those
over the leaves `v_i` divalent (the midpoints of the loops), and it has genus `g`; since `G` has
genus `g` too (`DV19.genus_caterpillarDatum`), the core is `G̃`
(`DV19.deleteDangling_caterpillarDatum`, by `DV19.deleteDangling_eq_of_le`). Everything else, the
singleton classes, is dangling.

## Main definitions

* `DV19.coreVertex`, `DV19.edgeCore`, `DV19.IsCoreEdge`, `DV19.caterpillarCore`.

## Main statements

* `DV19.caterpillarCore_inc_coreVertex`: a core edge is at the core vertex over each of its ends.
* `DV19.degree_caterpillarCore_u`, `_v`, `_w`: valencies `3`, `2`, `3`.
* `DV19.genus_caterpillarCore`: the core has genus `g`.
* `DV19.deleteDangling_caterpillarDatum`: `G̃` is the core.
-/

@[expose] public section

open Graph Finset

namespace DV19

open CatEdge CoolsDraisma

variable (p : DyckWord) (hp : 1 ≤ p.semilength)

/-- The sheets whose classes over an edge of `T^CL_g` lie in the core: `P_i` over the leaf edge
`loop i` (the two halves of the loop at `A_i`), `{0}` over the path and bridge edges. -/
def edgeCore : CatEdge → Finset (Fin (p.semilength + 1))
  | loop i => legSheets p i
  | path _ => {0}
  | bridge _ => {0}

/-- The core vertex over a vertex `x` of `T^CL_g`: the class of the sheet `0` over `x`. -/
def coreVertex (x : V(caterpillarTree (2 * p.semilength))) :
    Σ v : V(caterpillarTree (2 * p.semilength)), Quotient ((caterpillarDatum p hp).vertexRel v) :=
  ⟨x, Quotient.mk _ 0⟩

/-- An edge of `W/∼` is in the core if it is the class of a sheet of `DV19.edgeCore` over its
edge of `T^CL_g`. -/
def IsCoreEdge (f : Σ t : E(caterpillarTree (2 * p.semilength)),
    Quotient ((caterpillarDatum p hp).edgeRel t)) : Prop :=
  ∃ a ∈ edgeCore p f.1.val, Quotient.mk _ a = f.2

/-- Var26, Figure 280 (the source of `γ^CL_g`): the core of the source of the caterpillar datum,
the subgraph on the core vertices and the core edges. -/
def caterpillarCore :
    Graph (Σ v : V(caterpillarTree (2 * p.semilength)),
      Quotient ((caterpillarDatum p hp).vertexRel v))
      (Σ t : E(caterpillarTree (2 * p.semilength)), Quotient ((caterpillarDatum p hp).edgeRel t)) :=
  ((caterpillarDatum p hp).graph.induce (Set.range (coreVertex p hp))).restrict
    {f | IsCoreEdge p hp f}

theorem caterpillarCore_le : caterpillarCore p hp ≤ (caterpillarDatum p hp).graph :=
  restrict_le.trans (induce_le (Set.subset_univ _))

theorem coreVertex_injective : Function.Injective (coreVertex p hp) := fun _ _ h ↦
  (Sigma.mk.inj_iff.mp h).1

/-- Every sheet of `DV19.edgeCore` over an edge `t` is glued to the sheet `0` over each end of
`t`. -/
theorem mk_edgeCore_eq_zero {t : E(caterpillarTree (2 * p.semilength))}
    {x : V(caterpillarTree (2 * p.semilength))}
    (hx : (caterpillarTree (2 * p.semilength)).Inc t.val x.val) {a : Fin (p.semilength + 1)}
    (ha : a ∈ edgeCore p t.val) :
    Quotient.mk ((caterpillarDatum p hp).vertexRel x) a = Quotient.mk _ 0 := by
  obtain ⟨t, ht⟩ := t
  obtain ⟨x, hxT⟩ := x
  rcases t with i | i | i
  · have hx' := (caterpillarTree_inc.mp hx).2
    apply Quotient.sound
    rcases Sym2.mem_iff.mp hx' with rfl | rfl <;>
      exact blockSetoid_iff.mpr (.inl ⟨ha, mem_insert_self _ _⟩)
  · rw [show a = 0 from mem_singleton.mp ha]
  · rw [show a = 0 from mem_singleton.mp ha]

/-- A core edge is incident, in the core, to the core vertex over each end of its edge of `T`. -/
theorem caterpillarCore_inc_coreVertex
    {f : Σ t : E(caterpillarTree (2 * p.semilength)), Quotient ((caterpillarDatum p hp).edgeRel t)}
    {x : V(caterpillarTree (2 * p.semilength))} :
    (caterpillarCore p hp).Inc f (coreVertex p hp x) ↔
      IsCoreEdge p hp f ∧ (caterpillarTree (2 * p.semilength)).Inc f.1.val x.val := by
  constructor
  · rintro ⟨y, hf, hl, -, -⟩
    exact ⟨hf, ⟨_, hl.1⟩⟩
  · rintro ⟨⟨a, ha, hfa⟩, ⟨y, hy⟩⟩
    obtain ⟨t, c⟩ := f
    dsimp only at ha hfa hy
    subst hfa
    have hyV : y ∈ V(caterpillarTree (2 * p.semilength)) := hy.right_mem
    refine ⟨coreVertex p hp ⟨y, hyV⟩, ⟨a, ha, rfl⟩, ⟨hy, a, rfl, ?_, ?_⟩, ⟨x, rfl⟩, ⟨⟨y, hyV⟩, rfl⟩⟩
    · exact mk_edgeCore_eq_zero p hp hy.inc_left ha
    · exact mk_edgeCore_eq_zero p hp (x := ⟨y, hyV⟩) hy.inc_right ha

theorem mem_vertexSet_caterpillarCore
    {y : Σ v : V(caterpillarTree (2 * p.semilength)),
      Quotient ((caterpillarDatum p hp).vertexRel v)} :
    y ∈ V(caterpillarCore p hp) ↔ ∃ x, coreVertex p hp x = y := Iff.rfl

theorem mem_edgeSet_caterpillarCore {f : Σ t : E(caterpillarTree (2 * p.semilength)),
    Quotient ((caterpillarDatum p hp).edgeRel t)} :
    f ∈ E(caterpillarCore p hp) ↔ IsCoreEdge p hp f := by
  constructor
  · intro hf
    obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet hf
    exact h.1
  · intro hf
    obtain ⟨x, y, hx⟩ := exists_isLink_of_mem_edgeSet f.1.prop
    have hxV : x ∈ V(caterpillarTree (2 * p.semilength)) := hx.left_mem
    exact ((caterpillarCore_inc_coreVertex p hp (x := ⟨x, hxV⟩)).mpr ⟨hf, ⟨y, hx⟩⟩).edge_mem

instance : (caterpillarCore p hp).Loopless :=
  ⟨fun e x h ↦ (caterpillarDatum p hp).graph.not_isLoopAt e x
    (IsLink.mono (caterpillarCore_le p hp) h)⟩

/-- Distinct sheets of `DV19.edgeCore` give distinct classes over the edge. -/
theorem injOn_mk_edgeCore (t : E(caterpillarTree (2 * p.semilength))) :
    Set.InjOn (Quotient.mk ((caterpillarDatum p hp).edgeRel t)) ↑(edgeCore p t.val) := by
  obtain ⟨t, ht⟩ := t
  intro a ha b hb hab
  rcases t with i | i | i
  · have h : blockSetoid (∅ : Finset (Fin (p.semilength + 1))) a b := Quotient.exact hab
    rw [blockSetoid_iff] at h
    simpa using h
  · change a ∈ (({0} : Finset (Fin (p.semilength + 1))) : Set _) at ha
    change b ∈ (({0} : Finset (Fin (p.semilength + 1))) : Set _) at hb
    rw [mem_coe, mem_singleton] at ha hb
    rw [ha, hb]
  · change a ∈ (({0} : Finset (Fin (p.semilength + 1))) : Set _) at ha
    change b ∈ (({0} : Finset (Fin (p.semilength + 1))) : Set _) at hb
    rw [mem_coe, mem_singleton] at ha hb
    rw [ha, hb]

open scoped Classical in
/-- The core edges at the core vertex over `x`: the classes of `DV19.edgeCore t` over the edges
`t` at `x`. -/
theorem incidenceSet_caterpillarCore (x : V(caterpillarTree (2 * p.semilength))) :
    (caterpillarCore p hp).incidenceSet (coreVertex p hp x) =
      ↑((univ.filter fun t : E(caterpillarTree (2 * p.semilength)) ↦
        (caterpillarTree (2 * p.semilength)).Inc t.val x.val).sigma fun t ↦
          (edgeCore p t.val).image (Quotient.mk ((caterpillarDatum p hp).edgeRel t))) := by
  ext ⟨t, c⟩
  simp only [incidenceSet, Set.mem_ofPred_eq, caterpillarCore_inc_coreVertex, IsCoreEdge,
    coe_sigma, Set.mem_sigma_iff, coe_filter, mem_univ, true_and, coe_image, Set.mem_image,
    mem_coe]
  tauto

/-- The valency of a core vertex: `Σ_{t ∋ x} |edgeCore t|`. -/
theorem degree_caterpillarCore (x : V(caterpillarTree (2 * p.semilength))) :
    (caterpillarCore p hp).degree (coreVertex p hp x) =
      ∑ᶠ t ∈ (caterpillarTree (2 * p.semilength)).incidenceSet x.val, #(edgeCore p t) := by
  classical
  rw [degree_eq_incidenceCount, incidenceCount_def, incidenceSet_caterpillarCore,
    Set.ncard_coe_finset, card_sigma]
  rw [sum_congr rfl fun t _ ↦ card_image_of_injOn (injOn_mk_edgeCore p hp t)]
  rw [← finsum_cond_eq_sum_of_cond_iff (fun t : E(caterpillarTree (2 * p.semilength)) ↦
    #(edgeCore p t.val)) (p := fun t ↦ (caterpillarTree (2 * p.semilength)).Inc t.val x.val)
    (by simp)]
  exact finsum_coe_cond_eq (s := E(caterpillarTree (2 * p.semilength)))
    (p := fun t ↦ (caterpillarTree (2 * p.semilength)).Inc t x.val) (fun t ↦ #(edgeCore p t))
    fun _ h ↦ Inc.edge_mem h

theorem card_edgeCore_bridgeAt (i : ℕ) : #(edgeCore p (bridgeAt (2 * p.semilength) i)) = 1 := by
  unfold bridgeAt
  split_ifs <;> rfl

/-- The core vertex over `u_i` is trivalent: the two halves of the loop and the bridge. -/
theorem degree_caterpillarCore_u {i : ℕ} (h₁ : 1 ≤ i) (h₂ : i ≤ 2 * p.semilength)
    (hx : CatTVertex.u i ∈ V(caterpillarTree (2 * p.semilength))) :
    (caterpillarCore p hp).degree (coreVertex p hp ⟨.u i, hx⟩) = 3 := by
  rw [degree_caterpillarCore, caterpillarTree_incidenceSet_u (by omega) h₁ h₂,
    finsum_mem_pair (by unfold bridgeAt; split_ifs <;> simp), card_edgeCore_bridgeAt]
  change #(legSheets p i) + 1 = 3
  rw [card_legSheets p h₁ h₂]

/-- The core vertex over the leaf `v_i` is divalent: the two halves of the loop at `A_i`. -/
theorem degree_caterpillarCore_v {i : ℕ} (h₁ : 1 ≤ i) (h₂ : i ≤ 2 * p.semilength)
    (hx : CatTVertex.v i ∈ V(caterpillarTree (2 * p.semilength))) :
    (caterpillarCore p hp).degree (coreVertex p hp ⟨.v i, hx⟩) = 2 := by
  rw [degree_caterpillarCore, caterpillarTree_incidenceSet_v h₁ h₂, finsum_mem_singleton]
  exact card_legSheets p h₁ h₂

/-- The core vertex over `w_i` is trivalent: the two path edges and the bridge. -/
theorem degree_caterpillarCore_w {i : ℕ} (h₁ : 2 ≤ i) (h₂ : i + 1 ≤ 2 * p.semilength)
    (hx : CatTVertex.w i ∈ V(caterpillarTree (2 * p.semilength))) :
    (caterpillarCore p hp).degree (coreVertex p hp ⟨.w i, hx⟩) = 3 := by
  rw [degree_caterpillarCore, caterpillarTree_incidenceSet_w h₁ h₂,
    finsum_mem_insert _ (by simp; omega) (Set.toFinite _), finsum_mem_pair (by simp)]
  rfl

/-- Every core vertex has valency at least `2`. -/
theorem two_le_degree_caterpillarCore (x : V(caterpillarTree (2 * p.semilength))) :
    2 ≤ (caterpillarCore p hp).degree (coreVertex p hp x) := by
  obtain ⟨x, hx⟩ := x
  rcases x with i | i | i
  · rw [degree_caterpillarCore_u p hp hx.1 hx.2]
    omega
  · rw [degree_caterpillarCore_v p hp hx.1 hx.2]
  · rw [degree_caterpillarCore_w p hp hx.1 hx.2]
    omega

open scoped Classical in
/-- The core edges, as a finite set: the classes of `DV19.edgeCore t` over all edges `t`. -/
theorem edgeSet_caterpillarCore :
    E(caterpillarCore p hp) = ↑((univ : Finset E(caterpillarTree (2 * p.semilength))).sigma
      fun t ↦ (edgeCore p t.val).image (Quotient.mk ((caterpillarDatum p hp).edgeRel t))) := by
  ext ⟨t, c⟩
  simp only [mem_edgeSet_caterpillarCore, IsCoreEdge, coe_sigma, Set.mem_sigma_iff, coe_univ,
    Set.mem_univ, true_and, coe_image, Set.mem_image, mem_coe]

/-- The core has genus `g`: `4g - 3` edges (two over each leaf edge) and `3g - 2` vertices. -/
theorem genus_caterpillarCore : (caterpillarCore p hp).genus = 2 * p.semilength := by
  classical
  have hV : V(caterpillarCore p hp).ncard = 3 * (2 * p.semilength) - 2 := by
    change (Set.range (coreVertex p hp)).ncard = _
    rw [Set.ncard_range_of_injective (coreVertex_injective p hp), Nat.card_coe_set_eq,
      caterpillarTree_ncard_vertexSet (by omega)]
  have hE : E(caterpillarCore p hp).ncard = 4 * (2 * p.semilength) - 3 := by
    rw [edgeSet_caterpillarCore, Set.ncard_coe_finset, card_sigma]
    rw [sum_congr rfl fun t _ ↦ card_image_of_injOn (injOn_mk_edgeCore p hp t)]
    rw [sum_edgeSet_caterpillarTree (fun e ↦ #(edgeCore p e))]
    simp only [edgeCore, card_singleton]
    rw [sum_congr rfl fun j hj ↦ card_legSheets p (i := j + 1) (by omega)
      (by rw [mem_range] at hj; omega)]
    simp only [sum_const, card_range, smul_eq_mul, mul_one]
    omega
  rw [genus_def, hV, hE]
  omega

/-- Var26, proof of Lemma 3.9 and Figure 280: the non-dangling part `G̃` of the source of the
caterpillar datum is the core. -/
theorem deleteDangling_caterpillarDatum :
    (caterpillarDatum p hp).graph.deleteDangling = caterpillarCore p hp := by
  have hg := genus_caterpillarDatum p hp
  refine deleteDangling_eq_of_le (caterpillarDatum p hp).connected_graph (by omega)
    (caterpillarCore_le p hp) ⟨_, ⟨⟨.u 1, le_rfl, by omega⟩, rfl⟩⟩ ?_
    ((genus_caterpillarCore p hp).trans hg.symm)
  rintro _ ⟨x, rfl⟩
  exact two_le_degree_caterpillarCore p hp x

/-! ### Sanity examples -/

/-- Genus 4, `U U D D`: the core vertex over `w_2` is trivalent. -/
example : (caterpillarCore (0 : DyckWord).nest.nest (by decide)).degree
    (coreVertex _ _ ⟨.w 2, by decide, by decide⟩) = 3 :=
  degree_caterpillarCore_w _ _ le_rfl (by decide) _

/-- Degenerate: genus 2 (`U D`, the dumbbell): `G̃` is the core, of genus 2. -/
example : (caterpillarCore (0 : DyckWord).nest (by decide)).genus = 2 :=
  genus_caterpillarCore _ _

/-- The two edges over the leaf edge at `A_1` are distinct core edges. -/
example : #(edgeCore (0 : DyckWord).nest.nest (loop 1)) = 2 :=
  card_legSheets _ le_rfl (by decide)

end DV19
