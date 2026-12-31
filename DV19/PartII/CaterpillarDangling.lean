/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.CaterpillarCore

/-!
# The dangling trees of the caterpillar datum (Var26, Prop. 3.10(2), proof)

The proof of Var26, Prop. 3.10(2), builds the morphism `φ_s` from its non-dangling part by
attaching trees at the vertices `B_i`: "`m(B_i) - 2` paths of length 2, mapping them to the
lollipop incident to `B_i`. If `s_i - s_{i-1} = 1`, we attach a copy of the component of `T^CL_g`
to the left of `γ(B_i)`; if `s_i - s_{i-1} = -1`, we attach a copy of the component to the right."

Our `φ_s` is the gluing datum `DV19.caterpillarDatum` of a Dyck word, built from sheets. This file
shows that its dangling trees are the trees of the paper. Here `s_i = p.height i + 1`, `B_i` is
`coreVertex` over `w_i`, and `m(B_i) = #(spineSheets p i)`.

* The dangling edges at `B_i` over an edge `t` of `T` are the classes of the sheets of `B_i` that
  are not in the block of `t` (`DV19.dangling_inc_w_iff`), and their numbers over `bridge i`,
  `path (i - 1)`, `path i` are those of the paper (`DV19.card_danglingSheets_bridge`, `_left`,
  `_right`).
* Such a sheet is glued to nothing over the whole component of `T` beyond `t`, `t` included
  (`DV19.danglingSheet_bridge_eq`, `_left_eq`, `_right_eq`): so the tree attached there is a copy
  of that component, mapped to it by the identity (`DV19.GluingDatum.graph_inc_mk_iff`).
* At `A_i` and at the midpoints of the loops nothing is attached (`DV19.not_dangling_inc_u`,
  `DV19.not_dangling_inc_v`).
-/

@[expose] public section

open Graph Finset

namespace DyckWord

open DyckStep

variable (p : DyckWord) {i j k : ℕ}

/-- A label that is not alive after `i` steps, and not larger than the number of up steps read
until then, is never alive again: up steps push larger labels only. -/
theorem notMem_alive_of_le (hk : k ∉ p.alive i) (hle : k ≤ (p.toList.take i).count U)
    (hij : i ≤ j) : k ∉ p.alive j := by
  induction j, hij using Nat.le_induction with
  | base => exact hk
  | succ j hij ih =>
    rcases lt_or_ge j p.toList.length with hj | hj
    · rcases (p.toList[j]).dichotomy with hU | hD
      · rw [p.alive_succ_of_getElem_eq_U hj hU, Finset.mem_insert, not_or]
        refine ⟨?_, ih⟩
        rw [p.top_of_getElem_eq_U hj hU, p.count_U_take_succ_of_getElem_eq_U hj hU]
        have := (List.take_sublist_take_left (l := p.toList) hij).count_le U
        omega
      · intro h
        exact ih (by rw [p.alive_of_getElem_eq_D hj hD]; exact Finset.mem_insert_of_mem h)
    · rw [p.alive_of_length_le (by omega), ← p.alive_of_length_le hj]
      exact ih

/-- The label pushed at an up step was never alive before it. -/
theorem top_notMem_alive_of_le (hi : i < p.toList.length) (h : p.toList[i] = U) (hj : j ≤ i) :
    p.top i ∉ p.alive j := fun hk ↦ by
  have := p.le_count_U_of_mem_stack (p.mem_alive.mp hk)
  rw [p.top_of_getElem_eq_U hi h, p.count_U_take_succ_of_getElem_eq_U hi h] at this
  have := (List.take_sublist_take_left (l := p.toList) hj).count_le U
  omega

/-- The label popped at a down step is never alive after it. -/
theorem top_notMem_alive_of_lt (hi : i < p.toList.length) (h : p.toList[i] = D) (hj : i < j) :
    p.top i ∉ p.alive j := by
  refine p.notMem_alive_of_le (p.top_notMem_alive_succ_of_getElem_eq_D hi h) ?_ hj
  have hm : p.top i ∈ p.alive i := by
    rw [p.alive_of_getElem_eq_D hi h]
    exact Finset.mem_insert_self _ _
  rw [p.count_U_take_succ_of_getElem_eq_D hi h]
  exact p.le_count_U_of_mem_stack (p.mem_alive.mp hm)

end DyckWord

namespace DV19

open CatEdge CoolsDraisma

/-- In the source of a gluing datum, let the sheet `k` be glued to nothing over the vertex `x` of
`T`. Then the edges at the vertex `{k}` over `x` are the classes of `k` over the edges of `T` at
`x`: near `{k}` the map to `T` is an isomorphism. -/
theorem GluingDatum.graph_inc_mk_iff {α β : Type*} {T : Graph α β} {d : ℕ} (M : GluingDatum T d)
    {x : V(T)} {k : Fin d} (hk : ∀ j, M.vertexRel x k j → j = k)
    {f : Σ t : E(T), Quotient (M.edgeRel t)} :
    M.graph.Inc f ⟨x, Quotient.mk _ k⟩ ↔ T.Inc f.1.val x.val ∧ f.2 = Quotient.mk _ k := by
  rw [M.graph_inc]
  refine and_congr_right fun _ ↦ ⟨fun ⟨j, h₁, h₂⟩ ↦ ?_, fun h ↦ ⟨k, h.symm, rfl⟩⟩
  rw [← h₁, hk j (Setoid.symm' _ (Quotient.exact h₂))]

/-- A sheet outside the block is glued to nothing. -/
theorem eq_of_blockSetoid {d : ℕ} {X : Finset (Fin d)} {k k' : Fin d} (hk : k ∉ X)
    (h : blockSetoid X k k') : k' = k :=
  ((blockSetoid_iff.mp h).resolve_left fun h ↦ hk h.1).symm

variable (p : DyckWord) (hp : 1 ≤ p.semilength) {i j : ℕ} {k k' : Fin (p.semilength + 1)}

/-! ### The dangling edges at `B_i` -/

/-- The block of the sheet `0` over an edge of `T^CL_g`: `P_i` over the bridge edge at `B_i`, `C_i`
over the path edge `h_i`. (Over a leaf edge nothing is glued, but both classes of `P_i` lie in the
core, `DV19.edgeCore`.) -/
def edgeBlock : CatEdge → Finset (Fin (p.semilength + 1))
  | loop i => legSheets p i
  | path i => aliveSheets p i
  | bridge i => legSheets p i

/-- An edge of the source of the caterpillar datum is dangling if and only if it is not in the
core. -/
theorem isDanglingEdge_caterpillarDatum_iff
    {f : Σ t : E(caterpillarTree (2 * p.semilength)),
      Quotient ((caterpillarDatum p hp).edgeRel t)} :
    (caterpillarDatum p hp).graph.IsDanglingEdge f ↔ ¬ IsCoreEdge p hp f := by
  rw [← mem_edgeSet_caterpillarCore, ← deleteDangling_caterpillarDatum,
    edgeSet_deleteDangling]
  simp

/-- The class of the sheet `k` over an edge of `T^CL_g` is in the core if and only if `k` is in
the block over this edge. -/
theorem isCoreEdge_mk_iff {t : E(caterpillarTree (2 * p.semilength))} :
    IsCoreEdge p hp ⟨t, Quotient.mk _ k⟩ ↔ k ∈ edgeBlock p t.val := by
  obtain ⟨t, ht⟩ := t
  constructor
  · rintro ⟨a, ha, h⟩
    rcases t with i | i | i
    · rcases blockSetoid_iff.mp (Quotient.exact h) with ⟨h, -⟩ | rfl
      · exact absurd h (notMem_empty _)
      · exact ha
    · obtain rfl := mem_singleton.mp ha
      rcases blockSetoid_iff.mp (Quotient.exact h) with ⟨-, h⟩ | rfl
      · exact h
      · exact zero_mem_aliveSheets p i
    · obtain rfl := mem_singleton.mp ha
      rcases blockSetoid_iff.mp (Quotient.exact h) with ⟨-, h⟩ | rfl
      · exact h
      · exact mem_insert_self _ _
  · intro hk
    rcases t with i | i | i
    · exact ⟨k, hk, rfl⟩
    · exact ⟨0, mem_singleton_self _, Quotient.sound (blockSetoid_iff.mpr
        (.inl ⟨zero_mem_aliveSheets p i, hk⟩))⟩
    · exact ⟨0, mem_singleton_self _, Quotient.sound (blockSetoid_iff.mpr
        (.inl ⟨mem_insert_self _ _, hk⟩))⟩

/-- Var26, proof of Prop. 3.10(2): the dangling edges at `B_i` are the classes `{k}` of the sheets
`k` of `B_i` that are not in the block over the edge of `T`. -/
theorem dangling_inc_w_iff (hw : (CatTVertex.w i).IsIn (2 * p.semilength))
    {f : Σ t : E(caterpillarTree (2 * p.semilength)),
      Quotient ((caterpillarDatum p hp).edgeRel t)} :
    ((caterpillarDatum p hp).graph.Inc f (coreVertex p hp ⟨.w i, hw⟩) ∧
        (caterpillarDatum p hp).graph.IsDanglingEdge f) ↔
      (caterpillarTree (2 * p.semilength)).Inc f.1.val (.w i) ∧
        ∃ k ∈ spineSheets p i \ edgeBlock p f.1.val, f.2 = Quotient.mk _ k := by
  rw [isDanglingEdge_caterpillarDatum_iff, GluingDatum.graph_inc]
  obtain ⟨t, c⟩ := f
  constructor
  · rintro ⟨⟨ht, k, hkc, hkw⟩, hc⟩
    dsimp only at ht hkc
    subst hkc
    refine ⟨ht, k, mem_sdiff.mpr ⟨?_, fun hk ↦ hc ((isCoreEdge_mk_iff p hp).mpr hk)⟩, rfl⟩
    rcases blockSetoid_iff.mp (Quotient.exact hkw) with ⟨h, -⟩ | rfl
    · exact h
    · exact mem_union_left _ (zero_mem_aliveSheets p _)
  · rintro ⟨ht, k, hk, hkc⟩
    dsimp only at ht hkc
    subst hkc
    obtain ⟨hk₁, hk₂⟩ := mem_sdiff.mp hk
    refine ⟨⟨ht, k, rfl, Quotient.sound (blockSetoid_iff.mpr (.inl ⟨hk₁, ?_⟩))⟩,
      fun h ↦ hk₂ ((isCoreEdge_mk_iff p hp).mp h)⟩
    exact mem_union_left _ (zero_mem_aliveSheets p _)

/-- Different sheets outside the block give different dangling edges. -/
theorem injOn_mk_danglingSheets (t : E(caterpillarTree (2 * p.semilength))) :
    Set.InjOn (Quotient.mk ((caterpillarDatum p hp).edgeRel t)) {k | k ∉ edgeBlock p t.val} := by
  intro a ha b hb hab
  obtain ⟨t, ht⟩ := t
  have h := Quotient.exact hab
  rcases t with i | i | i
  · exact (blockSetoid_iff.mp h).resolve_left fun h ↦ absurd h.1 (notMem_empty _)
  · exact (blockSetoid_iff.mp h).resolve_left fun h ↦ ha h.1
  · exact (blockSetoid_iff.mp h).resolve_left fun h ↦ ha h.1

/-- Var26, proof of Prop. 3.10(2): "we restore balancing at `B_i` by attaching `m(B_i) - 2` paths
of length 2, mapping them to the lollipop incident to `B_i`". -/
theorem card_danglingSheets_bridge (hw : (CatTVertex.w i).IsIn (2 * p.semilength)) :
    #(spineSheets p i \ edgeBlock p (bridge i)) + 2 = #(spineSheets p i) := by
  obtain ⟨h₁, h₂⟩ := hw
  rw [← card_legSheets p (i := i) (by omega) (by omega)]
  exact card_sdiff_add_card_eq_card (legSheets_subset_spineSheets p (by omega))

/-- Var26, proof of Prop. 3.10(2): one tree is attached at `B_i` on the left if
`s_i - s_{i-1} = 1`, none otherwise. -/
theorem card_danglingSheets_left (hw : (CatTVertex.w i).IsIn (2 * p.semilength)) :
    #(spineSheets p i \ edgeBlock p (path (i - 1))) =
      if p.height i = p.height (i - 1) + 1 then 1 else 0 := by
  obtain ⟨h₁, h₂⟩ := hw
  have hsub' : aliveSheets p (i - 1) ⊆ spineSheets p i := subset_union_left
  have hc := card_sdiff_add_card_eq_card hsub'
  have hs := card_aliveSheets_pred_add_card_aliveSheets p (i := i) (by omega) (by omega)
  have hsub : aliveSheets p i ⊆ spineSheets p i := subset_union_right
  have hle := card_le_card hsub
  rw [card_aliveSheets] at hc hle
  rw [card_aliveSheets, card_aliveSheets] at hs
  change #(spineSheets p i \ aliveSheets p (i - 1)) = _
  split_ifs <;> omega

/-- Var26, proof of Prop. 3.10(2): one tree is attached at `B_i` on the right if
`s_i - s_{i-1} = -1`, none otherwise. -/
theorem card_danglingSheets_right (hw : (CatTVertex.w i).IsIn (2 * p.semilength)) :
    #(spineSheets p i \ edgeBlock p (path i)) =
      if p.height (i - 1) = p.height i + 1 then 1 else 0 := by
  obtain ⟨h₁, h₂⟩ := hw
  have hsub' : aliveSheets p i ⊆ spineSheets p i := subset_union_right
  have hc := card_sdiff_add_card_eq_card hsub'
  have hs := card_aliveSheets_pred_add_card_aliveSheets p (i := i) (by omega) (by omega)
  have hsub : aliveSheets p (i - 1) ⊆ spineSheets p i := subset_union_left
  have hle := card_le_card hsub
  rw [card_aliveSheets] at hc hle
  rw [card_aliveSheets, card_aliveSheets] at hs
  change #(spineSheets p i \ aliveSheets p i) = _
  split_ifs <;> omega

/-! ### The attached trees are copies of the components of `T` -/

/-- A sheet of a dangling edge at `B_i` over the bridge edge is glued to nothing over the lollipop
at `B_i`: over `u_i` and `v_i`, over the bridge edge and the leaf edge. So the attached tree is a
path of length 2. -/
theorem danglingSheet_bridge_eq (hk : k ∈ spineSheets p i \ edgeBlock p (bridge i)) :
    (catVertexRel p (.u i) k k' → k' = k) ∧ (catVertexRel p (.v i) k k' → k' = k) ∧
      (catEdgeRel p (bridge i) k k' → k' = k) ∧ (catEdgeRel p (loop i) k k' → k' = k) := by
  have hk' : k ∉ legSheets p i := (mem_sdiff.mp hk).2
  exact ⟨eq_of_blockSetoid hk', eq_of_blockSetoid hk', eq_of_blockSetoid hk',
    eq_of_blockSetoid (notMem_empty _)⟩

/-- The sheet of the dangling edge at `B_i` on the left is glued to nothing over the component of
`T^CL_g` to the left of `w_i`: over `u_j`, `v_j`, `w_j` with `j < i` and all edges between them,
and over `h_{i-1}`. So the attached tree is a copy of that component. -/
theorem danglingSheet_left_eq (hw : (CatTVertex.w i).IsIn (2 * p.semilength))
    (hk : k ∈ spineSheets p i \ edgeBlock p (path (i - 1))) (h₁ : 1 ≤ j) (hj : j < i) :
    (catVertexRel p (.u j) k k' → k' = k) ∧ (catVertexRel p (.v j) k k' → k' = k) ∧
      (catVertexRel p (.w j) k k' → k' = k) ∧ (catEdgeRel p (path j) k k' → k' = k) ∧
      (catEdgeRel p (bridge j) k k' → k' = k) ∧ (catEdgeRel p (loop j) k k' → k' = k) := by
  obtain ⟨h₂, h₃⟩ := hw
  have hlen := p.two_mul_semilength_eq_length
  have ha : ∀ l ≤ i - 1, k ∉ aliveSheets p l := fun l hl ↦ by
    obtain ⟨hk₁, hk₂⟩ := mem_sdiff.mp hk
    change k ∉ aliveSheets p (i - 1) at hk₂
    have hki : k ∈ aliveSheets p i := (mem_union.mp hk₁).resolve_left hk₂
    have hi : i - 1 < p.toList.length := by omega
    have hi' : i - 1 + 1 = i := by omega
    rcases (p.toList[i - 1]).dichotomy with hU | hD
    · have h := aliveSheets_succ_of_getElem_eq_U p hi hU
      rw [hi'] at h
      rw [h, mem_insert] at hki
      rw [hki.resolve_right hk₂, mem_aliveSheets]
      exact p.top_notMem_alive_of_le hi hU hl
    · have h := aliveSheets_of_getElem_eq_D p hi hD
      rw [hi'] at h
      exact absurd (h ▸ mem_insert_of_mem hki) hk₂
  have hs : k ∉ spineSheets p j := notMem_union.mpr ⟨ha _ (by omega), ha _ (by omega)⟩
  have hl : k ∉ legSheets p j := fun h ↦ hs (legSheets_subset_spineSheets p h₁ h)
  exact ⟨eq_of_blockSetoid hl, eq_of_blockSetoid hl, eq_of_blockSetoid hs,
    eq_of_blockSetoid (ha _ (by omega)), eq_of_blockSetoid hl, eq_of_blockSetoid (notMem_empty _)⟩

/-- The sheet of the dangling edge at `B_i` on the right is glued to nothing over the component of
`T^CL_g` to the right of `w_i`: over `u_j`, `v_j`, `w_j` with `j > i` and all edges between them,
and over `h_i` (the edges `h_j` with `j ≥ i`). -/
theorem danglingSheet_right_eq (hw : (CatTVertex.w i).IsIn (2 * p.semilength))
    (hk : k ∈ spineSheets p i \ edgeBlock p (path i)) (hj : i < j) :
    (catVertexRel p (.u j) k k' → k' = k) ∧ (catVertexRel p (.v j) k k' → k' = k) ∧
      (catVertexRel p (.w j) k k' → k' = k) ∧ (catEdgeRel p (path (j - 1)) k k' → k' = k) ∧
      (catEdgeRel p (bridge j) k k' → k' = k) ∧ (catEdgeRel p (loop j) k k' → k' = k) := by
  obtain ⟨h₁, h₃⟩ := hw
  have hlen := p.two_mul_semilength_eq_length
  have ha : ∀ l, i ≤ l → k ∉ aliveSheets p l := fun l hl ↦ by
    obtain ⟨hk₁, hk₂⟩ := mem_sdiff.mp hk
    change k ∉ aliveSheets p i at hk₂
    have hki : k ∈ aliveSheets p (i - 1) := (mem_union.mp hk₁).resolve_right hk₂
    have hi : i - 1 < p.toList.length := by omega
    have hi' : i - 1 + 1 = i := by omega
    rcases (p.toList[i - 1]).dichotomy with hU | hD
    · have h := aliveSheets_succ_of_getElem_eq_U p hi hU
      rw [hi'] at h
      exact absurd (h ▸ mem_insert_of_mem hki) hk₂
    · have h := aliveSheets_of_getElem_eq_D p hi hD
      rw [hi'] at h
      rw [h, mem_insert] at hki
      rw [hki.resolve_right hk₂, mem_aliveSheets]
      exact p.top_notMem_alive_of_lt hi hD (by omega)
  have hs : k ∉ spineSheets p j := notMem_union.mpr ⟨ha _ (by omega), ha _ (by omega)⟩
  have hl : k ∉ legSheets p j := fun h ↦ hs (legSheets_subset_spineSheets p (by omega) h)
  exact ⟨eq_of_blockSetoid hl, eq_of_blockSetoid hl, eq_of_blockSetoid hs,
    eq_of_blockSetoid (ha _ (by omega)), eq_of_blockSetoid hl, eq_of_blockSetoid (notMem_empty _)⟩

/-! ### Nothing is attached at the loops -/

/-- No dangling edge at `A_i`. -/
theorem not_dangling_inc_u (hu : (CatTVertex.u i).IsIn (2 * p.semilength))
    {f : Σ t : E(caterpillarTree (2 * p.semilength)),
      Quotient ((caterpillarDatum p hp).edgeRel t)}
    (hf : (caterpillarDatum p hp).graph.Inc f (coreVertex p hp ⟨.u i, hu⟩)) :
    ¬ (caterpillarDatum p hp).graph.IsDanglingEdge f := by
  obtain ⟨h₁, h₂⟩ := hu
  rw [isDanglingEdge_caterpillarDatum_iff, not_not]
  obtain ⟨ht, k, hkc, hku⟩ := (GluingDatum.graph_inc _).mp hf
  have hk : k ∈ legSheets p i := by
    rcases blockSetoid_iff.mp (Quotient.exact hku) with ⟨h, -⟩ | rfl
    · exact h
    · exact mem_insert_self _ _
  obtain ⟨t, c⟩ := f
  dsimp only at ht hkc
  subst hkc
  rw [isCoreEdge_mk_iff]
  obtain ⟨t, htT⟩ := t
  rcases caterpillarTree_inc_u.mp ht with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩
  · exact hk
  · exact hk
  · change k ∈ aliveSheets p 1
    rwa [aliveSheets_one p hp]
  · change k ∈ aliveSheets p (2 * p.semilength - 1)
    rwa [aliveSheets_two_mul_semilength_sub_one p hp]

/-- No dangling edge at the midpoint of the loop at `A_i`. -/
theorem not_dangling_inc_v (hv : (CatTVertex.v i).IsIn (2 * p.semilength))
    {f : Σ t : E(caterpillarTree (2 * p.semilength)),
      Quotient ((caterpillarDatum p hp).edgeRel t)}
    (hf : (caterpillarDatum p hp).graph.Inc f (coreVertex p hp ⟨.v i, hv⟩)) :
    ¬ (caterpillarDatum p hp).graph.IsDanglingEdge f := by
  obtain ⟨h₁, h₂⟩ := hv
  rw [isDanglingEdge_caterpillarDatum_iff, not_not]
  obtain ⟨ht, k, hkc, hkv⟩ := (GluingDatum.graph_inc _).mp hf
  have hk : k ∈ legSheets p i := by
    rcases blockSetoid_iff.mp (Quotient.exact hkv) with ⟨h, -⟩ | rfl
    · exact h
    · exact mem_insert_self _ _
  obtain ⟨t, c⟩ := f
  dsimp only at ht hkc
  subst hkc
  rw [isCoreEdge_mk_iff]
  obtain ⟨t, htT⟩ := t
  obtain ⟨-, -, rfl⟩ := caterpillarTree_inc_v.mp ht
  exact hk

/-! ### Sanity examples -/

/-- `U D U D` (genus 4, slopes `2, 1, 2`): at `B_2` nothing is
attached over the lollipop and on the left, one tree on the right, a copy of the component of `T`
to the right of `w_2`. -/
example : let p := (0 : DyckWord).nest + (0 : DyckWord).nest
    spineSheets p 2 \ edgeBlock p (bridge 2) = ∅ ∧ spineSheets p 2 \ edgeBlock p (path 1) = ∅ ∧
      spineSheets p 2 \ edgeBlock p (path 2) = {1} := by
  decide

/-- `U U D D` (genus 4, slopes `2, 3, 2`): at `B_2` one path of length 2 is attached over the
lollipop, and one tree on the left. -/
example : let p := (0 : DyckWord).nest.nest
    #(spineSheets p 2 \ edgeBlock p (bridge 2)) = 1 ∧
      #(spineSheets p 2 \ edgeBlock p (path 1)) = 1 ∧
      spineSheets p 2 \ edgeBlock p (path 2) = ∅ := by
  decide

/-- Degenerate: genus 2 (`U D`) has no vertex `B_i`, and nothing is attached at `A_1`. -/
example {f} (hf : (caterpillarDatum (0 : DyckWord).nest (by decide)).graph.Inc f
    (coreVertex _ _ ⟨.u 1, by decide, by decide⟩)) :
    ¬ (caterpillarDatum (0 : DyckWord).nest (by decide)).graph.IsDanglingEdge f :=
  not_dangling_inc_u _ _ _ hf

end DV19
