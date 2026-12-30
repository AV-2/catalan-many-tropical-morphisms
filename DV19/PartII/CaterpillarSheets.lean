/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.CaterpillarTree
public import DV19.ForMathlib.Combinatorics.DyckStack
public import DV19.CoolsDraisma.CycleMap
public import DV19.ForMathlib.Finsum

/-!
# The gluing datum over the caterpillar of loops of a Dyck word (Var26, Prop. 3.10(2))

Var26, Prop. 3.10(2) (L850, proof L857): every slope sequence `s` of genus `g = 2n` is the slope
sequence of a full-dimensional morphism over the caterpillar of loops. This file builds its
gluing datum (DV19, Def. 37) over the tree `T^CL_g` (`DV19.caterpillarTree`), from the Dyck word
`p` of semilength `n` with `s_i = p.height i + 1` (`DV19.IsSlopeSeq.existsUnique_dyckWord`).

The `n + 1` sheets are the labels of the stack of `p` (`DyckWord.stack`). Over the path edge `h_i`
the sheets alive after `i` steps, `C_i` (`DV19.aliveSheets`), are glued into one class, of size
`s_i`; over `w_i` the sheets `K_i = C_{i-1} ∪ C_i` (`DV19.spineSheets`); over the leaf edge
`u_i v_i` nothing; over `u_i`, `v_i` and the bridge `u_i w_i` the two sheets `P_i = {0, top_{i-1}}`
(`DV19.legSheets`), where `top_{i-1}` is the label pushed or popped at step `i - 1`
(`DyckWord.top`). Every other class is a singleton. All relations have one block
(`DV19.CoolsDraisma.blockSetoid`).

The paper builds `φ_s` from the shape of its non-dangling part and dangling trees (L857); the spine
side with the smaller slope gets a copy of the whole branch of `T`. Here the dangling trees are the
singleton classes and need no description.

## Main definitions

* `DV19.aliveSheets`, `DV19.topSheet`, `DV19.legSheets`, `DV19.spineSheets`: the blocks.
* `DV19.caterpillarDatum p hp : GluingDatum (caterpillarTree (2 * p.semilength))
  (p.semilength + 1)`.

## Main statements

* `DV19.ncard_image_mk_blockSetoid`: inside a block `Y ⊇ X`, the one-block relation of `X` has
  `|Y| - |X| + 1` classes.
* `DV19.eqvGen_gluingStep_of_walk`: a sheet is connected to itself along a walk of the tree.
* `DV19.catEdgeRel_le`: refinement; Riemann–Hurwitz is the field `rh` of `caterpillarDatum`, with
  equality over `w_i`: `Σ k_t - 2 = |K_i|`.
-/

@[expose] public section

open Graph Finset

namespace DV19

open CatVertex CatEdge CoolsDraisma

/-! ### Classes of a one-block relation -/

section Block

variable {d : ℕ} {X Y : Finset (Fin d)}

/-- Inside a block `Y ⊇ X`, the relation with the single block `X` (`blockSetoid X`) has the class
`X` and the singletons of `Y \ X`: `|Y| - |X| + 1` classes when `X` is non-empty. -/
theorem ncard_image_mk_blockSetoid (hXY : X ⊆ Y) (hX : X.Nonempty) :
    (Quotient.mk (blockSetoid X) '' (Y : Set (Fin d))).ncard + #X = #Y + 1 := by
  obtain ⟨x, hx⟩ := hX
  have himage : Quotient.mk (blockSetoid X) '' (Y : Set (Fin d)) =
      Quotient.mk (blockSetoid X) '' ↑(insert x (Y \ X)) := by
    ext c
    simp only [Set.mem_image, mem_coe, mem_insert, mem_sdiff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      by_cases hyX : y ∈ X
      · exact ⟨x, .inl rfl, Quotient.sound (blockSetoid_iff.mpr (.inl ⟨hx, hyX⟩))⟩
      · exact ⟨y, .inr ⟨hy, hyX⟩, rfl⟩
    · rintro ⟨y, rfl | hy, rfl⟩
      · exact ⟨y, hXY hx, rfl⟩
      · exact ⟨y, hy.1, rfl⟩
  have hinj : Set.InjOn (Quotient.mk (blockSetoid X)) ↑(insert x (Y \ X)) := by
    intro a ha b hb hab
    simp only [coe_insert, Set.mem_insert_iff, mem_coe, mem_sdiff] at ha hb
    rcases blockSetoid_iff.mp (Quotient.exact hab) with ⟨haX, hbX⟩ | h
    · rcases ha with rfl | ha
      · rcases hb with rfl | hb
        · rfl
        · exact absurd hbX hb.2
      · exact absurd haX ha.2
    · exact h
  rw [himage, hinj.ncard_image, Set.ncard_coe_finset, card_insert_of_notMem (by simp [hx])]
  have := card_sdiff_add_card_eq_card hXY
  omega

end Block

/-! ### Connectedness along the tree -/

/-- A sheet `k` over a vertex `a` of `T` is connected, in the connectedness condition of DV19,
Def. 37, to the sheet `k` over every vertex `b` joined to `a` by a walk of `T`. -/
theorem eqvGen_gluingStep_of_walk {α β : Type*} {T : Graph α β} {d : ℕ}
    {vr : V(T) → Setoid (Fin d)} {er : E(T) → Setoid (Fin d)} {a b : α} (w : T.Walk a b)
    (k : Fin d) : ∀ (ha : a ∈ V(T)) (hb : b ∈ V(T)),
      Relation.EqvGen (GluingStep T vr er) (.inl ⟨a, ha⟩, k) (.inl ⟨b, hb⟩, k) := by
  induction w with
  | nil => exact fun _ _ ↦ .refl _
  | @cons x y z e h w ih =>
    intro ha hb
    have s₁ : GluingStep T vr er (.inl ⟨x, ha⟩, k) (.inr ⟨e, h.edge_mem⟩, k) := ⟨h.inc_left, rfl⟩
    have s₂ : GluingStep T vr er (.inr ⟨e, h.edge_mem⟩, k) (.inl ⟨y, h.right_mem⟩, k) :=
      ⟨h.inc_right, rfl⟩
    exact .trans _ _ _ (.rel _ _ s₁) (.trans _ _ _ (.rel _ _ s₂) (ih h.right_mem hb))

/-! ### The blocks of a Dyck word -/

variable (p : DyckWord) {i : ℕ}

/-- Var26, Prop. 3.10(2): the labels alive after `i` steps of `p` (`DyckWord.alive`), as sheets
`Fin (p.semilength + 1)`: the block `C_i` glued over the path edge `h_i`, of size `s_i = p.height
i + 1`. -/
def aliveSheets (i : ℕ) : Finset (Fin (p.semilength + 1)) :=
  (p.alive i).attachFin fun _ hk ↦ Nat.lt_succ_of_le (p.le_semilength_of_mem_alive hk)

variable {p}

theorem mem_aliveSheets {k : Fin (p.semilength + 1)} : k ∈ aliveSheets p i ↔ k.val ∈ p.alive i :=
  mem_attachFin _

variable (p)

theorem card_aliveSheets (i : ℕ) : #(aliveSheets p i) = p.height i + 1 := by
  rw [aliveSheets, card_attachFin, DyckWord.card_alive]

theorem zero_mem_aliveSheets (i : ℕ) : 0 ∈ aliveSheets p i :=
  mem_aliveSheets.mpr (p.zero_mem_alive i)

/-- The label pushed or popped at step `i` of `p` (`DyckWord.top`), as a sheet. -/
def topSheet (i : ℕ) : Fin (p.semilength + 1) :=
  ⟨p.top i, Nat.lt_succ_of_le (p.top_le_semilength i)⟩

theorem topSheet_ne_zero (hi : i < p.toList.length) : topSheet p i ≠ 0 := fun h ↦
  p.top_ne_zero hi (by simpa [topSheet, Fin.ext_iff] using h)

theorem aliveSheets_succ_of_getElem_eq_U (hi : i < p.toList.length)
    (h : p.toList[i] = DyckStep.U) :
    aliveSheets p (i + 1) = insert (topSheet p i) (aliveSheets p i) := by
  ext k
  simp only [mem_aliveSheets, p.alive_succ_of_getElem_eq_U hi h, mem_insert, Fin.ext_iff]
  exact Iff.rfl

theorem topSheet_notMem_aliveSheets_of_getElem_eq_U (hi : i < p.toList.length)
    (h : p.toList[i] = DyckStep.U) : topSheet p i ∉ aliveSheets p i := fun hk ↦
  p.top_notMem_alive_of_getElem_eq_U hi h (mem_aliveSheets.mp hk)

theorem aliveSheets_of_getElem_eq_D (hi : i < p.toList.length) (h : p.toList[i] = DyckStep.D) :
    aliveSheets p i = insert (topSheet p i) (aliveSheets p (i + 1)) := by
  ext k
  simp only [mem_aliveSheets, p.alive_of_getElem_eq_D hi h, mem_insert, Fin.ext_iff]
  exact Iff.rfl

theorem topSheet_notMem_aliveSheets_succ_of_getElem_eq_D (hi : i < p.toList.length)
    (h : p.toList[i] = DyckStep.D) : topSheet p i ∉ aliveSheets p (i + 1) := fun hk ↦
  p.top_notMem_alive_succ_of_getElem_eq_D hi h (mem_aliveSheets.mp hk)

/-- The block `P_i = {0, top_{i-1}}` glued over `u_i`, `v_i` and the bridge `u_i w_i`. -/
def legSheets (i : ℕ) : Finset (Fin (p.semilength + 1)) := {0, topSheet p (i - 1)}

/-- The block `K_i = C_{i-1} ∪ C_i` glued over `w_i`. -/
def spineSheets (i : ℕ) : Finset (Fin (p.semilength + 1)) := aliveSheets p (i - 1) ∪ aliveSheets p i

theorem card_legSheets (h₁ : 1 ≤ i) (h₂ : i ≤ 2 * p.semilength) : #(legSheets p i) = 2 :=
  card_pair_eq_two_iff.mpr (topSheet_ne_zero p (by
    have := p.two_mul_semilength_eq_length
    omega)).symm

theorem legSheets_subset_spineSheets (h₁ : 1 ≤ i) : legSheets p i ⊆ spineSheets p i := by
  intro k hk
  rcases mem_insert.mp hk with rfl | hk
  · exact mem_union_left _ (zero_mem_aliveSheets p _)
  · rw [mem_singleton] at hk
    subst hk
    rcases p.top_mem_alive_or (i - 1) with h | h
    · exact mem_union_left _ (mem_aliveSheets.mpr h)
    · rw [show i - 1 + 1 = i by omega] at h
      exact mem_union_right _ (mem_aliveSheets.mpr h)

theorem aliveSheets_one (hp : 1 ≤ p.semilength) : aliveSheets p 1 = legSheets p 1 := by
  ext k
  simp only [mem_aliveSheets, p.alive_one hp, legSheets, mem_insert, mem_singleton, Fin.ext_iff,
    Fin.val_zero, Nat.sub_self]
  exact or_comm

theorem aliveSheets_two_mul_semilength_sub_one (hp : 1 ≤ p.semilength) :
    aliveSheets p (2 * p.semilength - 1) = legSheets p (2 * p.semilength) := by
  ext k
  simp only [mem_aliveSheets, p.alive_two_mul_semilength_sub_one hp, legSheets, mem_insert,
    mem_singleton, Fin.ext_iff, Fin.val_zero]
  exact or_comm

/-- The step `i - 1` pushes or pops one label, so `|C_{i-1}| + |C_i| + 1 = 2 |K_i|`: the slopes
`s_{i-1}`, `s_i` differ by one and `|K_i| = max(s_{i-1}, s_i)` (Var26, proof of Prop. 3.10:
`s_{i-1} + s_i = 2 m(B_i) - 1`). -/
theorem card_aliveSheets_pred_add_card_aliveSheets (h₁ : 1 ≤ i) (h₂ : i ≤ 2 * p.semilength) :
    #(aliveSheets p (i - 1)) + #(aliveSheets p i) + 1 = 2 * #(spineSheets p i) := by
  have hlen := p.two_mul_semilength_eq_length
  have hi : i - 1 < p.toList.length := by omega
  have hi' : i - 1 + 1 = i := by omega
  rcases (p.toList[i - 1]).dichotomy with hU | hD
  · have h := aliveSheets_succ_of_getElem_eq_U p hi hU
    have hn := topSheet_notMem_aliveSheets_of_getElem_eq_U p hi hU
    rw [hi'] at h
    rw [spineSheets, h, union_eq_right.mpr (subset_insert _ _), card_insert_of_notMem hn]
    omega
  · have h := aliveSheets_of_getElem_eq_D p hi hD
    have hn := topSheet_notMem_aliveSheets_succ_of_getElem_eq_D p hi hD
    rw [hi'] at h hn
    rw [spineSheets, h, union_eq_left.mpr (subset_insert _ _), card_insert_of_notMem hn]
    omega

/-! ### The gluing relations -/

/-- The gluing relation over a vertex of `T^CL_g`: the block `P_i` over `u_i` and `v_i`, the block
`K_i` over `w_i`. -/
def catVertexRel : CatTVertex → Setoid (Fin (p.semilength + 1))
  | .u i => blockSetoid (legSheets p i)
  | .v i => blockSetoid (legSheets p i)
  | .w i => blockSetoid (spineSheets p i)

/-- The gluing relation over an edge of `T^CL_g`: nothing over the leaf edges, the block `C_i` over
the path edge `h_i`, the block `P_i` over the bridge edge `u_i w_i`. -/
def catEdgeRel : CatEdge → Setoid (Fin (p.semilength + 1))
  | loop _ => blockSetoid ∅
  | path i => blockSetoid (aliveSheets p i)
  | bridge i => blockSetoid (legSheets p i)

/-- Refinement (DV19, Def. 37): the relation over an edge of `T^CL_g` refines the relations over
its ends. -/
theorem catEdgeRel_le (hp : 1 ≤ p.semilength) {e : CatEdge} {x : CatTVertex}
    (he : e.IsIn (2 * p.semilength)) (hx : x ∈ e.treeEnds (2 * p.semilength)) :
    catEdgeRel p e ≤ catVertexRel p x := by
  rcases e with j | j | j <;> rcases Sym2.mem_iff.mp hx with rfl | rfl
  · exact blockSetoid_mono (empty_subset _)
  · exact blockSetoid_mono (empty_subset _)
  · obtain ⟨h₁, h₂⟩ := he
    unfold spine
    split_ifs with h
    · rw [show j = 1 by omega]
      exact blockSetoid_mono (aliveSheets_one p hp).le
    · exact blockSetoid_mono subset_union_right
  · obtain ⟨h₁, h₂⟩ := he
    unfold spine
    split_ifs with h
    · refine blockSetoid_mono ?_
      rw [show j + 1 = 2 * p.semilength by omega, ← aliveSheets_two_mul_semilength_sub_one p hp,
        show 2 * p.semilength - 1 = j by omega]
    · refine blockSetoid_mono ?_
      rw [spineSheets, Nat.add_sub_cancel]
      exact subset_union_left
  · exact le_rfl
  · exact blockSetoid_mono (legSheets_subset_spineSheets p (by obtain ⟨h₁, -⟩ := he; omega))

/-- Var26, Prop. 3.10(2): the gluing datum of the Dyck word `p` over the tree `T^CL_g`, `g = 2 ·
p.semilength`, with `p.semilength + 1` sheets: the blocks `C_i` over the path edges, `K_i` over
`w_i`, `P_i` over `u_i`, `v_i` and the bridge edges, singletons elsewhere. -/
def caterpillarDatum (hp : 1 ≤ p.semilength) :
    GluingDatum (caterpillarTree (2 * p.semilength)) (p.semilength + 1) where
  vertexRel x := catVertexRel p x.val
  edgeRel t := catEdgeRel p t.val
  isTree := isTree_caterpillarTree (by omega)
  finite_vertexSet := Set.toFinite _
  finite_edgeSet := Set.toFinite _
  pos := Nat.succ_pos _
  refinement x t h := catEdgeRel_le p hp t.prop (caterpillarTree_inc.mp h).2
  connectedness := by
    let T := caterpillarTree (2 * p.semilength)
    let step := GluingStep T (fun x ↦ catVertexRel p x.val) (fun t ↦ catEdgeRel p t.val)
    have hT : T.Connected := caterpillarTree_connected (by omega)
    have hwalk : ∀ (x y : V(T)) k, Relation.EqvGen step (.inl x, k) (.inl y, k) := fun x y k ↦ by
      exact (hT.reachable x.prop y.prop).elim fun w ↦ eqvGen_gluingStep_of_walk w k x.prop y.prop
    let r : V(T) := ⟨.u 1, le_rfl, by omega⟩
    have hsheet : ∀ k, Relation.EqvGen step (.inl r, k) (.inl r, 0) := fun k ↦ by
      obtain ⟨i, h₁, h₂, hk⟩ := p.exists_mem_alive hp (Nat.lt_succ_iff.mp k.isLt)
      have hlen := p.two_mul_semilength_eq_length
      have he : path i ∈ E(T) := ⟨h₁, by omega⟩
      have hy : T.Inc (path i) (spine (2 * p.semilength) i).toTree := ⟨_, he, rfl⟩
      let y : V(T) := ⟨_, hy.vertex_mem⟩
      have s₁ : step (.inl y, k) (.inr ⟨_, he⟩, k) := ⟨hy, rfl⟩
      have s₂ : step (.inr ⟨_, he⟩, k) (.inr ⟨_, he⟩, 0) :=
        ⟨rfl, blockSetoid_iff.mpr (.inl ⟨mem_aliveSheets.mpr hk, zero_mem_aliveSheets p i⟩)⟩
      have s₃ : step (.inr ⟨_, he⟩, 0) (.inl y, 0) := ⟨hy, rfl⟩
      exact (hwalk r y k).trans _ _ _ (.trans _ _ _ (.rel _ _ s₁)
        (.trans _ _ _ (.rel _ _ s₂) (.trans _ _ _ (.rel _ _ s₃) (hwalk y r 0))))
    have key : ∀ q, Relation.EqvGen step q (.inl r, 0) := by
      rintro ⟨x | t, k⟩
      · exact (hwalk x r k).trans _ _ _ (hsheet k)
      · obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet t.prop
        have s : step (.inr t, k) (.inl ⟨a, hab.left_mem⟩, k) := ⟨hab.inc_left, rfl⟩
        exact (Relation.EqvGen.rel _ _ s).trans _ _ _ ((hwalk _ r k).trans _ _ _ (hsheet k))
    exact fun q q' ↦ (key q).trans _ _ _ ((key q') |>.symm _ _)
  rh x j := by
    obtain ⟨x, hx⟩ := x
    have hlen := p.two_mul_semilength_eq_length
    set g := 2 * p.semilength with hg
    change ((∑ᶠ (t : E(caterpillarTree g)) (_ : (caterpillarTree g).Inc t.val x),
        (Quotient.mk (catEdgeRel p t.val) '' {k | catVertexRel p x j k}).ncard : ℕ) : ℤ) - 2 ≥
      ({k | catVertexRel p x j k}.ncard : ℤ) * (((caterpillarTree g).degree x : ℤ) - 2)
    set A : Set (Fin (p.semilength + 1)) := {k | catVertexRel p x j k} with hA
    have hk : ∀ b, 1 ≤ (Quotient.mk (catEdgeRel p b) '' A).ncard := fun b ↦
      Nat.one_le_iff_ne_zero.mpr (Set.ncard_pos (Set.toFinite _) |>.mpr
        ⟨_, Set.mem_image_of_mem _ (Setoid.refl' _ j)⟩).ne'
    have hA₁ : 1 ≤ A.ncard := Nat.one_le_iff_ne_zero.mpr
      (Set.ncard_pos (Set.toFinite _) |>.mpr ⟨j, Setoid.refl' _ j⟩).ne'
    rw [finsum_coe_cond_eq (s := E(caterpillarTree g)) (p := fun b ↦ (caterpillarTree g).Inc b x)
      (fun b ↦ (Quotient.mk (catEdgeRel p b) '' A).ncard) fun _ h ↦ h.edge_mem]
    change ((∑ᶠ b ∈ (caterpillarTree g).incidenceSet x,
      (Quotient.mk (catEdgeRel p b) '' A).ncard : ℕ) : ℤ) - 2 ≥ _
    rcases x with i | i | i
    · -- `u_i`: valency 2, two edges
      obtain ⟨h₁, h₂⟩ := hx
      rw [caterpillarTree_incidenceSet_u (by omega) h₁ h₂,
        finsum_mem_pair (by unfold bridgeAt; split_ifs <;> simp),
        caterpillarTree_degree_u (by omega) h₁ h₂]
      have := hk (loop i)
      have := hk (bridgeAt g i)
      push_cast
      linarith
    · -- `v_i`: a leaf
      obtain ⟨h₁, h₂⟩ := hx
      rw [caterpillarTree_incidenceSet_v h₁ h₂, finsum_mem_singleton,
        caterpillarTree_degree_v h₁ h₂]
      have := hk (loop i)
      push_cast
      linarith
    · -- `w_i`: valency 3; equality on the block `K_i`
      obtain ⟨h₁, h₂⟩ := hx
      rw [caterpillarTree_incidenceSet_w h₁ h₂,
        finsum_mem_insert _ (by simp; omega) (Set.toFinite _), finsum_mem_pair (by simp),
        caterpillarTree_degree_w h₁ h₂]
      by_cases hj : j ∈ spineSheets p i
      · have hAK : A = ↑(spineSheets p i) := setOf_blockSetoid_of_mem hj
        rw [hAK, Set.ncard_coe_finset]
        have e₁ := ncard_image_mk_blockSetoid (Y := spineSheets p i) subset_union_left
          ⟨0, zero_mem_aliveSheets p (i - 1)⟩
        have e₂ := ncard_image_mk_blockSetoid (Y := spineSheets p i) subset_union_right
          ⟨0, zero_mem_aliveSheets p i⟩
        have e₃ := ncard_image_mk_blockSetoid (legSheets_subset_spineSheets p (i := i) (by omega))
          ⟨0, mem_insert_self _ _⟩
        rw [card_legSheets p (i := i) (by omega) (by omega)] at e₃
        have hsum := card_aliveSheets_pred_add_card_aliveSheets p (i := i) (by omega) (by omega)
        simp only [catEdgeRel] at e₁ e₂ e₃ ⊢
        push_cast
        omega
      · have hAj : A = {j} := setOf_blockSetoid_of_notMem hj
        have := hk (path (i - 1))
        have := hk (path i)
        have := hk (bridge i)
        rw [show A.ncard = 1 by rw [hAj, Set.ncard_singleton]]
        push_cast
        omega

/-! ### Sanity examples -/

/-- `U U D D` (`0.nest.nest`, genus 4, slopes `2, 3, 2`): all three sheets are glued over `w_2`. -/
example : spineSheets (0 : DyckWord).nest.nest 2 = univ := by decide

/-- `U D U D` (genus 4, slopes `2, 1, 2`): over `h_2` only the sheet `0` is in a block, and the
legs at `u_2` glue `0` to the popped sheet `1`. -/
example : aliveSheets ((0 : DyckWord).nest + (0 : DyckWord).nest) 2 = {0} ∧
    legSheets ((0 : DyckWord).nest + (0 : DyckWord).nest) 2 = {0, 1} := by
  decide

/-- Degenerate: over a leaf edge every class is a singleton. -/
example : ¬ catEdgeRel (0 : DyckWord).nest.nest (loop 1) 0 1 := by
  change ¬ blockSetoid ∅ _ _
  rw [blockSetoid_iff]
  decide

end DV19
