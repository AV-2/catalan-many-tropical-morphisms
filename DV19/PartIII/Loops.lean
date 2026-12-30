/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Deformation.LoopBridge
public import DV19.Deformation.Limit
public import DV19.PartIII.FullRank
public import DV19.PartII.RowDen
public import DV19.PartII.Rigidity

/-!
# Loops, leaf edges and the edges that lower the genus

In a full-dimensional `M`:
1. every loop of `H(M)` lies over a single edge of the base tree, and that edge is a leaf edge;
2. contracting an edge `t` of the tree lowers the genus exactly when `t` is a leaf edge with a loop
   of `H(M)` over it;
3. the vertex of `H(M)` carrying a loop lies over a divalent vertex of the tree, and the bridge at
   the loop has index 2 on its edge of `G` at that vertex.

The proofs go through the tools of DV19,
Lemma 79 (Deformation/LoopBridge):
* (1): cut parity (a loop of `H` crosses each edge of the tree an even number of times) and
  pass-once (Lemma 60) put each edge of the loop over an edge at a leaf
  (`DV19.DTMorphism.exists_leaf_inc_of_isLoopAt`); the loop passes above at most one leaf
  (Remark 51), so all its edges lie over the edge at that leaf.
* (2): the genus drops exactly when a cycle of `H` lies above `t` (Remark 80); two edges of `H`
  wholly above `t` would have proportional rows (
  `DV19.GluingDatum.IsFD.eq_of_subset_edgesAbove`), so the cycle is a loop, and (1) makes `t` a
  leaf edge.
* (4): the vertex `A` of a loop is in case (r1-nd3) of Prop. 57 (in case (r0-nd3) the two edges
  of the loop at `A` would have distinct images), so `φ(A)` is divalent; the two edges of the loop
  at `A` lie over the leaf edge and have index 1 (Remark 51), and `|e₁| + |e₂| = |A| = |e₃|`
  gives the bridge's edge `e₃` index 2.

## Main statements

* `DV19.GluingDatum.IsFD.exists_leafEdge_of_isLoopAt`.
* `DV19.GluingDatum.IsFD.genus_lt_iff`.
* `DV19.GluingDatum.IsFD.degree_eq_two_of_isLoopAt`.
* `DV19.GluingDatum.IsFD.edgeIndex_eq_two_of_loop_bridge`.
* `DV19.GluingDatum.not_isFD_of_isLoopAt_of_ne`, `.not_isFD_of_isLoopAt_of_not_leaf`
  and `.not_isFD_of_loop_bridge`: the same facts read as obstructions.
-/

@[expose] public section

open Graph

namespace DV19

namespace DTMorphism

variable {α β α' β' : Type*} {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless]
  {φ : DTMorphism G T}

open Finset in
/-- Local form of `DV19.DTMorphism.exists_leaf_inc_of_isLoopAt`: change-minimal only at the leaves
above which the loop passes and at their neighbours, with dangling-no-glue and no-return. -/
theorem exists_leaf_inc_of_isLoopAt_of_isChangeMinimalAt [Finite V(G)] [Finite E(G)] [Fintype E(T)]
    (hG : G.Connected) (hT : T.IsTree)
    (hdng : φ.DanglingNoGlue) (hnr : φ.NoReturn) (hfr : φ.HasFullRank)
    {h : E(combinatorialType G)}
    (hcmL : ∀ v : V(T), T.degree v.val = 1 → φ.PassesAbove h v →
      φ.IsChangeMinimalAt v ∧ ∀ (s : E(T)) (w : V(T)), T.IsLink s.val v.val w.val →
        φ.IsChangeMinimalAt w)
    {x₀ : α} (hh : (combinatorialType G).IsLoopAt h.val x₀)
    {e : E(G)} (he : e.val ∈ h.val) :
    ∃ w : V(T), T.Inc (φ.edgeMap e).val w.val ∧ T.degree w.val = 1 := by
  classical
  have := Fintype.ofFinite E(G)
  have hev := φ.even_card_filter_edgeMap_eq_of_isLoopAt hT hh (φ.edgeMap e)
  have hmem : e ∈ ({f : E(G) | f.val ∈ h.val ∧ φ.edgeMap f = φ.edgeMap e} : Finset E(G)) := by
    simp [he]
  have h1 : 1 < #{f : E(G) | f.val ∈ h.val ∧ φ.edgeMap f = φ.edgeMap e} := by
    have := Finset.card_pos.mpr ⟨e, hmem⟩
    obtain ⟨k, hk⟩ := hev
    omega
  obtain ⟨f, hf, hfe⟩ := Finset.exists_mem_ne h1 e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
  by_contra! hno
  exact hfe (φ.passOnceAt_of_isChangeMinimalAt hG hT hdng hnr hfr h hcmL
    ⟨hf.1, by rw [hf.2]; exact hno⟩
    ⟨he, hno⟩ hf.2)

open Finset in
/-- In a change-minimal `φ` of full rank, every edge `e` of a loop `h`
of `H(φ)` lies above an edge of `T` at a leaf. By cut parity a second edge of `h` lies above `φ(e)`,
so by pass-once (Lemma 60) `φ(e)` meets a leaf. -/
theorem exists_leaf_inc_of_isLoopAt [Finite V(G)] [Finite E(G)] [Fintype E(T)] (hG : G.Connected)
    (hT : T.IsTree) (hcm : φ.IsChangeMinimal) (hfr : φ.HasFullRank)
    {h : E(combinatorialType G)} {x₀ : α} (hh : (combinatorialType G).IsLoopAt h.val x₀)
    {e : E(G)} (he : e.val ∈ h.val) :
    ∃ w : V(T), T.Inc (φ.edgeMap e).val w.val ∧ T.degree w.val = 1 :=
  φ.exists_leaf_inc_of_isLoopAt_of_isChangeMinimalAt hG hT
    (IsChangeMinimal.danglingNoGlue φ hG hcm hfr)
    (IsChangeMinimal.noReturn φ hG hcm (IsChangeMinimal.danglingNoGlue φ hG hcm hfr)) hfr
    (fun v _ _ ↦ ⟨hcm v, fun _ w _ ↦ hcm w⟩) hh he

/-- Local form of `DV19.DTMorphism.exists_leafEdge_of_isLoopAt`: change-minimal only at the leaves
above which the loop passes and at their neighbours, with dangling-no-glue and no-return. -/
theorem exists_leafEdge_of_isLoopAt_of_isChangeMinimalAt [Finite V(G)] [Finite E(G)] [Fintype E(T)]
    (hG : G.Connected) (hT : T.IsTree)
    (hdng : φ.DanglingNoGlue) (hnr : φ.NoReturn) (hfr : φ.HasFullRank)
    {h : E(combinatorialType G)}
    (hcmL : ∀ v : V(T), T.degree v.val = 1 → φ.PassesAbove h v →
      φ.IsChangeMinimalAt v ∧ ∀ (s : E(T)) (w : V(T)), T.IsLink s.val v.val w.val →
        φ.IsChangeMinimalAt w)
    {x₀ : α} (hh : (combinatorialType G).IsLoopAt h.val x₀) :
    ∃ t : E(T), (∃ v : V(T), T.Inc t.val v.val ∧ T.degree v.val = 1) ∧
      ∀ e : E(G), e.val ∈ h.val → φ.edgeMap e = t := by
  have key : ∀ e : E(G), e.val ∈ h.val → ∃ w : V(T), T.Inc (φ.edgeMap e).val w.val ∧
      T.degree w.val = 1 ∧ φ.PassesAbove h w := by
    intro e he
    obtain ⟨w, hw, hw1⟩ :=
      exists_leaf_inc_of_isLoopAt_of_isChangeMinimalAt hG hT hdng hnr hfr hcmL hh he
    obtain ⟨A, hA, hAe⟩ := φ.exists_vertexMap_eq_of_inc hw
    exact ⟨w, hw, hw1, e, he, A, hA, hAe⟩
  obtain ⟨e₀, he₀D, hch⟩ := exists_eq_chain_of_mem_edgeSet h.prop
  have he₀ : e₀ ∈ h.val := hch ▸ mem_chain_self he₀D
  obtain ⟨w₀, hw₀, hw₀1, hp₀⟩ := key ⟨e₀, edgeSet_deleteDangling_subset he₀D⟩ he₀
  refine ⟨φ.edgeMap ⟨e₀, edgeSet_deleteDangling_subset he₀D⟩, ⟨w₀, hw₀, hw₀1⟩, fun e he ↦ ?_⟩
  obtain ⟨w, hw, hw1, hp⟩ := key e he
  obtain rfl := φ.passesAbove_leaf_unique_of_isChangeMinimalAt hG (hcmL w hw1 hp).1
    (hcmL w₀ hw₀1 hp₀).1 hfr hw1 hw₀1 hp hp₀
  obtain ⟨s, hs⟩ := exists_inc_iff_of_degree_eq_one hw1
  exact ((hs _).mp hw).trans ((hs _).mp hw₀).symm

/-- In a change-minimal `φ` of full rank, all edges of a
loop `h` of `H(φ)` lie above one edge `t` of `T`, and `t` meets a leaf. Each edge of `h` lies above
an edge at a leaf (`DV19.DTMorphism.exists_leaf_inc_of_isLoopAt`), so `h` passes above that leaf;
and `h` passes above at most one leaf (Remark 51), which has a single edge. -/
theorem exists_leafEdge_of_isLoopAt [Finite V(G)] [Finite E(G)] [Fintype E(T)] (hG : G.Connected)
    (hT : T.IsTree) (hcm : φ.IsChangeMinimal) (hfr : φ.HasFullRank)
    {h : E(combinatorialType G)} {x₀ : α} (hh : (combinatorialType G).IsLoopAt h.val x₀) :
    ∃ t : E(T), (∃ v : V(T), T.Inc t.val v.val ∧ T.degree v.val = 1) ∧
      ∀ e : E(G), e.val ∈ h.val → φ.edgeMap e = t :=
  φ.exists_leafEdge_of_isLoopAt_of_isChangeMinimalAt hG hT
    (IsChangeMinimal.danglingNoGlue φ hG hcm hfr)
    (IsChangeMinimal.noReturn φ hG hcm (IsChangeMinimal.danglingNoGlue φ hG hcm hfr)) hfr
    (fun v _ _ ↦ ⟨hcm v, fun _ w _ ↦ hcm w⟩) hh

open Finset in
/-- Local form of `DV19.DTMorphism.r_eq_one_of_isLoopAt`: change-minimal at `φ(A)` and near the
leaves above which the loop passes, `nd(A) ≤ 3` at `A` only, with dangling-no-glue and no-return. -/
theorem r_eq_one_of_isLoopAt_of_isChangeMinimalAt [Finite V(G)] [Finite E(G)] [Fintype E(T)]
    (hG : G.Connected) (hT : T.IsTree)
    (hdng : φ.DanglingNoGlue) (hnr : φ.NoReturn) (hfr : φ.HasFullRank)
    {h : E(combinatorialType G)}
    (hcmL : ∀ v : V(T), T.degree v.val = 1 → φ.PassesAbove h v →
      φ.IsChangeMinimalAt v ∧ ∀ (s : E(T)) (w : V(T)), T.IsLink s.val v.val w.val →
        φ.IsChangeMinimalAt w)
    {A : V(G)} (hcmA : φ.IsChangeMinimalAt (φ.vertexMap A)) (hnd3 : G.ndDegree A.val ≤ 3)
    (hh : (combinatorialType G).IsLoopAt h.val A.val) :
    φ.r A = 1 ∧ G.ndDegree A.val = 3 := by
  classical
  have := Fintype.ofFinite E(G)
  have hAess : A.val ∈ essentialVertices G := hh.inc.vertex_mem
  have hnd : G.ndDegree A.val = 3 := by
    have h2 := two_le_degree_deleteDangling hG hAess.1
    have := hnd3
    rw [ndDegree, ← degree_eq_incidenceCount] at this ⊢
    have := hAess.2
    omega
  -- The loop `h` meets `A` in two edges `a₁ ≠ a₂`.
  obtain ⟨a₁, a₂, ha12, hla⟩ := Finset.card_eq_two.mp (show
      #{e : E(G) | e.val ∈ h.val ∧ G.Inc e.val A.val} = 2 by
    rw [card_filter_mem_inc_eq_incMult h hAess, incMult_of_isLoopAt _ hh])
  have hmem : ∀ {e : E(G)},
      e ∈ ({e : E(G) | e.val ∈ h.val ∧ G.Inc e.val A.val} : Finset E(G)) →
      e.val ∈ h.val ∧ G.Inc e.val A.val := fun he ↦ by simpa using he
  obtain ⟨ha₁, hia₁⟩ := hmem (hla ▸ Finset.mem_insert_self a₁ {a₂})
  obtain ⟨ha₂, hia₂⟩ := hmem (hla ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂))
  have hndE : ∀ {e : E(G)}, e.val ∈ h.val → G.Inc e.val A.val → e ∈ G.ndEdges A.val :=
    fun he hi ↦ ⟨hi, not_isDanglingEdge_of_mem (mem_edgeSet_deleteDangling_of_mem he)⟩
  rcases local_cases_of_isChangeMinimalAt hcmA hdng (.inr hnd) with
    ⟨hr, -⟩ | ⟨-, h2⟩ | ⟨hr, -⟩ | ⟨-, h2⟩ | ⟨-, h2⟩
  · -- Case {r0-nd3}: `φ` is injective on `E_nd(A)`, but `a₁ ≠ a₂` lie above one edge of `T`.
    obtain ⟨hinj, hv3, -⟩ := local_r0_nd3_of_isChangeMinimalAt hcmA hdng hr hnd
    exact absurd (hinj (hndE ha₁ hia₁) (hndE ha₂ hia₂)
      (φ.edgeMap_eq_of_isLoopAt_of_isChangeMinimalAt hG hT hdng hnr hfr hcmL hh
        ha₁ ha₂ hia₁ hia₂ (by omega))) ha12
  · omega
  · -- Case {r1-nd3}
    exact ⟨hr, hnd⟩
  · omega
  · omega

open Finset in
/-- With `H(φ)` trivalent (every non-dangling valency at most 3). The vertex `A`
of a loop `h` of `H(φ)` is in case (r1-nd3) of Prop. 57: `nd(A) = 3`, and in case (r0-nd3) `φ`
would be injective on `E_nd(A)`, while the two edges of `h` at `A` have the same image (Remark 51,
`DV19.DTMorphism.edgeMap_eq_of_isLoopAt`). -/
theorem r_eq_one_of_isLoopAt [Finite V(G)] [Finite E(G)] [Fintype E(T)] (hG : G.Connected)
    (hT : T.IsTree) (hcm : φ.IsChangeMinimal) (hfr : φ.HasFullRank)
    (hnd3 : ∀ x, G.ndDegree x ≤ 3) {h : E(combinatorialType G)} {A : V(G)}
    (hh : (combinatorialType G).IsLoopAt h.val A.val) :
    φ.r A = 1 ∧ G.ndDegree A.val = 3 :=
  φ.r_eq_one_of_isLoopAt_of_isChangeMinimalAt hG hT
    (IsChangeMinimal.danglingNoGlue φ hG hcm hfr)
    (IsChangeMinimal.noReturn φ hG hcm (IsChangeMinimal.danglingNoGlue φ hG hcm hfr)) hfr
    (fun v _ _ ↦ ⟨hcm v, fun _ w _ ↦ hcm w⟩) (hcm _) (hnd3 A.val) hh

/-- Local form of `DV19.DTMorphism.degree_eq_two_of_isLoopAt`: change-minimal at `φ(A)` and near the
leaves above which the loop passes, `nd(A) ≤ 3` at `A` only, with dangling-no-glue and no-return. -/
theorem degree_eq_two_of_isLoopAt_of_isChangeMinimalAt [Finite V(G)] [Finite E(G)]
    [Fintype E(T)] (hG : G.Connected) (hT : T.IsTree)
    (hdng : φ.DanglingNoGlue) (hnr : φ.NoReturn) (hfr : φ.HasFullRank)
    {h : E(combinatorialType G)}
    (hcmL : ∀ v : V(T), T.degree v.val = 1 → φ.PassesAbove h v →
      φ.IsChangeMinimalAt v ∧ ∀ (s : E(T)) (w : V(T)), T.IsLink s.val v.val w.val →
        φ.IsChangeMinimalAt w)
    {A : V(G)} (hcmA : φ.IsChangeMinimalAt (φ.vertexMap A)) (hnd3 : G.ndDegree A.val ≤ 3)
    (hh : (combinatorialType G).IsLoopAt h.val A.val) :
    T.degree (φ.vertexMap A).val = 2 := by
  obtain ⟨hr, hnd⟩ := r_eq_one_of_isLoopAt_of_isChangeMinimalAt hG hT hdng hnr hfr hcmL hcmA hnd3 hh
  obtain ⟨_, _, _, -, -, -, -, -, -, hv2, -, -⟩ :=
    local_r1_nd3_of_isChangeMinimalAt hcmA hdng hr hnd
  exact hv2

/-- The vertex `A` of a loop of
`H(φ)` lies over a divalent vertex of `T`: it is in case (r1-nd3) of Prop. 57
(`DV19.DTMorphism.r_eq_one_of_isLoopAt`). -/
theorem degree_eq_two_of_isLoopAt [Finite V(G)] [Finite E(G)] [Fintype E(T)] (hG : G.Connected)
    (hT : T.IsTree) (hcm : φ.IsChangeMinimal) (hfr : φ.HasFullRank)
    (hnd3 : ∀ x, G.ndDegree x ≤ 3) {h : E(combinatorialType G)} {A : V(G)}
    (hh : (combinatorialType G).IsLoopAt h.val A.val) :
    T.degree (φ.vertexMap A).val = 2 :=
  φ.degree_eq_two_of_isLoopAt_of_isChangeMinimalAt hG hT
    (IsChangeMinimal.danglingNoGlue φ hG hcm hfr)
    (IsChangeMinimal.noReturn φ hG hcm (IsChangeMinimal.danglingNoGlue φ hG hcm hfr)) hfr
    (fun v _ _ ↦ ⟨hcm v, fun _ w _ ↦ hcm w⟩) (hcm _) (hnd3 A.val) hh

open Finset in
/-- Local form of `DV19.DTMorphism.edgeIndex_eq_two_of_isLoopAt_of_ne`: change-minimal at `φ(A)`
and near the leaves above which the loop passes, `nd(A) ≤ 3` at `A` only, with dangling-no-glue and
no-return. -/
theorem edgeIndex_eq_two_of_isLoopAt_of_ne_of_isChangeMinimalAt [Finite V(G)] [Finite E(G)]
    [Fintype E(T)] (hG : G.Connected) (hT : T.IsTree)
    (hdng : φ.DanglingNoGlue) (hnr : φ.NoReturn) (hfr : φ.HasFullRank)
    {hl : E(combinatorialType G)}
    (hcmL : ∀ v : V(T), T.degree v.val = 1 → φ.PassesAbove hl v →
      φ.IsChangeMinimalAt v ∧ ∀ (s : E(T)) (w : V(T)), T.IsLink s.val v.val w.val →
        φ.IsChangeMinimalAt w)
    {A : V(G)} (hcmA : φ.IsChangeMinimalAt (φ.vertexMap A)) (hnd3 : G.ndDegree A.val ≤ 3)
    {hb : E(combinatorialType G)} (hlb : hl ≠ hb)
    (hlA : (combinatorialType G).IsLoopAt hl.val A.val) {e : E(G)} (he : e.val ∈ hb.val)
    (heA : G.Inc e.val A.val) : φ.edgeIndex e = 2 := by
  classical
  have := Fintype.ofFinite E(G)
  obtain ⟨hr, hnd⟩ :=
    r_eq_one_of_isLoopAt_of_isChangeMinimalAt hG hT hdng hnr hfr hcmL hcmA hnd3 hlA
  obtain ⟨e₁, e₂, e₃, hE, h12, h13, h23, hφ12, hφ13, hv2, hidx12, hidx3⟩ :=
    local_r1_nd3_of_isChangeMinimalAt hcmA hdng hr hnd
  -- The loop `h_l` meets `A` in two edges `a₁ ≠ a₂`, with one image.
  have hAess : A.val ∈ essentialVertices G := hlA.inc.vertex_mem
  obtain ⟨a₁, a₂, ha12, hla⟩ := Finset.card_eq_two.mp (show
      #{e : E(G) | e.val ∈ hl.val ∧ G.Inc e.val A.val} = 2 by
    rw [card_filter_mem_inc_eq_incMult hl hAess, incMult_of_isLoopAt _ hlA])
  have hmem : ∀ {e : E(G)},
      e ∈ ({e : E(G) | e.val ∈ hl.val ∧ G.Inc e.val A.val} : Finset E(G)) →
      e.val ∈ hl.val ∧ G.Inc e.val A.val := fun he ↦ by simpa using he
  obtain ⟨ha₁, hia₁⟩ := hmem (hla ▸ Finset.mem_insert_self a₁ {a₂})
  obtain ⟨ha₂, hia₂⟩ := hmem (hla ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂))
  have hφa := φ.edgeMap_eq_of_isLoopAt_of_isChangeMinimalAt hG hT hdng hnr hfr hcmL hlA ha₁ ha₂
    hia₁ hia₂ (by omega)
  -- An edge on two edges of `H` makes them equal.
  have hne : ∀ f : E(G), f.val ∈ hl.val → f ≠ e := by
    intro f hf hfe
    rw [hfe] at hf
    exact hlb (Subtype.ext ((val_eq_chain_of_mem hf).trans (val_eq_chain_of_mem he).symm))
  have hE' : ∀ {h : E(combinatorialType G)} {f : E(G)}, f.val ∈ h.val → G.Inc f.val A.val →
      f = e₁ ∨ f = e₂ ∨ f = e₃ := by
    intro h f hf hi
    have : f ∈ G.ndEdges A.val :=
      ⟨hi, not_isDanglingEdge_of_mem (mem_edgeSet_deleteDangling_of_mem hf)⟩
    rw [hE] at this
    simpa using this
  -- So `{a₁, a₂} = {e₁, e₂}` and `e = e₃`.
  have key : φ.edgeMap a₁ = φ.edgeMap e₁ ∧ e = e₃ := by
    rcases hE' ha₁ hia₁ with rfl | rfl | rfl <;> rcases hE' ha₂ hia₂ with rfl | rfl | rfl <;>
      rcases hE' he heA with rfl | rfl | rfl
    all_goals first
      | exact ⟨rfl, rfl⟩
      | exact ⟨hφ12.symm, rfl⟩
      | exact (ha12 rfl).elim
      | exact (hne _ ha₁ rfl).elim
      | exact (hne _ ha₂ rfl).elim
      | exact (hφ13 hφa).elim
      | exact (hφ13 hφa.symm).elim
      | exact (hφ13 (hφ12.trans hφa)).elim
      | exact (hφ13 (hφ12.trans hφa.symm)).elim
  -- `e₁, e₂` lie over the edge `φ(a₁)` at a leaf `w`, so they have index 1 (Remark 51).
  obtain ⟨w, hw, hw1⟩ :=
    exists_leaf_inc_of_isLoopAt_of_isChangeMinimalAt hG hT hdng hnr hfr hcmL hlA ha₁
  obtain ⟨B, hBw, hBe⟩ := φ.exists_vertexMap_eq_of_inc hw
  have hBnd := not_isDanglingVertex_of_inc (mem_edgeSet_deleteDangling_of_mem ha₁) hBe
  have hidx := (IsChangeMinimalAt.of_degree_eq_one φ hG hw1
    (hcmL w hw1 ⟨a₁, ha₁, B, hBw, hBe⟩).1 hBw hBnd).2.2.2.2
  have hi₁ : φ.edgeIndex e₁ = 1 := hidx e₁ _ hw key.1.symm
  have hi₂ : φ.edgeIndex e₂ = 1 := hidx e₂ _ hw (hφ12.symm.trans key.1.symm)
  rw [key.2]
  omega

open Finset in
/-- Let `A` carry a loop `h_l` of
`H(φ)`, and let `e` be an edge of `G` at `A` in another edge `h_b` of `H(φ)`. Then `|e| = 2`. In
case (r1-nd3) at `A`, `E_nd(A) = {e₁, e₂, e₃}` with `φ(e₁) = φ(e₂) ≠ φ(e₃)` and
`|e₁| + |e₂| = |A| = |e₃|`; the two edges of `h_l` at `A` are `e₁, e₂`, so `e = e₃`; and `e₁, e₂`
lie over an edge at a leaf, so they have index 1 (Remark 51). -/
theorem edgeIndex_eq_two_of_isLoopAt_of_ne [Finite V(G)] [Finite E(G)] [Fintype E(T)]
    (hG : G.Connected) (hT : T.IsTree) (hcm : φ.IsChangeMinimal) (hfr : φ.HasFullRank)
    (hnd3 : ∀ x, G.ndDegree x ≤ 3) {A : V(G)} {hb hl : E(combinatorialType G)} (hlb : hl ≠ hb)
    (hlA : (combinatorialType G).IsLoopAt hl.val A.val) {e : E(G)} (he : e.val ∈ hb.val)
    (heA : G.Inc e.val A.val) : φ.edgeIndex e = 2 :=
  φ.edgeIndex_eq_two_of_isLoopAt_of_ne_of_isChangeMinimalAt hG hT
    (IsChangeMinimal.danglingNoGlue φ hG hcm hfr)
    (IsChangeMinimal.noReturn φ hG hcm (IsChangeMinimal.danglingNoGlue φ hG hcm hfr)) hfr
    (fun v _ _ ↦ ⟨hcm v, fun _ w _ ↦ hcm w⟩) (hcm _) (hnd3 A.val) hlb hlA he heA

end DTMorphism

namespace GluingDatum

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {g : ℤ}
  {M : GluingDatum T d}

/-- A full-dimensional `M` has `H(M)` trivalent: every vertex of `G` has non-dangling valency at
most 3 (`DV19.ndDegree_le_three_of_card`, with `|E(H)| = 3g - 3`). -/
theorem IsFD.ndDegree_le_three (hM : M.IsFD g) (x : Σ v : V(T), Quotient (M.vertexRel v)) :
    M.graph.ndDegree x ≤ 3 := by
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have hg2 := hM.two_le_genus
  obtain ⟨-, hEH, -, -⟩ := (M.toDTMorphism.isFullDimensional_iff M.hasDegree_toDTMorphism hM.1
    M.connected_graph hg2 M.isTree).mp hM.2.1
  rw [genus_combinatorialType M.connected_graph (by omega)] at hEH
  exact ndDegree_le_three_of_card M.connected_graph hg2 hEH x

/-- In a full-dimensional `M`, at most one edge
of `H(M)` lies wholly above an edge `t` of the base tree: the rows of two such edges vanish off
`t`, so they are proportional (`DV19.GluingDatum.IsFD.row_ne_smul`; a zero row is excluded by
full rank). -/
theorem IsFD.eq_of_subset_edgesAbove (hM : M.IsFD g) {t : E(T)}
    {h₁ h₂ : E(combinatorialType M.graph)} (h₁t : h₁.val ⊆ M.edgesAbove t)
    (h₂t : h₂.val ⊆ M.edgesAbove t) : h₁ = h₂ := by
  have hzero : ∀ {h : E(combinatorialType M.graph)}, h.val ⊆ M.edgesAbove t →
      ∀ s, s ≠ t → M.toDTMorphism.edgeLengthMatrix h s = 0 := by
    intro h ht s hs
    refine finsum_eq_zero_of_forall_eq_zero fun e ↦ ?_
    have hp : ¬ (e.val ∈ h.val ∧ M.toDTMorphism.edgeMap e = s) := fun hp ↦
      hs (hp.2.symm.trans (ht hp.1))
    rw [eq_false hp, finsum_false]
  by_contra hne
  by_cases h0 : M.toDTMorphism.edgeLengthMatrix h₁ t = 0
  · refine hM.linearIndependent_row.ne_zero h₁ (funext fun s ↦ ?_)
    change M.toDTMorphism.edgeLengthMatrix h₁ s = 0
    by_cases hs : s = t
    · rw [hs]
      exact h0
    · exact hzero h₁t s hs
  · refine hM.row_ne_smul hne (M.toDTMorphism.edgeLengthMatrix h₂ t /
      M.toDTMorphism.edgeLengthMatrix h₁ t) (funext fun s ↦ ?_)
    change M.toDTMorphism.edgeLengthMatrix h₂ s = M.toDTMorphism.edgeLengthMatrix h₂ t /
      M.toDTMorphism.edgeLengthMatrix h₁ t * M.toDTMorphism.edgeLengthMatrix h₁ s
    by_cases hs : s = t
    · rw [hs, div_mul_cancel₀ _ h0]
    · rw [hzero h₁t s hs, hzero h₂t s hs, mul_zero]

/-- In a full-dimensional `M`, a loop `h` of `H(M)` lies over a single edge `t` of the
base tree, and `t` is a leaf edge: all edges of `G` in `h` lie above `t`, and an end of `t` has
valency one. -/
theorem IsFD.exists_leafEdge_of_isLoopAt (hM : M.IsFD g)
    {h : E(combinatorialType M.graph)} {x₀ : Σ v : V(T), Quotient (M.vertexRel v)}
    (hh : (combinatorialType M.graph).IsLoopAt h.val x₀) :
    ∃ t : E(T), (∃ v : V(T), T.Inc t.val v.val ∧ T.degree v.val = 1) ∧ ∀ e ∈ h.val, e.1 = t := by
  obtain ⟨t, ht, hall⟩ := M.toDTMorphism.exists_leafEdge_of_isLoopAt M.connected_graph M.isTree
    hM.isChangeMinimal hM.hasFullRank hh
  exact ⟨t, ht, fun e he ↦ hall ⟨e, by simp⟩ he⟩

/-- Let `M` be full-dimensional and `t` an edge of its base
tree. Contracting the edges `F` of `G` above `t` lowers the genus exactly when `t` is a leaf edge
and some loop of `H(M)` lies wholly above `t`. (The genus drops exactly when a cycle of `H(M)` lies
in the chains inside `F` (Remark 80). Two edges of `H(M)` wholly above `t` would have proportional
rows (A2), so such a cycle is a loop, and by B1(1) `t` is a leaf edge.) -/
theorem IsFD.genus_contract_lt_iff (hM : M.IsFD g) (t : E(T)) :
    (M.graph.contract (M.edgesAbove t)).genus < M.graph.genus ↔
      (∃ v : V(T), T.Inc t.val v.val ∧ T.degree v.val = 1) ∧
        ∃ (h' : E(combinatorialType M.graph)) (x₀ : Σ v : V(T), Quotient (M.vertexRel v)),
          (combinatorialType M.graph).IsLoopAt h'.val x₀ ∧ h'.val ⊆ M.edgesAbove t := by
  have hG := M.connected_graph
  have hg2 := hM.two_le_genus
  have hle : (M.graph.contract (M.edgesAbove t)).genus ≤ M.graph.genus := genus_contract_le
  constructor
  · intro hlt
    -- Contracting the chains inside `F` lowers the genus of `H(M)` (Remark 80).
    have hZ : ((combinatorialType M.graph).contract {c | c ⊆ M.edgesAbove t}).genus ≠
        (combinatorialType M.graph).genus := fun hZ ↦ by
      have := genus_contract_eq_of_genus_contract_combinatorialType (Z := {c | c ⊆ M.edgesAbove t})
        (F := M.edgesAbove t) hG hg2 (fun _ _ ↦ Iff.rfl) hZ
      omega
    -- So a cycle `D` of `H(M)` lies above `t`.
    obtain ⟨u, D, hD, hDZ⟩ : ∃ (u : Σ v : V(T), Quotient (M.vertexRel v))
        (D : (combinatorialType M.graph).Walk u u), D.IsCycle ∧
          ∀ c ∈ D.edges, c ⊆ M.edgesAbove t := by
      by_contra! hno
      exact hZ (CyclesLeave.genus_contract_eq fun u D hD ↦ hno u D hD)
    -- `D` has one edge: two edges of `H(M)` wholly above `t` are equal (A2).
    obtain ⟨h', x₀, hloop, hsub⟩ : ∃ (h' : E(combinatorialType M.graph))
        (x₀ : Σ v : V(T), Quotient (M.vertexRel v)),
          (combinatorialType M.graph).IsLoopAt h'.val x₀ ∧ h'.val ⊆ M.edgesAbove t := by
      cases D with
      | nil => exact absurd rfl hD.ne_nil
      | cons c hc q =>
        cases q with
        | nil => exact ⟨⟨c, hc.edge_mem⟩, u, hc, hDZ c (by simp)⟩
        | cons c' hc' q' =>
          exfalso
          have hnd : (Walk.cons c hc (Walk.cons c' hc' q')).edges.Nodup :=
            (Walk.isTrail_def _).mp hD.isTrail
          simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd
          exact hnd.1 (.inl (congrArg Subtype.val
            (hM.eq_of_subset_edgesAbove (h₁ := ⟨c, hc.edge_mem⟩) (h₂ := ⟨c', hc'.edge_mem⟩)
              (hDZ c (by simp)) (hDZ c' (by simp)))))
    -- By B1(1), `t` is a leaf edge.
    refine ⟨?_, h', x₀, hloop, hsub⟩
    obtain ⟨t₁, ht₁, hall⟩ := hM.exists_leafEdge_of_isLoopAt hloop
    obtain ⟨e₀, he₀D, hch⟩ := exists_eq_chain_of_mem_edgeSet h'.prop
    have he₀ : e₀ ∈ h'.val := hch ▸ mem_chain_self he₀D
    obtain rfl : t = t₁ := (hsub he₀).symm.trans (hall e₀ he₀)
    exact ht₁
  · -- A loop of `H(M)` above `t` is a cycle inside the contracted chains.
    rintro ⟨-, h', x₀, hloop, hsub⟩
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hgH := genus_contract_combinatorialType_eq (Z := {c | c ⊆ M.edgesAbove t}) hG hg2
      (fun _ _ ↦ Iff.rfl) heq
    have hx : (combinatorialType M.graph).IsLink h'.val x₀ x₀ := hloop
    obtain ⟨f, hf, hfZ⟩ := cyclesLeave_of_genus_contract_eq hgH (Walk.cons h'.val hx .nil)
      ((Walk.cons_isCycle_iff _ hx .nil).2 ⟨(Walk.isPath_def .nil).2 (by simp), by simp⟩)
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at hf
    subst hf
    exact hfZ hsub

/-- Let `M` be full-dimensional with limit `M₀` at the edge `t` of its base tree.
The limit has smaller genus exactly when `t` is a leaf edge and some loop of `H(M)` lies wholly
above `t` (`G₀ ≅ G / F`, and `DV19.GluingDatum.IsFD.genus_contract_lt_iff`). -/
theorem IsFD.genus_lt_iff (hM : M.IsFD g) {t : E(T)} [(T.contract {t.val}).Loopless]
    {M₀ : GluingDatum (T.contract {t.val}) d} (h : M₀.IsLimit M) :
    M₀.graph.genus < M.graph.genus ↔
      (∃ v : V(T), T.Inc t.val v.val ∧ T.degree v.val = 1) ∧
        ∃ (h' : E(combinatorialType M.graph)) (x₀ : Σ v : V(T), Quotient (M.vertexRel v)),
          (combinatorialType M.graph).IsLoopAt h'.val x₀ ∧ h'.val ⊆ M.edgesAbove t := by
  rw [h.contractIso.genus_eq]
  exact hM.genus_contract_lt_iff t

/-- In a full-dimensional `M`, the edges of the base tree whose contraction lowers the
genus are as many as the loops of `H(M)`: each loop lies over one leaf edge (B1(1)), which it
lowers (B1(2)); two loops over one edge are equal (A2,
`DV19.GluingDatum.IsFD.eq_of_subset_edgesAbove`); and every genus-lowering edge carries a loop
(B1(2)). -/
theorem IsFD.ncard_genus_contract_lt (hM : M.IsFD g) :
    {t : E(T) | (M.graph.contract (M.edgesAbove t)).genus < M.graph.genus}.ncard =
      {h : E(combinatorialType M.graph) |
        ∃ x₀ : Σ v : V(T), Quotient (M.vertexRel v),
          (combinatorialType M.graph).IsLoopAt h.val x₀}.ncard := by
  classical
  -- The edge of the tree below a loop.
  have key : ∀ h : E(combinatorialType M.graph), (∃ x₀ : Σ v : V(T), Quotient (M.vertexRel v),
      (combinatorialType M.graph).IsLoopAt h.val x₀) →
      ∃ t : E(T), (∃ v : V(T), T.Inc t.val v.val ∧ T.degree v.val = 1) ∧ h.val ⊆ M.edgesAbove t :=
    fun h ⟨x₀, hx⟩ ↦ by
      obtain ⟨t, ht, hall⟩ := hM.exists_leafEdge_of_isLoopAt hx
      exact ⟨t, ht, fun e he ↦ hall e he⟩
  symm
  refine Set.ncard_congr (fun h hh ↦ (key h hh).choose) (fun h hh ↦ ?_) (fun h₁ h₂ hh₁ hh₂ heq ↦ ?_)
    (fun t ht ↦ ?_)
  · obtain ⟨hl, hsub⟩ := (key h hh).choose_spec
    obtain ⟨x₀, hx⟩ := hh
    exact (hM.genus_contract_lt_iff _).mpr ⟨hl, h, x₀, hx, hsub⟩
  · have h₁t := (key h₁ hh₁).choose_spec.2
    have h₂t := (key h₂ hh₂).choose_spec.2
    rw [heq] at h₁t
    exact hM.eq_of_subset_edgesAbove h₁t h₂t
  · obtain ⟨-, h', x₀, hx, hsub⟩ := (hM.genus_contract_lt_iff t).mp ht
    refine ⟨h', ⟨x₀, hx⟩, ?_⟩
    -- An edge `e₀` of the loop lies above both edges.
    obtain ⟨e₀, he₀D, hch⟩ := exists_eq_chain_of_mem_edgeSet h'.prop
    have he₀ : e₀ ∈ h'.val := hch ▸ mem_chain_self he₀D
    exact ((key h' ⟨x₀, hx⟩).choose_spec.2 he₀).symm.trans (hsub he₀)

/-- In a full-dimensional `M`, the vertex `A` of a loop of `H(M)` lies over a
divalent vertex of the base tree: it is in case (r1-nd3) of Prop. 57. (Over a
trivalent vertex `r(A) ≥ 1`, but `ch = 0` there.) -/
theorem IsFD.degree_eq_two_of_isLoopAt (hM : M.IsFD g) {h : E(combinatorialType M.graph)}
    {A : Σ v : V(T), Quotient (M.vertexRel v)}
    (hh : (combinatorialType M.graph).IsLoopAt h.val A) : T.degree A.1.val = 2 :=
  M.toDTMorphism.degree_eq_two_of_isLoopAt (A := ⟨A, M.mem_vertexSet_graph A⟩) M.connected_graph
    M.isTree hM.isChangeMinimal hM.hasFullRank hM.ndDegree_le_three hh

/-- In a full-dimensional `M`, let the vertex `A`
of `H(M)` carry a loop `h_l` and another edge `h_b` (the lollipop bridge: `H(M)` is trivalent of
genus at least 2, so `h_b` is the third half-edge at `A`). Then the edge of `G` in `h_b` at `A` has
index 2: the two edges of the loop at `A` lie over the leaf edge and have index 1, and the
balancing at `A` gives the bridge's edge index `|A| = 2`. That every edge of `G` in the bridge has
index 2 is not proved here. -/
theorem IsFD.edgeIndex_eq_two_of_loop_bridge (hM : M.IsFD g)
    {A : Σ v : V(T), Quotient (M.vertexRel v)} {hb hl : E(combinatorialType M.graph)}
    (hne : hb ≠ hl) (hlA : (combinatorialType M.graph).IsLoopAt hl.val A) :
    ∀ e : E(M.graph), e.val ∈ hb.val → M.graph.Inc e.val A →
      M.toDTMorphism.edgeIndex e = 2 := fun _ he heA ↦
  M.toDTMorphism.edgeIndex_eq_two_of_isLoopAt_of_ne (A := ⟨A, M.mem_vertexSet_graph A⟩)
    M.connected_graph M.isTree hM.isChangeMinimal hM.hasFullRank hM.ndDegree_le_three hne.symm hlA
    he heA

/-- First half (B1(1) as an obstruction): if a loop of `H(M)` contains edges of `G`
over two distinct edges of the base tree, then `M` is not full-dimensional. -/
theorem not_isFD_of_isLoopAt_of_ne {h : E(combinatorialType M.graph)}
    {x₀ : Σ v : V(T), Quotient (M.vertexRel v)}
    (hh : (combinatorialType M.graph).IsLoopAt h.val x₀)
    {e₁ e₂ : Σ t : E(T), Quotient (M.edgeRel t)} (he₁ : e₁ ∈ h.val) (he₂ : e₂ ∈ h.val)
    (hne : e₁.1 ≠ e₂.1) : ¬ M.IsFD g := fun hM ↦ by
  obtain ⟨t, -, hall⟩ := hM.exists_leafEdge_of_isLoopAt hh
  exact hne ((hall e₁ he₁).trans (hall e₂ he₂).symm)

/-- Second half (B1(1) as an obstruction): if a loop of `H(M)` contains an edge of `G`
over an edge `s` of the base tree with no end of valency one, then `M` is not full-dimensional. -/
theorem not_isFD_of_isLoopAt_of_not_leaf {h : E(combinatorialType M.graph)}
    {x₀ : Σ v : V(T), Quotient (M.vertexRel v)}
    (hh : (combinatorialType M.graph).IsLoopAt h.val x₀) {e : Σ t : E(T), Quotient (M.edgeRel t)}
    (he : e ∈ h.val) (hs : ∀ v : V(T), T.Inc e.1.val v.val → T.degree v.val ≠ 1) :
    ¬ M.IsFD g := fun hM ↦ by
  obtain ⟨t, ⟨v, hv, hv1⟩, hall⟩ := hM.exists_leafEdge_of_isLoopAt hh
  rw [← hall e he] at hv
  exact hs v hv hv1

/-- If a vertex `A` of `H(M)` carries a loop `h_l` and another
edge `h_b`, and an edge of `G` in `h_b` at `A` has index other than `2`, then `M` is not
full-dimensional. -/
theorem not_isFD_of_loop_bridge {A : Σ v : V(T), Quotient (M.vertexRel v)}
    {hb hl : E(combinatorialType M.graph)} (hne : hb ≠ hl)
    (hlA : (combinatorialType M.graph).IsLoopAt hl.val A) {e : E(M.graph)} (he : e.val ∈ hb.val)
    (heA : M.graph.Inc e.val A) (hi : M.toDTMorphism.edgeIndex e ≠ 2) : ¬ M.IsFD g :=
  fun hM ↦ hi (hM.edgeIndex_eq_two_of_loop_bridge hne hlA e he heA)

end GluingDatum

end DV19
