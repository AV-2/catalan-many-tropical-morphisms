/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Morphism.Local
public import DV19.Background.ChainContract

/-!
# Loop and bridge

DV19, Lemma 79 (loop and bridge), the converse of Lemma 59 that the lollipop trick of §5.4 needs:
"Let `M` be change-minimal and full-rank. Let `A` in `V(H(M))` be trivalent, incident to a bridge
`h_b` and a loop `h_l`. Then `h_b` and `h_l` are above a path of `T` of length 2 that leads to a
leaf. Moreover, they are the only edges of `H` above this path." As in §3, we state it for
DT-morphisms to trees (Lemma 46). The path is `v –t– u –t'– w` with `v` a leaf and `u` divalent:
the proof shows that `φ(A) = u` is divalent, and the lollipop trick deletes `t` and `t'`, which
needs it. The loop is the only edge of `H` over `t`, the bridge the only one over `t'`: Lemma 59's
configuration.

The proof uses cut parity: a loop of `H(φ)` meets the edges above each edge `t` of `T` an even
number of times (`DV19.DTMorphism.even_card_filter_edgeMap_eq_of_isLoopAt`, from
`Graph.even_card_filter_isLink_mem_notMem`), so with pass-once (Lemma 60) its edges at `A` lie
above an edge to a leaf (`DV19.DTMorphism.exists_leaf_of_isLoopAt`) and have the same image
(`DV19.DTMorphism.edgeMap_eq_of_isLoopAt`, Remark 51); then the local cases (r0-nd3), (r1-nd3)
and Lemma 59.
-/

@[expose] public section

open Graph

namespace DV19

variable {α β : Type*} {G : Graph α β}

open Finset in
open scoped Classical in
/-- An edge `h` of the combinatorial type `H` meets an essential vertex `x` in `H.incMult h x`
edges of `G`: two at the vertex of a loop of `H`, one at each end of any other edge. -/
theorem card_filter_mem_inc_eq_incMult [G.Loopless] [Finite V(G)] [Fintype E(G)]
    (h : E(combinatorialType G)) {x : α} (hx : x ∈ essentialVertices G) :
    #{e : E(G) | e.val ∈ h.val ∧ G.Inc e.val x} = (combinatorialType G).incMult h.val x := by
  have : G.deleteDangling.Loopless := Loopless.anti deleteDangling_le
  obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet h.prop
  have hsub : h.val ⊆ E(G) := fun e he ↦
    edgeSet_deleteDangling_subset (mem_edgeSet_deleteDangling_of_mem he)
  have hhf : h.val.Finite := (Set.toFinite E(G)).subset hsub
  have hess : (essentialVertices G).Finite :=
    (Set.toFinite V(G.deleteDangling)).subset fun _ hx ↦ hx.1
  rw [huv.incMult_eq_count, ← (combinatorialType_isLink.mp huv).2.2.2,
    count_chainEnds hhf hess hx]
  -- On an edge of `G̃` (loopless) the multiplicity at `x` is the incidence in `G`.
  have hmult : ∀ e ∈ hhf.toFinset,
      G.deleteDangling.incMult e x = if G.Inc e x then 1 else 0 := by
    intro e he
    have heD := mem_edgeSet_deleteDangling_of_mem (hhf.mem_toFinset.mp he)
    by_cases hi : G.Inc e x
    · rw [incMult_of_not_isLoopAt _ (hi.deleteDangling (not_isDanglingEdge_of_mem heD))
        (G.deleteDangling.not_isLoopAt e x)]
      simp [hi]
    · rw [incMult_eq_zero _ fun hi' ↦ hi (incidenceSet_deleteDangling_subset x hi')]
      simp [hi]
  rw [sum_congr rfl hmult, ← card_filter]
  refine card_bij (fun e _ ↦ e.val) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    fun e he ↦ ?_
  · simp only [mem_filter, mem_univ, true_and] at he
    exact mem_filter.mpr ⟨hhf.mem_toFinset.mpr he.1, he.2⟩
  · obtain ⟨he, hi⟩ := mem_filter.mp he
    exact ⟨⟨e, hsub (hhf.mem_toFinset.mp he)⟩, by simp [hhf.mem_toFinset.mp he, hi], rfl⟩

open Finset in
open scoped Classical in
/-- A loop `h` of the combinatorial type `H` meets every vertex of `G` in an even number of edges:
two at its vertex and at each divalent vertex of `G̃` it passes through, none elsewhere. -/
theorem even_card_filter_mem_inc_of_isLoopAt [G.Loopless] [Finite V(G)] [Fintype E(G)]
    {h : E(combinatorialType G)} {A : α} (hA : (combinatorialType G).IsLoopAt h.val A) (x : α) :
    Even #{e : E(G) | e.val ∈ h.val ∧ G.Inc e.val x} := by
  have : G.deleteDangling.Loopless := Loopless.anti deleteDangling_le
  by_cases hx : ∃ e : E(G), e.val ∈ h.val ∧ G.Inc e.val x
  swap
  · push Not at hx
    rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun e _ he ↦ hx e he.1 he.2)]
    exact ⟨0, rfl⟩
  obtain ⟨e₀, he₀h, he₀x⟩ := hx
  have he₀D := mem_edgeSet_deleteDangling_of_mem he₀h
  have hDx : G.deleteDangling.Inc e₀.val x := he₀x.deleteDangling (not_isDanglingEdge_of_mem he₀D)
  by_cases h2 : G.deleteDangling.degree x = 2
  · -- A divalent vertex of `G̃`: both of its edges lie on the chain `h`.
    obtain ⟨t₁, t₂, h12, ht⟩ := exists_inc_iff_of_degree_eq_two h2
    have hmem : ∀ t : E(G.deleteDangling), G.deleteDangling.Inc t.val x → t.val ∈ h.val :=
      fun t hi ↦ (val_eq_chain_of_mem he₀h).symm ▸
        mem_chain_of_inc_of_mem h2 (mem_chain_self he₀D) hDx hi
    have hset : ({e : E(G) | e.val ∈ h.val ∧ G.Inc e.val x} : Finset E(G)) =
        {⟨t₁.val, Set.mem_of_subset_of_mem edgeSet_deleteDangling_subset t₁.prop⟩,
          ⟨t₂.val, Set.mem_of_subset_of_mem edgeSet_deleteDangling_subset t₂.prop⟩} := by
      ext e
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · rintro ⟨he, hi⟩
        have heD := mem_edgeSet_deleteDangling_of_mem he
        rcases (ht ⟨e.val, heD⟩).mp (hi.deleteDangling (not_isDanglingEdge_of_mem heD)) with
          h' | h'
        · have h'' := congrArg Subtype.val h'
          exact .inl (Subtype.ext h'')
        · have h'' := congrArg Subtype.val h'
          exact .inr (Subtype.ext h'')
      · rintro (rfl | rfl)
        · have hi := (ht t₁).mpr (.inl rfl)
          exact ⟨hmem t₁ hi, incidenceSet_deleteDangling_subset x hi⟩
        · have hi := (ht t₂).mpr (.inr rfl)
          exact ⟨hmem t₂ hi, incidenceSet_deleteDangling_subset x hi⟩
    rw [hset, card_pair]
    · exact ⟨1, rfl⟩
    · intro h'
      have h'' := congrArg Subtype.val h'
      exact h12 (Subtype.ext h'')
  · -- An essential vertex: it meets the loop `h` twice if it is `A`, and not at all otherwise.
    rw [card_filter_mem_inc_eq_incMult h ⟨hDx.vertex_mem, h2⟩]
    by_cases hi : (combinatorialType G).Inc h.val x
    · obtain rfl : x = A := (hi.eq_or_eq_of_isLink hA).elim id id
      rw [incMult_of_isLoopAt _ hA]
      exact ⟨1, rfl⟩
    · rw [incMult_eq_zero _ hi]
      exact ⟨0, rfl⟩

namespace DTMorphism

variable {α' β' : Type*} {T : Graph α' β'} [G.Loopless] [T.Loopless] (φ : DTMorphism G T)

/-- Above an edge `t` of the tree `T` with an end `p`: an edge of `G` lies above `t` exactly when
it crosses from the vertices above the side of `p` in `T - t` to the other vertices. -/
theorem edgeMap_eq_iff_crosses (hT : T.IsTree) {t : E(T)} {p q : α'}
    (hpq : T.IsLink t.val p q) (e : E(G)) :
    φ.edgeMap e = t ↔ ∃ x y, G.IsLink e.val x y ∧
      x ∈ {x | ∃ hx : x ∈ V(G), (T.deleteEdges {t.val}).Reachable p (φ.vertexMap ⟨x, hx⟩).val} ∧
      y ∉ {x | ∃ hx : x ∈ V(G), (T.deleteEdges {t.val}).Reachable p (φ.vertexMap ⟨x, hx⟩).val} := by
  constructor
  · intro he
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet e.prop
    have himg := φ.map_isLink (e := e) (x := ⟨a, hab.left_mem⟩) (y := ⟨b, hab.right_mem⟩) hab
    rw [he] at himg
    have hnr := (hT.2.isBridge t.prop).not_reachable_deleteEdges hpq
    have hp : (T.deleteEdges {t.val}).Reachable p p :=
      Reachable.refl (by rw [vertexSet_deleteEdges]; exact hpq.left_mem)
    rcases hpq.eq_and_eq_or_eq_and_eq himg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨a, b, hab, ⟨hab.left_mem, by rw [← h1]; exact hp⟩, fun ⟨_, hr⟩ ↦ hnr ?_⟩
      rw [h2]
      exact hr
    · refine ⟨b, a, hab.symm, ⟨hab.right_mem, by rw [← h1]; exact hp⟩, fun ⟨_, hr⟩ ↦ hnr ?_⟩
      rw [h2]
      exact hr
  · rintro ⟨x, y, hxy, ⟨hx, hrx⟩, hy⟩
    by_contra hne
    refine hy ⟨hxy.right_mem, hrx.trans (IsLink.reachable (e := (φ.edgeMap e).val) ?_)⟩
    rw [deleteEdges_isLink]
    exact ⟨φ.map_isLink (e := e) (x := ⟨x, hx⟩) (y := ⟨y, hxy.right_mem⟩) hxy,
      fun h ↦ hne (Subtype.ext h)⟩

open Finset in
open scoped Classical in
/-- Cut parity over a tree: a loop `h` of `H(φ)` has an even number of edges above each edge `t` of
the tree `T`. The edges above `t` are those crossing between the vertices above the two sides of
`T - t`, and every vertex meets an even number of edges of `h`. -/
theorem even_card_filter_edgeMap_eq_of_isLoopAt [Finite V(G)] [Fintype E(G)] (hT : T.IsTree)
    {h : E(combinatorialType G)} {x₀ : α} (hh : (combinatorialType G).IsLoopAt h.val x₀)
    (t : E(T)) : Even #{e : E(G) | e.val ∈ h.val ∧ φ.edgeMap e = t} := by
  obtain ⟨p, q, hpq⟩ := exists_isLink_of_mem_edgeSet t.prop
  have hcut := even_card_filter_isLink_mem_notMem ({e : E(G) | e.val ∈ h.val} : Finset E(G))
    {x | ∃ hx : x ∈ V(G), (T.deleteEdges {t.val}).Reachable p (φ.vertexMap ⟨x, hx⟩).val}
    fun x _ ↦ by
      rw [filter_filter]
      exact even_card_filter_mem_inc_of_isLoopAt hh x
  rw [filter_filter] at hcut
  rwa [filter_congr fun e _ ↦ and_congr_right fun _ ↦ φ.edgeMap_eq_iff_crosses hT hpq e]

open Finset in
/-- Local form (change-minimal near the leaves `h` passes above). Within the proof of DV19,
Lemma 79. If an edge `a` of a loop `h` of `H(φ)` meets `A`, and
`φ(A)` is not a leaf, then the other end of `φ(a)` is a leaf above which `h` passes. By cut
parity a second edge of `h` lies above `φ(a)`, so by pass-once (Lemma 60) `φ(a)` meets a leaf. -/
theorem exists_leaf_of_isLoopAt_of_isChangeMinimalAt [Finite V(G)] [Finite E(G)] [Fintype E(T)]
    (hG : G.Connected) (hT : T.IsTree)
    (hdng : φ.DanglingNoGlue) (hnr : φ.NoReturn) (hfr : φ.HasFullRank)
    {h : E(combinatorialType G)}
    (hcm : ∀ v : V(T), T.degree v.val = 1 → φ.PassesAbove h v →
      φ.IsChangeMinimalAt v ∧ ∀ (s : E(T)) (w : V(T)), T.IsLink s.val v.val w.val →
        φ.IsChangeMinimalAt w)
    {x₀ : α} (hh : (combinatorialType G).IsLoopAt h.val x₀)
    {A : V(G)} {a : E(G)} (ha : a.val ∈ h.val) (hia : G.Inc a.val A.val)
    (hA : T.degree (φ.vertexMap A).val ≠ 1) :
    ∃ w : V(T), T.degree w.val = 1 ∧ T.IsLink (φ.edgeMap a).val (φ.vertexMap A).val w.val ∧
      φ.PassesAbove h w := by
  classical
  have := Fintype.ofFinite E(G)
  have hev := φ.even_card_filter_edgeMap_eq_of_isLoopAt hT hh (φ.edgeMap a)
  have hmem : a ∈ ({e : E(G) | e.val ∈ h.val ∧ φ.edgeMap e = φ.edgeMap a} : Finset E(G)) := by
    simp [ha]
  have h1 : 1 < #{e : E(G) | e.val ∈ h.val ∧ φ.edgeMap e = φ.edgeMap a} := by
    have := Finset.card_pos.mpr ⟨a, hmem⟩
    obtain ⟨k, hk⟩ := hev
    omega
  obtain ⟨f, hf, hfa⟩ := Finset.exists_mem_ne h1 a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
  -- Pass-once: `φ(a)` meets a leaf.
  obtain ⟨w, hw, hwl⟩ : ∃ w : V(T), T.Inc (φ.edgeMap a).val w.val ∧ T.degree w.val = 1 := by
    by_contra! hno
    exact hfa (φ.passOnceAt_of_isChangeMinimalAt hG hT hdng hnr hfr h hcm
      ⟨hf.1, by rw [hf.2]; exact hno⟩ ⟨ha, hno⟩ hf.2)
  obtain ⟨B, hAB⟩ := hia
  have hl := φ.map_isLink (e := a) (x := A) (y := ⟨B, hAB.right_mem⟩) hAB
  rcases hw.eq_or_eq_of_isLink hl with h' | h'
  · exact absurd (by rw [← Subtype.ext h']; exact hwl) hA
  · obtain rfl : w = φ.vertexMap ⟨B, hAB.right_mem⟩ := Subtype.ext h'
    exact ⟨_, hwl, hl, a, ha, ⟨B, hAB.right_mem⟩, rfl, hAB.inc_right⟩

open Finset in
/-- Within the proof of DV19, Lemma 79. If an edge `a` of a loop `h` of `H(φ)` meets `A`, and
`φ(A)` is not a leaf, then the other end of `φ(a)` is a leaf above which `h` passes. By cut
parity a second edge of `h` lies above `φ(a)`, so by pass-once (Lemma 60) `φ(a)` meets a leaf. -/
theorem exists_leaf_of_isLoopAt [Finite V(G)] [Finite E(G)] [Fintype E(T)] (hG : G.Connected)
    (hT : T.IsTree) (hcm : φ.IsChangeMinimal) (hfr : φ.HasFullRank)
    {h : E(combinatorialType G)} {x₀ : α} (hh : (combinatorialType G).IsLoopAt h.val x₀)
    {A : V(G)} {a : E(G)} (ha : a.val ∈ h.val) (hia : G.Inc a.val A.val)
    (hA : T.degree (φ.vertexMap A).val ≠ 1) :
    ∃ w : V(T), T.degree w.val = 1 ∧ T.IsLink (φ.edgeMap a).val (φ.vertexMap A).val w.val ∧
      φ.PassesAbove h w :=
  φ.exists_leaf_of_isLoopAt_of_isChangeMinimalAt hG hT (IsChangeMinimal.danglingNoGlue φ hG hcm hfr)
    (IsChangeMinimal.noReturn φ hG hcm (IsChangeMinimal.danglingNoGlue φ hG hcm hfr)) hfr
    (fun v _ _ ↦ ⟨hcm v, fun _ w _ ↦ hcm w⟩) hh ha hia hA

/-- Local form of `DTMorphism.edgeMap_eq_of_isLoopAt` (change-minimal near the leaves `h` passes
above). Within the proof of DV19, Lemma 79. Two edges of a loop `h` of `H(φ)` at a vertex `A` with
`φ(A)` not a leaf lie above the same edge of `T`. Otherwise each would lead to a leaf above which
`h` passes (`exists_leaf_of_isLoopAt`); the two leaves are equal by Remark 51, and the tree `T`
would have two edges with the same ends. -/
theorem edgeMap_eq_of_isLoopAt_of_isChangeMinimalAt [Finite V(G)] [Finite E(G)] [Fintype E(T)]
    (hG : G.Connected) (hT : T.IsTree)
    (hdng : φ.DanglingNoGlue) (hnr : φ.NoReturn) (hfr : φ.HasFullRank)
    {h : E(combinatorialType G)}
    (hcm : ∀ v : V(T), T.degree v.val = 1 → φ.PassesAbove h v →
      φ.IsChangeMinimalAt v ∧ ∀ (s : E(T)) (w : V(T)), T.IsLink s.val v.val w.val →
        φ.IsChangeMinimalAt w)
    {x₀ : α} (hh : (combinatorialType G).IsLoopAt h.val x₀)
    {A : V(G)} {a a' : E(G)} (ha : a.val ∈ h.val) (ha' : a'.val ∈ h.val)
    (hia : G.Inc a.val A.val) (hia' : G.Inc a'.val A.val)
    (hA : T.degree (φ.vertexMap A).val ≠ 1) : φ.edgeMap a = φ.edgeMap a' := by
  obtain ⟨w, hw, hlw, hpw⟩ :=
    φ.exists_leaf_of_isLoopAt_of_isChangeMinimalAt hG hT hdng hnr hfr hcm hh ha hia hA
  obtain ⟨w', hw', hlw', hpw'⟩ :=
    φ.exists_leaf_of_isLoopAt_of_isChangeMinimalAt hG hT hdng hnr hfr hcm hh ha' hia' hA
  obtain rfl := φ.passesAbove_leaf_unique_of_isChangeMinimalAt hG (hcm w hw hpw).1
    (hcm w' hw' hpw').1 hfr hw hw' hpw hpw'
  exact Subtype.ext (hT.2.eq_of_isLink hlw' hlw)

/-- Within the proof of DV19, Lemma 79. Two edges of a loop `h` of `H(φ)` at a vertex `A` with
`φ(A)` not a leaf lie above the same edge of `T`. Otherwise each would lead to a leaf above which
`h` passes (`exists_leaf_of_isLoopAt`); the two leaves are equal by Remark 51, and the tree `T`
would have two edges with the same ends. -/
theorem edgeMap_eq_of_isLoopAt [Finite V(G)] [Finite E(G)] [Fintype E(T)] (hG : G.Connected)
    (hT : T.IsTree) (hcm : φ.IsChangeMinimal) (hfr : φ.HasFullRank)
    {h : E(combinatorialType G)} {x₀ : α} (hh : (combinatorialType G).IsLoopAt h.val x₀)
    {A : V(G)} {a a' : E(G)} (ha : a.val ∈ h.val) (ha' : a'.val ∈ h.val)
    (hia : G.Inc a.val A.val) (hia' : G.Inc a'.val A.val)
    (hA : T.degree (φ.vertexMap A).val ≠ 1) : φ.edgeMap a = φ.edgeMap a' :=
  φ.edgeMap_eq_of_isLoopAt_of_isChangeMinimalAt hG hT (IsChangeMinimal.danglingNoGlue φ hG hcm hfr)
    (IsChangeMinimal.noReturn φ hG hcm (IsChangeMinimal.danglingNoGlue φ hG hcm hfr)) hfr
    (fun v _ _ ↦ ⟨hcm v, fun _ w _ ↦ hcm w⟩) hh ha ha' hia hia' hA

variable {φ} [Finite V(G)] [Finite E(G)] [Finite V(T)] [Fintype E(T)]

omit [Finite V(T)] in
open Finset in
/-- DV19, Lemma 79 (loop and bridge). Let `φ` be change-minimal of full rank, and `A` a trivalent
vertex of `H(φ)` incident to a bridge `h_b` and a loop `h_l`. Then there are a leaf `v`, a
divalent vertex `u`, the edge `t` from `u` to `v` and the other edge `t'` at `u`, such that `h_l`
is the only edge of `H(φ)` over `t` and `h_b` the only one over `t'`. -/
theorem exists_passesOver_iff_of_loop_bridge (hG : G.Connected) (hT : T.IsTree)
    (hcm : φ.IsChangeMinimal) (hfr : φ.HasFullRank) {A : α}
    (hA : (combinatorialType G).degree A = 3) {hb hl : E(combinatorialType G)}
    (hbA : (combinatorialType G).Inc hb.val A) (hbr : hb.val ∈ (combinatorialType G).bridgeSet)
    (hlA : (combinatorialType G).IsLoopAt hl.val A) :
    ∃ (u v : V(T)) (t t' : E(T)), t ≠ t' ∧ T.degree u.val = 2 ∧ T.degree v.val = 1 ∧
      T.Inc t.val u.val ∧ T.Inc t'.val u.val ∧ T.Inc t.val v.val ∧
      (∀ h, φ.PassesOver h t ↔ h = hl) ∧ ∀ h, φ.PassesOver h t' ↔ h = hb := by
  classical
  have := Fintype.ofFinite E(G)
  have hDL : G.deleteDangling.Loopless := Loopless.anti deleteDangling_le
  -- `A` is an essential vertex: a non-dangling vertex of `G`.
  have hAess : A ∈ essentialVertices G := hlA.inc.vertex_mem
  have hAD := hAess.1
  rw [vertexSet_deleteDangling] at hAD
  obtain ⟨hAV, hAnd⟩ := hAD
  have hg := two_le_genus_of_mem_essentialVertices hG hAess
  -- `nd(A) = 3`.
  have hnd3 : G.ndDegree A = 3 := by
    rw [ndDegree, ← degree_eq_incidenceCount, ← degree_combinatorialType hG hg hAess, hA]
  -- The loop `h_l` meets `A` in two edges `a₁ ≠ a₂`, the bridge `h_b` in one edge `b₁`.
  have hlb : hl ≠ hb := fun h ↦ hlA.not_isBridge (h ▸ mem_bridgeSet.mp hbr)
  obtain ⟨a₁, a₂, ha12, hla⟩ := Finset.card_eq_two.mp (show
      #{e : E(G) | e.val ∈ hl.val ∧ G.Inc e.val A} = 2 by
    rw [card_filter_mem_inc_eq_incMult hl hAess, incMult_of_isLoopAt _ hlA])
  obtain ⟨b₁, hbb⟩ := Finset.card_eq_one.mp (show
      #{e : E(G) | e.val ∈ hb.val ∧ G.Inc e.val A} = 1 by
    rw [card_filter_mem_inc_eq_incMult hb hAess,
      incMult_of_not_isLoopAt _ hbA fun hl' ↦ hl'.not_isBridge (mem_bridgeSet.mp hbr)])
  have hmem : ∀ {h : E(combinatorialType G)} {e : E(G)},
      e ∈ ({e : E(G) | e.val ∈ h.val ∧ G.Inc e.val A} : Finset E(G)) →
      e.val ∈ h.val ∧ G.Inc e.val A := fun he ↦ by simpa using he
  obtain ⟨ha₁, hia₁⟩ := hmem (hla ▸ Finset.mem_insert_self a₁ {a₂})
  obtain ⟨ha₂, hia₂⟩ := hmem (hla ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂))
  obtain ⟨hb₁, hib₁⟩ := hmem (hbb ▸ Finset.mem_singleton_self b₁)
  -- An edge on two edges of `H` makes them equal.
  have hne : ∀ {e f : E(G)}, e.val ∈ hl.val → f.val ∈ hb.val → e ≠ f := by
    rintro e f he hf rfl
    exact hlb (Subtype.ext ((val_eq_chain_of_mem he).trans (val_eq_chain_of_mem hf).symm))
  have hnd : ∀ {h : E(combinatorialType G)} {e : E(G)}, e.val ∈ h.val → G.Inc e.val A →
      e ∈ G.ndEdges A := fun he hi ↦
    ⟨hi, not_isDanglingEdge_of_mem (mem_edgeSet_deleteDangling_of_mem he)⟩
  have hdng := IsChangeMinimal.danglingNoGlue φ hG hcm hfr
  let A' : V(G) := ⟨A, hAV⟩
  rcases local_cases hcm hdng (A := A') (.inr hnd3) with
    ⟨hr, -⟩ | ⟨-, h2⟩ | ⟨hr, -⟩ | ⟨-, h2⟩ | ⟨-, h2⟩
  · -- Case {r0-nd3}: `φ` is injective on `E_nd(A)`, but `a₁ ≠ a₂` lie above one edge of `T`.
    obtain ⟨hinj, hv3, -⟩ := local_r0_nd3 hcm hdng (A := A') hr hnd3
    exact absurd (hinj (hnd ha₁ hia₁) (hnd ha₂ hia₂) (φ.edgeMap_eq_of_isLoopAt hG hT hcm hfr hlA
      (A := A') ha₁ ha₂ hia₁ hia₂ (by omega))) ha12
  · exact absurd (h2.symm.trans hnd3) (by decide)
  · -- Case {r1-nd3}: `E_nd(A) = {e₁, e₂, e₃}`, `φ(e₁) = φ(e₂) = t ≠ t' = φ(e₃)`, `φ(A)` divalent.
    obtain ⟨e₁, e₂, e₃, hE, h12, h13, h23, hφ12, hφ13, hv2, -, -⟩ :=
      local_r1_nd3 hcm hdng (A := A') hr hnd3
    have hφa := φ.edgeMap_eq_of_isLoopAt hG hT hcm hfr hlA (A := A') ha₁ ha₂ hia₁ hia₂ (by omega)
    have hab1 := hne ha₁ hb₁
    have hab2 := hne ha₂ hb₁
    have hE' : ∀ {h : E(combinatorialType G)} {e : E(G)}, e.val ∈ h.val → G.Inc e.val A →
        e = e₁ ∨ e = e₂ ∨ e = e₃ := fun he hi ↦ by
      have := hnd he hi
      rw [show G.ndEdges A = G.ndEdges A'.val from rfl, hE] at this
      simpa using this
    -- So `{a₁, a₂} = {e₁, e₂}` and `b₁ = e₃`.
    have key : φ.edgeMap a₁ = φ.edgeMap e₁ ∧ φ.edgeMap b₁ = φ.edgeMap e₃ := by
      rcases hE' ha₁ hia₁ with rfl | rfl | rfl <;> rcases hE' ha₂ hia₂ with rfl | rfl | rfl <;>
        rcases hE' hb₁ hib₁ with rfl | rfl | rfl
      all_goals first
        | exact ⟨rfl, rfl⟩
        | exact ⟨hφ12.symm, rfl⟩
        | exact (ha12 rfl).elim
        | exact (hab1 rfl).elim
        | exact (hab2 rfl).elim
        | exact (hφ13 hφa).elim
        | exact (hφ13 hφa.symm).elim
        | exact (hφ13 (hφ12.trans hφa)).elim
        | exact (hφ13 (hφ12.trans hφa.symm)).elim
    obtain ⟨w, hw1, hlw, -⟩ :=
      φ.exists_leaf_of_isLoopAt hG hT hcm hfr hlA (A := A') ha₁ hia₁ (by omega)
    rw [key.1] at hlw
    have ht'u : T.Inc (φ.edgeMap e₃).val (φ.vertexMap A').val := by
      have := (show e₃ ∈ G.ndEdges A'.val by rw [hE]; simp).1
      exact φ.map_inc this
    have hlt : φ.PassesOver hl (φ.edgeMap e₁) := ⟨a₁, ha₁, key.1⟩
    have hbt : φ.PassesOver hb (φ.edgeMap e₃) := ⟨b₁, hb₁, key.2⟩
    obtain ⟨hu1, hu2, -, -⟩ := φ.existsUnique_passesOver_of_leaf hG hT hcm hfr hφ13 hv2 hw1
      hlw.inc_left ht'u hlw.inc_right
    exact ⟨φ.vertexMap A', w, φ.edgeMap e₁, φ.edgeMap e₃, hφ13, hv2, hw1, hlw.inc_left, ht'u,
      hlw.inc_right, fun h ↦ ⟨fun hh ↦ hu1.unique hh hlt, fun hh ↦ hh ▸ hlt⟩,
      fun h ↦ ⟨fun hh ↦ hu2.unique hh hbt, fun hh ↦ hh ▸ hbt⟩⟩
  · exact absurd (h2.symm.trans hnd3) (by decide)
  · exact absurd (h2.symm.trans hnd3) (by decide)

end DTMorphism

end DV19
