/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.TwoWeights
public import DV19.PartII.TwoWeightsRegrowAux
public import DV19.PartII.Setup
public import DV19.Constructions.W2Members
public import DV19.Constructions.W3

/-!
# At most two weights (Var26, Prop. 2.25), Case 2 by contracting and regrowing

The proof of the second item of Prop. 2.25 in the paper. Two changes of index along `h` with a
constant stretch between them are brought together, one edge at a time, by contracting the last
target edge of the stretch and regrowing it to the other morphism of Case {w3-r1-nd2} or
{w2-r1-nd2} (`DV19.GluingDatum.IsFD.exists_regrow_edgeIndex`). When they are adjacent, `φ` has a
local part of Case {v2-r2-nd2-ka-1}, {v2-r2-nd2-ka-2} (two equal columns) or {v2-r2-nd2-kb}
(three dependent columns), against full rank
(`DV19.DTMorphism.edgeLengthMatrix_eq_of_two_changes`, `.edgeLengthMatrix_relation_of_two_changes`,
`DV19.GluingDatum.IsFD.edgeIndex_eq_of_adjacent`).
The proposition itself is `DV19.GluingDatum.IsFD.edgeIndex_two_values`
(`PartII/TwoWeightsProof`).
-/

@[expose] public section

open Graph

namespace DV19

namespace DTMorphism

variable {α β α' β' : Type*} {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless]
  {φ : DTMorphism G T}

/-- With pass-once, the entry of `A_φ` at an edge `h` of `H(φ)` and a target edge `t` with no end a
leaf is `1 / |e|`, where `e` is the edge of `h` above `t`. -/
private theorem entry_eq_inv (hpo : φ.PassOnce) {h : E(combinatorialType G)} {t : E(T)}
    (ht : ∀ w : V(T), T.Inc t.val w.val → T.degree w.val ≠ 1) {e : E(G)} (he : e.val ∈ h.val)
    (het : φ.edgeMap e = t) : φ.edgeLengthMatrix h t = 1 / φ.edgeIndex e := by
  classical
  have key : ∀ f : E(G), f.val ∈ h.val ∧ φ.edgeMap f = t ↔ f = e := fun f ↦
    ⟨fun hf ↦ φ.eq_of_passOnceAt (hpo h) ht hf.1 hf.2 he het, fun hf ↦ hf ▸ ⟨he, het⟩⟩
  unfold edgeLengthMatrix
  simp only [finsum_eq_if, key]
  rw [finsum_eq_single _ e (fun f hf ↦ ite_eq_right hf), ite_eq_left rfl]

/-- Var26, proof of Prop. 2.25, the local parts of length one: the target edge below `a` has no end
a leaf. Otherwise `h` would pass twice above the edge below `b`, against pass-once. -/
private theorem not_leaf_of_two_changes [Finite V(G)] [Finite E(G)] [Finite E(T)]
    (hG : G.Connected) (hcm : φ.IsChangeMinimal) (hdng : φ.DanglingNoGlue) (hpo : φ.PassOnce)
    (hnd3 : ∀ x, G.ndDegree x ≤ 3) {X Y : V(G)} {a b : E(G)} (hX : G.ndEdges X.val = {a, b})
    (hbY : G.Inc b.val Y.val) (hXY : X ≠ Y) (hab : φ.edgeMap a ≠ φ.edgeMap b) (hrX : φ.r X = 1)
    (hvX : T.degree (φ.vertexMap X).val = 2) (hvY : T.degree (φ.vertexMap Y).val = 2)
    {h : E(combinatorialType G)} (hah : a.val ∈ h.val) (hbh : b.val ∈ h.val)
    (w : V(T)) (hw : T.Inc (φ.edgeMap a).val w.val) : T.degree w.val ≠ 1 := by
  intro hw1
  have haX : a ∈ G.ndEdges X.val := by rw [hX]; simp
  have hbX : b ∈ G.ndEdges X.val := by rw [hX]; simp
  have haD := mem_edgeSet_deleteDangling_of_mem hah
  have hbD := mem_edgeSet_deleteDangling_of_mem hbh
  -- the images of `X` and `Y` are the two ends of `φ(b)`
  have hbXY : T.IsLink (φ.edgeMap b).val (φ.vertexMap X).val (φ.vertexMap Y).val := by
    obtain ⟨z, hz⟩ := hbX.1
    rcases hbY.eq_or_eq_of_isLink hz with h1 | h1
    · exact absurd (Subtype.ext h1).symm hXY
    · exact φ.map_isLink (h1 ▸ hz)
  have hXw : φ.vertexMap X ≠ w := fun h1 ↦ by
    rw [h1] at hvX
    rw [hvX] at hw1
    omega
  have haw : T.IsLink (φ.edgeMap a).val w.val (φ.vertexMap X).val := by
    obtain ⟨z, hz⟩ := hw
    rcases (φ.map_inc haX.1).eq_or_eq_of_isLink hz with h1 | h1
    · exact absurd (Subtype.ext h1) hXw
    · exact h1 ▸ hz
  -- the vertex `W` above the leaf
  obtain ⟨W, hW, hWa⟩ := φ.exists_vertexMap_eq_of_inc (e := a) hw
  have hWnd := not_isDanglingVertex_of_inc haD hWa
  obtain ⟨-, hdeg2⟩ :=
    deleteDangling_incidenceSet_eq_of_degree_eq_one φ hG hw1 (hcm w) hW hWnd
  have hndW : G.ndDegree W.val = 2 := by
    rw [ndDegree, ← degree_eq_incidenceCount]
    exact hdeg2
  obtain ⟨a', ha'W, ha'a⟩ : ∃ a', a' ∈ G.ndEdges W.val ∧ a' ≠ a := by
    have h2 : (G.ndEdges W.val).ncard = 2 := by rw [← ndDegree_eq_ncard_ndEdges]; exact hndW
    exact Set.exists_ne_of_one_lt_ncard (by omega) a
  have ha'h : a'.val ∈ h.val :=
    mem_of_inc_of_degree_eq_two hdeg2 hah hWa
      (ha'W.1.deleteDangling ha'W.2).edge_mem ha'W.1
  have ha'w : T.Inc (φ.edgeMap a').val w.val := hW ▸ φ.map_inc ha'W.1
  have ha't : φ.edgeMap a' = φ.edgeMap a := by
    obtain ⟨s, hs⟩ := exists_inc_iff_of_degree_eq_one (G := T) hw1
    exact ((hs _).mp ha'w).trans ((hs _).mp hw).symm
  -- its other end `Z`, above `φ(X)`
  obtain ⟨Z, hZ, hZa'⟩ :=
    φ.exists_vertexMap_eq_of_inc (e := a') (w := φ.vertexMap X) (ha't ▸ haw.inc_right)
  have hZX : Z ≠ X := by
    rintro rfl
    have : a' ∈ G.ndEdges Z.val := ⟨hZa', ha'W.2⟩
    rw [hX] at this
    rcases this with h1 | h1
    · exact ha'a h1
    · exact hab (ha't ▸ h1 ▸ rfl)
  have hZY : Z ≠ Y := fun h1 ↦ hbXY.adj.ne (by rw [← hZ, h1])
  have ha'D := mem_edgeSet_deleteDangling_of_mem ha'h
  have hch : φ.change (φ.vertexMap X) = 1 := by
    have := hcm (φ.vertexMap X)
    rw [IsChangeMinimalAt, hvX] at this
    push_cast at this
    omega
  have hr0 := r_eq_zero_of_r_eq_change (hrX.trans hch.symm) hZX hZ
  have hndZ : G.ndDegree Z.val = 2 := by
    rcases ndDegree_eq_two_or_three_of_mem hG hnd3 ha'h hZa' with h2 | h3
    · exact h2
    · have := (local_r0_nd3 hcm hdng hr0 h3).2.1
      rw [hZ, hvX] at this
      omega
  have hdegZ : G.deleteDangling.degree Z.val = 2 := by
    rw [degree_eq_incidenceCount, ← ndDegree]
    exact hndZ
  obtain ⟨b', hb'Z, hb'a'⟩ : ∃ b', b' ∈ G.ndEdges Z.val ∧ b' ≠ a' := by
    have h2 : (G.ndEdges Z.val).ncard = 2 := by rw [← ndDegree_eq_ncard_ndEdges]; exact hndZ
    exact Set.exists_ne_of_one_lt_ncard (by omega) a'
  have hb'h : b'.val ∈ h.val :=
    mem_of_inc_of_degree_eq_two hdegZ ha'h hZa'
      (hb'Z.1.deleteDangling hb'Z.2).edge_mem hb'Z.1
  have hb't : φ.edgeMap b' = φ.edgeMap b := by
    obtain ⟨hinj, -, -⟩ := local_r0_nd2 hcm hdng hr0 hndZ
    have hne : φ.edgeMap b' ≠ φ.edgeMap a' := fun h1 ↦
      hb'a' (hinj hb'Z ⟨hZa', ha'W.2⟩ h1)
    have hb'X : T.Inc (φ.edgeMap b').val (φ.vertexMap X).val := hZ ▸ φ.map_inc hb'Z.1
    obtain ⟨t₁, t₂, -, h12⟩ := exists_inc_iff_of_degree_eq_two hvX
    rw [ha't] at hne
    rcases (h12 _).mp hb'X with h1 | h1 <;> rcases (h12 _).mp haw.inc_right with h2 | h2 <;>
      rcases (h12 _).mp hbXY.inc_left with h3 | h3
    all_goals
      first
      | exact h1.trans h3.symm
      | exact absurd (h1.trans h2.symm) hne
      | exact absurd (h2.trans h3.symm) hab
  have hbl : ∀ v : V(T), T.Inc (φ.edgeMap b).val v.val → T.degree v.val ≠ 1 := fun v hv h1 ↦ by
    obtain ⟨z, hz⟩ := hv
    rcases hbXY.inc_left.eq_or_eq_of_isLink hz with h2 | h2
    · rw [← Subtype.ext h2, hvX] at h1
      omega
    · rcases hbXY.inc_right.eq_or_eq_of_isLink hz with h3 | h3
      · rw [← Subtype.ext h3, hvY] at h1
        omega
      · exact hbXY.adj.ne (h2.trans h3.symm)
  have := φ.eq_of_passOnceAt (hpo h) hbl hb'h hb't hbh rfl
  have hbZ : G.Inc b.val Z.val := this ▸ hb'Z.1
  obtain ⟨z, hz⟩ := hbX.1
  rcases hbY.eq_or_eq_of_isLink hz with h1 | h1
  · exact hXY (Subtype.ext h1).symm
  · rcases hbZ.eq_or_eq_of_isLink hz with h2 | h2
    · exact hZX (Subtype.ext h2)
    · exact hZY (Subtype.ext (h2.trans h1.symm))

/-- The hypotheses on the three edges give: `X ≠ Y`, and neither `φ(a)`, `φ(b)` nor `φ(c)` is an
edge at a leaf. -/
private theorem two_changes_setup [Finite V(G)] [Finite E(G)] [Finite E(T)] (hG : G.Connected)
    (hcm : φ.IsChangeMinimal) (hdng : φ.DanglingNoGlue) (hpo : φ.PassOnce)
    (hnd3 : ∀ x, G.ndDegree x ≤ 3) {X Y : V(G)} {a b c : E(G)} (hX : G.ndEdges X.val = {a, b})
    (hY : G.ndEdges Y.val = {b, c}) (hab : φ.edgeMap a ≠ φ.edgeMap b)
    (hbc : φ.edgeMap b ≠ φ.edgeMap c) (hrX : φ.r X = 1) (hrY : φ.r Y = 1)
    (hvX : T.degree (φ.vertexMap X).val = 2) (hvY : T.degree (φ.vertexMap Y).val = 2)
    {h : E(combinatorialType G)} (hah : a.val ∈ h.val) (hbh : b.val ∈ h.val) (hch : c.val ∈ h.val)
    (hac : a ≠ c) :
    (∀ v : V(T), T.Inc (φ.edgeMap a).val v.val → T.degree v.val ≠ 1) ∧
      (∀ v : V(T), T.Inc (φ.edgeMap b).val v.val → T.degree v.val ≠ 1) ∧
      ∀ v : V(T), T.Inc (φ.edgeMap c).val v.val → T.degree v.val ≠ 1 := by
  have haX : a ∈ G.ndEdges X.val := by rw [hX]; simp
  have hbX : b ∈ G.ndEdges X.val := by rw [hX]; simp
  have hbY : b ∈ G.ndEdges Y.val := by rw [hY]; simp
  have hcY : c ∈ G.ndEdges Y.val := by rw [hY]; simp
  have hXY : X ≠ Y := by
    rintro rfl
    rw [hY] at haX
    rcases haX with h1 | h1
    · exact hab (h1 ▸ rfl)
    · exact hac h1
  have hbXY : T.IsLink (φ.edgeMap b).val (φ.vertexMap X).val (φ.vertexMap Y).val := by
    obtain ⟨z, hz⟩ := hbX.1
    rcases hbY.1.eq_or_eq_of_isLink hz with h1 | h1
    · exact absurd (Subtype.ext h1).symm hXY
    · exact φ.map_isLink (h1 ▸ hz)
  refine ⟨not_leaf_of_two_changes hG hcm hdng hpo hnd3 hX hbY.1 hXY hab hrX hvX hvY hah hbh,
    fun v hv h1 ↦ ?_, not_leaf_of_two_changes hG hcm hdng hpo hnd3
      (hY.trans (Set.pair_comm b c)) hbX.1 hXY.symm hbc.symm hrY hvY hvX hch hbh⟩
  obtain ⟨z, hz⟩ := hv
  rcases hbXY.inc_left.eq_or_eq_of_isLink hz with h2 | h2
  · rw [← Subtype.ext h2, hvX] at h1
    omega
  · rcases hbXY.inc_right.eq_or_eq_of_isLink hz with h3 | h3
    · rw [← Subtype.ext h3, hvY] at h1
      omega
    · exact hbXY.adj.ne (h2.trans h3.symm)

/-- Var26, §2, Cases {v2-r2-nd2-ka-1} and {v2-r2-nd2-ka-2}. Let `a, b, c` be consecutive edges of
an edge `h` of `H(φ)`, over three edges of `T`, whose common vertices `X`, `Y` lie over divalent
vertices and have `r = 1`. If `a` and `c` have the same index, the columns of `φ(a)` and `φ(c)`
are equal. -/
theorem edgeLengthMatrix_eq_of_two_changes [Finite V(G)] [Finite E(G)] [Finite E(T)]
    (hG : G.Connected) (hT : T.IsTree) (hcm : φ.IsChangeMinimal) (hdng : φ.DanglingNoGlue)
    (hpo : φ.PassOnce) (hnd3 : ∀ x, G.ndDegree x ≤ 3) {X Y : V(G)} {a b c : E(G)}
    (hX : G.ndEdges X.val = {a, b}) (hY : G.ndEdges Y.val = {b, c})
    (hab : φ.edgeMap a ≠ φ.edgeMap b) (hbc : φ.edgeMap b ≠ φ.edgeMap c)
    (hrX : φ.r X = 1) (hrY : φ.r Y = 1) (hvX : T.degree (φ.vertexMap X).val = 2)
    (hvY : T.degree (φ.vertexMap Y).val = 2) {h : E(combinatorialType G)} (hah : a.val ∈ h.val)
    (hbh : b.val ∈ h.val) (hch : c.val ∈ h.val) (hac : φ.edgeIndex a = φ.edgeIndex c)
    (h' : E(combinatorialType G)) :
    φ.edgeLengthMatrix h' (φ.edgeMap a) = φ.edgeLengthMatrix h' (φ.edgeMap c) := by
  have _ := hT
  by_cases hac' : a = c
  · rw [hac']
  obtain ⟨hla, -, hlc⟩ := two_changes_setup hG hcm hdng hpo hnd3 hX hY hab hbc hrX hrY hvX hvY hah
    hbh hch hac'
  by_cases hh' : h' = h
  · rw [hh', entry_eq_inv hpo hla hah rfl, entry_eq_inv hpo hlc hch rfl, hac]
  · exact (edgeLengthMatrix_eq_of_r_eq_one hG hcm hdng hnd3 hX hab hrX hvX hah hbh hh').trans
      (edgeLengthMatrix_eq_of_r_eq_one hG hcm hdng hnd3 hY hbc hrY hvY hbh hch hh')

/-- Var26, §2, Case {v2-r2-nd2-kb}. As in `DV19.DTMorphism.edgeLengthMatrix_eq_of_two_changes`, but
with indices `k`, `k + 1`, `k + 2` of `a`, `b`, `c`: the columns of `φ(b)`, `φ(a)`, `φ(c)` satisfy
`2(k + 1) v₁ = k v₂ + (k + 2) v₃`. -/
theorem edgeLengthMatrix_relation_of_two_changes [Finite V(G)] [Finite E(G)] [Finite E(T)]
    (hG : G.Connected) (hT : T.IsTree) (hcm : φ.IsChangeMinimal) (hdng : φ.DanglingNoGlue)
    (hpo : φ.PassOnce) (hnd3 : ∀ x, G.ndDegree x ≤ 3) {X Y : V(G)} {a b c : E(G)}
    (hX : G.ndEdges X.val = {a, b}) (hY : G.ndEdges Y.val = {b, c})
    (hab : φ.edgeMap a ≠ φ.edgeMap b) (hbc : φ.edgeMap b ≠ φ.edgeMap c)
    (hrX : φ.r X = 1) (hrY : φ.r Y = 1) (hvX : T.degree (φ.vertexMap X).val = 2)
    (hvY : T.degree (φ.vertexMap Y).val = 2) {h : E(combinatorialType G)} (hah : a.val ∈ h.val)
    (hbh : b.val ∈ h.val) (hch : c.val ∈ h.val) {k : ℕ} (hka : φ.edgeIndex a = k)
    (hkb : φ.edgeIndex b = k + 1) (hkc : φ.edgeIndex c = k + 2) (h' : E(combinatorialType G)) :
    2 * ((k : ℝ) + 1) * φ.edgeLengthMatrix h' (φ.edgeMap b) =
      k * φ.edgeLengthMatrix h' (φ.edgeMap a) + (k + 2) * φ.edgeLengthMatrix h' (φ.edgeMap c) := by
  have _ := hT
  have hac : a ≠ c := fun h1 ↦ by
    rw [h1] at hka
    omega
  obtain ⟨hla, hlb, hlc⟩ := two_changes_setup hG hcm hdng hpo hnd3 hX hY hab hbc hrX hrY hvX hvY
    hah hbh hch hac
  have hk : (k : ℝ) ≠ 0 := by
    have := φ.edgeIndex_pos a
    exact_mod_cast (show k ≠ 0 by omega)
  by_cases hh' : h' = h
  · rw [hh', entry_eq_inv hpo hla hah rfl, entry_eq_inv hpo hlb hbh rfl,
      entry_eq_inv hpo hlc hch rfl, hka, hkb, hkc]
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  · rw [edgeLengthMatrix_eq_of_r_eq_one hG hcm hdng hnd3 hX hab hrX hvX hah hbh hh',
      ← edgeLengthMatrix_eq_of_r_eq_one hG hcm hdng hnd3 hY hbc hrY hvY hbh hch hh']
    ring

end DTMorphism

namespace GluingDatum

variable {α β : Type} {T : Graph α β} {d m : ℕ} [T.Loopless] [Fintype E(T)] {g : ℤ}
  {M : GluingDatum T d}

/-- Var26, proof of Prop. 2.25, the case of length one: along an edge `h` of `H(M)` of a
full-dimensional `M`, the index does not change at two consecutive vertices. -/
theorem IsFD.edgeIndex_eq_of_adjacent (hM : M.IsFD g) (h : E(combinatorialType M.graph)) {ν : ℕ}
    (B : Fin (ν + 1) → V(M.graph)) (e : Fin ν → E(M.graph)) (he : Function.Injective e)
    (hlink : ∀ i, M.graph.IsLink (e i).val (B i.castSucc).val (B i.succ).val)
    (hh : ∀ x, x ∈ h.val ↔ ∃ i, (e i).val = x) {i : ℕ} (hi : i + 2 < ν) :
    M.toDTMorphism.edgeIndex (e ⟨i, by omega⟩) =
        M.toDTMorphism.edgeIndex (e ⟨i + 1, by omega⟩) ∨
      M.toDTMorphism.edgeIndex (e ⟨i + 1, by omega⟩) =
        M.toDTMorphism.edgeIndex (e ⟨i + 2, hi⟩) := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hne1, hne2⟩ := hcon
  have hmin := hM.isRigidMinimal
  have hG := M.connected_graph
  have hT := M.isTree
  have hcm := hmin.isChangeMinimal
  have hfr := hmin.hasFullRank
  have hnd3 := hmin.ndDegree_le_three
  set φ := M.toDTMorphism
  have hdng := DTMorphism.IsChangeMinimal.danglingNoGlue φ hG hcm hfr
  have hpo := DTMorphism.IsChangeMinimal.passOnce φ hG hT hcm hfr
  have : Finite E(T) := Finite.of_fintype _
  set a := e ⟨i, by omega⟩ with ha
  set b := e ⟨i + 1, by omega⟩ with hb
  set c := e ⟨i + 2, hi⟩ with hc
  have hmem : ∀ j, (e j).val ∈ h.val := fun j ↦ (hh _).mpr ⟨j, rfl⟩
  have hah : a.val ∈ h.val := hmem _
  have hbh : b.val ∈ h.val := hmem _
  have hch : c.val ∈ h.val := hmem _
  have habne : a ≠ b := fun h1 ↦ by
    have := Fin.val_eq_of_eq (he h1)
    simp at this
  have hbcne : b ≠ c := fun h1 ↦ by
    have := Fin.val_eq_of_eq (he h1)
    simp at this
  have hacne : a ≠ c := fun h1 ↦ by
    have := Fin.val_eq_of_eq (he h1)
    simp at this
  -- `h` is not a loop: along a loop of `H` all indices are 1
  have hloop : ∀ x, ¬ (combinatorialType M.graph).IsLoopAt h.val x := by
    intro x hx
    obtain ⟨s, ⟨v, hv, hv1⟩, hall⟩ := φ.exists_leafEdge_of_isLoopAt hG hT hcm hfr hx
    have h1 : ∀ f : E(M.graph), f.val ∈ h.val → φ.edgeIndex f = 1 := fun f hf ↦
      φ.edgeIndex_eq_one_of_inc_leaf hG hcm hf ((hall f hf).symm ▸ hv) hv1
    exact hne1 (by rw [h1 a hah, h1 b hbh])
  -- the two inner vertices `X`, `Y`, both of case (r1-nd2)
  set X := B ⟨i + 1, by omega⟩ with hXdef
  set Y := B ⟨i + 2, by omega⟩ with hYdef
  have haX : M.graph.Inc a.val X.val := (hlink ⟨i, by omega⟩).inc_right
  have hbX : M.graph.Inc b.val X.val := (hlink ⟨i + 1, by omega⟩).inc_left
  have hbY : M.graph.Inc b.val Y.val := (hlink ⟨i + 1, by omega⟩).inc_right
  have hcY : M.graph.Inc c.val Y.val := (hlink ⟨i + 2, hi⟩).inc_left
  obtain ⟨hX, hX2⟩ := DTMorphism.ndEdges_eq_pair_of_not_isLoopAt hloop habne hah hbh haX hbX
  obtain ⟨hY, hY2⟩ := DTMorphism.ndEdges_eq_pair_of_not_isLoopAt hloop hbcne hbh hch hbY hcY
  have hndX : M.graph.ndDegree X.val = 2 := by
    rw [ndDegree, ← degree_eq_incidenceCount]
    exact hX2
  have hndY : M.graph.ndDegree Y.val = 2 := by
    rw [ndDegree, ← degree_eq_incidenceCount]
    exact hY2
  obtain ⟨hrX, hvX, hab, hi1⟩ : φ.r X = 1 ∧ T.degree (φ.vertexMap X).val = 2 ∧
      φ.edgeMap a ≠ φ.edgeMap b ∧
      (φ.edgeIndex a = φ.edgeIndex b + 1 ∨ φ.edgeIndex b = φ.edgeIndex a + 1) := by
    rcases DTMorphism.step_cases hcm hdng habne hX hndX with ⟨-, -, heq⟩ | h' | ⟨-, h1, h2⟩
    · exact absurd heq hne1
    · exact h'
    · exact absurd (h1.trans h2.symm) hne1
  obtain ⟨hrY, hvY, hbc, hi2⟩ : φ.r Y = 1 ∧ T.degree (φ.vertexMap Y).val = 2 ∧
      φ.edgeMap b ≠ φ.edgeMap c ∧
      (φ.edgeIndex b = φ.edgeIndex c + 1 ∨ φ.edgeIndex c = φ.edgeIndex b + 1) := by
    rcases DTMorphism.step_cases hcm hdng hbcne hY hndY with ⟨-, -, heq⟩ | h' | ⟨-, h1, h2⟩
    · exact absurd heq hne2
    · exact h'
    · exact absurd (h1.trans h2.symm) hne2
  obtain ⟨hla, -, -⟩ := DTMorphism.two_changes_setup hG hcm hdng hpo hnd3 hX hY hab hbc hrX hrY
    hvX hvY hah hbh hch hacne
  have hac : φ.edgeMap a ≠ φ.edgeMap c := fun h1 ↦
    hacne (φ.eq_of_passOnceAt (hpo h) hla hah rfl hch h1.symm)
  by_cases hidx : φ.edgeIndex a = φ.edgeIndex c
  · -- Cases {v2-r2-nd2-ka-1}, {v2-r2-nd2-ka-2}: two equal columns
    refine hfr.false_of_col_relation (t₁ := φ.edgeMap a) (t₂ := φ.edgeMap c)
      (t₃ := φ.edgeMap c) (t₄ := φ.edgeMap c) hac.symm hac.symm hac.symm one_ne_zero (b := -1)
      (c := 0) (d := 0) fun h' ↦ ?_
    rw [DTMorphism.edgeLengthMatrix_eq_of_two_changes hG hT hcm hdng hpo hnd3 hX hY hab hbc hrX
      hrY hvX hvY hah hbh hch hidx h']
    ring
  · -- Case {v2-r2-nd2-kb}: three dependent columns
    have key : ∀ (p q : E(M.graph)) (k : ℕ), φ.edgeMap p ≠ φ.edgeMap b →
        φ.edgeMap q ≠ φ.edgeMap b → (∀ h', 2 * ((k : ℝ) + 1) * φ.edgeLengthMatrix h'
          (φ.edgeMap b) = k * φ.edgeLengthMatrix h' (φ.edgeMap p) +
          (k + 2) * φ.edgeLengthMatrix h' (φ.edgeMap q)) → False := by
      intro p q k hp hq hrel
      refine hfr.false_of_col_relation (t₁ := φ.edgeMap b) (t₂ := φ.edgeMap p)
        (t₃ := φ.edgeMap q) (t₄ := φ.edgeMap q) hp hq hq
        (show (2 * ((k : ℝ) + 1)) ≠ 0 by positivity) (b := -k) (c := -(k + 2)) (d := 0)
        fun h' ↦ ?_
      linear_combination hrel h'
    rcases hi1 with h1 | h1
    · have hkc : φ.edgeIndex c + 1 = φ.edgeIndex b := by omega
      refine key c a (φ.edgeIndex c) hbc.symm hab fun h' ↦ ?_
      exact DTMorphism.edgeLengthMatrix_relation_of_two_changes hG hT hcm hdng hpo hnd3
        (hY.trans (Set.pair_comm b c)) (hX.trans (Set.pair_comm a b)) hbc.symm hab.symm hrY hrX
        hvY hvX hch hbh hah rfl hkc.symm (by omega) h'
    · have hkc : φ.edgeIndex c = φ.edgeIndex a + 2 := by omega
      refine key a c (φ.edgeIndex a) hab hbc.symm fun h' ↦ ?_
      exact DTMorphism.edgeLengthMatrix_relation_of_two_changes hG hT hcm hdng hpo hnd3 hX hY hab
        hbc hrX hrY hvX hvY hah hbh hch rfl h1 hkc h'

/-- Var26, proof of Prop. 2.25, Case 2, one step. Let `M` be full-dimensional and let the edge `h`
of `H(M)` be the path `B 0 –e 0– ⋯ –e (ν-1)– B ν`. Suppose that `e i` and `e (i + 1)` have the same
index and `e (i + 2)` another one. Contract the target edge `t` below `e (i + 1)`, with limit `M₀`.
Then `M₀` has another full-dimensional member `N`, compatible with `M` in the labels, such that
* the edge of `H(N)` with the label of `h` is again a path of `ν` edges, the edge `i + 1` lies above
  the regrown target edge, and the indices are those of `M` except that the edge `i + 1` now has the
  index of `e (i + 2)`;
* the columns of the contracted and of the regrown edge add up to the sum of the columns below `e i`
  and `e (i + 2)`, which `M` and `N` have in common (the paper: "a combination of the common
  columns"); so `N` has full rank because `M` has. -/
theorem IsFD.exists_regrow_edgeIndex (hM : M.IsFD g) (L : M.Labelling m m)
    (h : E(combinatorialType M.graph)) {ν : ℕ} (B : Fin (ν + 1) → V(M.graph))
    (e : Fin ν → E(M.graph)) (he : Function.Injective e)
    (hlink : ∀ i, M.graph.IsLink (e i).val (B i.castSucc).val (B i.succ).val)
    (hh : ∀ x, x ∈ h.val ↔ ∃ i, (e i).val = x) {i : ℕ} (hi : i + 2 < ν)
    (heq : M.toDTMorphism.edgeIndex (e ⟨i, by omega⟩) =
      M.toDTMorphism.edgeIndex (e ⟨i + 1, by omega⟩))
    (hne : M.toDTMorphism.edgeIndex (e ⟨i + 1, by omega⟩) ≠
      M.toDTMorphism.edgeIndex (e ⟨i + 2, hi⟩))
    {t : E(T)} (ht : t = M.toDTMorphism.edgeMap (e ⟨i + 1, by omega⟩))
    [(T.contract {t.val}).Loopless] :
    ∃ (M₀ : GluingDatum (T.contract {t.val}) d) (N : CompatibleMember L M₀),
      M₀.IsLimit M ∧ N.datum.IsFD g ∧
      (∃ (h' : E(combinatorialType N.datum.graph)) (B' : Fin (ν + 1) → V(N.datum.graph))
        (e' : Fin ν → E(N.datum.graph)), N.labelling.source h' = L.source h ∧
          Function.Injective e' ∧
          (∀ j, N.datum.graph.IsLink (e' j).val (B' j.castSucc).val (B' j.succ).val) ∧
          (∀ x, x ∈ h'.val ↔ ∃ j, (e' j).val = x) ∧
          N.datum.toDTMorphism.edgeMap (e' ⟨i + 1, by omega⟩) = N.edge ∧
          ∀ j, N.datum.toDTMorphism.edgeIndex (e' j) =
            if j.val = i + 1 then M.toDTMorphism.edgeIndex (e ⟨i + 2, hi⟩)
            else M.toDTMorphism.edgeIndex (e j)) ∧
      ∀ r, L.matrix r (L.tree t) + N.labelling.matrix r (L.tree t) =
        L.matrix r (L.tree (M.toDTMorphism.edgeMap (e ⟨i, by omega⟩))) +
          L.matrix r (L.tree (M.toDTMorphism.edgeMap (e ⟨i + 2, hi⟩))) := by
  classical
  have hmin := hM.isRigidMinimal
  have hG := M.connected_graph
  have hT := M.isTree
  have hcm := hmin.isChangeMinimal
  have hfr := hmin.hasFullRank
  have hnd3 := hmin.ndDegree_le_three
  have hdng := DTMorphism.IsChangeMinimal.danglingNoGlue M.toDTMorphism hG hcm hfr
  have hpo := DTMorphism.IsChangeMinimal.passOnce M.toDTMorphism hG hT hcm hfr
  have hgM : 2 ≤ M.graph.genus := IsFD.two_le_genus hM
  have hmemh : ∀ j, (e j).val ∈ h.val := fun j ↦ (hh _).mpr ⟨j, rfl⟩
  -- no edge of `h` is above an edge at a leaf (else all indices are 1), and `h` is no loop
  have hleaf : ∀ (j : Fin ν) (w : V(T)), T.Inc (M.toDTMorphism.edgeMap (e j)).val w.val →
      T.degree w.val ≠ 1 := by
    intro j w hw hw1
    have h1 := (IsFD.edgeIndex_eq_one_of_leaf hM h B e he hlink hh ⟨j, w, hw, hw1⟩).1
    exact hne (by rw [h1, h1])
  have hloop : ∀ x, ¬ (combinatorialType M.graph).IsLoopAt h.val x := by
    intro x hx
    obtain ⟨s, ⟨w, hw, hw1⟩, hall⟩ :=
      M.toDTMorphism.exists_leafEdge_of_isLoopAt hG hT hcm hfr hx
    exact hleaf ⟨0, by omega⟩ w ((hall _ (hmemh _)).symm ▸ hw) hw1
  have hinje : ∀ j k, M.toDTMorphism.edgeMap (e j) = M.toDTMorphism.edgeMap (e k) → j = k :=
    fun j k hjk ↦ he (M.toDTMorphism.eq_of_passOnceAt (hpo h) (hleaf j) (hmemh j) rfl (hmemh k)
      hjk.symm)
  -- the inner vertices of `h`
  have hinner : ∀ j (hj : j + 1 < ν),
      M.graph.ndEdges (B ⟨j + 1, by omega⟩).val = {e ⟨j, by omega⟩, e ⟨j + 1, hj⟩} ∧
        M.graph.ndDegree (B ⟨j + 1, by omega⟩).val = 2 := by
    intro j hj
    have hne' : e ⟨j, by omega⟩ ≠ e ⟨j + 1, hj⟩ := fun h1 ↦ by
      have := congrArg Fin.val (he h1)
      simp at this
    obtain ⟨h1, h2⟩ := DTMorphism.ndEdges_eq_pair_of_not_isLoopAt hloop hne' (hmemh _) (hmemh _)
      (hlink ⟨j, by omega⟩).inc_right (hlink ⟨j + 1, hj⟩).inc_left
    refine ⟨h1, ?_⟩
    rw [ndDegree, ← degree_eq_incidenceCount]
    exact h2
  -- the two inner vertices `X = B (i+1)`, in case (r0), and `Y = B (i+2)`, in case (r1)
  set a := e ⟨i, by omega⟩ with ha
  set b := e ⟨i + 1, by omega⟩ with hb
  set c := e ⟨i + 2, hi⟩ with hc
  set X := B ⟨i + 1, by omega⟩ with hX
  set Y := B ⟨i + 2, by omega⟩ with hY
  obtain ⟨hXe, hXnd⟩ := hinner i (by omega)
  obtain ⟨hYe, hYnd⟩ := hinner (i + 1) hi
  change M.graph.ndEdges X.val = {a, b} at hXe
  change M.graph.ndDegree X.val = 2 at hXnd
  change M.graph.ndEdges Y.val = {b, c} at hYe
  change M.graph.ndDegree Y.val = 2 at hYnd
  have hbX : M.graph.Inc b.val X.val := (hlink ⟨i + 1, by omega⟩).inc_left
  have haX : M.graph.Inc a.val X.val := (hlink ⟨i, by omega⟩).inc_right
  have hcY : M.graph.Inc c.val Y.val := (hlink ⟨i + 2, hi⟩).inc_left
  have hbXY : M.graph.IsLink b.val X.val Y.val := hlink ⟨i + 1, by omega⟩
  have habne : a ≠ b := fun h1 ↦ by
    have := congrArg Fin.val (he h1)
    simp at this
  have hbcne : b ≠ c := fun h1 ↦ by
    have := congrArg Fin.val (he h1)
    simp at this
  have hacne : a ≠ c := fun h1 ↦ by
    have := congrArg Fin.val (he h1)
    simp at this
  obtain ⟨hrY, hvY, -, hbc⟩ : M.toDTMorphism.r Y = 1 ∧
      T.degree (M.toDTMorphism.vertexMap Y).val = 2 ∧
      M.toDTMorphism.edgeMap b ≠ M.toDTMorphism.edgeMap c ∧
      (M.toDTMorphism.edgeIndex b = M.toDTMorphism.edgeIndex c + 1 ∨
        M.toDTMorphism.edgeIndex c = M.toDTMorphism.edgeIndex b + 1) := by
    rcases DTMorphism.step_cases hcm hdng hbcne hYe hYnd with ⟨-, -, h1⟩ | h1 | ⟨-, h1, h2⟩
    · exact absurd h1 hne
    · exact h1
    · exact absurd (h1.trans h2.symm) hne
  have hrX : M.toDTMorphism.r X = 0 := by
    rcases DTMorphism.step_cases hcm hdng habne hXe hXnd with
      ⟨h1, -, -⟩ | ⟨-, -, -, h1⟩ | ⟨h1, -, -⟩
    · exact h1
    · omega
    · exact absurd h1 (hleaf ⟨i, by omega⟩ _ (M.toDTMorphism.map_inc haX))
  set u := M.toDTMorphism.vertexMap X with hu
  set v := M.toDTMorphism.vertexMap Y with hv
  have huv : T.IsLink t.val u.val v.val := by
    rw [ht]
    exact M.toDTMorphism.map_isLink hbXY
  have htinc : ∀ w : V(T), T.Inc t.val w.val → T.degree w.val ≠ 1 := fun w hw ↦
    hleaf ⟨i + 1, by omega⟩ w (by rw [← hb, ← ht]; exact hw)
  have hchu : M.toDTMorphism.change u + T.degree u.val = 3 := hcm u
  have hchv : M.toDTMorphism.change v = 1 := by
    have h1 : M.toDTMorphism.change v + T.degree v.val = 3 := hcm v
    rw [hvY] at h1
    push_cast at h1
    omega
  have hdu : 2 ≤ T.degree u.val := by
    have h1 := htinc u huv.inc_left
    have h2 : 0 < T.degree u.val := degree_pos_of_inc huv.inc_left
    omega
  -- the limit at `t`
  have hgc : (M.graph.contract (M.edgesAbove t)).genus = M.graph.genus := by
    refine le_antisymm genus_contract_le (not_lt.mp fun hlt ↦ ?_)
    obtain ⟨⟨w, hw, hw1⟩, -⟩ := (hM.genus_contract_lt_iff t).mp hlt
    exact htinc w hw hw1
  obtain ⟨M₀, h0⟩ := M.exists_isLimit t hgc
  have hg : M₀.graph.genus = M.graph.genus := by
    have h1 := h0.contractIso.genus_eq
    omega
  have : M₀.graph.Loopless := inferInstance
  have : M.graph.Loopless := inferInstance
  have hHm : Nat.card E(combinatorialType M.graph) = m := by
    simpa using Nat.card_congr L.source
  -- no edge of `H` contracts
  have hH : Nat.card E(combinatorialType M₀.graph) = m := by
    rcases h0.card_edgeSet_combinatorialType_eq_or_add_one_eq hM hg with h1 | h1
    · rw [h1, hHm]
    exfalso
    obtain ⟨h₁, hsub, -⟩ := h0.existsUnique_subset_edgesAbove hg h1
    obtain ⟨f, hfD', hfc⟩ := exists_eq_chain_of_mem_edgeSet h₁.prop
    have hf : f ∈ h₁.val := hfc ▸ mem_chain_self hfD'
    lift f to E(M.graph) using edgeSet_deleteDangling_subset hfD'
    have hft : M.toDTMorphism.edgeMap f = t := Subtype.ext (congrArg Subtype.val (hsub hf))
    obtain ⟨Z, hZ, hZf⟩ := M.toDTMorphism.exists_vertexMap_eq_of_inc (e := f) (w := v)
      (by rw [hft]; exact huv.inc_right)
    rcases DTMorphism.ndDegree_eq_two_or_three_of_mem hG hnd3 hf hZf with h2 | h3
    · have hd2 : M.graph.deleteDangling.degree Z.val = 2 := by
        rw [degree_eq_incidenceCount]
        exact h2
      have hfD := mem_edgeSet_deleteDangling_of_mem hf
      have hfZ : f ∈ M.graph.ndEdges Z.val := ⟨hZf, not_isDanglingEdge_of_mem hfD⟩
      obtain ⟨f', hf'Z, hf'f⟩ : ∃ f', f' ∈ M.graph.ndEdges Z.val ∧ f' ≠ f := by
        have h4 : (M.graph.ndEdges Z.val).ncard = 2 := by rw [← ndDegree_eq_ncard_ndEdges]; exact h2
        exact Set.exists_ne_of_one_lt_ncard (by omega) f
      have hf'h : f'.val ∈ h₁.val := DTMorphism.mem_of_inc_of_degree_eq_two hd2 hf hZf
        (hf'Z.1.deleteDangling hf'Z.2).edge_mem hf'Z.1
      have hf't : M.toDTMorphism.edgeMap f' = t :=
        Subtype.ext (congrArg Subtype.val (hsub hf'h))
      have hpair : M.graph.ndEdges Z.val = {f, f'} := by
        refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)).symm
        · rintro y (rfl | rfl)
          exacts [hfZ, hf'Z]
        · rw [← ndDegree_eq_ncard_ndEdges, h2, Set.ncard_pair hf'f.symm]
      rcases DTMorphism.step_cases hcm hdng hf'f.symm hpair h2 with
        ⟨-, h4, -⟩ | ⟨-, -, h4, -⟩ | ⟨h4, -, -⟩
      · exact h4 (hft.trans hf't.symm)
      · exact h4 (hft.trans hf't.symm)
      · rw [hZ, hvY] at h4
        omega
    · have hZY : Z ≠ Y := fun h4 ↦ by
        rw [h4] at h3
        omega
      have hr0 := DTMorphism.r_eq_zero_of_r_eq_change (φ := M.toDTMorphism) (X := Y) (Y := Z)
        (by rw [hrY, ← hv, hchv]) hZY hZ
      have h4 := (DTMorphism.local_r0_nd3 hcm hdng hr0 h3).2.1
      rw [hZ, hvY] at h4
      omega
  -- the vertex `A₀` of `G₀` below `X` and `Y`, and the picture of `M` itself there
  set A₀ : V(M₀.graph) := ⟨h0.below X.val, M₀.mem_vertexSet_graph _⟩ with hA₀def
  have hXA : ContractsTo M₀ M X A₀ := (h0.contractsTo_iff_below_eq _ _).mpr rfl
  have hbelowXY : h0.below Y.val = h0.below X.val := by
    refine (h0.below_eq_of_contractLink ⟨b.val, ?_, hbXY⟩).symm
    change b.val.1 = t
    exact ht.symm
  have hYA : ContractsTo M₀ M Y A₀ := (h0.contractsTo_iff_below_eq _ _).mpr hbelowXY
  have hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u := rfl
  have haD := mem_edgeSet_deleteDangling_of_mem (hmemh ⟨i, by omega⟩)
  have hbD := mem_edgeSet_deleteDangling_of_mem (hmemh ⟨i + 1, by omega⟩)
  have hcD := mem_edgeSet_deleteDangling_of_mem (hmemh ⟨i + 2, hi⟩)
  have hXnotd : ¬ M.graph.IsDanglingVertex X.val := not_isDanglingVertex_of_inc hbD hbX
  have hAnd : ¬ M₀.graph.IsDanglingVertex A₀.val := fun h1 ↦
    hXnotd ((h0.isDanglingVertex_iff hg A₀).mp h1 X hXA)
  have hchw : M₀.toDTMorphism.change (contractVertex {t.val} u) =
      M.toDTMorphism.change u + M.toDTMorphism.change v := h0.change_eq_add huv hg
  have hdegw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = T.degree u.val := by
    have h1 := h0.change_add_degree huv hg hcm
    rw [hchw, hchv] at h1
    omega
  have hnd3₀ : ∀ C₀ : V(M₀.graph), M₀.graph.ndDegree C₀.val ≤ 3 := fun C₀ ↦ by
    have h1 := h0.ndDegree_mem hM hg (by rw [hH, hHm]) C₀
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    omega
  have hr2 : ∀ C₀ : V(M₀.graph), M₀.toDTMorphism.vertexMap C₀ = contractVertex {t.val} u →
      M₀.toDTMorphism.r C₀ ≤ 2 := by
    intro C₀ hC₀
    have h1 := M₀.toDTMorphism.r_le_change C₀
    rw [hC₀, hchw, hchv] at h1
    have h2 : (0 : ℤ) ≤ T.degree u.val := Int.natCast_nonneg _
    omega
  have hm : m ≤ Nat.card E(combinatorialType M₀.graph) + 1 := by omega
  set N₀ := CompatibleMember.self L h0 hm with hN₀def
  have hN₀ : N₀.datum.InPStar g M₀ := InCStar.inPStar ⟨hM, t, M₀, h0, ⟨Iso.refl M₀⟩⟩
  have hf₀ : CompatibleVia L N₀.labelling (Iso.refl M₀) := CompatibleVia.refl L
  have hpic : ∀ (K : CompatibleMember L M₀), K.datum.InPStar g M₀ → ∀ fK : M₀.Iso K.limit,
      ∀ C₀ : V(M₀.graph), M₀.toDTMorphism.vertexMap C₀ = contractVertex {t.val} u →
      ¬ M₀.graph.IsDanglingVertex C₀.val →
      ∃ P : LocalPicture M₀ C₀ m, K.HasPictureVia fK C₀ P := fun K hK fK C₀ h1 h2 ↦
    W2.exists_hasPictureVia_of_r_le_two h0 huv hM hg C₀ h1 (hr2 C₀ h1) h2 (hnd3₀ C₀) K hK fK
  obtain ⟨PM, hPM⟩ := hpic N₀ hN₀ (Iso.refl M₀) A₀ hA₀ hAnd
  -- its edges are the non-dangling edges above `t` contracting into `A₀`: only `b`
  have hPM' := hPM
  obtain ⟨Bm, em, hBm, hem, hBr, her, hPl, -, hsize, hlabel, -⟩ := hPM'
  have hbem : b ∈ Set.range em := by
    have hrefl : (Iso.refl M₀).toGraphIso.vertexEquiv A₀ = A₀ := by
      obtain ⟨⟨x, q⟩, hx⟩ := A₀
      obtain ⟨j, rfl⟩ := Quotient.exists_rep q
      rfl
    refine (her b).mpr ⟨⟨?_, X, hbX, ?_⟩, not_isDanglingEdge_of_mem hbD⟩
    · exact ht.symm
    · change ContractsTo M₀ M X ((Iso.refl M₀).toGraphIso.vertexEquiv A₀)
      rw [hrefl]
      exact hXA
  obtain ⟨k₀, hk₀⟩ := hbem
  have hBm : ∀ q, Bm q = X ∨ Bm q = Y → True := fun _ _ ↦ trivial
  have hnd_of : ∀ (Z : V(M.graph)) (p : E(M.graph)), M.graph.ndEdges Z.val = {p, b} ∨
      M.graph.ndEdges Z.val = {b, p} → M.toDTMorphism.edgeMap p ≠ t →
      ∀ q : Fin PM.length, M.graph.Inc (em q).val Z.val → em q = b := by
    intro Z p hZ hp q hq
    have hq' := (her (em q)).mp ⟨q, rfl⟩
    have h1 : em q ∈ M.graph.ndEdges Z.val := ⟨hq, hq'.2⟩
    have h2 : em q = p ∨ em q = b := by
      rcases hZ with hZ | hZ <;> rw [hZ] at h1 <;> rcases h1 with h1 | h1
      exacts [.inl h1, .inr h1, .inr h1, .inl h1]
    rcases h2 with h2 | h2
    · refine absurd ?_ hp
      rw [← h2]
      exact Subtype.ext (congrArg Subtype.val hq'.1.1)
    · exact h2
  have hta : M.toDTMorphism.edgeMap a ≠ t := by
    intro h1
    have h2 := hinje ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (h1.trans ht)
    simp [Fin.ext_iff] at h2
  have htc : M.toDTMorphism.edgeMap c ≠ t := by
    intro h1
    have h2 := hinje ⟨i + 2, hi⟩ ⟨i + 1, by omega⟩ (h1.trans ht)
    simp [Fin.ext_iff] at h2
  have hends : ∀ q : Fin (PM.length + 1), M.graph.Inc b.val (Bm q).val → Bm q = X ∨ Bm q = Y := by
    intro q hq
    rcases hq.eq_or_eq_of_isLink hbXY with h1 | h1
    exacts [.inl (Subtype.ext h1), .inr (Subtype.ext h1)]
  have hadj : ∀ q : Fin PM.length, (Bm q.castSucc = X ∨ Bm q.castSucc = Y ∨
      Bm q.succ = X ∨ Bm q.succ = Y) → q = k₀ := by
    intro q hq
    refine hem (Eq.trans ?_ hk₀.symm)
    have h1 := hPl q
    rcases hq with h2 | h2 | h2 | h2
    · exact hnd_of X a (.inl hXe) hta q (h2 ▸ h1.inc_left)
    · exact hnd_of Y c (.inr hYe) htc q (h2 ▸ h1.inc_left)
    · exact hnd_of X a (.inl hXe) hta q (h2 ▸ h1.inc_right)
    · exact hnd_of Y c (.inr hYe) htc q (h2 ▸ h1.inc_right)
  have hk₀l : M.graph.IsLink b.val (Bm k₀.castSucc).val (Bm k₀.succ).val := hk₀ ▸ hPl k₀
  have hk₀e : ∀ q : Fin (PM.length + 1), q = k₀.castSucc ∨ q = k₀.succ → Bm q = X ∨ Bm q = Y := by
    rintro q (rfl | rfl)
    exacts [hends _ hk₀l.inc_left, hends _ hk₀l.inc_right]
  have hlen : PM.length = 1 := by
    have h1 := k₀.isLt
    by_contra hne1
    rcases Nat.eq_zero_or_pos k₀.val with h2 | h2
    · have h3 : 1 < PM.length := by omega
      have h4 := hadj ⟨1, h3⟩ (by
        have h5 : (⟨1, h3⟩ : Fin PM.length).castSucc = k₀.succ :=
          Fin.ext (by simp [h2])
        rcases hk₀e k₀.succ (.inr rfl) with h6 | h6
        · exact .inl (by rw [h5]; exact h6)
        · exact .inr (.inl (by rw [h5]; exact h6)))
      have := congrArg Fin.val h4
      simp at this
      omega
    · have h3 : k₀.val - 1 < PM.length := by omega
      have h4 := hadj ⟨k₀.val - 1, h3⟩ (by
        have h5 : (⟨k₀.val - 1, h3⟩ : Fin PM.length).succ = k₀.castSucc :=
          Fin.ext (by simp; omega)
        rcases hk₀e k₀.castSucc (.inl rfl) with h6 | h6
        · exact .inr (.inr (.inl (by rw [h5]; exact h6)))
        · exact .inr (.inr (.inr (by rw [h5]; exact h6))))
      have := congrArg Fin.val h4
      simp at this
      omega
  have hk1 : ∀ q : Fin PM.length, q = k₀ := fun q ↦ Fin.ext (by
    have := q.isLt
    have := k₀.isLt
    omega)
  -- hence `X` and `Y` are the only non-dangling vertices contracting to `A₀`
  have hXYr : ∀ A : V(M.graph), ContractsTo M₀ M A A₀ → ¬ M.graph.IsDanglingVertex A.val →
      A = X ∨ A = Y := by
    intro A hA hAd
    have hrefl : (Iso.refl M₀).toGraphIso.vertexEquiv A₀ = A₀ := by
      obtain ⟨⟨x, q⟩, hx⟩ := A₀
      obtain ⟨j, rfl⟩ := Quotient.exists_rep q
      rfl
    obtain ⟨q, hq⟩ := (hBr A).mpr ⟨show ContractsTo M₀ M A ((Iso.refl M₀).toGraphIso.vertexEquiv A₀)
      by rw [hrefl]; exact hA, hAd⟩
    rw [← hq]
    refine hk₀e q ?_
    have h1 := q.isLt
    have h2 := k₀.isLt
    rcases Nat.eq_zero_or_pos q.val with h3 | h3
    · exact .inl (Fin.ext (by simp; omega))
    · exact .inr (Fin.ext (by simp; omega))
  have hrdang : ∀ A : V(M.graph), M.graph.IsDanglingVertex A.val → M.toDTMorphism.r A = 0 := by
    intro A hA
    rw [DTMorphism.DanglingNoGlue.r_eq (φ := M.toDTMorphism) hdng A]
    have h1 : M.graph.ndDegree A.val = 0 := by
      rw [ndDegree_eq_ncard_ndEdges, Set.ncard_eq_zero (Set.toFinite _)]
      refine Set.eq_empty_of_forall_notMem fun f hf ↦ hf.2 (hA.2 _ hf.1)
    have h2 : M.toDTMorphism.vertexIndex A = 1 := hdng.1 A hA
    have h3 : ∑ᶠ f ∈ M.graph.ndEdges A.val, (M.toDTMorphism.edgeIndex f : ℤ) = 0 := by
      have : M.graph.ndEdges A.val = ∅ := Set.eq_empty_of_forall_notMem fun f hf ↦
        hf.2 (hA.2 _ hf.1)
      rw [this, finsum_mem_empty]
    rw [h1, h2, h3]
    norm_num
  have hXYne : X ≠ Y := fun h1 ↦ by
    rw [h1] at hrX
    omega
  have hrA : M₀.toDTMorphism.r A₀ = 1 := by
    rw [h0.r_eq_finsum huv hg A₀ hA₀]
    have h1 : ∀ A : V(M.graph), (∑ᶠ (_ : ContractsTo M₀ M A A₀), M.toDTMorphism.r A) =
        if A = Y then 1 else 0 := by
      intro A
      rw [finsum_eq_if]
      by_cases hA : ContractsTo M₀ M A A₀
      swap
      · rw [ite_eq_right hA, ite_eq_right fun h2 : A = Y ↦ hA (by rw [h2]; exact hYA)]
      rw [ite_eq_left hA]
      by_cases hd : M.graph.IsDanglingVertex A.val
      · rw [hrdang A hd, ite_eq_right fun h2 ↦ ?_]
        rw [h2] at hd
        exact not_isDanglingVertex_of_inc hcD hcY hd
      rcases hXYr A hA hd with rfl | rfl
      · rw [hrX, ite_eq_right hXYne]
      · rw [hrY, ite_eq_left rfl]
    rw [finsum_congr h1, finsum_eq_single _ Y fun A hA ↦ ite_eq_right hA, ite_eq_left rfl]
  -- the edges `ā`, `c̄` of `G₀` at `A₀`
  have hGF : ∀ (p : E(M.graph)), M.toDTMorphism.edgeMap p ≠ t →
      ∃ z : E(M₀.graph), h0.edgeOver z.val = p.val := by
    intro p hp
    obtain ⟨z, hz⟩ := h0.exists_edgeOver_eq (e := p.val)
      ⟨M.mem_edgeSet_graph' _, fun h' ↦ hp (Subtype.ext (congrArg Subtype.val h'))⟩
    exact ⟨⟨z, M₀.mem_edgeSet_graph' z⟩, hz⟩
  obtain ⟨a₀, ha₀⟩ := hGF a hta
  obtain ⟨c₀, hc₀⟩ := hGF c htc
  have ha₀c₀ : a₀ ≠ c₀ := fun h1 ↦ hacne (Subtype.ext (by rw [← ha₀, ← hc₀, h1]))
  have hinc₀ : ∀ (z : E(M₀.graph)) (p : E(M.graph)), h0.edgeOver z.val = p.val →
      ∀ Z : V(M.graph), ContractsTo M₀ M Z A₀ → M.graph.Inc p.val Z.val →
      ¬ M.graph.IsDanglingEdge p.val → z ∈ M₀.graph.ndEdges A₀.val := by
    intro z p hz Z hZ hZp hpd
    refine ⟨(h0.inc_iff z A₀).mpr ⟨Z, hZ, by rw [hz]; exact hZp⟩, fun h1 ↦ hpd ?_⟩
    rw [← hz]
    exact (h0.isDanglingEdge_edgeOver_iff hg _).mpr h1
  have ha₀A := hinc₀ a₀ a ha₀ X hXA haX (not_isDanglingEdge_of_mem haD)
  have hc₀A := hinc₀ c₀ c hc₀ Y hYA hcY (not_isDanglingEdge_of_mem hcD)
  have hA₀nd : M₀.graph.ndEdges A₀.val = {a₀, c₀} := by
    refine Set.Subset.antisymm ?_ (by
      rintro y (rfl | rfl)
      exacts [ha₀A, hc₀A])
    rintro x ⟨hxi, hxd⟩
    obtain ⟨A, hA, hAx⟩ := (h0.inc_iff x A₀).mp hxi
    have hxd' : ¬ M.graph.IsDanglingEdge (h0.edgeOver x.val) := fun h1 ↦
      hxd ((h0.isDanglingEdge_edgeOver_iff hg _).mp h1)
    set p : E(M.graph) := ⟨h0.edgeOver x.val, M.mem_edgeSet_graph' _⟩ with hp
    have hpA : p ∈ M.graph.ndEdges A.val := ⟨hAx, hxd'⟩
    have hAd : ¬ M.graph.IsDanglingVertex A.val := not_isDanglingVertex_of_inc
      (by rw [edgeSet_deleteDangling]; exact ⟨p.prop, hxd'⟩) hAx
    have hpt : p ≠ b := fun h1 ↦ by
      have h2 : p.val.1 = t := by
        rw [h1]
        exact ht.symm
      exact (h0.edgeOver_mem x.val).2 h2
    rcases hXYr A hA hAd with rfl | rfl
    · rw [hXe] at hpA
      rcases hpA with h1 | h1
      · exact .inl (Subtype.ext (h0.edgeOver_injective
          ((congrArg Subtype.val h1).trans ha₀.symm)))
      · exact absurd h1 hpt
    · rw [hYe] at hpA
      rcases hpA with h1 | h1
      · exact absurd h1 hpt
      · exact .inr (Subtype.ext (h0.edgeOver_injective
          ((congrArg Subtype.val h1).trans hc₀.symm)))
  have hndA : M₀.graph.ndDegree A₀.val = 2 := by
    rw [ndDegree_eq_ncard_ndEdges, hA₀nd, Set.ncard_pair ha₀c₀]
  -- indices, images and labels of `ā`, `c̄`
  have hidx₀ : ∀ (z : E(M₀.graph)) (p : E(M.graph)), h0.edgeOver z.val = p.val →
      M₀.edgeIndex z = M.toDTMorphism.edgeIndex p := by
    intro z p hz
    rw [← h0.edgeIndex_edgeOver z]
    exact congrArg M.edgeIndex (Subtype.ext hz)
  have hmap₀ : ∀ (z : E(M₀.graph)) (p : E(M.graph)), h0.edgeOver z.val = p.val →
      ofContractEdge (M₀.toDTMorphism.edgeMap z) = M.toDTMorphism.edgeMap p := by
    intro z p hz
    exact Subtype.ext (congrArg (fun q : Σ s : E(T), Quotient (M.edgeRel s) ↦ q.1.val) hz)
  have hαβ : M₀.toDTMorphism.edgeMap a₀ ≠ M₀.toDTMorphism.edgeMap c₀ := by
    intro h1
    have h2 := congrArg ofContractEdge h1
    rw [hmap₀ a₀ a ha₀, hmap₀ c₀ c hc₀] at h2
    have h3 := hinje ⟨i, by omega⟩ ⟨i + 2, hi⟩ h2
    simp [Fin.ext_iff] at h3
  obtain ⟨ℓ, hℓ⟩ := W2.exists_labels h0 hM hg L
  have hlab : ∀ (z : E(M₀.graph)) (p : E(M.graph)), h0.edgeOver z.val = p.val → p.val ∈ h.val →
      z ∈ M₀.graph.ndEdges A₀.val → ℓ z = L.source h := by
    intro z p hz hp hzA
    obtain ⟨j, hj⟩ := Quotient.exists_rep z.val.2
    obtain ⟨hh', hmem, hl⟩ := hℓ A₀ z hzA j hj
    have h1 : h0.edgeOver z.val = ⟨ofContractEdge z.val.1, Quotient.mk _ j⟩ := by
      obtain ⟨⟨s', q⟩, hs'⟩ := z
      dsimp only at hj ⊢
      subst hj
      rfl
    rw [← h1, hz] at hmem
    rw [← hl, Subtype.ext ((val_eq_chain_of_mem hmem).trans (val_eq_chain_of_mem hp).symm)]
  have hℓa := hlab a₀ a ha₀ (hmemh _) ha₀A
  have hℓc := hlab c₀ c hc₀ (hmemh _) hc₀A
  -- the picture of `M` is `b`
  have hPMdata : PM.edgeData = {(M.toDTMorphism.edgeIndex a, L.source h)} := by
    have h1 : PM.edgeSize k₀ = M.toDTMorphism.edgeIndex a := by
      rw [← hsize k₀, hk₀, heq]
      rfl
    have h2 : PM.edgeLabel k₀ = L.source h := by
      obtain ⟨h'', h3, h4⟩ := hlabel k₀
      rw [← h4]
      rw [hk₀] at h3
      exact congrArg L.source (Subtype.ext ((val_eq_chain_of_mem h3).trans
        (val_eq_chain_of_mem (hmemh _)).symm))
    have h3 : (Finset.univ : Finset (Fin PM.length)) = {k₀} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun q _ ↦ hk1 q⟩
    simp [LocalPicture.edgeData, h3, h1, h2]
  -- the labels of all non-dangling edges of `G₀`
  set ℓ' : E(M₀.graph) → Fin m := fun e₀ ↦
    if hx : ∃ hh : E(combinatorialType M.graph), h0.edgeOver e₀.val ∈ hh.val then
      L.source hx.choose else L.tree t with hℓ'def
  have hℓ' : ∀ x : E(M₀.graph), ¬ M₀.graph.IsDanglingEdge x.val →
      ∃ hh : E(combinatorialType M.graph), h0.edgeOver x.val ∈ hh.val ∧ L.source hh = ℓ' x := by
    intro x hx
    have h1 : ∃ hh : E(combinatorialType M.graph), h0.edgeOver x.val ∈ hh.val := by
      have hd : ¬ M.graph.IsDanglingEdge (h0.edgeOver x.val) :=
        fun hd ↦ hx ((h0.isDanglingEdge_edgeOver_iff hg _).mp hd)
      have hmE : h0.edgeOver x.val ∈ E(M.graph.deleteDangling) := by
        rw [edgeSet_deleteDangling]; exact ⟨M.mem_edgeSet_graph' _, hd⟩
      exact ⟨⟨_, chain_mem_edgeSet_combinatorialType hG hgM hmE⟩, mem_chain_self hmE⟩
    refine ⟨h1.choose, h1.choose_spec, ?_⟩
    simp only [hℓ'def, h1, ↓reduceDIte]
  have hℓ'A : ∀ C₀ : V(M₀.graph), ∀ x ∈ M₀.graph.ndEdges C₀.val, ∀ j : Fin d,
      Quotient.mk _ j = x.val.2 → ∃ hh : E(combinatorialType M.graph),
        (⟨ofContractEdge x.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          hh.val ∧ L.source hh = ℓ' x := by
    intro C₀ x hx j hj
    obtain ⟨hh', hmem, hl⟩ := hℓ' x hx.2
    refine ⟨hh', ?_, hl⟩
    have : h0.edgeOver x.val = ⟨ofContractEdge x.val.1, Quotient.mk _ j⟩ := by
      obtain ⟨⟨s', q⟩, hs'⟩ := x
      dsimp only at hj ⊢
      subst hj
      rfl
    rw [← this]
    exact hmem
  have hℓ'h : ∀ (z : E(M₀.graph)) (p : E(M.graph)), h0.edgeOver z.val = p.val → p.val ∈ h.val →
      ¬ M₀.graph.IsDanglingEdge z.val → ℓ' z = L.source h := by
    intro z p hz hp hzd
    obtain ⟨hh', hmem, hl⟩ := hℓ' z hzd
    rw [hz] at hmem
    rw [← hl, Subtype.ext ((val_eq_chain_of_mem hmem).trans (val_eq_chain_of_mem hp).symm)]
  have hfa : ∀ s : E(T.contract {t.val}), M₀.toDTMorphism.edgeMap a₀ = s →
      {x ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap x = s} = {a₀} := by
    intro s hs
    ext x
    rw [hA₀nd]
    constructor
    · rintro ⟨rfl | rfl, hx⟩
      · rfl
      · exact absurd (hs.trans hx.symm) hαβ
    · rintro rfl
      exact ⟨.inl rfl, hs⟩
  have hfc : ∀ s : E(T.contract {t.val}), M₀.toDTMorphism.edgeMap c₀ = s →
      {x ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap x = s} = {c₀} := by
    intro s hs
    ext x
    rw [hA₀nd]
    constructor
    · rintro ⟨rfl | rfl, hx⟩
      · exact absurd (hx.trans hs.symm) hαβ
      · rfl
    · rintro rfl
      exact ⟨.inr rfl, hs⟩
  -- the other member: the one whose picture at `A₀` has the index of `e (i+2)`
  set k := M.toDTMorphism.edgeIndex a with hk
  set k' := M.toDTMorphism.edgeIndex c with hk'
  have hkk' : k' = k + 1 ∨ k = k' + 1 := by
    have h1 : M.toDTMorphism.edgeIndex b = k := heq.symm
    omega
  have hma : M₀.edgeIndex a₀ = k := hidx₀ a₀ a ha₀
  have hmc : M₀.edgeIndex c₀ = k' := hidx₀ c₀ c hc₀
  have haw : (T.contract {t.val}).Inc (M₀.toDTMorphism.edgeMap a₀).val
      (contractVertex {t.val} u).val := hA₀ ▸ M₀.toDTMorphism.map_inc ha₀A.1
  have hcw : (T.contract {t.val}).Inc (M₀.toDTMorphism.edgeMap c₀).val
      (contractVertex {t.val} u).val := hA₀ ▸ M₀.toDTMorphism.map_inc hc₀A.1
  have hcontr : ∀ (P : LocalPicture M₀ A₀ m) (n : ℕ), P.edgeData = {(n, L.source h)} →
      ∀ w : Fin m → ℝ, P.contribution w = w (L.source h) / n := by
    intro P n hP w
    rw [P.contribution_eq_edgeData, hP, Multiset.map_singleton, Multiset.sum_singleton]
  have hdu3 : T.degree u.val ≤ 3 := by
    have h1 : 0 ≤ M.toDTMorphism.change u := by
      rw [DTMorphism.change]
      exact finsum_nonneg fun A ↦ finsum_nonneg fun _ ↦ M.toDTMorphism.r_nonneg A
    omega
  obtain ⟨N, f, hN, hf, PN, hPN, hPNdata, hcol⟩ :
      ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit), N.datum.InPStar g M₀ ∧
        CompatibleVia L N.labelling f ∧ ∃ PN : LocalPicture M₀ A₀ m, N.HasPictureVia f A₀ PN ∧
        PN.edgeData = {(k', L.source h)} ∧ ∀ r, L.matrix r (L.tree t) +
          N.labelling.matrix r (L.tree t) =
            L.matrix r (L.tree (ofContractEdge (M₀.toDTMorphism.edgeMap a₀))) +
              L.matrix r (L.tree (ofContractEdge (M₀.toDTMorphism.edgeMap c₀))) := by
    rcases (by omega : T.degree u.val = 2 ∨ T.degree u.val = 3) with h2 | h3
    · -- Case {w2-r1-nd2}
      have hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2 := by
        rw [hdegw, h2]
      obtain ⟨N, f, x, PN, hN, hf, -, -, hPN, hPNdata⟩ :
          ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree))
            (P : LocalPicture M₀ A₀ m), N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧
            N.tree.Inc N.edge.val x.val ∧ (N.side f x ∩ W4.edgesAt t u).ncard = 1 ∧
            N.HasPictureVia f A₀ P ∧ P.edgeData = {(k', L.source h)} := by
        rcases hkk' with h4 | h4
        · refine W2.R1.Nd2.members_exist h0 huv hM hg hH hw A₀ hA₀ hrA hndA L ℓ (hℓ A₀)
            ⟨a₀, ha₀A⟩ ⟨c₀, hc₀A⟩ hαβ (by change M₀.edgeIndex c₀ = M₀.edgeIndex a₀ + 1; omega)
            1 _ (.inl ⟨rfl, ?_⟩)
          change _ = {(M₀.edgeIndex a₀ + 1, ℓ a₀)}
          rw [hma, hℓa, ← h4]
        · refine W2.R1.Nd2.members_exist h0 huv hM hg hH hw A₀ hA₀ hrA hndA L ℓ (hℓ A₀)
            ⟨c₀, hc₀A⟩ ⟨a₀, ha₀A⟩ hαβ.symm (by change M₀.edgeIndex a₀ = M₀.edgeIndex c₀ + 1; omega)
            1 _ (.inr ⟨rfl, ?_⟩)
          change _ = {(M₀.edgeIndex c₀, ℓ c₀)}
          rw [hmc, hℓc]
      refine ⟨N, f, hN, hf, PN, hPN, hPNdata, column_add_of_pictures h0 huv hM hg hm N hN f hf
        _ _ haw hcw ℓ' hℓ' fun C₀ hC₀ hC₀d ↦ ?_⟩
      -- at every vertex above `w₀` the two pictures carry all non-dangling edges
      have hsplit : ∀ w : Fin m → ℝ,
          (∑ᶠ e ∈ {e ∈ M₀.graph.ndEdges C₀.val | M₀.toDTMorphism.edgeMap e =
            M₀.toDTMorphism.edgeMap a₀}, w (ℓ' e) / M₀.edgeIndex e) +
          (∑ᶠ e ∈ {e ∈ M₀.graph.ndEdges C₀.val | M₀.toDTMorphism.edgeMap e =
            M₀.toDTMorphism.edgeMap c₀}, w (ℓ' e) / M₀.edgeIndex e) =
          ∑ᶠ e ∈ M₀.graph.ndEdges C₀.val, w (ℓ' e) / M₀.edgeIndex e := by
        intro w
        have : Finite E(M₀.graph) := by
          have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
          rw [edgeSet_graph]; infer_instance
        rw [← finsum_mem_union _ (Set.toFinite _) (Set.toFinite _)]
        · refine finsum_mem_congr ?_ fun _ _ ↦ rfl
          ext x'
          refine ⟨fun h5 ↦ h5.elim (·.1) (·.1), fun h5 ↦ ?_⟩
          have h6 : (T.contract {t.val}).Inc (M₀.toDTMorphism.edgeMap x').val
              (contractVertex {t.val} u).val := hC₀ ▸ M₀.toDTMorphism.map_inc h5.1
          obtain ⟨t₁, t₂, -, h12⟩ := exists_inc_iff_of_degree_eq_two hw
          rcases (h12 _).mp h6 with h7 | h7 <;> rcases (h12 _).mp haw with h8 | h8 <;>
            rcases (h12 _).mp hcw with h9 | h9
          all_goals
            first
            | exact .inl ⟨h5, h7.trans h8.symm⟩
            | exact .inr ⟨h5, h7.trans h9.symm⟩
            | exact absurd (h8.trans h9.symm) hαβ
        · exact Set.disjoint_left.mpr fun x' h5 h6 ↦ hαβ (h5.2.symm.trans h6.2)
      have hHH : Nat.card E(combinatorialType M₀.graph) =
          Nat.card E(combinatorialType M.graph) := by rw [hH, hHm]
      -- the two members with different pictures at a vertex with `r = 1`
      have htwo : ∀ (w : Fin m → ℝ) (C₁ : V(M₀.graph)),
          M₀.toDTMorphism.vertexMap C₁ = contractVertex {t.val} u →
          M₀.toDTMorphism.r C₁ = 1 → ∀ (P Q : LocalPicture M₀ C₁ m),
          N₀.HasPictureVia (Iso.refl M₀) C₁ P → N.HasPictureVia f C₁ Q → P.edgeData ≠ Q.edgeData →
          P.contribution w + Q.contribution w =
            ∑ᶠ e ∈ M₀.graph.ndEdges C₁.val, w (ℓ' e) / M₀.edgeIndex e := by
        intro w C₁ h1 h1r P Q hP hQ hne'
        have h5 := W2.R1.sum_contribution h0 huv hM hg hHH hw C₁ h1 h1r ℓ' (hℓ'A C₁) ![N₀, N]
          (fun q ↦ by fin_cases q <;> assumption)
          (fun q ↦ match q with | 0 => Iso.refl M₀ | 1 => f)
          (fun q ↦ by fin_cases q <;> assumption)
          (fun q ↦ match q with | 0 => P | 1 => Q)
          (fun q ↦ by fin_cases q <;> assumption) hne' w
        simpa [Fin.sum_univ_two] using h5
      have hdata : PM.edgeData ≠ PN.edgeData := by
        rw [hPMdata, hPNdata]
        intro h5
        have h6 := congrArg Prod.fst (Multiset.singleton_inj.mp h5)
        dsimp only at h6
        omega
      have hrC := hr2 C₀ hC₀
      by_cases hCA : C₀ = A₀
      · subst hCA
        refine ⟨PM, PN, hPM, hPN, fun w ↦ ?_⟩
        rw [hsplit]
        exact htwo w _ hA₀ hrA PM PN hPM hPN hdata
      obtain ⟨PM', hPM'⟩ := hpic N₀ hN₀ (Iso.refl M₀) C₀ hC₀ hC₀d
      obtain ⟨PN', hPN'⟩ := hpic N hN f C₀ hC₀ hC₀d
      refine ⟨PM', PN', hPM', hPN', fun w ↦ ?_⟩
      rw [hsplit]
      have hsumr : M₀.toDTMorphism.r C₀ ≤ 1 := by
        have h5 := M₀.toDTMorphism.r_add_r_le_change (A := C₀) (B := A₀) hCA (hC₀.trans hA₀.symm)
        rw [hC₀, hchw, hchv, hrA] at h5
        omega
      have hr01 : M₀.toDTMorphism.r C₀ = 0 ∨ M₀.toDTMorphism.r C₀ = 1 := by
        have := M₀.toDTMorphism.r_nonneg C₀
        omega
      rcases hr01 with h5 | h5
      · have hside : ∀ (K : CompatibleMember L M₀), K.datum.InPStar g M₀ → ∀ fK : M₀.Iso K.limit,
            CompatibleVia L K.labelling fK → ∀ z : V(K.tree), K.tree.Inc K.edge.val z.val →
            (K.side fK z ∩ W4.edgesAt t u).ncard = 1 := fun K hK fK hfK z hz ↦
          W2.R1.ncard_side_eq_one h0 huv hM hg hHH hw A₀ hA₀ hrA ℓ' (hℓ'A A₀) K hK fK hfK z hz
            (hpic K hK fK A₀ hA₀ hAnd).choose_spec
        have htm : ∀ (K : CompatibleMember L M₀), K.datum.InPStar g M₀ → ∀ fK : M₀.Iso K.limit,
            CompatibleVia L K.labelling fK → ∀ P : LocalPicture M₀ C₀ m, K.HasPictureVia fK C₀ P →
            2 * P.contribution w =
              ∑ᶠ e ∈ M₀.graph.ndEdges C₀.val, w (ℓ' e) / M₀.edgeIndex e := by
          intro K hK fK hfK P hP
          obtain ⟨z₁, z₂, hz⟩ : ∃ z₁ z₂ : V(K.tree), K.tree.IsLink K.edge.val z₁.val z₂.val := by
            obtain ⟨p, q, hpq⟩ := exists_isLink_of_mem_edgeSet K.edge.prop
            exact ⟨⟨p, hpq.left_mem⟩, ⟨q, hpq.right_mem⟩, hpq⟩
          exact W2.two_mul_contribution_r0 h0 huv hM hg hHH hw C₀ hC₀ h5 ℓ' (hℓ'A C₀) K hK fK hfK
            hz (hside K hK fK hfK z₁ hz.inc_left).le (hside K hK fK hfK z₂ hz.inc_right).le hP w
        have h6 := htm N₀ hN₀ (Iso.refl M₀) hf₀ PM' hPM'
        have h7 := htm N hN f hf PN' hPN'
        linarith
      · refine htwo w C₀ hC₀ h5 PM' PN' hPM' hPN' ?_
        exact W2.R1.edgeData_ne h0 huv hM hg hHH hw hA₀ hC₀ (Ne.symm hCA) hrA h5 ℓ' hℓ'A N₀ N
          hN₀ hN (Iso.refl M₀) f hf₀ hf hPM hPN hPM' hPN' hdata
    · -- Case {w3-r1-nd2}
      have hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3 := by
        rw [hdegw, h3]
      obtain ⟨N, f, x, PN, hN, hf, hx, hside, hPN, hPNdata⟩ :
          ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree))
            (P : LocalPicture M₀ A₀ m), N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧
            N.tree.Inc N.edge.val x.val ∧
            N.side f x ∩ W4.edgesAt t u = {M₀.toDTMorphism.edgeMap a₀} ∧
            N.HasPictureVia f A₀ P ∧ P.edgeData = {(k', L.source h)} := by
        rcases hkk' with h4 | h4
        · refine W3.Nd2.members_exist h0 huv hM hg hH hw A₀ hA₀ hrA hndA L ℓ (hℓ A₀)
            ⟨a₀, ha₀A⟩ ⟨c₀, hc₀A⟩ (fun h5 ↦ ha₀c₀ (congrArg Subtype.val h5))
            (by change M₀.edgeIndex a₀ ≤ M₀.edgeIndex c₀; omega) _ _ (.inl ⟨rfl, ?_⟩)
          change _ = {(M₀.edgeIndex a₀ + 1, ℓ a₀)}
          rw [hma, hℓa, ← h4]
        · refine W3.Nd2.members_exist h0 huv hM hg hH hw A₀ hA₀ hrA hndA L ℓ (hℓ A₀)
            ⟨c₀, hc₀A⟩ ⟨a₀, ha₀A⟩ (fun h5 ↦ ha₀c₀ (congrArg Subtype.val h5).symm)
            (by change M₀.edgeIndex c₀ ≤ M₀.edgeIndex a₀; omega) _ _ (.inr ⟨rfl, ?_⟩)
          change _ = {(M₀.edgeIndex c₀, ℓ c₀)}
          rw [hmc, hℓc]
      refine ⟨N, f, hN, hf, PN, hPN, hPNdata, column_add_of_pictures h0 huv hM hg hm N hN f hf
        _ _ haw hcw ℓ' hℓ' fun C₀ hC₀ hC₀d ↦ ?_⟩
      by_cases hCA : C₀ = A₀
      · subst hCA
        refine ⟨PM, PN, hPM, hPN, fun w ↦ ?_⟩
        rw [hfa _ rfl, hfc _ rfl, finsum_mem_singleton, finsum_mem_singleton,
          hℓ'h a₀ a ha₀ (hmemh _) ha₀A.2, hℓ'h c₀ c hc₀ (hmemh _) hc₀A.2, hma, hmc,
          hcontr PM k hPMdata w, hcontr PN k' hPNdata w]
      obtain ⟨PM', hPM'⟩ := hpic N₀ hN₀ (Iso.refl M₀) C₀ hC₀ hC₀d
      obtain ⟨PN', hPN'⟩ := hpic N hN f C₀ hC₀ hC₀d
      refine ⟨PM', PN', hPM', hPN', fun w ↦ ?_⟩
      have hr0 := W3.r_eq_zero_of_ne h0 huv hcm hg hw hA₀ hrA hC₀ hCA
      have hHH : Nat.card E(combinatorialType M₀.graph) =
          Nat.card E(combinatorialType M.graph) := by rw [hH, hHm]
      -- the side of `M` at `v` is the edge below `e (i+2)`
      set y : V(T) := v with hy
      have hMside : N₀.side (Iso.refl M₀) y ∩ W4.edgesAt t u =
          {M₀.toDTMorphism.edgeMap c₀} := by
        have hcv : T.Inc (M.toDTMorphism.edgeMap c).val v.val := M.toDTMorphism.map_inc hcY
        obtain ⟨t₁, t₂, -, h12⟩ := exists_inc_iff_of_degree_eq_two hvY
        have htv : T.Inc t.val v.val := huv.inc_right
        have hiff : ∀ s : E(T), T.Inc s.val v.val ↔ s = t ∨ s = M.toDTMorphism.edgeMap c := by
          intro s
          constructor
          · intro hs
            rcases (h12 s).mp hs with h5 | h5 <;> rcases (h12 t).mp htv with h6 | h6 <;>
              rcases (h12 _).mp hcv with h7 | h7
            all_goals
              first
              | exact .inl (h5.trans h6.symm)
              | exact .inr (h5.trans h7.symm)
              | exact absurd (h7.trans h6.symm) htc
          · rintro (rfl | rfl)
            exacts [htv, hcv]
        have hmc₀ := hmap₀ c₀ c hc₀
        ext s
        constructor
        · rintro ⟨hs, -⟩
          have hs' : T.Inc (ofContractEdge s).val v.val := hs
          rcases (hiff _).mp hs' with h5 | h5
          · exact absurd (Set.mem_singleton_iff.mpr (congrArg Subtype.val h5)) s.prop.2
          · have h6 := congrArg Subtype.val (h5.trans hmc₀.symm)
            exact Subtype.ext (by simpa using h6)
        · rintro rfl
          refine ⟨?_, hcw⟩
          change T.Inc (ofContractEdge (M₀.toDTMorphism.edgeMap c₀)).val v.val
          rw [hmc₀]
          exact hcv
      have h5 := W3.contribution_r0 h0 huv hM hg hHH hw C₀ hC₀ hr0 ℓ' (hℓ'A C₀) N₀ hN₀
        (Iso.refl M₀) hf₀ y huv.inc_right _ hMside hPM' w
      have h6 := W3.contribution_r0 h0 huv hM hg hHH hw C₀ hC₀ hr0 ℓ' (hℓ'A C₀) N hN
        f hf x hx _ hside hPN' w
      rw [h5, h6, add_comm]
  -- `N` is full-dimensional: its column of the new edge is that of `M` up to sign and two others
  have hNr : ∀ (r : Fin m) (j : Fin m), j ≠ L.tree t → L.matrix r j = N.labelling.matrix r j :=
    fun r j hj ↦ N.compatibleAt.matrix_apply_of_ne hg (N.genus_limit hM hg hN f) r hj
  have hdet : N.labelling.matrix.det = - L.matrix.det := by
    have hcolne : ∀ z : E(M₀.graph), L.tree (ofContractEdge (M₀.toDTMorphism.edgeMap z)) ≠
        L.tree t := fun z h1 ↦
      (M₀.toDTMorphism.edgeMap z).prop.2
        (Set.mem_singleton_iff.mpr (congrArg Subtype.val (L.tree.injective h1)))
    have h1 : N.labelling.matrix = L.matrix.updateCol (L.tree t)
        (fun r ↦ L.matrix r (L.tree (ofContractEdge (M₀.toDTMorphism.edgeMap a₀))) +
          L.matrix r (L.tree (ofContractEdge (M₀.toDTMorphism.edgeMap c₀))) +
          (-1 : ℝ) * L.matrix r (L.tree t)) := by
      ext r j
      rw [Matrix.updateCol_apply]
      split_ifs with hj
      · subst hj
        have := hcol r
        linarith
      · exact (hNr r j hj).symm
    have h2 : ∀ z : E(M₀.graph), (L.matrix.updateCol (L.tree t)
        (fun r ↦ L.matrix r (L.tree (ofContractEdge (M₀.toDTMorphism.edgeMap z))))).det = 0 := by
      intro z
      refine Matrix.det_zero_of_column_eq (hcolne z).symm fun r ↦ ?_
      rw [Matrix.updateCol_self, Matrix.updateCol_ne (hcolne z)]
    have h3 := Matrix.det_updateCol_smul L.matrix (L.tree t) (-1 : ℝ) (fun r ↦ L.matrix r (L.tree
        t))
    rw [show (fun r ↦ L.matrix r (L.tree t)) = fun r ↦ L.matrix r (L.tree t) from rfl,
      Matrix.updateCol_eq_self] at h3
    rw [h1]
    have h4 : (fun r ↦ L.matrix r (L.tree (ofContractEdge (M₀.toDTMorphism.edgeMap a₀))) +
          L.matrix r (L.tree (ofContractEdge (M₀.toDTMorphism.edgeMap c₀))) +
          (-1 : ℝ) * L.matrix r (L.tree t)) =
        (fun r ↦ L.matrix r (L.tree (ofContractEdge (M₀.toDTMorphism.edgeMap a₀)))) +
          (fun r ↦ L.matrix r (L.tree (ofContractEdge (M₀.toDTMorphism.edgeMap c₀)))) +
          (-1 : ℝ) • (fun r ↦ L.matrix r (L.tree t)) := rfl
    rw [h4, Matrix.det_updateCol_add, Matrix.det_updateCol_add, h2 a₀, h2 c₀, h3]
    ring
  have hNFD : N.datum.IsFD g := by
    refine (IsPossiblyFullDim.isFD_iff_det_ne_zero hN.1 hM.two_mul_degree_eq N.labelling).mpr ?_
    rw [hdet, neg_ne_zero]
    exact L.det_matrix_ne_zero hM
  -- the path in `N`
  have hinjB : Function.Injective fun j ↦ M.toDTMorphism.vertexMap (B j) := by
    have h1 : Function.Injective fun j ↦ (M.toDTMorphism.vertexMap (B j)).val :=
      hT.2.injective_of_isLink (fun j ↦ (M.toDTMorphism.vertexMap (B j)).val)
        (fun j ↦ (M.toDTMorphism.edgeMap (e j)).val)
        (fun j ↦ M.toDTMorphism.map_isLink (hlink j))
        fun j l hjl ↦ hinje j l (Subtype.ext hjl)
    exact fun j l hjl ↦ h1 (congrArg Subtype.val hjl)
  have hfirst : M.graph.ndDegree (B 0).val ≠ 2 := by
    intro h1
    have hd2 : M.graph.deleteDangling.degree (B 0).val = 2 := by
      rw [degree_eq_incidenceCount]
      exact h1
    have h0D := mem_edgeSet_deleteDangling_of_mem (hmemh ⟨0, by omega⟩)
    have h0i : M.graph.Inc (e ⟨0, by omega⟩).val (B 0).val := (hlink ⟨0, by omega⟩).inc_left
    obtain ⟨f', hf', hf'ne⟩ : ∃ f', f' ∈ M.graph.ndEdges (B 0).val ∧ f' ≠ e ⟨0, by omega⟩ := by
      have h4 : (M.graph.ndEdges (B 0).val).ncard = 2 := by
        rw [← ndDegree_eq_ncard_ndEdges]
        exact h1
      exact Set.exists_ne_of_one_lt_ncard (by omega) _
    have hf'h : f'.val ∈ h.val := DTMorphism.mem_of_inc_of_degree_eq_two hd2 (hmemh _) h0i
      (hf'.1.deleteDangling hf'.2).edge_mem hf'.1
    obtain ⟨j, hj⟩ := (hh _).mp hf'h
    have hjf : e j = f' := Subtype.ext hj
    have h2 : M.graph.Inc (e j).val (B 0).val := hjf.symm ▸ hf'.1
    rcases h2.eq_or_eq_of_isLink (hlink j) with h3 | h3
    · have h4 := hinjB (show M.toDTMorphism.vertexMap (B 0) = M.toDTMorphism.vertexMap (B
        j.castSucc)
        from congrArg _ (Subtype.ext h3))
      have h5 : j = ⟨0, by omega⟩ := Fin.ext (by simpa using (congrArg Fin.val h4).symm)
      exact hf'ne (hjf.symm.trans (congrArg e h5))
    · have h4 := hinjB (show M.toDTMorphism.vertexMap (B 0) = M.toDTMorphism.vertexMap (B j.succ)
        from congrArg _ (Subtype.ext h3))
      have h5 := congrArg Fin.val h4
      simp at h5
  have hlast : M.graph.ndDegree (B (Fin.last ν)).val ≠ 2 := by
    intro h1
    have hd2 : M.graph.deleteDangling.degree (B (Fin.last ν)).val = 2 := by
      rw [degree_eq_incidenceCount]
      exact h1
    set jl : Fin ν := ⟨ν - 1, by omega⟩ with hjl
    have hsl : jl.succ = Fin.last ν := Fin.ext (by simp [hjl]; omega)
    have h0i : M.graph.Inc (e jl).val (B (Fin.last ν)).val := hsl ▸ (hlink jl).inc_right
    obtain ⟨f', hf', hf'ne⟩ : ∃ f', f' ∈ M.graph.ndEdges (B (Fin.last ν)).val ∧ f' ≠ e jl := by
      have h4 : (M.graph.ndEdges (B (Fin.last ν)).val).ncard = 2 := by
        rw [← ndDegree_eq_ncard_ndEdges]; exact h1
      exact Set.exists_ne_of_one_lt_ncard (by omega) _
    have hf'h : f'.val ∈ h.val := DTMorphism.mem_of_inc_of_degree_eq_two hd2 (hmemh _) h0i
      (hf'.1.deleteDangling hf'.2).edge_mem hf'.1
    obtain ⟨j, hj⟩ := (hh _).mp hf'h
    have hjf : e j = f' := Subtype.ext hj
    have h2 : M.graph.Inc (e j).val (B (Fin.last ν)).val := hjf.symm ▸ hf'.1
    rcases h2.eq_or_eq_of_isLink (hlink j) with h3 | h3
    · have h4 := hinjB (show M.toDTMorphism.vertexMap (B (Fin.last ν)) =
          M.toDTMorphism.vertexMap (B j.castSucc) from congrArg _ (Subtype.ext h3))
      have h5 := congrArg Fin.val h4
      simp at h5
      omega
    · have h4 := hinjB (show M.toDTMorphism.vertexMap (B (Fin.last ν)) =
          M.toDTMorphism.vertexMap (B j.succ) from congrArg _ (Subtype.ext h3))
      have h5 := congrArg Fin.val h4
      simp at h5
      exact hf'ne (hjf.symm.trans (congrArg e (Fin.ext (by simp [hjl]; omega))))
  have hlen' : PN.length = 1 := by
    have h1 := congrArg Multiset.card hPNdata
    simpa [LocalPicture.edgeData] using h1
  obtain ⟨h', B', e', k₁, hsrc, he'inj, hlinkN, hmemN, hedge, hidxN⟩ :=
    exists_path_of_picture h0 huv hM hg N hN f h B e he hlink hh hi ht.symm hinje hinjB rfl rfl
      (fun j hj ↦ (hinner j hj).2) hfirst hlast A₀ hA₀ a₀ c₀ ha₀ hc₀ hA₀nd PN hPN hlen'
  have hPNk : (PN.edgeSize k₁, PN.edgeLabel k₁) = (k', L.source h) := by
    have h1 : (PN.edgeSize k₁, PN.edgeLabel k₁) ∈ PN.edgeData :=
      Multiset.mem_map.mpr ⟨k₁, Finset.mem_univ_val _, rfl⟩
    rwa [hPNdata, Multiset.mem_singleton] at h1
  refine ⟨M₀, N, h0, hNFD, ⟨h', B', e', hsrc.trans (congrArg Prod.snd hPNk), he'inj, hlinkN,
    hmemN, hedge, fun j ↦ ?_⟩, fun r ↦ ?_⟩
  · rw [hidxN j]
    split_ifs
    exacts [congrArg Prod.fst hPNk, rfl]
  · have h1 := hcol r
    rw [hmap₀ a₀ a ha₀, hmap₀ c₀ c hc₀] at h1
    exact h1

end GluingDatum

end DV19
