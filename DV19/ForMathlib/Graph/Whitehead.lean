/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.Genus
public import DV19.ForMathlib.Graph.Contract
public import DV19.ForMathlib.Graph.OfEnds
public import DV19.ForMathlib.Graph.IncMult
public import DV19.ForMathlib.Graph.Subdivide

/-!
# Whitehead moves of graphs

A *Whitehead move* at a non-loop edge `h = uv` exchanges an end at `u` of an edge `a ≠ h` with an
end at `v` of an edge `b ≠ h` (`a ≠ b`): Pflueger's dart swap. Loops and parallel edges are
allowed; an edge parallel to `h` may become a loop. The vertex and edge sets, the valencies, the
genus and connectivity are kept, and contracting `h` gives the same graph on both sides
(`Graph.IsWhiteheadMoveAt.exists_contractIso`), which is how the walls of the tropical moduli
space see the move (Var26, step 4 of Theorem 1).

## Main definitions

* `Graph.moveEnd`: one end of an edge re-attached at another vertex.
* `Graph.IsWhiteheadMoveAt`, `Graph.IsWhiteheadMove`, `.symm`.
* `Graph.IsWhiteheadMoveAt.degree_eq`, `.connected`, `.genus_eq`, `.vertexSet_eq`, `.edgeSet_eq`
  and their versions along `Relation.ReflTransGen`.
* `Graph.IsWhiteheadMoveAt.exists_contractIso`: `H/h ≅ H'/h`, the identity on edges.
* `Graph.IsWhiteheadMove.exists_of_iso`, `Graph.exists_reflTransGen_of_iso`: moves are carried along
  isomorphisms.
-/

@[expose] public section

open Graph

namespace Graph

variable {α β : Type*} {H : Graph α β} {a e : β} {u v x y : α}

/-- The edge `a`, with one of its ends at `u` moved to `v`: if `a` links `u` and `w` it now links
`v` and `w` (a loop at `u` becomes an edge from `v` to `u`). Every other edge keeps its ends, and
the vertex set is kept. -/
def moveEnd (H : Graph α β) (a : β) (u v : α) : Graph α β where
  vertexSet := V(H)
  IsLink e x y := (e = a ∧ v ∈ V(H) ∧ ((x = v ∧ H.IsLink a u y) ∨ (y = v ∧ H.IsLink a u x))) ∨
    (e ≠ a ∧ H.IsLink e x y)
  isLink_symm e _ := ⟨fun x y h ↦ by
    rcases h with ⟨he, hv, h⟩ | ⟨he, h⟩
    · exact .inl ⟨he, hv, h.symm⟩
    · exact .inr ⟨he, h.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink e x y z w h h' := by
    rcases h with ⟨rfl, -, h⟩ | ⟨he, h⟩ <;> rcases h' with ⟨he', -, h'⟩ | ⟨he', h'⟩
    · rcases h with ⟨rfl, hy⟩ | ⟨rfl, hx⟩ <;> rcases h' with ⟨rfl, hw⟩ | ⟨rfl, hz⟩
      · exact .inl rfl
      · exact .inr rfl
      · exact .inr (hx.right_unique hw)
      · exact .inl (hx.right_unique hz)
    · exact absurd rfl he'
    · exact absurd he' he
    · exact H.eq_or_eq_of_isLink_of_isLink h h'
  left_mem_of_isLink e x y h := by
    rcases h with ⟨-, hv, ⟨rfl, -⟩ | ⟨-, hx⟩⟩ | ⟨-, h⟩
    · exact hv
    · exact hx.right_mem
    · exact h.left_mem

theorem moveEnd_isLink_self :
    (H.moveEnd a u v).IsLink a x y ↔
      v ∈ V(H) ∧ ((x = v ∧ H.IsLink a u y) ∨ (y = v ∧ H.IsLink a u x)) :=
  ⟨fun h ↦ h.elim (fun h ↦ h.2) fun h ↦ absurd rfl h.1, fun h ↦ .inl ⟨rfl, h⟩⟩

theorem moveEnd_isLink_of_ne (he : e ≠ a) : (H.moveEnd a u v).IsLink e x y ↔ H.IsLink e x y :=
  ⟨fun h ↦ h.elim (fun h ↦ absurd h.1 he) fun h ↦ h.2, fun h ↦ .inr ⟨he, h⟩⟩

@[simp]
theorem vertexSet_moveEnd : V(H.moveEnd a u v) = V(H) := rfl

/-- If `a` meets `u` and `v` is a vertex, the edge set is kept. -/
theorem edgeSet_moveEnd (ha : H.Inc a u) (hv : v ∈ V(H)) : E(H.moveEnd a u v) = E(H) := by
  ext e
  rw [(H.moveEnd a u v).edge_mem_iff_exists_isLink, H.edge_mem_iff_exists_isLink]
  by_cases he : e = a
  · subst he
    obtain ⟨w, hw⟩ := ha
    exact ⟨fun _ ↦ ⟨u, w, hw⟩, fun _ ↦ ⟨v, w, moveEnd_isLink_self.mpr ⟨hv, .inl ⟨rfl, hw⟩⟩⟩⟩
  · simp only [moveEnd_isLink_of_ne he]

/-- Moving an end of `a` from `u` to the vertex `v` and back gives the graph back. -/
theorem moveEnd_moveEnd_self (ha : H.Inc a u) (hu : u ∈ V(H)) (hv : v ∈ V(H)) :
    (H.moveEnd a u v).moveEnd a v u = H := by
  refine Graph.ext rfl fun e x y ↦ ?_
  by_cases he : e = a
  · subst he
    simp only [moveEnd_isLink_self, vertexSet_moveEnd, hu, hv, true_and]
    constructor
    · rintro (⟨rfl, hy | ⟨rfl, hy⟩⟩ | ⟨rfl, hx | ⟨rfl, hx⟩⟩)
      · exact hy
      · exact hy
      · exact hx.symm
      · exact hx.symm
    · intro hxy
      rcases ha.eq_or_eq_of_isLink hxy with rfl | rfl
      · exact .inl ⟨rfl, .inl hxy⟩
      · exact .inr ⟨rfl, .inl hxy.symm⟩
  · simp only [moveEnd_isLink_of_ne he]

/-- Moves of ends of two different edges commute. -/
theorem moveEnd_comm {b : β} (hab : a ≠ b) (u' v' : α) :
    (H.moveEnd a u v).moveEnd b u' v' = (H.moveEnd b u' v').moveEnd a u v := by
  refine Graph.ext rfl fun e x y ↦ ?_
  by_cases hea : e = a
  · subst hea
    simp only [moveEnd_isLink_self, moveEnd_isLink_of_ne hab, vertexSet_moveEnd]
  by_cases heb : e = b
  · subst heb
    simp only [moveEnd_isLink_self, moveEnd_isLink_of_ne (Ne.symm hab), vertexSet_moveEnd]
  · simp only [moveEnd_isLink_of_ne hea, moveEnd_isLink_of_ne heb]

theorem Inc.moveEnd_of_ne {b : β} (hb : H.Inc b x) (hab : b ≠ a) : (H.moveEnd a u v).Inc b x := by
  obtain ⟨y, hy⟩ := hb
  exact ⟨y, (moveEnd_isLink_of_ne hab).mpr hy⟩

/-- After the move, `a` meets `v`. -/
theorem Inc.moveEnd_self (ha : H.Inc a u) (hv : v ∈ V(H)) : (H.moveEnd a u v).Inc a v := by
  obtain ⟨w, hw⟩ := ha
  exact ⟨w, moveEnd_isLink_self.mpr ⟨hv, .inl ⟨rfl, hw⟩⟩⟩

/-- A Whitehead move at the non-loop edge `h = uv` (Pflueger's dart swap): the edge `a ≠ h` at
`u` and the edge `b ≠ h` at `v`, `a ≠ b`, exchange those ends; `H'` is the result. -/
def IsWhiteheadMoveAt (H H' : Graph α β) (h a b : β) (u v : α) : Prop :=
  H.IsLink h u v ∧ u ≠ v ∧ a ≠ h ∧ b ≠ h ∧ a ≠ b ∧ H.Inc a u ∧ H.Inc b v ∧
    H' = (H.moveEnd a u v).moveEnd b v u

/-- A Whitehead move, somewhere. -/
def IsWhiteheadMove (H H' : Graph α β) : Prop :=
  ∃ h a b u v, IsWhiteheadMoveAt H H' h a b u v

namespace IsWhiteheadMoveAt

variable {H' : Graph α β} {h a b : β}

theorem vertexSet_eq (hm : IsWhiteheadMoveAt H H' h a b u v) : V(H') = V(H) := by
  rw [hm.2.2.2.2.2.2.2]
  rfl

theorem edgeSet_eq (hm : IsWhiteheadMoveAt H H' h a b u v) : E(H') = E(H) := by
  obtain ⟨hh, -, -, -, hab, ha, hb, rfl⟩ := hm
  rw [edgeSet_moveEnd (hb.moveEnd_of_ne (Ne.symm hab)) hh.left_mem, edgeSet_moveEnd ha hh.right_mem]

theorem genus_eq (hm : IsWhiteheadMoveAt H H' h a b u v) : H'.genus = H.genus := by
  rw [genus_def, genus_def, hm.vertexSet_eq, hm.edgeSet_eq]

/-- The edge `h` is untouched. -/
theorem isLink_h (hm : IsWhiteheadMoveAt H H' h a b u v) : H'.IsLink h u v := by
  obtain ⟨hh, -, hah, hbh, -, -, -, rfl⟩ := hm
  exact (moveEnd_isLink_of_ne hbh.symm).mpr ((moveEnd_isLink_of_ne hah.symm).mpr hh)

/-- The move back, at the same edge `h`: now `b` meets `u` and `a` meets `v`. -/
theorem symm (hm : IsWhiteheadMoveAt H H' h a b u v) : IsWhiteheadMoveAt H' H h b a u v := by
  have hh' := hm.isLink_h
  obtain ⟨hh, huv, hah, hbh, hab, ha, hb, rfl⟩ := hm
  have hb' : (H.moveEnd a u v).Inc b v := hb.moveEnd_of_ne (Ne.symm hab)
  refine ⟨hh', huv, hbh, hah, Ne.symm hab, hb'.moveEnd_self hh.left_mem,
    (ha.moveEnd_self hh.right_mem).moveEnd_of_ne hab, ?_⟩
  rw [moveEnd_moveEnd_self hb' hh.right_mem hh.left_mem,
    moveEnd_moveEnd_self ha hh.left_mem hh.right_mem]

end IsWhiteheadMoveAt

/-- An edge with the same links in two graphs meets each vertex as often in both. -/
theorem incMult_congr {G G' : Graph α β} (h : ∀ x y, G.IsLink e x y ↔ G'.IsLink e x y) (x : α) :
    G.incMult e x = G'.incMult e x := by
  have hl : G.IsLoopAt e x ↔ G'.IsLoopAt e x := h x x
  have hi : G.Inc e x ↔ G'.Inc e x := exists_congr fun y ↦ h x y
  by_cases h1 : G.IsLoopAt e x
  · simp [incMult, h1, hl.mp h1]
  · by_cases h2 : G.Inc e x
    · simp [incMult, h1, h2, hl.not.mp h1, hi.mp h2]
    · simp [incMult, h1, h2, hl.not.mp h1, hi.not.mp h2]

namespace IsWhiteheadMoveAt

variable {H' : Graph α β} {h a b : β}

/-- After the move, `a` links `v` and the other end `w` of `a` at `u`. -/
theorem isLink_a (hm : IsWhiteheadMoveAt H H' h a b u v) {w : α} (hw : H.IsLink a u w) :
    H'.IsLink a v w := by
  obtain ⟨hh, -, -, -, hab, -, -, rfl⟩ := hm
  exact (moveEnd_isLink_of_ne hab).mpr (moveEnd_isLink_self.mpr ⟨hh.right_mem, .inl ⟨rfl, hw⟩⟩)

/-- After the move, `b` links `u` and the other end `z` of `b` at `v`. -/
theorem isLink_b (hm : IsWhiteheadMoveAt H H' h a b u v) {z : α} (hz : H.IsLink b v z) :
    H'.IsLink b u z := by
  obtain ⟨hh, -, -, -, hab, -, -, rfl⟩ := hm
  exact moveEnd_isLink_self.mpr ⟨hh.left_mem, .inl ⟨rfl,
    (moveEnd_isLink_of_ne (Ne.symm hab)).mpr hz⟩⟩

/-- Every other edge keeps its links. -/
theorem isLink_of_ne (hm : IsWhiteheadMoveAt H H' h a b u v) {e : β} (hea : e ≠ a) (heb : e ≠ b)
    {x y : α} : H'.IsLink e x y ↔ H.IsLink e x y := by
  obtain ⟨-, -, -, -, -, -, -, rfl⟩ := hm
  rw [moveEnd_isLink_of_ne heb, moveEnd_isLink_of_ne hea]

/-- The valencies are kept: `u` gives up an end of `a` and gets one of `b`, and `v` the reverse. -/
theorem degree_eq [Finite E(H)] (hm : IsWhiteheadMoveAt H H' h a b u v) (x : α) :
    H'.degree x = H.degree x := by
  classical
  have hE := hm.edgeSet_eq
  have : Finite E(H') := by rw [hE]; infer_instance
  obtain ⟨w, hw⟩ := hm.2.2.2.2.2.1
  obtain ⟨z, hz⟩ := hm.2.2.2.2.2.2.1
  have hab := hm.2.2.2.2.1
  have hfin : (Set.toFinite E(H')).toFinset = (Set.toFinite E(H)).toFinset := by
    ext e
    simp [hE]
  have haF : a ∈ (Set.toFinite E(H)).toFinset := by simpa using hw.edge_mem
  have hbF : b ∈ ((Set.toFinite E(H)).toFinset.erase a) :=
    Finset.mem_erase.mpr ⟨Ne.symm hab, by simpa using hz.edge_mem⟩
  rw [degree_eq_sum_toFinset_incMult, degree_eq_sum_toFinset_incMult, hfin,
    ← Finset.add_sum_erase _ _ haF, ← Finset.add_sum_erase _ _ haF,
    ← Finset.add_sum_erase _ _ hbF, ← Finset.add_sum_erase _ _ hbF,
    Finset.sum_congr rfl fun e he ↦ incMult_congr (fun x y ↦ hm.isLink_of_ne
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase he))
      (Finset.ne_of_mem_erase he)) x,
    (hm.isLink_a hw).incMult_eq_count, (hm.isLink_b hz).incMult_eq_count,
    hw.incMult_eq_count, hz.incMult_eq_count, ← add_assoc, ← add_assoc]
  congr 1
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  split_ifs <;> omega

/-- Connectivity is kept: the ends of `a` and of `b` stay joined through `h`. -/
theorem connected (hm : IsWhiteheadMoveAt H H' h a b u v) (hH : H.Connected) : H'.Connected := by
  have hV := hm.vertexSet_eq
  have hh' := hm.isLink_h
  refine connected_iff_forall_reachable.mpr ⟨by rw [hV]; exact hH.nonempty,
    fun x y hx hy ↦ ?_⟩
  rw [hV] at hx hy
  refine (hH.reachable hx hy).of_forall_isLink id (fun f p q hpq ↦ ?_) (by rw [hV]; exact hx)
  by_cases hfa : f = a
  · subst hfa
    obtain ⟨w, hw⟩ := hm.2.2.2.2.2.1
    have r : H'.Reachable u w := hh'.reachable.trans (hm.isLink_a hw).reachable
    rcases hpq.eq_and_eq_or_eq_and_eq hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact r
    · exact r.symm
  by_cases hfb : f = b
  · subst hfb
    obtain ⟨z, hz⟩ := hm.2.2.2.2.2.2.1
    have r : H'.Reachable v z := hh'.reachable.symm.trans (hm.isLink_b hz).reachable
    rcases hpq.eq_and_eq_or_eq_and_eq hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact r
    · exact r.symm
  · exact ((hm.isLink_of_ne hfa hfb).mpr hpq).reachable

/-- The walls see no difference: contracting `h` gives the same graph before and after the move,
by an isomorphism that is the identity on the edges (the classes of `u` and `v` merge). -/
theorem exists_contractIso (hm : IsWhiteheadMoveAt H H' h a b u v) :
    ∃ φ : (H.contract {h}).Iso (H'.contract {h}), ∀ e, (φ.edgeEquiv e).val = e.val := by
  obtain ⟨w, hw⟩ := hm.2.2.2.2.2.1
  obtain ⟨z, hz⟩ := hm.2.2.2.2.2.2.1
  have hha : h ≠ a := hm.2.2.1.symm
  have hhb : h ≠ b := hm.2.2.2.1.symm
  have hrel : ∀ x y, H.ContractLink {h} x y ↔ H'.ContractLink {h} x y := fun x y ↦ by
    simp only [ContractLink, Set.mem_singleton_iff, exists_eq_left, hm.isLink_of_ne hha hhb]
  let q : Quot (H.ContractLink {h}) ≃ Quot (H'.ContractLink {h}) :=
    Quot.congr (Equiv.refl α) fun x y ↦ hrel x y
  have hq : ∀ x, q (Quot.mk _ x) = Quot.mk _ x := fun _ ↦ rfl
  have hmk : ∀ p x, Quot.mk (H'.ContractLink {h}) p = Quot.mk _ x ↔
      Quot.mk (H.ContractLink {h}) p = Quot.mk _ x := fun p x ↦
    ⟨fun h' ↦ q.injective (by rw [hq, hq, h']), fun h' ↦ by rw [← hq, ← hq, h']⟩
  have huv : Quot.mk (H.ContractLink {h}) u = Quot.mk _ v := Quot.sound ⟨h, rfl, hm.1⟩
  have hV := hm.vertexSet_eq
  refine ⟨{ vertexEquiv := q.subtypeEquiv fun X ↦ ?_,
            edgeEquiv := Set.equivOfEq (by rw [edgeSet_contract, edgeSet_contract, hm.edgeSet_eq])
            map_isLink_iff := fun e X Y ↦ ?_ }, fun _ ↦ rfl⟩
  · induction X using Quot.ind with | mk x => ?_
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact ⟨y, by rwa [hV], by rw [← hq y, hyx]⟩
    · rintro ⟨y, hy, hyx⟩
      exact ⟨y, by rwa [hV] at hy, q.injective (by rw [hq, hyx])⟩
  · obtain ⟨X, hX⟩ := X
    obtain ⟨Y, hY⟩ := Y
    obtain ⟨x, rfl⟩ := Quot.exists_rep X
    obtain ⟨y, rfl⟩ := Quot.exists_rep Y
    change (H'.contract {h}).IsLink e.val (Quot.mk _ x) (Quot.mk _ y) ↔
      (H.contract {h}).IsLink e.val (Quot.mk _ x) (Quot.mk _ y)
    rw [contract_isLink, contract_isLink]
    refine and_congr_left fun _ ↦ ?_
    by_cases hea : e.val = a
    · rw [hea]
      constructor
      · rintro ⟨p, r, hpr, hpx, hry⟩
        rw [hmk] at hpx hry
        rcases hpr.eq_and_eq_or_eq_and_eq (hm.isLink_a hw) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨u, r, hw, huv.trans hpx, hry⟩
        · exact ⟨p, u, hw.symm, hpx, huv.trans hry⟩
      · rintro ⟨p, r, hpr, hpx, hry⟩
        rcases hpr.eq_and_eq_or_eq_and_eq hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨v, r, hm.isLink_a hw, (hmk _ _).mpr (huv.symm.trans hpx), (hmk _ _).mpr hry⟩
        · exact ⟨p, v, (hm.isLink_a hw).symm, (hmk _ _).mpr hpx,
            (hmk _ _).mpr (huv.symm.trans hry)⟩
    by_cases heb : e.val = b
    · rw [heb]
      constructor
      · rintro ⟨p, r, hpr, hpx, hry⟩
        rw [hmk] at hpx hry
        rcases hpr.eq_and_eq_or_eq_and_eq (hm.isLink_b hz) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨v, r, hz, huv.symm.trans hpx, hry⟩
        · exact ⟨p, v, hz.symm, hpx, huv.symm.trans hry⟩
      · rintro ⟨p, r, hpr, hpx, hry⟩
        rcases hpr.eq_and_eq_or_eq_and_eq hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨u, r, hm.isLink_b hz, (hmk _ _).mpr (huv.trans hpx), (hmk _ _).mpr hry⟩
        · exact ⟨p, u, (hm.isLink_b hz).symm, (hmk _ _).mpr hpx,
            (hmk _ _).mpr (huv.trans hry)⟩
    · simp only [hm.isLink_of_ne hea heb, hmk]

end IsWhiteheadMoveAt

theorem IsWhiteheadMove.symm {H' : Graph α β} (hm : IsWhiteheadMove H H') :
    IsWhiteheadMove H' H := by
  obtain ⟨h, a, b, u, v, hm⟩ := hm
  exact ⟨h, b, a, u, v, hm.symm⟩

section Transport

variable {α' β' : Type*}

/-- An isomorphism carries a moved end along: `G.moveEnd a u v ≅ G'.moveEnd φ(a) φ(u) φ(v)`, by
the same maps on vertices and edges. -/
theorem Iso.exists_moveEnd {G : Graph α β} {G' : Graph α' β'} (φ : G.Iso G') (a : E(G))
    (u v : V(G)) (hinc : G.Inc a.val u.val) :
    ∃ ψ : (G.moveEnd a.val u.val v.val).Iso
        (G'.moveEnd (φ.edgeEquiv a).val (φ.vertexEquiv u).val (φ.vertexEquiv v).val),
      (∀ x : V(G), (ψ.vertexEquiv x).val = (φ.vertexEquiv x).val) ∧
      ∀ (e : E(G)) (he : e.val ∈ E(G.moveEnd a.val u.val v.val)),
        (ψ.edgeEquiv ⟨e.val, he⟩).val = (φ.edgeEquiv e).val := by
  have hE : E(G.moveEnd a.val u.val v.val) = E(G) := edgeSet_moveEnd hinc v.prop
  have hinc' : G'.Inc (φ.edgeEquiv a).val (φ.vertexEquiv u).val := (φ.map_inc_iff a u).mpr hinc
  have hE' : E(G'.moveEnd (φ.edgeEquiv a).val (φ.vertexEquiv u).val (φ.vertexEquiv v).val) =
      E(G') := edgeSet_moveEnd hinc' (φ.vertexEquiv v).prop
  have hx : ∀ p q : V(G), (φ.vertexEquiv p).val = (φ.vertexEquiv q).val ↔ p.val = q.val :=
    fun p q ↦ by rw [← Subtype.ext_iff, ← Subtype.ext_iff, φ.vertexEquiv.apply_eq_iff_eq]
  refine ⟨{ vertexEquiv := φ.vertexEquiv
            edgeEquiv := (Set.equivOfEq hE).trans (φ.edgeEquiv.trans (Set.equivOfEq hE'.symm))
            map_isLink_iff := fun e x y ↦ ?_ }, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  set e₀ : E(G) := ⟨e.val, (Set.ext_iff.mp hE e.val).mp e.prop⟩
  change (G'.moveEnd _ _ _).IsLink (φ.edgeEquiv e₀).val (φ.vertexEquiv x).val
    (φ.vertexEquiv y).val ↔ (G.moveEnd _ _ _).IsLink e₀.val x.val y.val
  by_cases hea : e₀ = a
  · rw [hea, moveEnd_isLink_self, moveEnd_isLink_self]
    simp only [(φ.vertexEquiv v).prop, v.prop, true_and]
    exact or_congr (and_congr (hx x v) (φ.map_isLink_iff a u y))
      (and_congr (hx y v) (φ.map_isLink_iff a u x))
  · have hne : (φ.edgeEquiv e₀).val ≠ (φ.edgeEquiv a).val := fun h' ↦
      hea (φ.edgeEquiv.injective (Subtype.ext h'))
    have hne' : e₀.val ≠ a.val := fun h' ↦ hea (Subtype.ext h')
    rw [moveEnd_isLink_of_ne hne, moveEnd_isLink_of_ne hne']
    exact φ.map_isLink_iff e₀ x y

/-- A Whitehead move is carried along an isomorphism: a move of `H₁` gives a move of any `H₂ ≅ H₁`
with isomorphic results. -/
theorem IsWhiteheadMoveAt.exists_of_iso {H' : Graph α β} {h a b : β} {H₂ : Graph α' β'}
    (φ : H.Iso H₂) (hm : IsWhiteheadMoveAt H H' h a b u v) :
    ∃ K₂ : Graph α' β', IsWhiteheadMove H₂ K₂ ∧ Nonempty (H'.Iso K₂) := by
  obtain ⟨hh, huv, hah, hbh, hab, ha, hb, rfl⟩ := hm
  set a₀ : E(H) := ⟨a, ha.edge_mem⟩
  set b₀ : E(H) := ⟨b, hb.edge_mem⟩
  set h₀ : E(H) := ⟨h, hh.edge_mem⟩
  set u₀ : V(H) := ⟨u, hh.left_mem⟩
  set v₀ : V(H) := ⟨v, hh.right_mem⟩
  obtain ⟨ψ₁, hv₁, he₁⟩ := φ.exists_moveEnd a₀ u₀ v₀ ha
  have hb₁ : b ∈ E(H.moveEnd a u v) := by
    rw [edgeSet_moveEnd ha hh.right_mem]
    exact hb.edge_mem
  obtain ⟨ψ₂, -, -⟩ := ψ₁.exists_moveEnd ⟨b, hb₁⟩ v₀ u₀ (hb.moveEnd_of_ne (Ne.symm hab))
  have hvv : ∀ p q : V(H), (φ.vertexEquiv p).val = (φ.vertexEquiv q).val → p = q := fun p q h' ↦
    φ.vertexEquiv.injective (Subtype.ext h')
  have hee : ∀ p q : E(H), (φ.edgeEquiv p).val = (φ.edgeEquiv q).val → p = q := fun p q h' ↦
    φ.edgeEquiv.injective (Subtype.ext h')
  refine ⟨_, ⟨(φ.edgeEquiv h₀).val, (φ.edgeEquiv a₀).val, (φ.edgeEquiv b₀).val,
    (φ.vertexEquiv u₀).val, (φ.vertexEquiv v₀).val, (φ.map_isLink_iff h₀ u₀ v₀).mpr hh,
    fun h' ↦ huv (congrArg Subtype.val (hvv _ _ h')),
    fun h' ↦ hah (congrArg Subtype.val (hee _ _ h')),
    fun h' ↦ hbh (congrArg Subtype.val (hee _ _ h')),
    fun h' ↦ hab (congrArg Subtype.val (hee _ _ h')), (φ.map_inc_iff a₀ u₀).mpr ha,
    (φ.map_inc_iff b₀ v₀).mpr hb, ?_⟩, ⟨ψ₂⟩⟩
  rw [he₁ b₀ hb₁, hv₁ u₀, hv₁ v₀]

theorem IsWhiteheadMove.exists_of_iso {H' : Graph α β} {H₂ : Graph α' β'} (φ : H.Iso H₂)
    (hm : IsWhiteheadMove H H') :
    ∃ K₂ : Graph α' β', IsWhiteheadMove H₂ K₂ ∧ Nonempty (H'.Iso K₂) :=
  let ⟨_, _, _, _, _, hm⟩ := hm
  hm.exists_of_iso φ

/-- A sequence of Whitehead moves is carried along an isomorphism. -/
theorem exists_reflTransGen_of_iso {H' : Graph α β} {H₂ : Graph α' β'} (φ : H.Iso H₂)
    (hm : Relation.ReflTransGen IsWhiteheadMove H H') :
    ∃ K₂ : Graph α' β', Relation.ReflTransGen IsWhiteheadMove H₂ K₂ ∧ Nonempty (H'.Iso K₂) := by
  induction hm with
  | refl => exact ⟨H₂, .refl, ⟨φ⟩⟩
  | tail _ hstep ih =>
    obtain ⟨K, hK, ⟨χ⟩⟩ := ih
    obtain ⟨K₂, hK₂, hiso⟩ := hstep.exists_of_iso χ
    exact ⟨K₂, hK.tail hK₂, hiso⟩

end Transport

section Chains

variable {H' : Graph α β}

theorem IsWhiteheadMove.vertexSet_eq (hm : IsWhiteheadMove H H') : V(H') = V(H) :=
  let ⟨_, _, _, _, _, hm⟩ := hm
  hm.vertexSet_eq

theorem IsWhiteheadMove.edgeSet_eq (hm : IsWhiteheadMove H H') : E(H') = E(H) :=
  let ⟨_, _, _, _, _, hm⟩ := hm
  hm.edgeSet_eq

theorem IsWhiteheadMove.degree_eq [Finite E(H)] (hm : IsWhiteheadMove H H') (x : α) :
    H'.degree x = H.degree x :=
  let ⟨_, _, _, _, _, hm⟩ := hm
  hm.degree_eq x

theorem IsWhiteheadMove.connected (hm : IsWhiteheadMove H H') (hH : H.Connected) :
    H'.Connected :=
  let ⟨_, _, _, _, _, hm⟩ := hm
  hm.connected hH

/-- A sequence of moves can be reversed, move by move (`Graph.IsWhiteheadMove.symm`). -/
theorem reflTransGen_isWhiteheadMove_symm (hm : Relation.ReflTransGen IsWhiteheadMove H H') :
    Relation.ReflTransGen IsWhiteheadMove H' H := by
  induction hm with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.head hstep.symm

/-- Along a sequence of moves the vertex and edge sets, the genus, the valencies and connectivity
are kept. -/
theorem reflTransGen_isWhiteheadMove_sets (hm : Relation.ReflTransGen IsWhiteheadMove H H') :
    V(H') = V(H) ∧ E(H') = E(H) := by
  induction hm with
  | refl => exact ⟨rfl, rfl⟩
  | tail _ hstep ih => exact ⟨hstep.vertexSet_eq.trans ih.1, hstep.edgeSet_eq.trans ih.2⟩

theorem reflTransGen_isWhiteheadMove_genus (hm : Relation.ReflTransGen IsWhiteheadMove H H') :
    H'.genus = H.genus := by
  obtain ⟨hV, hE⟩ := reflTransGen_isWhiteheadMove_sets hm
  rw [genus_def, genus_def, hV, hE]

theorem reflTransGen_isWhiteheadMove_degree [Finite E(H)]
    (hm : Relation.ReflTransGen IsWhiteheadMove H H') (x : α) : H'.degree x = H.degree x := by
  induction hm with
  | refl => rfl
  | @tail K K' hK hstep ih =>
    have : Finite E(K) := by rw [(reflTransGen_isWhiteheadMove_sets hK).2]; infer_instance
    exact (hstep.degree_eq x).trans ih

theorem reflTransGen_isWhiteheadMove_connected
    (hm : Relation.ReflTransGen IsWhiteheadMove H H') (hH : H.Connected) : H'.Connected := by
  induction hm with
  | refl => exact hH
  | tail _ hstep ih => exact hstep.connected ih

end Chains

section Examples

/-- The theta graph: two vertices, three edges between them. -/
private abbrev theta : Graph (Fin 2) (Fin 3) := ofEnds fun _ ↦ (0, 1)

/-- On the theta graph the move at `h = 0` with `a = 1` at `u = 0` and `b = 2` at `v = 1` (both
parallel to `h`) is legal: it is the move from the theta graph to the dumbbell. -/
example : IsWhiteheadMoveAt theta ((theta.moveEnd 1 0 1).moveEnd 2 1 0) 0 1 2 0 1 :=
  ⟨ofEnds_isLink.mpr (.inl ⟨rfl, rfl⟩), by decide, by decide, by decide, by decide,
    ⟨1, ofEnds_isLink.mpr (.inl ⟨rfl, rfl⟩)⟩, ⟨0, ofEnds_isLink.mpr (.inr ⟨rfl, rfl⟩)⟩, rfl⟩

/-- After it, `a = 1` is a loop at `v = 1` (and `b = 2` a loop at `u = 0`). -/
example : ((theta.moveEnd 1 0 1).moveEnd 2 1 0).IsLink 1 1 1 := by
  rw [moveEnd_isLink_of_ne (by decide), moveEnd_isLink_self]
  exact ⟨Set.mem_univ _, .inl ⟨rfl, ofEnds_isLink.mpr (.inl ⟨rfl, rfl⟩)⟩⟩

/-- The valencies stay `3`. -/
example (x : Fin 2) : ((theta.moveEnd 1 0 1).moveEnd 2 1 0).degree x = 3 := by
  have hm : IsWhiteheadMoveAt theta ((theta.moveEnd 1 0 1).moveEnd 2 1 0) 0 1 2 0 1 :=
    ⟨ofEnds_isLink.mpr (.inl ⟨rfl, rfl⟩), by decide, by decide, by decide, by decide,
      ⟨1, ofEnds_isLink.mpr (.inl ⟨rfl, rfl⟩)⟩, ⟨0, ofEnds_isLink.mpr (.inr ⟨rfl, rfl⟩)⟩, rfl⟩
  rw [hm.degree_eq, degree_ofEnds]
  revert x
  decide

end Examples

end Graph
