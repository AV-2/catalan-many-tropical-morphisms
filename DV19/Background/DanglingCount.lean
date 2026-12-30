/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Background.CombinatorialType
public import DV19.ForMathlib.Graph.DegreeSum

/-!
# `G̃` by counting

DV19, §1.3. Two tools for finding `G̃` (Def. 4) in a graph built by hand, without deciding for each
edge whether it dangles: the edges of a subgraph `K` whose valencies are all at least 2 do not
dangle (`DV19.not_isDanglingEdge_of_le`, a degree count on the tree side of a dangling edge), and
if moreover `K` has the genus of `G`, then `K = G̃` (`DV19.deleteDangling_eq_of_le`).

## Main statements

* `DV19.not_isDanglingEdge_of_le`, `DV19.le_deleteDangling`.
* `DV19.deleteDangling_eq_of_le`.
-/

@[expose] public section

open Graph Finset

namespace DV19

variable {α β : Type*} {G K : Graph α β}

open scoped Classical in
/-- An edge of a subgraph `K` whose valencies are all at least 2 is not dangling in a finite
connected loopless `G`: on the tree side `T₀` of a dangling edge `e`, the part `W` of `K` would
span a forest with `e` as its only edge out, so `∑_{w ∈ W} val_K w ≤ 2 (|W| - 1) + 1`. -/
theorem not_isDanglingEdge_of_le [G.Loopless] [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    (hKG : K ≤ G) (h2 : ∀ x ∈ V(K), 2 ≤ K.degree x) {e : β} (he : e ∈ E(K)) :
    ¬ G.IsDanglingEdge e := by
  intro hd
  obtain ⟨c, z, T₀, hl, hT, hc, hz⟩ := hd.exists_isTree hG
  have : K.Loopless := ⟨fun f x h ↦ G.not_isLoopAt f x (h.mono hKG)⟩
  have : Finite E(K) := Finite.Set.subset E(G) (IsSubgraph.edgeSet_mono hKG)
  have : Fintype E(K) := Fintype.ofFinite _
  have hcl := T₀.prop.isClosedSubgraph
  have hWfin : (V(T₀.val) ∩ V(K)).Finite :=
    (Set.toFinite V(G)).subset fun x hx ↦ IsSubgraph.vertexSet_mono hKG hx.2
  set W : Finset α := hWfin.toFinset with hWdef
  have hW : (↑W : Set α) = V(T₀.val) ∩ V(K) := hWfin.coe_toFinset
  -- `e` joins `c ∈ W` to `z ∉ W`
  obtain ⟨c', z', hK⟩ := exists_isLink_of_mem_edgeSet he
  have hcK : c ∈ V(K) := by
    rcases hl.eq_and_eq_or_eq_and_eq (hK.mono hKG) with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [hK.left_mem, hK.right_mem]
  have hcW : c ∈ W := by rw [← Finset.mem_coe, hW]; exact ⟨hc, hcK⟩
  -- the internal edges of `W` in `K` form a forest inside `T₀`
  have hle : K.induce ↑W ≤ T₀.val := by
    refine ⟨fun x hx ↦ (hW ▸ hx : x ∈ V(T₀.val) ∩ V(K)).1, fun f x y h ↦ ?_⟩
    obtain ⟨h, hx, hy⟩ := h
    rw [hW] at hx hy
    have hfe : f ≠ e := by
      rintro rfl
      rcases hl.eq_and_eq_or_eq_and_eq (h.mono hKG) with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [hz hy.1, hz hx.1]
    exact (hcl.isLink_congr hx.1).mpr ⟨h.mono hKG, hfe⟩
  have hF : (K.induce ↑W).IsForest := hT.isForest.anti hle
  have : Finite V(K.induce ↑W) := by rw [vertexSet_induce]; exact W.finite_toSet
  have hcc := hF.componentCount_add_ncard_edgeSet
  have hc0 : (K.induce ↑W).componentCount ≠ 0 := fun h0 ↦ by
    rw [componentCount_eq_zero_iff, vertexSet_induce] at h0
    exact (Set.ne_empty_iff_nonempty.mpr ⟨c, hcW⟩) h0
  rw [vertexSet_induce, Set.ncard_coe_finset] at hcc
  have hint : #{f : E(K) | #{w ∈ W | K.Inc f.val w} = 2} = E(K.induce ↑W).ncard := by
    have hsub : E(K.induce ↑W) ⊆ E(K) := fun f hf ↦ by
      obtain ⟨x, y, h, -⟩ := hf
      exact h.edge_mem
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun f _ ↦ f.val) (fun f hf ↦ ?_) (fun f _ g _ h ↦ Subtype.ext h)
      fun f hf ↦ ⟨⟨f, hsub hf⟩, ?_, rfl⟩
    · have hf' : #{w ∈ W | K.Inc f.val w} = 2 := by simpa using hf
      exact (card_filter_inc_eq_two_iff W f).mp hf'
    · simpa using (card_filter_inc_eq_two_iff W ⟨f, hsub hf⟩).mpr hf
  have hbd : #{f : E(K) | #{w ∈ W | K.Inc f.val w} = 1} ≤ 1 := by
    have key : ∀ f : E(K), #{w ∈ W | K.Inc f.val w} = 1 → f.val = e := by
      intro f hf
      by_contra hfe
      obtain ⟨w, hw⟩ : ({w ∈ W | K.Inc f.val w} : Finset α).Nonempty :=
        Finset.card_pos.mp (by omega)
      rw [Finset.mem_filter] at hw
      obtain ⟨y, hy⟩ := hw.2
      have hwW : w ∈ V(T₀.val) ∩ V(K) := hW ▸ hw.1
      have hyT : y ∈ V(T₀.val) :=
        (hcl.mem_iff_of_isLink (show (G.deleteEdges {e}).IsLink f.val w y from
          ⟨hy.mono hKG, hfe⟩)).mp hwW.1
      have h2' := (card_filter_inc_eq_two_iff W f).mpr
        ⟨w, y, hy, hW ▸ hwW, hW ▸ (⟨hyT, hy.right_mem⟩ : y ∈ V(T₀.val) ∩ V(K))⟩
      omega
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    exact Subtype.ext ((key a ha.2).trans (key b hb.2).symm)
  have hge : #W * 2 ≤ ∑ w ∈ W, K.degree w := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun w hw ↦ ?_
    have hw' : w ∈ V(T₀.val) ∩ V(K) := hW ▸ Finset.mem_coe.mpr hw
    exact h2 w hw'.2
  have hsum := sum_degree_eq (G := K) W
  omega

/-- A subgraph `K` whose valencies are all at least 2 lies in `G̃`. -/
theorem le_deleteDangling [G.Loopless] [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    (hKG : K ≤ G) (h2 : ∀ x ∈ V(K), 2 ≤ K.degree x) : K ≤ G.deleteDangling := by
  have : Finite E(K) := Finite.Set.subset E(G) (IsSubgraph.edgeSet_mono hKG)
  have hnd : ∀ x ∈ V(K), ¬ G.IsDanglingVertex x := by
    intro x hx hd
    obtain ⟨f, hf⟩ := exists_inc_of_degree_ne_zero (G := K) (x := x)
      (by have := h2 x hx; omega)
    exact not_isDanglingEdge_of_le hG hKG h2 hf.edge_mem (hd.2 f (hf.mono hKG))
  refine ⟨fun x hx ↦ ?_, fun f x y h ↦ ?_⟩
  · rw [vertexSet_deleteDangling]
    exact ⟨IsSubgraph.vertexSet_mono hKG hx, hnd x hx⟩
  · rw [deleteDangling_isLink]
    exact ⟨h.mono hKG, not_isDanglingEdge_of_le hG hKG h2 h.edge_mem, hnd x h.left_mem,
      hnd y h.right_mem⟩

/-- A finite connected loopless graph whose valencies are all at least 2 has no dangling part:
`G̃ = G`. -/
theorem deleteDangling_eq_self [G.Loopless] [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    (h2 : ∀ x ∈ V(G), 2 ≤ G.degree x) : G.deleteDangling = G :=
  le_antisymm deleteDangling_le (le_deleteDangling hG le_rfl h2)

open scoped Classical in
/-- `G̃` by counting: a nonempty subgraph `K` of a finite connected loopless `G` of genus at
least 1, with all valencies at least 2 and the genus of `G`, is `G̃`. (`K ≤ G̃`; the rest `W` of
the vertices of `G̃` carries as many edges as vertices, all of valency at least 2 and none leading
to `K`, so `W` is empty since `G̃` is connected.) -/
theorem deleteDangling_eq_of_le [G.Loopless] [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    (hg : 1 ≤ G.genus) (hKG : K ≤ G) (hK : V(K).Nonempty) (h2 : ∀ x ∈ V(K), 2 ≤ K.degree x)
    (hgK : K.genus = G.genus) : G.deleteDangling = K := by
  have : Finite V(K) := Finite.Set.subset V(G) (IsSubgraph.vertexSet_mono hKG)
  have : Finite E(K) := Finite.Set.subset E(G) (IsSubgraph.edgeSet_mono hKG)
  set D := G.deleteDangling with hD
  have hKD : K ≤ D := le_deleteDangling hG hKG h2
  have hDG : D ≤ G := deleteDangling_le
  have : D.Loopless := ⟨fun f x h ↦ G.not_isLoopAt f x (h.mono hDG)⟩
  have : Finite V(D) := Finite.Set.subset V(G) (IsSubgraph.vertexSet_mono hDG)
  have : Finite E(D) := Finite.Set.subset E(G) (IsSubgraph.edgeSet_mono hDG)
  have : Fintype E(D) := Fintype.ofFinite _
  have hVKD := IsSubgraph.vertexSet_mono hKD
  have hEKD := IsSubgraph.edgeSet_mono hKD
  have hgD : D.genus = G.genus := genus_deleteDangling hG hg
  have hWfin : (V(D) \ V(K)).Finite := Set.toFinite _
  have hFfin : (E(D) \ E(K)).Finite := Set.toFinite _
  set W : Finset α := hWfin.toFinset with hWdef
  have hW : (↑W : Set α) = V(D) \ V(K) := hWfin.coe_toFinset
  -- `|F| = |W|`
  have hcount : (E(D) \ E(K)).ncard = #W := by
    rw [← Set.ncard_coe_finset, hW, Set.ncard_sdiff hEKD, Set.ncard_sdiff hVKD]
    have h1 := Set.ncard_le_ncard hEKD
    have h2' := Set.ncard_le_ncard hVKD
    rw [genus_def, genus_def] at hgD hgK
    omega
  -- an edge with an end in `W` is not an edge of `K`
  have hout : ∀ f : E(D), (∃ w ∈ W, D.Inc f.val w) → f.val ∈ E(D) \ E(K) := by
    rintro f ⟨w, hw, hfw⟩
    refine ⟨f.prop, fun hfK ↦ ?_⟩
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet hfK
    have hw' : w ∈ V(D) \ V(K) := hW ▸ Finset.mem_coe.mpr hw
    rcases hfw.eq_or_eq_of_isLink (hab.mono hKD) with rfl | rfl
    exacts [hw'.2 hab.left_mem, hw'.2 hab.right_mem]
  have hIB : #{f : E(D) | #{w ∈ W | D.Inc f.val w} = 2} +
      #{f : E(D) | #{w ∈ W | D.Inc f.val w} = 1} ≤ (E(D) \ E(K)).ncard := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h h' ↦ by omega),
      Set.ncard_eq_toFinset_card _ hFfin]
    refine Finset.card_le_card_of_injOn Subtype.val (fun f hf ↦ ?_)
      (fun f _ g _ h ↦ Subtype.ext h)
    rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_filter] at hf
    rw [Set.Finite.coe_toFinset]
    refine hout f ?_
    obtain ⟨w, hw⟩ : ({w ∈ W | D.Inc f.val w} : Finset α).Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨w, (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩
  have hge : #W * 2 ≤ ∑ w ∈ W, D.degree w := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun w hw ↦ ?_
    have hw' : w ∈ V(D) \ V(K) := hW ▸ Finset.mem_coe.mpr hw
    exact two_le_degree_deleteDangling hG hw'.1
  have hsum := sum_degree_eq (G := D) W
  have hB : #{f : E(D) | #{w ∈ W | D.Inc f.val w} = 1} = 0 := by omega
  -- no edge leaves `W`, so `W` is empty
  have hWempty : W = ∅ := by
    by_contra hne
    obtain ⟨w, hw⟩ := Finset.ne_empty_iff_nonempty.mp hne
    have hw' : w ∈ V(D) \ V(K) := hW ▸ Finset.mem_coe.mpr hw
    obtain ⟨x, hx⟩ := hK
    have hr := (connected_deleteDangling hG hg).reachable hw'.1 (hVKD hx)
    have hxW : x ∈ V(D) \ V(K) := hr.mem_of_forall_isLink hw' fun f u v huv hu ↦ by
      refine ⟨huv.right_mem, fun hvK ↦ ?_⟩
      have hfF := hout ⟨f, huv.edge_mem⟩ ⟨u, hW ▸ hu |> Finset.mem_coe.mp, huv.inc_left⟩
      have h1 : #{w ∈ W | D.Inc f w} = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨u, Finset.ext fun a ↦ ?_⟩
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨ha, hfa⟩
          rcases hfa.eq_or_eq_of_isLink huv with rfl | rfl
          · rfl
          · exact absurd hvK (hW ▸ Finset.mem_coe.mpr ha : a ∈ V(D) \ V(K)).2
        · rintro rfl
          exact ⟨Finset.mem_coe.mp (hW ▸ hu), huv.inc_left⟩
      have : (⟨f, huv.edge_mem⟩ : E(D)) ∈ ({f : E(D) | #{w ∈ W | D.Inc f.val w} = 1} :
          Finset E(D)) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      rw [Finset.card_eq_zero] at hB
      rw [hB] at this
      exact Finset.notMem_empty _ this
    exact hxW.2 hx
  have hVeq : V(D) \ V(K) = ∅ := by rw [← hW, hWempty, Finset.coe_empty]
  have hEeq : E(D) \ E(K) = ∅ := by
    rw [← Set.ncard_eq_zero hFfin, hcount, hWempty, Finset.card_empty]
  refine IsSubgraph.antisymm ⟨fun x hx ↦ ?_, fun f x y h ↦ ?_⟩ hKD
  · by_contra hxK
    exact Set.eq_empty_iff_forall_notMem.mp hVeq x ⟨hx, hxK⟩
  · have hfK : f ∈ E(K) := by
      by_contra hfK
      exact Set.eq_empty_iff_forall_notMem.mp hEeq f ⟨h.edge_mem, hfK⟩
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet hfK
    rcases (hab.mono hKD).eq_and_eq_or_eq_and_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hab, hab.symm]

end DV19
