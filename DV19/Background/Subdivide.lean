/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Background.CombinatorialType
public import DV19.ForMathlib.Graph.DegreeSum
public import DV19.ForMathlib.Graph.Subdivide
public import DV19.ForMathlib.Multiset

/-!
# The combinatorial type of a subdivision

DV19, §1.3, for the subdivision `H.subdivide s t` (ForMathlib/Graph/Subdivide) of a finite
connected graph `H` whose valencies are all at least 3: nothing dangles, the essential vertices
are the old vertices, the chains are the pairs of halves of the edges of `H`, and the
combinatorial type is `H` again (`DV19.isoCombinatorialTypeSubdivide`). [CD18]'s base case
`g = 2` (CoolsDraisma/GenusTwo) builds its morphisms on such subdivisions.

## Main statements

* `DV19.not_isDanglingEdge_of_two_le_degree`, `DV19.deleteDangling_eq_self_of_two_le_degree`:
  a finite connected loopless graph with all valencies at least 2 has nothing dangling.
* `DV19.chain_subdivide`, `DV19.chainEnds_subdivide`, `DV19.edgeSet_combinatorialType_subdivide`.
* `DV19.isoCombinatorialTypeSubdivide : H.Iso (combinatorialType (H.subdivide s t))`.
-/

@[expose] public section

open Graph Finset

namespace DV19

variable {α β : Type*}

section NoDangling

variable {G : Graph α β}

open scoped Classical in
/-- In a finite connected loopless graph whose valencies are all at least 2, no edge is dangling:
the tree side `W` of a dangling edge would have `∑_{w ∈ W} val w + 2 ≤ 2 |W| + 1`
(`Graph.sum_degree_add_two_of_isTree`; the dangling edge is the only edge leaving `W`). -/
theorem not_isDanglingEdge_of_two_le_degree [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hG : G.Connected) (h2 : ∀ x ∈ V(G), 2 ≤ G.degree x) (e : β) : ¬ G.IsDanglingEdge e := by
  intro hd
  obtain ⟨c, z, K, hl, hK, hc, hz⟩ := hd.exists_isTree hG
  have hcl := K.prop.isClosedSubgraph
  have hKV : V(K.val) ⊆ V(G) :=
    IsSubgraph.vertexSet_mono (K.prop.le.trans deleteEdges_le)
  have : Fintype E(G) := Fintype.ofFinite _
  have hKfin : V(K.val).Finite := (Set.toFinite V(G)).subset hKV
  set W : Finset α := hKfin.toFinset with hWdef
  have hW : (↑W : Set α) = V(K.val) := hKfin.coe_toFinset
  have hind : G.induce ↑W = K.val := by
    refine Graph.ext (by rw [vertexSet_induce, hW]) fun f x y ↦ ?_
    rw [induce_isLink, hW]
    constructor
    · rintro ⟨h, hx, hy⟩
      have hfe : f ≠ e := by
        rintro rfl
        rcases hl.eq_and_eq_or_eq_and_eq h with ⟨-, rfl⟩ | ⟨-, rfl⟩
        exacts [hz hy, hz hx]
      exact (hcl.isLink_congr hx).mpr ⟨h, hfe⟩
    · intro h
      have h' : K.val.IsLink f x y := h
      exact ⟨(IsLink.mono K.prop.le h').1, Graph.IsLink.left_mem h',
        Graph.IsLink.right_mem h'⟩
  have hsum := sum_degree_add_two_of_isTree W (by rw [hind]; exact hK)
  have key : ∀ f : E(G), #{w ∈ W | G.Inc f.val w} = 1 → f.val = e := by
    intro f hf
    by_contra hfe
    obtain ⟨w, hw⟩ : ({w ∈ W | G.Inc f.val w} : Finset α).Nonempty :=
      Finset.card_pos.mp (by omega)
    rw [Finset.mem_filter] at hw
    obtain ⟨y, hy⟩ := hw.2
    have hwK : w ∈ V(K.val) := hW ▸ hw.1
    have hyK : y ∈ V(K.val) :=
      (hcl.mem_iff_of_isLink (show (G.deleteEdges {e}).IsLink f.val w y from ⟨hy, hfe⟩)).mp hwK
    have h2' := (card_filter_inc_eq_two_iff W f).mpr ⟨w, y, hy, hW ▸ hwK, hW ▸ hyK⟩
    omega
  have hB : #{f : E(G) | #{w ∈ W | G.Inc f.val w} = 1} ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    exact Subtype.ext ((key a ha.2).trans (key b hb.2).symm)
  have hge : #W * 2 ≤ ∑ w ∈ W, G.degree w := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun w hw ↦ h2 w (hKV (hW ▸ hw))
  omega

/-- A finite connected loopless graph whose valencies are all at least 2 is its own `G̃`. -/
theorem deleteDangling_eq_self_of_two_le_degree [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hG : G.Connected) (h2 : ∀ x ∈ V(G), 2 ≤ G.degree x) : G.deleteDangling = G := by
  have hne := not_isDanglingEdge_of_two_le_degree hG h2
  have hnv : ∀ x, ¬ G.IsDanglingVertex x := by
    rintro x ⟨hx, hall⟩
    obtain ⟨f, hf⟩ := exists_inc_of_degree_ne_zero (G := G) (x := x) (by have := h2 x hx; omega)
    exact hne f (hall f hf)
  refine Graph.ext ?_ fun f x y ↦ ?_
  · simp [hnv]
  · simp [deleteDangling_isLink, hne, hnv]

end NoDangling

section Subdivide

variable {H : Graph α β} {s t : β → α} [Finite V(H)] [Finite E(H)]
  (hst : ∀ e ∈ E(H), H.IsLink e (s e) (t e)) (hH : H.Connected)
  (h3 : ∀ x ∈ V(H), 3 ≤ H.degree x)

include hst hH h3

theorem deleteDangling_subdivide : (H.subdivide s t).deleteDangling = H.subdivide s t := by
  refine deleteDangling_eq_self_of_two_le_degree (hH.subdivide hst) ?_
  rintro a (⟨x, hx, rfl⟩ | ⟨e, he, rfl⟩)
  · rw [degree_subdivide_inl hst]
    exact (h3 x hx).trans' (by norm_num)
  · rw [degree_subdivide_inr hst he]

theorem essentialVertices_subdivide :
    essentialVertices (H.subdivide s t) = Sum.inl '' V(H) := by
  ext a
  simp only [essentialVertices, deleteDangling_subdivide hst hH h3, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩ | ⟨e, he, rfl⟩, h⟩
    · exact ⟨x, hx, rfl⟩
    · exact (h (degree_subdivide_inr hst he)).elim
  · rintro ⟨x, hx, rfl⟩
    refine ⟨Or.inl ⟨x, hx, rfl⟩, ?_⟩
    rw [degree_subdivide_inl hst]
    have := h3 x hx
    omega

theorem chain_subdivide {e : β} (he : e ∈ E(H)) (b : Bool) :
    chain (H.subdivide s t) (e, b) = {(e, false), (e, true)} := by
  have hE : ∀ c, (e, c) ∈ E((H.subdivide s t).deleteDangling) := fun c ↦ by
    rw [deleteDangling_subdivide hst hH h3, edgeSet_subdivide hst]
    exact he
  have hstep : ∀ c c', ChainStep (H.subdivide s t) (e, c) (e, c') := fun c c' ↦ by
    refine ⟨Sum.inr e, ?_, ?_, ?_⟩
    · rw [deleteDangling_subdivide hst hH h3, degree_subdivide_inr hst he]
    all_goals
      rw [deleteDangling_subdivide hst hH h3, subdivide_inc_inr hst]
      exact ⟨rfl, he⟩
  apply subset_antisymm
  · refine chain_subset_of_forall_chainStep (fun f g hfg hf ↦ ?_) (by cases b <;> simp)
    obtain ⟨x, hx, hfx, hgx⟩ := hfg
    rw [deleteDangling_subdivide hst hH h3] at hx hfx hgx
    have hfe : f.1 = e := by rcases hf with rfl | rfl <;> rfl
    rcases x with y | e'
    · have hy : y ∈ V(H) := by simpa using hfx.vertex_mem
      rw [degree_subdivide_inl hst] at hx
      have := h3 y hy
      omega
    · obtain ⟨rfl, -⟩ := (subdivide_inc_inr hst).mp hfx
      obtain ⟨hg, -⟩ := (subdivide_inc_inr hst).mp hgx
      obtain ⟨g, c⟩ := g
      simp only at hg
      subst hg hfe
      cases c <;> simp
  · rintro ⟨e', c⟩ hc
    have he' : e' = e := by rcases hc with h | h <;> exact (Prod.ext_iff.mp h).1
    subst he'
    exact ⟨hE c, Relation.EqvGen.rel _ _ (hstep b c)⟩

omit [Finite V(H)] [Finite E(H)] hH h3 in
open scoped Classical in
theorem incMult_subdivide_inl {f : β × Bool} {y : α} :
    (H.subdivide s t).incMult f (Sum.inl y) =
      if f.1 ∈ E(H) ∧ cond f.2 (t f.1) (s f.1) = y then 1 else 0 := by
  by_cases h : (H.subdivide s t).Inc f (Sum.inl y)
  · rw [incMult_of_not_isLoopAt _ h ((H.subdivide s t).not_isLoopAt f _),
      ite_eq_left_of_eq_true _ _ (eq_true ((subdivide_inc_inl hst).mp h))]
  · rw [incMult_eq_zero _ h,
      ite_eq_right_of_eq_false _ _ (eq_false fun h' ↦ h ((subdivide_inc_inl hst).mpr h'))]

theorem chainEnds_subdivide {e : β} (he : e ∈ E(H)) :
    chainEnds (H.subdivide s t) {(e, false), (e, true)} = {Sum.inl (s e), Sum.inl (t e)} := by
  classical
  have hfin : ({(e, false), (e, true)} : Set (β × Bool)).Finite := Set.toFinite _
  have hess : (essentialVertices (H.subdivide s t)).Finite := by
    rw [essentialVertices_subdivide hst hH h3]
    exact (Set.toFinite _).image _
  ext a
  by_cases ha : a ∈ essentialVertices (H.subdivide s t)
  · rw [count_chainEnds hfin hess ha, deleteDangling_subdivide hst hH h3]
    rw [essentialVertices_subdivide hst hH h3] at ha
    obtain ⟨y, hy, rfl⟩ := ha
    have : hfin.toFinset = {(e, false), (e, true)} := by ext; simp
    rw [this, Finset.sum_pair (by simp), incMult_subdivide_inl hst, incMult_subdivide_inl hst]
    simp only [he, true_and, Bool.cond_false, Bool.cond_true, Multiset.insert_eq_cons,
      Multiset.count_cons, Multiset.count_singleton, Sum.inl.injEq]
    rw [add_comm]
    congr 1 <;> exact if_congr eq_comm rfl rfl
  · rw [Multiset.count_eq_zero.mpr fun h ↦ ha (mem_essentialVertices_of_mem_chainEnds h),
      eq_comm, Multiset.count_eq_zero]
    rw [essentialVertices_subdivide hst hH h3] at ha
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, not_or]
    exact ⟨fun h ↦ ha ⟨_, (hst e he).left_mem, h.symm⟩,
      fun h ↦ ha ⟨_, (hst e he).right_mem, h.symm⟩⟩

/-- An edge `e` of `H`, with its two halves, is an edge of the combinatorial type of the
subdivision, with the same ends. -/
theorem combinatorialType_subdivide_isLink {e : β} (he : e ∈ E(H)) {x y : α} :
    (combinatorialType (H.subdivide s t)).IsLink {(e, false), (e, true)} (Sum.inl x)
      (Sum.inl y) ↔ H.IsLink e x y := by
  rw [combinatorialType_isLink, chainEnds_subdivide hst hH h3 he,
    essentialVertices_subdivide hst hH h3, (hst e he).isLink_iff]
  constructor
  · rintro ⟨-, -, -, h⟩
    rcases Multiset.eq_and_eq_or_eq_and_eq_of_pair_eq_pair h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨Sum.inl_injective h₁, Sum.inl_injective h₂⟩
    · exact Or.inr ⟨Sum.inl_injective h₁, Sum.inl_injective h₂⟩
  · intro h
    have hxy : x ∈ V(H) ∧ y ∈ V(H) := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨(hst e he).left_mem, (hst e he).right_mem⟩,
        ⟨(hst e he).right_mem, (hst e he).left_mem⟩]
    refine ⟨⟨(e, false), ?_, (chain_subdivide hst hH h3 he false).symm⟩, ⟨x, hxy.1, rfl⟩,
      ⟨y, hxy.2, rfl⟩, ?_⟩
    · rw [deleteDangling_subdivide hst hH h3, edgeSet_subdivide hst]
      exact he
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, Multiset.pair_comm _ _]

theorem pair_mem_edgeSet_combinatorialType_subdivide {e : β} (he : e ∈ E(H)) :
    ({(e, false), (e, true)} : Set (β × Bool)) ∈ E(combinatorialType (H.subdivide s t)) :=
  ((combinatorialType_subdivide_isLink hst hH h3 he).mpr (hst e he)).edge_mem

theorem edgeSet_combinatorialType_subdivide :
    E(combinatorialType (H.subdivide s t)) =
      (fun e ↦ ({(e, false), (e, true)} : Set (β × Bool))) '' E(H) := by
  ext h
  constructor
  · intro hh
    obtain ⟨⟨e, b⟩, hf, rfl⟩ := exists_eq_chain_of_mem_edgeSet hh
    rw [deleteDangling_subdivide hst hH h3, edgeSet_subdivide hst] at hf
    exact ⟨e, hf, (chain_subdivide hst hH h3 hf b).symm⟩
  · rintro ⟨e, he, rfl⟩
    exact pair_mem_edgeSet_combinatorialType_subdivide hst hH h3 he

/-- DV19, §1.3, for a subdivision: a finite connected graph `H` whose valencies are all at least
3 is the combinatorial type of its subdivision. The vertex `x` goes to `inl x` and the edge `e`
to the chain of its two halves. -/
noncomputable def isoCombinatorialTypeSubdivide :
    H.Iso (combinatorialType (H.subdivide s t)) where
  vertexEquiv := Equiv.ofBijective
    (fun x ↦ ⟨Sum.inl x.val, by
      rw [vertexSet_combinatorialType, essentialVertices_subdivide hst hH h3]
      exact ⟨x.val, x.prop, rfl⟩⟩)
    ⟨fun x y h ↦ Subtype.ext (Sum.inl_injective (congrArg Subtype.val h)), fun a ↦ by
      obtain ⟨a, ha⟩ := a
      rw [vertexSet_combinatorialType, essentialVertices_subdivide hst hH h3] at ha
      obtain ⟨x, hx, rfl⟩ := ha
      exact ⟨⟨x, hx⟩, rfl⟩⟩
  edgeEquiv := Equiv.ofBijective
    (fun e ↦ ⟨{(e.val, false), (e.val, true)},
      pair_mem_edgeSet_combinatorialType_subdivide hst hH h3 e.prop⟩)
    ⟨fun e f h ↦ by
      have h' : ({(e.val, false), (e.val, true)} : Set (β × Bool)) =
          {(f.val, false), (f.val, true)} := congrArg Subtype.val h
      have hmem : (e.val, false) ∈ ({(f.val, false), (f.val, true)} : Set (β × Bool)) := by
        rw [← h']
        exact Or.inl rfl
      rcases hmem with h' | h' <;> exact Subtype.ext (Prod.ext_iff.mp h').1, fun h ↦ by
      obtain ⟨h, hh⟩ := h
      rw [edgeSet_combinatorialType_subdivide hst hH h3] at hh
      obtain ⟨e, he, rfl⟩ := hh
      exact ⟨⟨e, he⟩, rfl⟩⟩
  map_isLink_iff e x y := combinatorialType_subdivide_isLink hst hH h3 e.prop

end Subdivide

end DV19
