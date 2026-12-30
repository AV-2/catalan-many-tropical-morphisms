/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Morphism.Modification

/-!
# Smoothing a divalent target vertex of a tropical morphism

DV19, Construction 17 and Lemma 18: the essential model of a tropical morphism to a tree arises
by smoothing, one at a time, the target vertices that are not essential: a divalent vertex `v`
of the target whose preimages are all divalent (`DV19.DTMorphism.ZeroChange`). Each vertex `a`
above `v` has one edge `f₁ a` above `t₁` (to `u`) and one edge `f₂ a` above `t₂` (to `w`), both of
the index of `a`; smoothing replaces `v`, `t₁`, `t₂` by one edge `none` from `u` to `w` of length
`ℓ(t₁) + ℓ(t₂)`, and each `a` with `f₁ a`, `f₂ a` by one edge `inr a` of the index of `a`. The
realization we started from, relabelled, is a subdivision of the smoothed one.

## Main definitions

* `DV19.DTMorphism.transport`, `DV19.TropicalMorphism.transport`: a morphism carried along
  isomorphisms of the source and the target; `DV19.TropicalMorphism.relabel`: along `inl`, `some`.
* For `D : φ.ZeroChange`: `D.smoothGraph`, `D.smoothTarget` (`DV19.smoothAt`),
  `D.smoothMorphism`; `DV19.TropicalMorphism.smooth` with lengths.

## Main statements

* `DV19.DTMorphism.ZeroChange.mapEdge_eq_graph`: the relabelled source subdivides the smoothed
  source (`DV19.SubdivisionData`); hence the old vertices keep their valencies, and the smoothed
  morphism is balanced (the new edges at a vertex above `u` match its edges above `t₁`) and
  satisfies the RH-condition.
* `DV19.TropicalMorphism.isSubdivision_relabel_smooth`: `τ`, relabelled, is a subdivision of its
  smoothing.
* `DV19.MorphismRealization.exists_isEssential_isometric` (Construction 17, Lemma 18), by
  induction on the number of target vertices (a source without vertices is first relabelled by
  `Unit`); hence `DV19.MorphismRealization.exists_isCombinatorialTypeOf` (Def. 21).
-/

@[expose] public section

open Graph

namespace DV19

namespace DTMorphism

variable {α β α' β' α₁ β₁ α₁' β₁' : Type*} {G : Graph α β} {T : Graph α' β'} [G.Loopless]
  [T.Loopless] {G₁ : Graph α₁ β₁} {T₁ : Graph α₁' β₁'} [G₁.Loopless] [T₁.Loopless]

/-- A DT-morphism carried along isomorphisms `ι : G₁ ≅ G` of the sources and `κ : T ≅ T₁` of the
targets: `κ ∘ φ ∘ ι`, with the indices of `φ`. -/
def transport (φ : DTMorphism G T) (ι : G₁.Iso G) (κ : T.Iso T₁) : DTMorphism G₁ T₁ where
  vertexMap A := κ.vertexEquiv (φ.vertexMap (ι.vertexEquiv A))
  edgeMap e := κ.edgeEquiv (φ.edgeMap (ι.edgeEquiv e))
  map_isLink e x y h :=
    (κ.map_isLink_iff _ _ _).mpr (φ.map_isLink ((ι.map_isLink_iff e x y).mpr h))
  vertexIndex A := φ.vertexIndex (ι.vertexEquiv A)
  edgeIndex e := φ.edgeIndex (ι.edgeEquiv e)
  vertexIndex_pos _ := φ.vertexIndex_pos _
  edgeIndex_pos _ := φ.edgeIndex_pos _
  balancing A e' he' := by
    have hinc : T.Inc (κ.edgeEquiv.symm e').val (φ.vertexMap (ι.vertexEquiv A)).val := by
      rw [← κ.map_inc_iff, Equiv.apply_symm_apply]
      exact he'
    rw [φ.balancing _ _ hinc, ← finsum_comp_equiv ι.edgeEquiv]
    refine finsum_congr fun e ↦ finsum_congr_Prop (propext ?_) fun _ ↦ rfl
    rw [ι.map_inc_iff, Equiv.eq_symm_apply]
  rh A := by
    have := φ.rh (ι.vertexEquiv A)
    rwa [ι.degree_vertexEquiv, ← κ.degree_vertexEquiv] at this

end DTMorphism

namespace TropicalMorphism

variable {α β α' β' α₁ β₁ α₁' β₁' : Type} {G : Graph α β} {T : Graph α' β'} [G.Loopless]
  [T.Loopless] {G₁ : Graph α₁ β₁} {T₁ : Graph α₁' β₁'} [G₁.Loopless] [T₁.Loopless]

open scoped Classical in
/-- A realization of a tropical morphism carried along isomorphisms of the source and the target;
the target lengths go along `κ`. -/
noncomputable def transport (τ : TropicalMorphism G T) (ι : G₁.Iso G) (κ : T.Iso T₁) :
    TropicalMorphism G₁ T₁ :=
  { τ.toDTMorphism.transport ι κ with
    targetLength := fun t ↦
      if h : t ∈ E(T₁) then τ.targetLength (κ.edgeEquiv.symm ⟨t, h⟩).val else 0
    targetLength_pos := fun t ht ↦ by
      simp only [ht, ↓reduceDIte]
      exact τ.targetLength_pos _ (Subtype.prop _) }

/-- The transported realization is isomorphic to the original one. -/
theorem isIso_transport (τ : TropicalMorphism G T) (ι : G₁.Iso G) (κ : T.Iso T₁) :
    (τ.transport ι κ).IsIso τ := by
  classical
  refine ⟨⟨ι, κ.symm, fun A ↦ ?_, fun e ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun t ↦ ?_⟩
  · change κ.symm.vertexEquiv (κ.vertexEquiv _) = _
    simp
  · change κ.symm.edgeEquiv (κ.edgeEquiv _) = _
    simp
  · change _ = if h : t.val ∈ E(T₁) then _ else _
    simp [t.prop]

end TropicalMorphism


namespace DTMorphism

namespace ZeroChange

variable {α β α' β' : Type} {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless]
  {φ : DTMorphism G T} (D : φ.ZeroChange)

/-- The same data with `t₁` and `t₂` exchanged. -/
def swap : φ.ZeroChange where
  v := D.v
  t₁ := D.t₂
  t₂ := D.t₁
  u := D.w
  w := D.u
  degree_eq := D.degree_eq
  change_eq := D.change_eq
  ne := D.ne.symm
  inc_iff s := (D.inc_iff s).trans or_comm
  isLink₁ := D.isLink₂
  isLink₂ := D.isLink₁
  u_ne_w := D.u_ne_w.symm

/-- The smoothed target. -/
abbrev smoothTarget : Graph α' (Option β') := smoothAt T D.v.val D.u D.w

/-- The smoothed target is loopless: `u ≠ w`. -/
instance loopless_smoothTarget : D.smoothTarget.Loopless where
  not_isLoopAt o a h := by
    rcases smoothAt_isLink.mp h with ⟨t, -, ht, -⟩ | ⟨-, hs⟩
    · exact T.not_isLoopAt t a ht
    · rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [D.u_ne_w (h1.symm.trans h2), D.u_ne_w (h2.symm.trans h1)]

/-- The edges at `v` are `t₁` and `t₂`. -/
theorem incidenceSet_v : T.incidenceSet D.v.val = {D.t₁.val, D.t₂.val} := by
  ext t
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases (D.inc_iff ⟨t, (h : T.Inc t D.v.val).edge_mem⟩).mp h with h | h
    · exact .inl (congrArg Subtype.val h)
    · exact .inr (congrArg Subtype.val h)
  · rcases h with rfl | rfl
    exacts [D.isLink₁.inc_left, D.isLink₂.inc_left]

/-- The smoothed target has the vertices other than `v`. -/
theorem vertexSet_smoothTarget : V(D.smoothTarget) = V(T) \ {D.v.val} :=
  vertexSet_smoothAt D.isLink₁.right_mem D.isLink₂.right_mem D.u_ne_v D.w_ne_v

/-- The target, relabelled by `some`, is the subdivision of the smoothed target at `v`. -/
theorem isSubdivision_smoothTarget (ℓ : Option β' → ℝ)
    (hℓ : ℓ (some D.t₁.val) + ℓ (some D.t₂.val) = ℓ none) :
    IsSubdivision (T.mapEdge Function.Embedding.some) ℓ D.smoothTarget ℓ :=
  isSubdivision_smoothAt D.incidenceSet_v (fun h ↦ D.ne (Subtype.ext h)) D.isLink₁ D.isLink₂
    D.u_ne_v D.w_ne_v ℓ hℓ

/-- The smoothed target has finitely many edges. -/
instance finite_edgeSet_smoothTarget [Finite E(T)] : Finite E(D.smoothTarget) :=
  (((Set.toFinite E(T)).image _).insert none |>.subset (edgeSet_smoothAt_subset _ _ _ _)).to_subtype

/-- The smoothed target has finitely many vertices. -/
instance finite_vertexSet_smoothTarget [Finite V(T)] : Finite V(D.smoothTarget) :=
  ((Set.toFinite V(T)).subset (by rw [D.vertexSet_smoothTarget]; exact Set.sdiff_subset)).to_subtype

/-- Smoothing keeps the valencies of the other target vertices. -/
theorem degree_smoothTarget [Finite E(T)] {x : α'} (hx : x ∈ V(D.smoothTarget)) :
    D.smoothTarget.degree x = T.degree x := by
  obtain ⟨e, x', y', c, f₁, f₂, hl, hc, hf₁, hf₂, hf12, -, hL, -, -⟩ :=
    D.isSubdivision_smoothTarget (fun _ ↦ 0) (by simp)
  have hxc : x ≠ c := fun h ↦ hc (h ▸ hx)
  rw [← IsSubdivision.degree_eq_of_ne hl hf₁ hf₂ hf12 hL hxc]
  exact (Iso.mapEdge _ T).degree_vertexEquiv ⟨x, (D.vertexSet_smoothTarget ▸ hx).1⟩

variable [Finite V(G)] [Finite E(G)] [Finite E(T)]

/-- The smoothed source: the vertices of `G` not above `v`; the edges `inl e` of `G` with no end
above `v`, and for each `c` above `v` a new edge `inr c` from `D.swap.ρ c` (above `u`) to `D.ρ c`
(above `w`). -/
def smoothGraph : Graph α (β ⊕ α) where
  vertexSet := {a | a ∈ V(G) ∧ ¬ D.Over a}
  IsLink z a b := Sum.elim (fun e ↦ G.IsLink e a b ∧ ¬ D.Over a ∧ ¬ D.Over b)
    (fun c ↦ D.Over c ∧ s(a, b) = s(D.swap.ρ c, D.ρ c)) z
  isLink_symm := fun z _ ↦ ⟨fun a b h ↦ by
    rcases z with e | c
    · exact ⟨h.1.symm, h.2.2, h.2.1⟩
    · exact ⟨h.1, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro (e | c) x y v' w' h h'
    · exact h.1.left_eq_or_eq h'.1
    · rcases Sym2.eq_iff.mp (h.2.trans h'.2.symm) with ⟨hx, -⟩ | ⟨hx, -⟩
      exacts [.inl hx, .inr hx]
  left_mem_of_isLink := by
    rintro (e | c) a b h
    · exact ⟨h.1.left_mem, h.2.1⟩
    · rcases Sym2.eq_iff.mp h.2 with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨D.swap.ρ_mem h.1.1, D.swap.not_over_ρ h.1.1⟩
      · exact ⟨D.ρ_mem h.1.1, D.not_over_ρ h.1.1⟩

/-- The old edges of the smoothed source are the edges of `G` with no end above `v`. -/
theorem smoothGraph_isLink_inl {e : β} {a b : α} :
    D.smoothGraph.IsLink (.inl e) a b ↔ G.IsLink e a b ∧ ¬ D.Over a ∧ ¬ D.Over b := Iff.rfl

/-- The new edge `inr c` joins the other ends of the two edges at `c`. -/
theorem smoothGraph_isLink_inr {c a b : α} :
    D.smoothGraph.IsLink (.inr c) a b ↔ D.Over c ∧ s(a, b) = s(D.swap.ρ c, D.ρ c) := Iff.rfl

/-- The edges at a vertex above `v` are its edge above `t₁` and its edge above `t₂`. -/
theorem eq_or_eq_of_inc {c : α} (hc : D.Over c) {e : β} (he : G.Inc e c) :
    (e ∈ D.swap.F ∧ G.IsLink e c (D.swap.ρ c)) ∨ (e ∈ D.F ∧ G.IsLink e c (D.ρ c)) := by
  obtain ⟨hcV, hcv⟩ := hc
  obtain ⟨y, hy⟩ := he
  have hT := φ.map_isLink (e := ⟨e, hy.edge_mem⟩) (x := ⟨c, hcV⟩) (y := ⟨y, hy.right_mem⟩) hy
  rw [hcv] at hT
  rcases (D.inc_iff _).mp hT.inc_left with h | h
  · have hF : e ∈ D.swap.F := ⟨hy.edge_mem, h⟩
    exact .inl ⟨hF, by rwa [D.swap.ρ_eq_of_isLink ⟨hcV, hcv⟩ hF hy]⟩
  · have hF : e ∈ D.F := ⟨hy.edge_mem, h⟩
    exact .inr ⟨hF, by rwa [D.ρ_eq_of_isLink ⟨hcV, hcv⟩ hF hy]⟩

open scoped Classical in
/-- The edge above `t₁` at a vertex `c` above `v`, as an edge of the subdivision of the smoothed
source (`inr c` elsewhere). -/
noncomputable def edge₁ (c : α) : β ⊕ α :=
  if h : D.Over c then .inl (D.swap.ρ_spec h).choose else .inr c

open scoped Classical in
/-- The edge above `t₂` at a vertex `c` above `v` (`inr c` elsewhere). -/
noncomputable def edge₂ (c : α) : β ⊕ α :=
  if h : D.Over c then .inl (D.ρ_spec h).choose else .inr c

/-- `edge₁ c` is the edge above `t₁` at `c`, joining `c` to `D.swap.ρ c`. -/
theorem edge₁_spec {c : α} (hc : D.Over c) :
    ∃ f ∈ D.swap.F, D.edge₁ c = .inl f ∧ G.IsLink f c (D.swap.ρ c) := by
  refine ⟨(D.swap.ρ_spec hc).choose, (D.swap.ρ_spec hc).choose_spec.1, ?_,
    (D.swap.ρ_spec hc).choose_spec.2⟩
  simp only [edge₁, hc, ↓reduceDIte]

/-- `edge₂ c` is the edge above `t₂` at `c`, joining `c` to `D.ρ c`. -/
theorem edge₂_spec {c : α} (hc : D.Over c) :
    ∃ f ∈ D.F, D.edge₂ c = .inl f ∧ G.IsLink f c (D.ρ c) := by
  refine ⟨(D.ρ_spec hc).choose, (D.ρ_spec hc).choose_spec.1, ?_, (D.ρ_spec hc).choose_spec.2⟩
  simp only [edge₂, hc, ↓reduceDIte]

omit [Finite E(G)] [Finite E(T)] in
/-- The vertices above `v` form a finite set. -/
theorem finite_over : {c | D.Over c}.Finite :=
  (Set.toFinite V(G)).subset fun _ h ↦ h.1

/-- The smoothed source has finitely many edges. -/
theorem finite_edgeSet_smoothGraph : E(D.smoothGraph).Finite := by
  refine ((Set.toFinite E(G)).image Sum.inl |>.union (D.finite_over.image Sum.inr)).subset ?_
  intro z hz
  obtain ⟨a, b, h⟩ := D.smoothGraph.exists_isLink_of_mem_edgeSet hz
  rcases z with e | c
  · exact .inl ⟨e, h.1.edge_mem, rfl⟩
  · exact .inr ⟨c, h.1, rfl⟩

/-- The smoothed source has finitely many edges. -/
instance : Finite E(D.smoothGraph) := D.finite_edgeSet_smoothGraph.to_subtype

/-- The smoothed source has finitely many vertices. -/
instance : Finite V(D.smoothGraph) :=
  ((Set.toFinite V(G)).subset (show V(D.smoothGraph) ⊆ V(G) from
    fun a (h : a ∈ V(G) ∧ ¬ D.Over a) ↦ h.1)).to_subtype

/-- The smoothed source is loopless: the ends of a new edge lie above `u ≠ w`. -/
instance : D.smoothGraph.Loopless where
  not_isLoopAt z a h := by
    rcases z with e | c
    · exact G.not_isLoopAt e a h.1
    · obtain ⟨hc, hs⟩ := h
      have hx := D.swap.ρ_mem hc.1
      have hy := D.ρ_mem hc.1
      have hu := D.swap.vertexMap_ρ_of_over hc hx
      have hw := D.vertexMap_ρ_of_over hc hy
      have hxy : D.swap.ρ c = D.ρ c := by
        rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        exacts [h1.symm.trans h2, h2.symm.trans h1]
      have : (⟨D.swap.ρ c, hx⟩ : V(G)) = ⟨D.ρ c, hy⟩ := Subtype.ext hxy
      rw [this] at hu
      exact D.u_ne_w (hu.symm.trans hw)

/-- The new edges: one for each vertex above `v`. -/
def newEdges : Set (β ⊕ α) := Sum.inr '' {c | D.Over c}

/-- The source of `φ`, relabelled, subdivides each new edge `inr c` of the smoothed source back at
`c` into its edges above `t₁` and `t₂`. -/
noncomputable def subdivisionData [Nonempty α] : SubdivisionData D.smoothGraph D.newEdges where
  xE z := Sum.elim (fun _ ↦ Classical.arbitrary α) D.swap.ρ z
  yE z := Sum.elim (fun _ ↦ Classical.arbitrary α) D.ρ z
  cV z := Sum.elim (fun _ ↦ Classical.arbitrary α) id z
  e₁ z := Sum.elim Sum.inl D.edge₁ z
  e₂ z := Sum.elim Sum.inl D.edge₂ z
  isLink := by
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨hc, rfl⟩
  injOn_cV := by
    rintro _ ⟨c, -, rfl⟩ _ ⟨c', -, rfl⟩ h
    exact congrArg Sum.inr h
  disjoint_cV := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩ ⟨-, hnc⟩
    exact hnc hc
  injOn_e₁ := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ h
    obtain ⟨f, -, hf, hl⟩ := D.edge₁_spec hc
    obtain ⟨f', -, hf', hl'⟩ := D.edge₁_spec hc'
    change D.edge₁ c = D.edge₁ c' at h
    rw [hf, hf', Sum.inl.injEq] at h
    subst h
    rcases hl.left_eq_or_eq hl' with h | h
    · rw [h]
    · exact absurd (h ▸ hc) (D.swap.not_over_ρ hc'.1)
  injOn_e₂ := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ h
    obtain ⟨f, -, hf, hl⟩ := D.edge₂_spec hc
    obtain ⟨f', -, hf', hl'⟩ := D.edge₂_spec hc'
    change D.edge₂ c = D.edge₂ c' at h
    rw [hf, hf', Sum.inl.injEq] at h
    subst h
    rcases hl.left_eq_or_eq hl' with h | h
    · rw [h]
    · exact absurd (h ▸ hc) (D.not_over_ρ hc'.1)
  disjoint_e₁ := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩ hE
    obtain ⟨f, -, hf, hl⟩ := D.edge₁_spec hc
    change D.edge₁ c ∈ _ at hE
    rw [hf] at hE
    obtain ⟨a, b, hab, hna, hnb⟩ := D.smoothGraph.exists_isLink_of_mem_edgeSet hE
    rcases hl.left_eq_or_eq hab with rfl | rfl
    exacts [hna hc, hnb hc]
  disjoint_e₂ := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩ hE
    obtain ⟨f, -, hf, hl⟩ := D.edge₂_spec hc
    change D.edge₂ c ∈ _ at hE
    rw [hf] at hE
    obtain ⟨a, b, hab, hna, hnb⟩ := D.smoothGraph.exists_isLink_of_mem_edgeSet hE
    rcases hl.left_eq_or_eq hab with rfl | rfl
    exacts [hna hc, hnb hc]
  disjoint_e₁₂ := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩ ⟨_, ⟨c', hc', rfl⟩, h⟩
    obtain ⟨f, ⟨hfE, hf₁⟩, hf, -⟩ := D.edge₁_spec hc
    obtain ⟨f', ⟨hfE', hf₂⟩, hf', -⟩ := D.edge₂_spec hc'
    change D.edge₂ c' = D.edge₁ c at h
    rw [hf, hf', Sum.inl.injEq] at h
    subst h
    exact D.ne (hf₁.symm.trans hf₂)

/-- The source of `φ`, relabelled by `inl`, is the subdivision of the smoothed source. -/
theorem mapEdge_eq_graph [Nonempty α] :
    G.mapEdge ⟨Sum.inl, Sum.inl_injective⟩ = D.subdivisionData.graph D.newEdges := by
  refine Graph.ext ?_ fun z a b ↦ ?_
  · rw [SubdivisionData.vertexSet_graph, vertexSet_mapEdge, Set.inter_self]
    ext a
    simp only [Set.mem_union, Set.mem_image]
    constructor
    · intro ha
      by_cases hov : D.Over a
      · exact .inr ⟨.inr a, ⟨a, hov, rfl⟩, rfl⟩
      · exact .inl ⟨ha, hov⟩
    · rintro (⟨ha, -⟩ | ⟨_, ⟨c, hc, rfl⟩, rfl⟩)
      exacts [ha, hc.1]
  rw [mapEdge_isLink, SubdivisionData.graph_isLink]
  rcases z with e | c
  · simp only [Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_left]
    constructor
    · intro h
      by_cases ha : D.Over a
      · right
        refine ⟨.inr a, ⟨a, ha, rfl⟩, ⟨a, ha, rfl⟩, ?_⟩
        rcases D.eq_or_eq_of_inc ha h.inc_left with ⟨hF, hl⟩ | ⟨hF, hl⟩
        · obtain ⟨f, hfF, hf, hfl⟩ := D.edge₁_spec ha
          have : e = f := D.swap.eq_of_mem_F ha hF hfF h.inc_left hfl.inc_left
          subst this
          left
          refine ⟨hf.symm, ?_⟩
          change s(a, b) = s(D.swap.ρ a, a)
          rw [h.right_unique hl, Sym2.eq_swap]
        · obtain ⟨f, hfF, hf, hfl⟩ := D.edge₂_spec ha
          have : e = f := D.eq_of_mem_F ha hF hfF h.inc_left hfl.inc_left
          subst this
          right
          refine ⟨hf.symm, ?_⟩
          change s(a, b) = s(a, D.ρ a)
          rw [h.right_unique hl]
      · by_cases hb : D.Over b
        · right
          refine ⟨.inr b, ⟨b, hb, rfl⟩, ⟨b, hb, rfl⟩, ?_⟩
          rcases D.eq_or_eq_of_inc hb h.inc_right with ⟨hF, hl⟩ | ⟨hF, hl⟩
          · obtain ⟨f, hfF, hf, hfl⟩ := D.edge₁_spec hb
            have : e = f := D.swap.eq_of_mem_F hb hF hfF h.inc_right hfl.inc_left
            subst this
            left
            refine ⟨hf.symm, ?_⟩
            change s(a, b) = s(D.swap.ρ b, b)
            rw [h.symm.right_unique hl]
          · obtain ⟨f, hfF, hf, hfl⟩ := D.edge₂_spec hb
            have : e = f := D.eq_of_mem_F hb hF hfF h.inc_right hfl.inc_left
            subst this
            right
            refine ⟨hf.symm, ?_⟩
            change s(a, b) = s(b, D.ρ b)
            rw [h.symm.right_unique hl, Sym2.eq_swap]
        · left
          refine ⟨⟨h, ha, hb⟩, ?_⟩
          rintro ⟨c, -, hc⟩
          exact Sum.inl_ne_inr hc.symm
    · rintro (⟨⟨h, -⟩, -⟩ | ⟨_, -, ⟨c, hc, rfl⟩, h | h⟩)
      · exact h
      · obtain ⟨f, -, hf, hfl⟩ := D.edge₁_spec hc
        obtain ⟨h1, h2⟩ := h
        change Sum.inl e = D.edge₁ c at h1
        rw [hf, Sum.inl.injEq] at h1
        subst h1
        change s(a, b) = s(D.swap.ρ c, c) at h2
        exact hfl.isLink_iff_sym2_eq.mpr (h2.trans Sym2.eq_swap).symm
      · obtain ⟨f, -, hf, hfl⟩ := D.edge₂_spec hc
        obtain ⟨h1, h2⟩ := h
        change Sum.inl e = D.edge₂ c at h1
        rw [hf, Sum.inl.injEq] at h1
        subst h1
        change s(a, b) = s(c, D.ρ c) at h2
        exact hfl.isLink_iff_sym2_eq.mpr h2.symm
  · simp only [Function.Embedding.coeFn_mk, reduceCtorEq, false_and, exists_false, false_iff,
      not_or, not_and]
    refine ⟨fun h hne ↦ hne ⟨c, h.1, rfl⟩, ?_⟩
    rintro ⟨_, -, ⟨c', hc', rfl⟩, (⟨h, -⟩ | ⟨h, -⟩)⟩
    · change Sum.inr c = D.edge₁ c' at h
      obtain ⟨f, -, hf, -⟩ := D.edge₁_spec hc'
      rw [hf] at h
      exact Sum.inr_ne_inl h
    · change Sum.inr c = D.edge₂ c' at h
      obtain ⟨f, -, hf, -⟩ := D.edge₂_spec hc'
      rw [hf] at h
      exact Sum.inr_ne_inl h

/-- Smoothing keeps the valencies of the other source vertices. -/
theorem degree_smoothGraph [Nonempty α] {a : α} (ha : a ∈ V(D.smoothGraph)) :
    D.smoothGraph.degree a = G.degree a := by
  rw [← D.subdivisionData.degree_graph (D.finite_over.image _) subset_rfl ha, ← D.mapEdge_eq_graph]
  exact (Iso.mapEdge _ G).degree_vertexEquiv ⟨a, ha.1⟩

/-- The vertices of the smoothed source are those of `G` not above `v`. -/
theorem mem_vertexSet_smoothGraph {a : α} : a ∈ V(D.smoothGraph) ↔ a ∈ V(G) ∧ ¬ D.Over a :=
  Iff.rfl

open scoped Classical in
/-- The image of an edge label of the smoothed source: `some (φ e)` for an edge `inl e` of `G`,
`none` for a new edge. -/
noncomputable def edgeLabel (z : β ⊕ α) : Option β' :=
  Sum.elim (fun e ↦ if h : e ∈ E(G) then some (φ.edgeMap ⟨e, h⟩).val else none) (fun _ ↦ none) z

open scoped Classical in
/-- The index of an edge label of the smoothed source: that of `e` for `inl e`, that of `c` for
`inr c`. -/
noncomputable def indexLabel (z : β ⊕ α) : ℕ :=
  Sum.elim (fun e ↦ if h : e ∈ E(G) then φ.edgeIndex ⟨e, h⟩ else 1)
    (fun c ↦ if h : c ∈ V(G) then φ.vertexIndex ⟨c, h⟩ else 1) z

omit [Finite V(G)] [Finite E(G)] [Finite E(T)] in
/-- The other end of an edge at `A` (`A` if there is none). -/
noncomputable def otherEnd (A : α) (e : β) : α :=
  haveI := Classical.propDecidable
  if h : ∃ c, G.IsLink e A c then h.choose else A

omit [G.Loopless] [Finite V(G)] [Finite E(G)] [Finite E(T)] in
/-- An edge at `A` joins `A` to its other end. -/
theorem isLink_otherEnd {A : α} {e : β} (h : G.Inc e A) :
    G.IsLink e A (otherEnd (G := G) A e) := by
  have h' : ∃ c, G.IsLink e A c := h
  simp only [otherEnd, h', ↓reduceDIte]
  exact h'.choose_spec

omit [Finite V(G)] [Finite E(G)] [Finite E(T)] in
/-- A conditional sum over the edges of `G`, over labels. -/
theorem finsum_edges_G {A : α} {s : E(T)} :
    ∑ᶠ (e : E(G)) (_ : G.Inc e.val A ∧ φ.edgeMap e = s), φ.edgeIndex e =
      ∑ᶠ e ∈ {e | ∃ he : e ∈ E(G), G.Inc e A ∧ φ.edgeMap ⟨e, he⟩ = s},
        indexLabel (φ := φ) (.inl e) := by
  classical
  rw [← finsum_coe_cond_eq (s := E(G)) _ fun e ⟨he, _⟩ ↦ he]
  refine finsum_congr fun e ↦ finsum_congr_Prop (propext ⟨fun h ↦ ⟨e.prop, h⟩,
    fun ⟨_, h⟩ ↦ h⟩) fun _ ↦ ?_
  simp [indexLabel, e.prop]

/-- At a vertex `A` above `u`, the new edges are those of the vertices above `v` joined to `A`
above `t₁`, and they carry the indices of those edges. -/
theorem finsum_new_eq {A : α} (hA : A ∈ V(G)) (hAu : (φ.vertexMap ⟨A, hA⟩).val = D.u) :
    ∑ᶠ z ∈ {z | D.smoothGraph.Inc z A ∧ edgeLabel (φ := φ) z = none}, indexLabel (φ := φ) z =
      ∑ᶠ e ∈ {e | ∃ he : e ∈ E(G), G.Inc e A ∧ φ.edgeMap ⟨e, he⟩ = D.t₁},
        indexLabel (φ := φ) (.inl e) := by
  classical
  set C : Set α := {c | D.Over c ∧ D.swap.ρ c = A} with hC
  have hset : {z | D.smoothGraph.Inc z A ∧ edgeLabel (φ := φ) z = none} = Sum.inr '' C := by
    ext z
    rcases z with e | c
    · simp only [Set.mem_ofPred_eq, Set.mem_image, reduceCtorEq, and_false, exists_false,
        iff_false, not_and]
      rintro ⟨b, hb, -, -⟩
      simp [edgeLabel, hb.edge_mem]
    · simp only [Set.mem_ofPred_eq, Set.mem_image, Sum.inr.injEq, exists_eq_right, hC]
      constructor
      · rintro ⟨⟨b, hc, hs⟩, -⟩
        refine ⟨hc, ?_⟩
        rcases Sym2.eq_iff.mp hs with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact h1.symm
        · exfalso
          have hw := D.vertexMap_ρ_of_over hc (D.ρ_mem hc.1)
          have : (⟨D.ρ c, D.ρ_mem hc.1⟩ : V(G)) = ⟨A, hA⟩ := Subtype.ext h1.symm
          rw [this, hAu] at hw
          exact D.u_ne_w hw
      · rintro ⟨hc, hx⟩
        exact ⟨⟨D.ρ c, hc, by rw [hx]⟩, rfl⟩
  rw [hset, finsum_mem_image Sum.inr_injective.injOn]
  symm
  refine finsum_mem_eq_of_bijOn (otherEnd (G := G) A) ⟨?_, ?_, ?_⟩ ?_
  · rintro e ⟨he, hinc, het⟩
    have hl := isLink_otherEnd hinc
    have hT := φ.map_isLink (e := ⟨e, he⟩) (x := ⟨A, hA⟩) (y := ⟨_, hl.right_mem⟩) hl
    rw [het] at hT
    have hov : D.Over (otherEnd (G := G) A e) := by
      refine ⟨hl.right_mem, Subtype.ext ?_⟩
      rcases hT.eq_and_eq_or_eq_and_eq D.isLink₁ with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact absurd (hAu.symm.trans h1) D.u_ne_v
      · exact h2
    exact ⟨hov, D.swap.ρ_eq_of_isLink hov ⟨he, het⟩ hl.symm⟩
  · rintro e ⟨he, hinc, het⟩ e' ⟨he', hinc', het'⟩ h
    have hl := isLink_otherEnd hinc
    have hl' := isLink_otherEnd hinc'
    have hov : D.Over (otherEnd (G := G) A e) := by
      have hT := φ.map_isLink (e := ⟨e, he⟩) (x := ⟨A, hA⟩) (y := ⟨_, hl.right_mem⟩) hl
      rw [het] at hT
      refine ⟨hl.right_mem, Subtype.ext ?_⟩
      rcases hT.eq_and_eq_or_eq_and_eq D.isLink₁ with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact absurd (hAu.symm.trans h1) D.u_ne_v
      · exact h2
    rw [h] at hl hov
    exact D.swap.eq_of_mem_F hov ⟨he, het⟩ ⟨he', het'⟩ hl.inc_right hl'.inc_right
  · rintro c ⟨hc, hx⟩
    obtain ⟨f, ⟨hfE, hft⟩, -, hfl⟩ := D.edge₁_spec hc
    rw [hx] at hfl
    refine ⟨f, ⟨hfE, hfl.inc_right, hft⟩, ?_⟩
    exact (isLink_otherEnd hfl.inc_right).right_unique hfl.symm
  · rintro e ⟨he, hinc, het⟩
    have hl := isLink_otherEnd hinc
    have hT := φ.map_isLink (e := ⟨e, he⟩) (x := ⟨A, hA⟩) (y := ⟨_, hl.right_mem⟩) hl
    rw [het] at hT
    have hov : φ.vertexMap ⟨otherEnd (G := G) A e, hl.right_mem⟩ = D.v := by
      refine Subtype.ext ?_
      rcases hT.eq_and_eq_or_eq_and_eq D.isLink₁ with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact absurd (hAu.symm.trans h1) D.u_ne_v
      · exact h2
    simp only [indexLabel, Sum.elim_inl, Sum.elim_inr, he, hl.right_mem, ↓reduceDIte]
    exact D.edgeIndex_eq hov (e := ⟨e, he⟩) hl.inc_right

/-- Smoothing for the exchanged data gives the same graph. -/
theorem swap_smoothGraph : D.swap.smoothGraph = D.smoothGraph := by
  refine Graph.ext rfl fun z a b ↦ ?_
  rcases z with e | c
  · exact Iff.rfl
  · exact and_congr Iff.rfl (by rw [Sym2.eq_swap (a := D.swap.ρ c)]; rfl)

/-- A vertex of the smoothed source lies above a vertex of the smoothed target. -/
theorem vertexMap_mem_smoothTarget {a : α} (ha : a ∈ V(D.smoothGraph)) :
    (φ.vertexMap ⟨a, (D.mem_vertexSet_smoothGraph.mp ha).1⟩).val ∈ V(D.smoothTarget) := by
  rw [D.vertexSet_smoothTarget]
  exact ⟨(φ.vertexMap _).prop, fun h ↦ (D.mem_vertexSet_smoothGraph.mp ha).2 ⟨_, Subtype.ext h⟩⟩

/-- The links of the smoothed source go to links of the smoothed target. -/
theorem isLink_edgeLabel {z : β ⊕ α} {a b : α} (h : D.smoothGraph.IsLink z a b) :
    D.smoothTarget.IsLink (edgeLabel (φ := φ) z)
      (φ.vertexMap ⟨a, (D.mem_vertexSet_smoothGraph.mp h.left_mem).1⟩).val
      (φ.vertexMap ⟨b, (D.mem_vertexSet_smoothGraph.mp h.right_mem).1⟩).val := by
  classical
  rcases z with e | c
  · obtain ⟨hl, ha, hb⟩ := h
    have hT := φ.map_isLink (e := ⟨e, hl.edge_mem⟩) (x := ⟨a, hl.left_mem⟩)
      (y := ⟨b, hl.right_mem⟩) hl
    simp only [edgeLabel, Sum.elim_inl, hl.edge_mem, ↓reduceDIte]
    exact smoothAt_isLink.mpr (.inl ⟨_, rfl, hT, fun h ↦ ha ⟨_, Subtype.ext h⟩,
      fun h ↦ hb ⟨_, Subtype.ext h⟩⟩)
  · obtain ⟨hc, hs⟩ := h
    have hu := D.swap.vertexMap_ρ_of_over hc (D.swap.ρ_mem hc.1)
    have hw := D.vertexMap_ρ_of_over hc (D.ρ_mem hc.1)
    refine smoothAt_isLink.mpr (.inr ⟨rfl, ?_⟩)
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact congrArg₂ (fun p q ↦ s(p, q)) hu hw
    · rw [Sym2.eq_swap]
      exact congrArg₂ (fun p q ↦ s(p, q)) hu hw

/-- An edge of the smoothed source lies above an edge of the smoothed target. -/
theorem edgeLabel_mem {z : β ⊕ α} (hz : z ∈ E(D.smoothGraph)) :
    edgeLabel (φ := φ) z ∈ E(D.smoothTarget) := by
  obtain ⟨a, b, h⟩ := D.smoothGraph.exists_isLink_of_mem_edgeSet hz
  exact (D.isLink_edgeLabel h).edge_mem

/-- DV19, Construction 17 (one step): the smoothed DT-morphism. A vertex keeps its image and its
index; an edge `inl e` keeps those of `e`; the new edge `inr c` goes to the new edge `none`, with
the index of `c`. -/
noncomputable def smoothMorphism [Nonempty α] : DTMorphism D.smoothGraph D.smoothTarget where
  vertexMap A := ⟨_, D.vertexMap_mem_smoothTarget A.prop⟩
  edgeMap z := ⟨edgeLabel (φ := φ) z.val, D.edgeLabel_mem z.prop⟩
  map_isLink := by
    rintro ⟨z, hz⟩ ⟨a, ha⟩ ⟨b, hb⟩ h
    exact D.isLink_edgeLabel h
  vertexIndex A := φ.vertexIndex ⟨A.val, (D.mem_vertexSet_smoothGraph.mp A.prop).1⟩
  edgeIndex z := indexLabel (φ := φ) z.val
  vertexIndex_pos A := φ.vertexIndex_pos _
  edgeIndex_pos z := by
    classical
    rcases z with ⟨e | c, -⟩ <;> simp only [indexLabel, Sum.elim_inl, Sum.elim_inr] <;>
      split_ifs <;> first | exact φ.edgeIndex_pos _ | exact φ.vertexIndex_pos _ | exact one_pos
  balancing A e' he' := by
    classical
    obtain ⟨A, hA⟩ := A
    obtain ⟨hAG, hAv⟩ := D.mem_vertexSet_smoothGraph.mp hA
    have key : (∑ᶠ (z : E(D.smoothGraph)) (_ : D.smoothGraph.Inc z.val A ∧
        (⟨edgeLabel (φ := φ) z.val, D.edgeLabel_mem z.prop⟩ : E(D.smoothTarget)) = e'),
          indexLabel (φ := φ) z.val) =
        ∑ᶠ z ∈ {z | D.smoothGraph.Inc z A ∧ edgeLabel (φ := φ) z = e'.val},
          indexLabel (φ := φ) z := by
      rw [← finsum_coe_cond_eq (s := E(D.smoothGraph)) _ fun z h ↦ h.1.edge_mem]
      exact finsum_congr fun z ↦ finsum_congr_Prop (propext (and_congr Iff.rfl Subtype.ext_iff))
        fun _ ↦ rfl
    refine Eq.trans ?_ key.symm
    obtain ⟨o, ho⟩ := e'
    obtain ⟨y, hy⟩ := he'
    rcases smoothAt_isLink.mp hy with ⟨t, rfl, ht, -, hyv⟩ | ⟨rfl, hs⟩
    · -- an old edge `t` of the target
      have hset : {z | D.smoothGraph.Inc z A ∧ edgeLabel (φ := φ) z = some t} =
          Sum.inl '' {e | ∃ he : e ∈ E(G), G.Inc e A ∧ φ.edgeMap ⟨e, he⟩ = ⟨t, ht.edge_mem⟩} := by
        ext z
        rcases z with e | c
        · simp only [Set.mem_ofPred_eq, Set.mem_image, Sum.inl.injEq, exists_eq_right]
          constructor
          · rintro ⟨⟨b, hb, -, -⟩, hl⟩
            simp only [edgeLabel, Sum.elim_inl, hb.edge_mem, ↓reduceDIte, Option.some.injEq] at hl
            exact ⟨hb.edge_mem, hb.inc_left, Subtype.ext hl⟩
          · rintro ⟨he, hinc, het⟩
            have hl := isLink_otherEnd hinc
            have hT := φ.map_isLink (e := ⟨e, he⟩) (x := ⟨A, hAG⟩) (y := ⟨_, hl.right_mem⟩) hl
            rw [het] at hT
            have hyb := ht.right_unique hT
            refine ⟨⟨_, hl, hAv, fun ⟨_, h⟩ ↦ hyv (hyb.trans (congrArg Subtype.val h))⟩, ?_⟩
            simp [edgeLabel, he, het]
        · simp [edgeLabel]
      rw [hset, finsum_mem_image Sum.inl_injective.injOn, ← finsum_edges_G]
      exact φ.balancing ⟨A, hAG⟩ ⟨t, ht.edge_mem⟩ ht.inc_left
    · -- the new edge `none`, at a vertex above `u` or above `w`
      rcases Sym2.eq_iff.mp hs with ⟨hAu, -⟩ | ⟨hAw, -⟩
      · rw [D.finsum_new_eq hAG hAu, ← finsum_edges_G]
        exact φ.balancing ⟨A, hAG⟩ D.t₁ (by rw [hAu]; exact D.isLink₁.inc_right)
      · have := D.swap.finsum_new_eq hAG hAw
        rw [D.swap_smoothGraph] at this
        rw [this, ← finsum_edges_G]
        exact φ.balancing ⟨A, hAG⟩ D.t₂ (by rw [hAw]; exact D.isLink₂.inc_right)
  rh A := by
    have h := φ.rh ⟨A.val, (D.mem_vertexSet_smoothGraph.mp A.prop).1⟩
    rw [D.degree_smoothGraph A.prop, D.degree_smoothTarget (D.vertexMap_mem_smoothTarget A.prop)]
    exact h

end ZeroChange

end DTMorphism

/-- The embedding `inl : β ↪ β ⊕ α`, the relabelling of the old edges in a smoothing. -/
abbrev inlEmb (α β : Type*) : β ↪ β ⊕ α := ⟨Sum.inl, Sum.inl_injective⟩

namespace TropicalMorphism

variable {α β α' β' : Type} {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless]
  (τ : TropicalMorphism G T)

/-- `τ` relabelled onto the label types of its smoothings: edges `inl e`, target edges `some t`. -/
noncomputable def relabel :
    TropicalMorphism (G.mapEdge (inlEmb α β)) (T.mapEdge Function.Embedding.some) :=
  τ.transport (Iso.mapEdge _ G).symm (Iso.mapEdge _ T)

/-- The relabelled realization is isomorphic to `τ`. -/
theorem relabel_isIso : τ.relabel.IsIso τ := τ.isIso_transport _ _

/-- Relabelling keeps the images of the vertices. -/
theorem relabel_vertexMap (A : V(G.mapEdge (inlEmb α β))) :
    (τ.relabel.vertexMap A).val = (τ.vertexMap ⟨A.val, A.prop⟩).val := by
  change ((Iso.mapEdge _ T).vertexEquiv
    (τ.vertexMap ((Iso.mapEdge (inlEmb α β) G).symm.vertexEquiv A))).val = _
  rw [Iso.symm_vertexEquiv]
  rfl

/-- Relabelling keeps the indices of the vertices. -/
theorem relabel_vertexIndex (A : V(G.mapEdge (inlEmb α β))) :
    τ.relabel.vertexIndex A = τ.vertexIndex ⟨A.val, A.prop⟩ := by
  change τ.vertexIndex ((Iso.mapEdge (inlEmb α β) G).symm.vertexEquiv A) = _
  rw [Iso.symm_vertexEquiv]
  rfl

omit [G.Loopless] in
/-- The relabelling `inl` sends `inl e` back to `e`. -/
theorem symm_edgeEquiv_inl {e : β} (he : e ∈ E(G))
    (he' : Sum.inl e ∈ E(G.mapEdge (inlEmb α β))) :
    (Iso.mapEdge (inlEmb α β) G).symm.edgeEquiv ⟨.inl e, he'⟩ = ⟨e, he⟩ := by
  rw [Iso.symm_edgeEquiv, Equiv.symm_apply_eq]
  exact Subtype.ext rfl

/-- Relabelling sends the image `t` of `e` to `some t`. -/
theorem relabel_edgeMap {e : β} (he : e ∈ E(G))
    (he' : Sum.inl e ∈ E(G.mapEdge (inlEmb α β))) :
    (τ.relabel.edgeMap ⟨.inl e, he'⟩).val = some (τ.edgeMap ⟨e, he⟩).val := by
  change ((Iso.mapEdge _ T).edgeEquiv (τ.edgeMap
    ((Iso.mapEdge (inlEmb α β) G).symm.edgeEquiv ⟨.inl e, he'⟩))).val = _
  rw [symm_edgeEquiv_inl he]
  rfl

/-- Relabelling keeps the indices of the edges. -/
theorem relabel_edgeIndex {e : β} (he : e ∈ E(G))
    (he' : Sum.inl e ∈ E(G.mapEdge (inlEmb α β))) :
    τ.relabel.edgeIndex ⟨.inl e, he'⟩ = τ.edgeIndex ⟨e, he⟩ := by
  change τ.edgeIndex ((Iso.mapEdge (inlEmb α β) G).symm.edgeEquiv ⟨.inl e, he'⟩) = _
  rw [symm_edgeEquiv_inl he]

/-- Relabelling keeps the target lengths. -/
theorem relabel_targetLength {t : β'} (ht : t ∈ E(T)) :
    τ.relabel.targetLength (some t) = τ.targetLength t := by
  classical
  have ht' : some t ∈ E(T.mapEdge Function.Embedding.some) := ⟨t, ht, rfl⟩
  change (if h : some t ∈ E(T.mapEdge Function.Embedding.some) then
    τ.targetLength ((Iso.mapEdge _ T).edgeEquiv.symm ⟨some t, h⟩).val else 0) = _
  simp only [ht', ↓reduceDIte]
  congr 1
  have : (Iso.mapEdge Function.Embedding.some T).edgeEquiv ⟨t, ht⟩ = ⟨some t, ht'⟩ :=
    Subtype.ext rfl
  rw [← this, Equiv.symm_apply_apply]

variable [Finite V(G)] [Finite E(G)] [Finite E(T)] [Nonempty α] (D : τ.toDTMorphism.ZeroChange)

/-- DV19, Construction 17 (one step), with lengths: the smoothed tropical morphism. The new
target edge `none` has the length `ℓ(t₁) + ℓ(t₂)`. -/
noncomputable def smooth : TropicalMorphism D.smoothGraph D.smoothTarget :=
  { D.smoothMorphism with
    targetLength := fun o ↦ o.elim (τ.targetLength D.t₁.val + τ.targetLength D.t₂.val)
      τ.targetLength
    targetLength_pos := by
      rintro (_ | t) ht
      · exact add_pos (τ.targetLength_pos _ D.t₁.prop) (τ.targetLength_pos _ D.t₂.prop)
      · obtain ⟨a, b, hab⟩ := D.smoothTarget.exists_isLink_of_mem_edgeSet ht
        rcases smoothAt_isLink.mp hab with ⟨t', ht', hl, -⟩ | ⟨h, -⟩
        · rw [Option.some_inj] at ht'
          subst ht'
          exact τ.targetLength_pos _ hl.edge_mem
        · exact absurd h (Option.some_ne_none t) }

omit [Nonempty α] in
/-- The new edges of the smoothed source are the edges above `none`. -/
theorem mem_newEdges_iff {z : β ⊕ α} :
    z ∈ D.newEdges ↔ ∃ _ : z ∈ E(D.smoothGraph),
      DTMorphism.ZeroChange.edgeLabel (φ := τ.toDTMorphism) z = none := by
  classical
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨D.smoothGraph.edge_mem_iff_exists_isLink _ |>.mpr ⟨_, _, hc, rfl⟩, rfl⟩
  · rintro ⟨hz, hl⟩
    obtain ⟨a, b, h⟩ := D.smoothGraph.exists_isLink_of_mem_edgeSet hz
    rcases z with e | c
    · simp [DTMorphism.ZeroChange.edgeLabel, h.1.edge_mem] at hl
    · exact ⟨c, h.1, rfl⟩

/-- DV19, Construction 17 and Lemma 18: the realization `τ`, relabelled, is a subdivision of its
smoothing at a divalent vertex of change `0`. -/
theorem isSubdivision_relabel_smooth : τ.relabel.IsSubdivision (τ.smooth D) := by
  classical
  have h12 : D.t₁.val ≠ D.t₂.val := fun h ↦ D.ne (Subtype.ext h)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mapEdge_some_subdivides_smoothAt D.incidenceSet_v h12
    D.isLink₁ D.isLink₂ D.u_ne_v D.w_ne_v
  set D₀ := D.subdivisionData with hD₀
  refine ⟨⟨none, h1.edge_mem⟩, D.u, D.w, D.v.val, some D.t₁.val, some D.t₂.val, D₀.cV, D₀.e₁,
    D₀.e₂, h1, h2, h3, h4, h5, h6, h7, ?_, ?_, ?_⟩
  · -- the old target edges keep their lengths
    rintro (_ | t) ht hne
    · exact absurd rfl hne
    · obtain ⟨a, b, hab⟩ := D.smoothTarget.exists_isLink_of_mem_edgeSet ht
      rcases smoothAt_isLink.mp hab with ⟨t', ht', hl, -⟩ | ⟨h, -⟩
      · rw [Option.some_inj] at ht'
        subst ht'
        exact τ.relabel_targetLength hl.edge_mem
      · exact absurd h (Option.some_ne_none t)
  · rw [τ.relabel_targetLength D.t₁.prop, τ.relabel_targetLength D.t₂.prop]
    rfl
  -- the source
  have hF : {e | ∃ he : e ∈ E(D.smoothGraph), (τ.smooth D).edgeMap ⟨e, he⟩ =
      (⟨none, h1.edge_mem⟩ : E(D.smoothTarget))} = D.newEdges := by
    ext z
    rw [τ.mem_newEdges_iff D]
    exact exists_congr fun _ ↦ Subtype.ext_iff
  intro F
  have hF' : F = D.newEdges := hF
  rw [hF']
  have hG' := D.mapEdge_eq_graph
  refine ⟨D₀.injOn_cV, D₀.disjoint_cV, D₀.injOn_e₁, D₀.injOn_e₂, D₀.disjoint_e₁, D₀.disjoint_e₂,
    D₀.disjoint_e₁₂, ?_, fun f a b ↦ ?_, fun A hA hA' ↦
    ⟨(τ.relabel_vertexMap ⟨A, hA'⟩).trans rfl, (τ.relabel_vertexIndex ⟨A, hA'⟩).trans rfl⟩,
    fun f hf hf' ↦ ?_, ?_⟩
  · rw [hG', SubdivisionData.vertexSet_graph, Set.inter_self]
  · -- the links
    rw [hG', SubdivisionData.graph_isLink]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨e, he, -, h⟩
      obtain ⟨c, hc, rfl⟩ := he
      refine ⟨.inr c, ⟨c, hc, rfl⟩, D.swap.ρ c, D.ρ c, ⟨hc, rfl⟩,
        ⟨⟨D.swap.ρ_mem hc.1, D.swap.not_over_ρ hc.1⟩, ?_⟩, h⟩
      exact D.swap.vertexMap_ρ_of_over hc _
    · rintro ⟨e, he, x, y, hxy, ⟨hx, hxu⟩, h⟩
      obtain ⟨c, hc, rfl⟩ := he
      obtain ⟨-, hs⟩ := hxy
      have hxy' : x = D.swap.ρ c ∧ y = D.ρ c := by
        rcases Sym2.eq_iff.mp hs with h' | ⟨h1', -⟩
        · exact h'
        · exfalso
          have hw := D.vertexMap_ρ_of_over hc (D.ρ_mem hc.1)
          have : (⟨D.ρ c, D.ρ_mem hc.1⟩ : V(G)) = ⟨x, (D.mem_vertexSet_smoothGraph.mp hx).1⟩ :=
            Subtype.ext h1'.symm
          rw [this] at hw
          exact D.u_ne_w (hxu.symm.trans hw)
      obtain ⟨rfl, rfl⟩ := hxy'
      exact ⟨.inr c, ⟨c, hc, rfl⟩, ⟨c, hc, rfl⟩, h⟩
  · -- the old edges keep their images and indices
    have hf'' := hf'
    obtain ⟨e, heG, rfl⟩ := hf''
    refine ⟨(τ.relabel_edgeMap heG hf').trans ?_, (τ.relabel_edgeIndex heG hf').trans ?_⟩
    · change _ = DTMorphism.ZeroChange.edgeLabel (φ := τ.toDTMorphism) (.inl e)
      simp [DTMorphism.ZeroChange.edgeLabel, heG]
    · change _ = DTMorphism.ZeroChange.indexLabel (φ := τ.toDTMorphism) (.inl e)
      simp [DTMorphism.ZeroChange.indexLabel, heG]
  · -- the new vertex and edges above `none`
    rintro ⟨z, hz⟩ hzt hc h₁ h₂
    have hzF : z ∈ D.newEdges := by
      rw [← hF]
      exact ⟨hz, hzt⟩
    obtain ⟨c, hc', rfl⟩ := hzF
    obtain ⟨f₁, ⟨hf₁E, hf₁t⟩, hf₁, hf₁l⟩ := D.edge₁_spec hc'
    obtain ⟨f₂, ⟨hf₂E, hf₂t⟩, hf₂, hf₂l⟩ := D.edge₂_spec hc'
    have hidx : (τ.smooth D).edgeIndex ⟨.inr c, hz⟩ = τ.vertexIndex ⟨c, hc'.1⟩ := by
      change DTMorphism.ZeroChange.indexLabel (φ := τ.toDTMorphism) (.inr c) = _
      simp [DTMorphism.ZeroChange.indexLabel, hc'.1]
    have e₁eq : D₀.e₁ (.inr c) = .inl f₁ := hf₁
    have e₂eq : D₀.e₂ (.inr c) = .inl f₂ := hf₂
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (τ.relabel_vertexMap _).trans (congrArg Subtype.val hc'.2)
    · have h₁' := h₁
      rw [e₁eq] at h₁'
      have : (⟨D₀.e₁ (.inr c), h₁⟩ : E(G.mapEdge (inlEmb α β))) =
        ⟨.inl f₁, h₁'⟩ := Subtype.ext e₁eq
      rw [this, τ.relabel_edgeMap hf₁E, hf₁t]
      rfl
    · have h₂' := h₂
      rw [e₂eq] at h₂'
      have : (⟨D₀.e₂ (.inr c), h₂⟩ : E(G.mapEdge (inlEmb α β))) =
        ⟨.inl f₂, h₂'⟩ := Subtype.ext e₂eq
      rw [this, τ.relabel_edgeMap hf₂E, hf₂t]
    · exact (τ.relabel_vertexIndex _).trans hidx.symm
    · have h₁' := h₁
      rw [e₁eq] at h₁'
      have : (⟨D₀.e₁ (.inr c), h₁⟩ : E(G.mapEdge (inlEmb α β))) =
        ⟨.inl f₁, h₁'⟩ := Subtype.ext e₁eq
      rw [this, τ.relabel_edgeIndex hf₁E, hidx]
      exact D.edgeIndex_eq hc'.2 (e := ⟨f₁, hf₁E⟩) hf₁l.inc_left
    · have h₂' := h₂
      rw [e₂eq] at h₂'
      have : (⟨D₀.e₂ (.inr c), h₂⟩ : E(G.mapEdge (inlEmb α β))) =
        ⟨.inl f₂, h₂'⟩ := Subtype.ext e₂eq
      rw [this, τ.relabel_edgeIndex hf₂E, hidx]
      exact D.edgeIndex_eq hc'.2 (e := ⟨f₂, hf₂E⟩) hf₂l.inc_left

end TropicalMorphism

namespace MorphismRealization

/-- DV19, Construction 17 (one step). A realization to a tree with a divalent target vertex `v`
all of whose preimages are divalent is an isometry move away from one with fewer target
vertices: its smoothing at `v`, of which it is a subdivision, relabelled. -/
theorem exists_isometryMove_smooth (τ : MorphismRealization) [Nonempty τ.V]
    (hT : τ.target.IsTree) {v : V(τ.target)} (hv : τ.target.degree v.val = 2)
    (hpre : ∀ A, τ.morphism.vertexMap A = v → τ.source.degree A.val = 2) :
    ∃ τ₀ : MorphismRealization, IsometryMove τ₀ τ ∧ V(τ₀.target).ncard < V(τ.target).ncard := by
  classical
  have : Finite V(τ.source) := τ.finite_vertexSet_source.to_subtype
  have : Finite E(τ.source) := τ.finite_edgeSet_source.to_subtype
  have : Finite V(τ.target) := τ.finite_vertexSet_target.to_subtype
  have : Finite E(τ.target) := τ.finite_edgeSet_target.to_subtype
  have hr : ∀ A, τ.morphism.vertexMap A = v → τ.morphism.r A = 0 := fun A h ↦ by
    rw [DTMorphism.r, h, hpre A h, hv]
    ring
  have hch0 : τ.morphism.change v = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun A ↦ ?_
    by_cases h : τ.morphism.vertexMap A = v
    · simp [h, hr A h]
    · simp [h]
  obtain ⟨t₁, t₂, hne, h12⟩ := exists_inc_iff_of_degree_eq_two hv
  obtain ⟨u, hu⟩ := (h12 t₁).mpr (.inl rfl)
  obtain ⟨w, hw⟩ := (h12 t₂).mpr (.inr rfl)
  have huw : u ≠ w := fun h ↦ hne (Subtype.ext (hT.2.eq_of_isLink (h ▸ hw) hu))
  let D : τ.morphism.toDTMorphism.ZeroChange := ⟨v, t₁, t₂, u, w, hv, hch0, hne, h12, hu, hw, huw⟩
  have hl₁ : (τ.source.mapEdge (inlEmb τ.V τ.E)).Loopless := inferInstance
  have hl₂ : (τ.target.mapEdge Function.Embedding.some).Loopless := inferInstance
  have := D.loopless_smoothTarget
  have := D.finite_edgeSet_smoothTarget
  have := D.finite_vertexSet_smoothTarget
  let τ₀ : MorphismRealization := (τ.morphism.smooth D).toMorphismRealization (Set.toFinite _)
    (Set.toFinite _) (Set.toFinite _) (Set.toFinite _)
  refine ⟨τ₀, @IsometryMove.subdivide τ₀ τ (τ.source.mapEdge (inlEmb τ.V τ.E))
    (τ.target.mapEdge Function.Embedding.some) (hl₁ :) (hl₂ :) τ.morphism.relabel
    (τ.morphism.isSubdivision_relabel_smooth D) τ.morphism.relabel_isIso, ?_⟩
  change V(D.smoothTarget).ncard < _
  rw [D.vertexSet_smoothTarget]
  exact Set.ncard_sdiff_singleton_lt_of_mem v.prop (Set.toFinite _)

/-- DV19, Construction 17 (one step), for any source. -/
theorem exists_isometric_of_not_isEssential (τ : MorphismRealization) (hT : τ.target.IsTree)
    (he : ¬ τ.morphism.IsEssential) :
    ∃ τ₀ : MorphismRealization, τ₀.Isometric τ ∧ V(τ₀.target).ncard < V(τ.target).ncard := by
  unfold DTMorphism.IsEssential at he
  push Not at he
  obtain ⟨v, hv, hpre⟩ := he
  by_cases hV : Nonempty τ.V
  · obtain ⟨τ₀, hm, hlt⟩ := τ.exists_isometryMove_smooth hT hv hpre
    exact ⟨τ₀, .rel _ _ hm, hlt⟩
  · -- no source vertex: first relabel the (empty) source by `Unit` and `Empty`
    rw [not_nonempty_iff] at hV
    have hE : IsEmpty E(τ.source) := ⟨fun e ↦ by
      obtain ⟨x, -, -⟩ := exists_isLink_of_mem_edgeSet e.prop
      exact hV.elim x⟩
    have : IsEmpty V(Graph.noEdge (∅ : Set Unit) Empty) := ⟨fun x ↦ x.prop⟩
    have : IsEmpty E(Graph.noEdge (∅ : Set Unit) Empty) := ⟨fun e ↦ e.prop⟩
    have : IsEmpty V(τ.source) := ⟨fun x ↦ hV.elim x.val⟩
    let ι : (Graph.noEdge (∅ : Set Unit) Empty).Iso τ.source :=
      { vertexEquiv := Equiv.equivOfIsEmpty _ _
        edgeEquiv := Equiv.equivOfIsEmpty _ _
        map_isLink_iff := fun e ↦ isEmptyElim e }
    have : (Graph.noEdge (∅ : Set Unit) Empty).Loopless := ⟨fun _ _ h ↦ h⟩
    let τ₁ : MorphismRealization :=
      (τ.morphism.transport ι (Iso.refl _)).toMorphismRealization (Set.toFinite _)
        (Set.toFinite _) τ.finite_vertexSet_target τ.finite_edgeSet_target
    have : Nonempty τ₁.V := ⟨()⟩
    obtain ⟨τ₀, hm, hlt⟩ := τ₁.exists_isometryMove_smooth (v := v) hT hv
      fun A _ ↦ isEmptyElim (α := V(Graph.noEdge (∅ : Set Unit) Empty)) A
    exact ⟨τ₀, (Relation.EqvGen.rel _ _ hm).trans _ _ _
      (.rel _ _ (.iso (τ.morphism.isIso_transport _ _))), hlt⟩

/-- DV19, Construction 17 and Lemma 18 ("`(φ_ess, ℓ')` realizes `τ`"). A realization of a
tropical morphism to a tree is isomorphic, as a tropical morphism, to a
realization whose model is essential. By strong induction on the number of target vertices:
smooth a divalent target vertex all of whose preimages are divalent
(`DV19.MorphismRealization.exists_isometric_of_not_isEssential`). -/
theorem exists_isEssential_isometric (τ : MorphismRealization) (hT : τ.target.IsTree) :
    ∃ τ' : MorphismRealization, τ'.morphism.IsEssential ∧ τ'.Isometric τ := by
  suffices h : ∀ n, ∀ τ : MorphismRealization, V(τ.target).ncard = n → τ.target.IsTree →
      ∃ τ' : MorphismRealization, τ'.morphism.IsEssential ∧ τ'.Isometric τ from
    h _ τ rfl hT
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro τ hn hT
  by_cases he : τ.morphism.IsEssential
  · exact ⟨τ, he, Relation.EqvGen.refl _⟩
  obtain ⟨τ₀, hm, hlt⟩ := τ.exists_isometric_of_not_isEssential hT he
  obtain ⟨τ', he', hiso⟩ := ih _ (hn ▸ hlt) τ₀ rfl ((Isometric.isTree_iff hm).mpr hT)
  exact ⟨τ', he', hiso.trans _ _ _ hm⟩

/-- DV19, Def. 21. The combinatorial type of a tropical morphism from a connected graph of
genus at least 1 to a tree exists: the essential model (Construction 17) of the deletion of
dangling fibres, whose target is a tree. -/
theorem exists_isCombinatorialTypeOf (τ : MorphismRealization) (hG : τ.source.Connected)
    (hT : τ.target.IsTree) (hg : 1 ≤ τ.source.genus) :
    ∃ σ : MorphismRealization, σ.IsCombinatorialTypeOf τ := by
  have : Finite V(τ.source) := τ.finite_vertexSet_source.to_subtype
  have : Finite E(τ.source) := τ.finite_edgeSet_source.to_subtype
  have : Finite E(τ.target) := τ.finite_edgeSet_target.to_subtype
  obtain ⟨Ĝ, Ĝ', _, _, ρ, hρ⟩ := τ.morphism.exists_isDanglingDeletion hG hg
  have hpre : τ.morphism.preimage Ĝ' ≤ τ.source := by
    unfold DTMorphism.preimage
    exact (induce_le fun A hA ↦ by obtain ⟨h, -⟩ := hA; exact h).trans restrict_le
  have hle : Ĝ ≤ τ.source := hρ.isConnectedComponentOf.le.trans hpre
  have hle' : Ĝ' ≤ τ.target := by
    rw [hρ.target_eq]
    exact DTMorphism.nonDanglingTarget_le
  have hV := τ.finite_vertexSet_source.subset hle.vertexSet_mono
  have hE := τ.finite_edgeSet_source.subset hle.edgeSet_mono
  have hV' := τ.finite_vertexSet_target.subset hle'.vertexSet_mono
  have hE' := τ.finite_edgeSet_target.subset hle'.edgeSet_mono
  obtain ⟨x₀, hx₀, hnx₀⟩ := exists_not_isDanglingVertex hG hg
  have hx₀K : x₀ ∈ V(τ.source.deleteDangling) := by
    rw [vertexSet_deleteDangling]
    exact ⟨hx₀, hnx₀⟩
  have hρT : Ĝ'.IsTree := by
    rw [hρ.target_eq]
    exact τ.morphism.toDTMorphism.isTree_nonDanglingTarget hG hg hT hx₀K
  obtain ⟨σ, hσ, hiso⟩ :=
    (ρ.toMorphismRealization hV hE hV' hE').exists_isEssential_isometric hρT
  exact ⟨σ, hσ, Ĝ, Ĝ', inferInstance, inferInstance, ρ, hV, hE, hV', hE', hρ, hiso⟩

end MorphismRealization

end DV19
