/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Background.Essential

/-!
# Several moves at once: subdividing a set of edges, deleting the dangling trees

DV19, §2.2–§2.3. Subdividing a tropical morphism at a point of a target edge `t` subdivides every
edge above `t` at once (`DV19.TropicalMorphism.IsSubdivision`), and deleting the dangling fibres
deletes trees. On the source these are sequences of the elementary moves of `DV19.Realization`:
* `DV19.SubdivisionData G F`: every edge of a finite set `F` subdivided at a new vertex;
  `DV19.SubdivisionData.graph D S` subdivides the edges of `S ∩ F`, and one more edge is one
  subdivision (`DV19.SubdivisionData.isSubdivision_insert`). So the result is isometric to `G`
  (`DV19.Realization.isometric_of_subdivisionData`, by `Set.Finite.induction_on_subset`), the
  old vertices keep their valencies (`DV19.SubdivisionData.degree_graph`), and the core of the
  result is the core `G̃` with its edges in `F` subdivided
  (`DV19.SubdivisionData.deleteDangling_graph`, by counting with `DV19.deleteDangling_eq_of_le'`).
  These hold for the subdivision `D.graph S` of any `S ⊆ F`, and a certificate of the combinatorial
  type passes through, each half labelled as its edge
  (`DV19.SubdivisionData.exists_isChainLabel_graph`).
* `DV19.Realization.ofLE`: the realization on a subgraph of the model.
  `DV19.Realization.tropEquiv_ofLE_deleteDangling`: a connected realization of genus at least 1
  is equivalent under tropical modification to its core `(G̃, ℓ)`, by deleting leaves one at a
  time (`DV19.isLeafAttachment_deleteVerts`).

Mathlib and Tau Ceti subdivide one edge at a time, if at all (Tau Ceti's `SerreGraph.subdivide`,
DV19's `Graph.subdivide` of all edges); neither subdivides a chosen set of edges with chosen new
labels, which the moves of `DV19.TropicalMorphism.IsSubdivision` need.
-/

@[expose] public section

open Graph

namespace DV19

variable {α β : Type*}

/-- Data for subdividing every edge `e` of a set `F` of edges of `G` at once: `G` links `e` from
`xE e` to `yE e`, and `e` is replaced by a new vertex `cV e`, a new edge `e₁ e` from `xE e` to
`cV e` and a new edge `e₂ e` from `cV e` to `yE e`. The new labels are distinct and fresh. -/
structure SubdivisionData (G : Graph α β) (F : Set β) where
  /-- The first end of an edge of `F`. -/
  xE : β → α
  /-- The second end of an edge of `F`. -/
  yE : β → α
  /-- The new vertex on an edge of `F`. -/
  cV : β → α
  /-- The new edge from the first end to the new vertex. -/
  e₁ : β → β
  /-- The new edge from the new vertex to the second end. -/
  e₂ : β → β
  isLink : ∀ e ∈ F, G.IsLink e (xE e) (yE e)
  injOn_cV : F.InjOn cV
  disjoint_cV : Disjoint (cV '' F) V(G)
  injOn_e₁ : F.InjOn e₁
  injOn_e₂ : F.InjOn e₂
  disjoint_e₁ : Disjoint (e₁ '' F) E(G)
  disjoint_e₂ : Disjoint (e₂ '' F) E(G)
  disjoint_e₁₂ : Disjoint (e₁ '' F) (e₂ '' F)

namespace SubdivisionData

variable {G : Graph α β} {F : Set β} (D : SubdivisionData G F)

/-- The links of the new edges of the edges `e ∈ S ∩ F`. -/
def NewLink (S : Set β) (f : β) (a b : α) : Prop :=
  ∃ e, e ∈ S ∧ e ∈ F ∧ ((f = D.e₁ e ∧ s(a, b) = s(D.xE e, D.cV e)) ∨
    (f = D.e₂ e ∧ s(a, b) = s(D.cV e, D.yE e)))

variable {D}

/-- A new edge is not an edge of `G`. -/
theorem NewLink.notMem {S : Set β} {f : β} {a b : α} (h : D.NewLink S f a b) : f ∉ E(G) := by
  obtain ⟨e, -, he, (⟨rfl, -⟩ | ⟨rfl, -⟩)⟩ := h
  exacts [Set.disjoint_left.mp D.disjoint_e₁ ⟨e, he, rfl⟩,
    Set.disjoint_left.mp D.disjoint_e₂ ⟨e, he, rfl⟩]

/-- A new edge has one pair of ends. -/
theorem NewLink.sym2_eq {S : Set β} {f : β} {a b c d : α} (h : D.NewLink S f a b)
    (h' : D.NewLink S f c d) : s(a, b) = s(c, d) := by
  obtain ⟨e, -, he, h⟩ := h
  obtain ⟨e', -, he', h'⟩ := h'
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rcases h' with ⟨hf, h'⟩ | ⟨hf, h'⟩
  · rw [D.injOn_e₁ he he' hf] at h
    rw [h, h']
  · exact absurd ⟨e', he', hf.symm⟩ (Set.disjoint_left.mp D.disjoint_e₁₂ ⟨e, he, rfl⟩)
  · exact absurd ⟨e, he, hf⟩ (Set.disjoint_left.mp D.disjoint_e₁₂ ⟨e', he', rfl⟩)
  · rw [D.injOn_e₂ he he' hf] at h
    rw [h, h']

/-- The new links after one more edge `e ∈ F`. -/
theorem newLink_insert {e : β} (he : e ∈ F) {S : Set β} {f : β} {a b : α} :
    D.NewLink (insert e S) f a b ↔ D.NewLink S f a b ∨
      (f = D.e₁ e ∧ s(a, b) = s(D.xE e, D.cV e)) ∨ (f = D.e₂ e ∧ s(a, b) = s(D.cV e, D.yE e)) := by
  constructor
  · rintro ⟨e', he'S, he'F, h⟩
    rcases Set.mem_insert_iff.mp he'S with rfl | he'S
    · exact .inr h
    · exact .inl ⟨e', he'S, he'F, h⟩
  · rintro (⟨e', he'S, he'F, h⟩ | h)
    · exact ⟨e', Set.mem_insert_of_mem e he'S, he'F, h⟩
    · exact ⟨e, Set.mem_insert e S, he, h⟩

variable (D)

/-- `G` with the edges of `S ∩ F` subdivided as `D` says. -/
def graph (S : Set β) : Graph α β where
  vertexSet := V(G) ∪ D.cV '' (S ∩ F)
  IsLink f a b := (G.IsLink f a b ∧ f ∉ S) ∨ D.NewLink S f a b
  isLink_symm := fun f _ ↦ ⟨fun a b h ↦ by
    rcases h with ⟨h, hf⟩ | ⟨e, hS, hF, h⟩
    · exact .inl ⟨h.symm, hf⟩
    · refine .inr ⟨e, hS, hF, ?_⟩
      rw [Sym2.eq_swap (a := b)]
      exact h⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro f x y v w (⟨h, -⟩ | h) (⟨h', -⟩ | h')
    · exact h.left_eq_or_eq h'
    · exact absurd h.edge_mem h'.notMem
    · exact absurd h'.edge_mem h.notMem
    · rcases Sym2.eq_iff.mp (h.sym2_eq h') with ⟨hx, -⟩ | ⟨hx, -⟩
      exacts [.inl hx, .inr hx]
  left_mem_of_isLink := by
    rintro f a b (⟨h, -⟩ | ⟨e, hS, hF, (⟨-, h⟩ | ⟨-, h⟩)⟩)
    · exact .inl h.left_mem
    · rcases Sym2.eq_iff.mp h with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [.inl (D.isLink e hF).left_mem, .inr ⟨e, ⟨hS, hF⟩, rfl⟩]
    · rcases Sym2.eq_iff.mp h with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [.inr ⟨e, ⟨hS, hF⟩, rfl⟩, .inl (D.isLink e hF).right_mem]

theorem graph_isLink {S : Set β} {f : β} {a b : α} :
    (D.graph S).IsLink f a b ↔ (G.IsLink f a b ∧ f ∉ S) ∨ D.NewLink S f a b := Iff.rfl

theorem vertexSet_graph (S : Set β) : V(D.graph S) = V(G) ∪ D.cV '' (S ∩ F) := rfl

/-- Nothing subdivided: `G`. -/
theorem graph_empty : D.graph ∅ = G := by
  refine Graph.ext (by simp [vertexSet_graph]) fun f a b ↦ ?_
  simp only [graph_isLink, Set.mem_empty_iff_false, not_false_eq_true, and_true,
    or_iff_left_iff_imp]
  rintro ⟨e, he, -⟩
  exact he.elim

/-- The edges of `D.graph S` are edges of `G` or new edges. -/
theorem edgeSet_graph_subset (S : Set β) : E(D.graph S) ⊆ E(G) ∪ D.e₁ '' F ∪ D.e₂ '' F := by
  intro f hf
  obtain ⟨a, b, h⟩ := (D.graph S).exists_isLink_of_mem_edgeSet hf
  rcases h with ⟨h, -⟩ | ⟨e, -, he, (⟨rfl, -⟩ | ⟨rfl, -⟩)⟩
  exacts [.inl (.inl h.edge_mem), .inl (.inr ⟨e, he, rfl⟩), .inr ⟨e, he, rfl⟩]

theorem finite_vertexSet_graph (hV : V(G).Finite) (hF : F.Finite) (S : Set β) :
    V(D.graph S).Finite :=
  hV.union ((hF.subset Set.inter_subset_right).image _)

theorem finite_edgeSet_graph (hE : E(G).Finite) (hF : F.Finite) (S : Set β) :
    E(D.graph S).Finite :=
  ((hE.union (hF.image _)).union (hF.image _)).subset (D.edgeSet_graph_subset S)

/-- A new edge of an edge of `S ∩ F` is an edge of the subdivision of all of `F`. -/
theorem mem_edgeSet_graph_of_newLink {S : Set β} {f : β} {a b : α} (h : D.NewLink S f a b) :
    f ∈ E(D.graph F) := by
  obtain ⟨e, -, he, h⟩ := h
  exact (D.graph F).edge_mem_iff_exists_isLink f |>.mpr ⟨a, b, .inr ⟨e, he, he, h⟩⟩

/-- The new vertex of an edge `e ∈ F \ S` is not a vertex of `D.graph S`. -/
theorem cV_notMem_vertexSet_graph {e : β} (he : e ∈ F) {S : Set β} (heS : e ∉ S) :
    D.cV e ∉ V(D.graph S) := by
  rintro (hc | ⟨e', ⟨he'S, he'F⟩, hc⟩)
  · exact Set.disjoint_left.mp D.disjoint_cV ⟨e, he, rfl⟩ hc
  · exact heS (D.injOn_cV he'F he hc ▸ he'S)

/-- An edge of `S` is not an edge of `D.graph S`: it is replaced by its halves. -/
theorem notMem_edgeSet_graph {S : Set β} {f : β} (hfS : f ∈ S) (hfG : f ∈ E(G)) :
    f ∉ E(D.graph S) := by
  intro hf
  obtain ⟨a, b, h⟩ := (D.graph S).exists_isLink_of_mem_edgeSet hf
  rcases h with ⟨-, h⟩ | h
  · exact h hfS
  · exact h.notMem hfG

/-- Subdividing one more edge `e ∈ F`, with the witnesses of `DV19.IsSubdivision`: `e`, from
`xE e` to `yE e`, is replaced by the new vertex `cV e` and the new edges `e₁ e`, `e₂ e`. -/
theorem isSubdivision_insert_spec {e : β} (he : e ∈ F) {S : Set β} (heS : e ∉ S) :
    (D.graph S).IsLink e (D.xE e) (D.yE e) ∧ D.cV e ∉ V(D.graph S) ∧ D.e₁ e ∉ E(D.graph S) ∧
      D.e₂ e ∉ E(D.graph S) ∧ D.e₁ e ≠ D.e₂ e ∧
      V(D.graph (insert e S)) = insert (D.cV e) V(D.graph S) ∧
      ∀ f u v, (D.graph (insert e S)).IsLink f u v ↔ ((D.graph S).IsLink f u v ∧ f ≠ e) ∨
        (f = D.e₁ e ∧ s(u, v) = s(D.xE e, D.cV e)) ∨
        (f = D.e₂ e ∧ s(u, v) = s(D.cV e, D.yE e)) := by
  have heG : e ∈ E(G) := (D.isLink e he).edge_mem
  have hnew : ∀ {f a b}, D.NewLink S f a b → f ≠ e := fun h hfe ↦ h.notMem (hfe ▸ heG)
  -- the new edges of `e` are not edges yet
  have hfresh : ∀ {g}, (g = D.e₁ e ∨ g = D.e₂ e) → g ∉ E(D.graph S) := by
    rintro g hg hgS
    obtain ⟨a, b, h⟩ := (D.graph S).exists_isLink_of_mem_edgeSet hgS
    rcases h with ⟨h, -⟩ | ⟨e', he'S, he'F, h⟩
    · rcases hg with rfl | rfl
      exacts [Set.disjoint_left.mp D.disjoint_e₁ ⟨e, he, rfl⟩ h.edge_mem,
        Set.disjoint_left.mp D.disjoint_e₂ ⟨e, he, rfl⟩ h.edge_mem]
    · rcases hg with rfl | rfl <;> rcases h with ⟨hf, -⟩ | ⟨hf, -⟩
      · exact heS (D.injOn_e₁ he he'F hf ▸ he'S)
      · exact Set.disjoint_left.mp D.disjoint_e₁₂ ⟨e, he, rfl⟩ ⟨e', he'F, hf.symm⟩
      · exact Set.disjoint_left.mp D.disjoint_e₁₂ ⟨e', he'F, rfl⟩ ⟨e, he, hf⟩
      · exact heS (D.injOn_e₂ he he'F hf ▸ he'S)
  refine ⟨.inl ⟨D.isLink e he, heS⟩, D.cV_notMem_vertexSet_graph he heS, hfresh (.inl rfl),
    hfresh (.inr rfl), fun h ↦ Set.disjoint_left.mp D.disjoint_e₁₂ ⟨e, he, rfl⟩
      ⟨e, he, h.symm⟩, ?_, fun f u v ↦ ?_⟩
  · rw [vertexSet_graph, vertexSet_graph, Set.insert_inter_of_mem he, Set.image_insert_eq,
      Set.union_insert]
  · rw [graph_isLink, newLink_insert he, graph_isLink, Set.mem_insert_iff]
    constructor
    · rintro (⟨h, hf⟩ | h | h)
      · push Not at hf
        exact .inl ⟨.inl ⟨h, hf.2⟩, hf.1⟩
      · exact .inl ⟨.inr h, hnew h⟩
      · exact .inr h
    · rintro (⟨⟨h, hf⟩ | h, hfe⟩ | h)
      · exact .inl ⟨h, by tauto⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)

/-- Subdividing one more edge `e ∈ F` is a subdivision (`DV19.IsSubdivision`). -/
theorem isSubdivision_insert {e : β} (he : e ∈ F) {S : Set β} (heS : e ∉ S) (ℓ : β → ℝ)
    (hℓ : ℓ (D.e₁ e) + ℓ (D.e₂ e) = ℓ e) :
    IsSubdivision (D.graph (insert e S)) ℓ (D.graph S) ℓ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := D.isSubdivision_insert_spec he heS
  exact ⟨e, D.xE e, D.yE e, D.cV e, D.e₁ e, D.e₂ e, h1, h2, h3, h4, h5, h6, h7,
    fun _ _ _ ↦ rfl, hℓ⟩

/-- Subdividing keeps the valency of the old vertices. -/
theorem degree_graph (hF : F.Finite) [Finite E(G)] {S : Set β} (hS : S ⊆ F) {a : α}
    (ha : a ∈ V(G)) : (D.graph S).degree a = G.degree a := by
  refine Set.Finite.induction_on_subset (motive := fun t _ ↦ (D.graph t).degree a = G.degree a)
    S (hF.subset hS) (by rw [D.graph_empty]) ?_
  intro e t he _ het ih
  have : Finite E(D.graph t) := (D.finite_edgeSet_graph (Set.toFinite _) hF t).to_subtype
  obtain ⟨hl, hc, hf₁, hf₂, hf12, -, hL⟩ := D.isSubdivision_insert_spec (hS he) het
  have hac : a ≠ D.cV e := fun h ↦ hc (h ▸ Or.inl ha)
  rw [IsSubdivision.degree_eq_of_ne hl hf₁ hf₂ hf12 hL hac, ih]

/-- Subdividing the edges of `S ⊆ F` keeps connectivity, both ways. -/
theorem connected_graph_iff (hF : F.Finite) {S : Set β} (hS : S ⊆ F) :
    (D.graph S).Connected ↔ G.Connected := by
  refine Set.Finite.induction_on_subset (motive := fun t _ ↦ (D.graph t).Connected ↔ G.Connected)
    S (hF.subset hS) (by rw [D.graph_empty]) ?_
  intro e t he _ het ih
  exact (D.isSubdivision_insert (hS he) het (fun _ ↦ 0) (by simp)).connected_iff.trans ih

/-- Subdividing the edges of `S ⊆ F` keeps the genus. -/
theorem genus_graph (hF : F.Finite) [Finite V(G)] [Finite E(G)] {S : Set β} (hS : S ⊆ F) :
    (D.graph S).genus = G.genus := by
  refine Set.Finite.induction_on_subset (motive := fun t _ ↦ (D.graph t).genus = G.genus)
    S (hF.subset hS) (by rw [D.graph_empty]) ?_
  intro e t he _ het ih
  have : Finite V(D.graph t) := (D.finite_vertexSet_graph (Set.toFinite _) hF t).to_subtype
  have : Finite E(D.graph t) := (D.finite_edgeSet_graph (Set.toFinite _) hF t).to_subtype
  rw [(D.isSubdivision_insert (hS he) het (fun _ ↦ 0) (by simp)).genus_eq, ih]

/-- The new vertices are divalent. -/
theorem degree_graph_cV (hF : F.Finite) [Finite E(G)] {S : Set β} (hS : S ⊆ F) {e : β}
    (he : e ∈ S) : (D.graph S).degree (D.cV e) = 2 := by
  refine Set.Finite.induction_on_subset
    (motive := fun t _ ↦ ∀ e ∈ t, (D.graph t).degree (D.cV e) = 2) S (hF.subset hS)
    (fun _ h ↦ h.elim) ?_ e he
  intro a t ha htS hat ih e heat
  have : Finite E(D.graph t) := (D.finite_edgeSet_graph (Set.toFinite _) hF t).to_subtype
  obtain ⟨hl, hc, hf₁, hf₂, hf12, -, hL⟩ := D.isSubdivision_insert_spec (hS ha) hat
  rcases Set.mem_insert_iff.mp heat with hea | het
  · subst hea
    exact IsSubdivision.degree_c hl hc hf₁ hf₂ hf12 hL
  · have hne : D.cV e ≠ D.cV a := fun h ↦ hc (h ▸ .inr ⟨e, ⟨het, hS (htS het)⟩, rfl⟩)
    rw [IsSubdivision.degree_eq_of_ne hl hf₁ hf₂ hf12 hL hne, ih e het]

/-- The data for the edges of `F` in a subgraph `K` of `G`. -/
def restrict {K : Graph α β} (hK : K ≤ G) : SubdivisionData K (F ∩ E(K)) where
  xE := D.xE
  yE := D.yE
  cV := D.cV
  e₁ := D.e₁
  e₂ := D.e₂
  isLink e he := (IsSubgraph.isLink_iff hK he.2).mpr (D.isLink e he.1)
  injOn_cV := D.injOn_cV.mono Set.inter_subset_left
  disjoint_cV := (D.disjoint_cV.mono_left (Set.image_mono Set.inter_subset_left)).mono_right
    hK.vertexSet_mono
  injOn_e₁ := D.injOn_e₁.mono Set.inter_subset_left
  injOn_e₂ := D.injOn_e₂.mono Set.inter_subset_left
  disjoint_e₁ := (D.disjoint_e₁.mono_left (Set.image_mono Set.inter_subset_left)).mono_right
    hK.edgeSet_mono
  disjoint_e₂ := (D.disjoint_e₂.mono_left (Set.image_mono Set.inter_subset_left)).mono_right
    hK.edgeSet_mono
  disjoint_e₁₂ := D.disjoint_e₁₂.mono (Set.image_mono Set.inter_subset_left)
    (Set.image_mono Set.inter_subset_left)

/-- DV19, §1.3. The core of the subdivision is the subdivision of the core: `G̃` with its edges
in `S` subdivided (`G̃` by counting, `DV19.deleteDangling_eq_of_le'`). -/
theorem deleteDangling_graph (hF : F.Finite) [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    (hg : 1 ≤ G.genus) {S : Set β} (hS : S ⊆ F) : (D.graph S).deleteDangling =
      (D.restrict (deleteDangling_le (G := G))).graph (S ∩ E(G.deleteDangling)) := by
  set K := G.deleteDangling
  set D' := D.restrict (deleteDangling_le (G := G))
  have : Finite V(D.graph S) := (D.finite_vertexSet_graph (Set.toFinite _) hF S).to_subtype
  have : Finite E(D.graph S) := (D.finite_edgeSet_graph (Set.toFinite _) hF S).to_subtype
  have : Finite E(K) := Finite.Set.subset E(G) edgeSet_deleteDangling_subset
  have hF' : (F ∩ E(K)).Finite := hF.subset Set.inter_subset_left
  have hS' : S ∩ E(K) ⊆ F ∩ E(K) := Set.inter_subset_inter_left _ hS
  refine deleteDangling_eq_of_le' ((D.connected_graph_iff hF hS).mpr hG)
    (by rw [D.genus_graph hF hS]; exact hg) ⟨?_, fun f a b h ↦ ?_⟩ ?_ ?_ ?_
  · rintro x (hx | ⟨e, ⟨⟨heS, -⟩, heF, -⟩, rfl⟩)
    · exact .inl (vertexSet_deleteDangling_subset hx)
    · exact .inr ⟨e, ⟨heS, heF⟩, rfl⟩
  · rcases h with ⟨h, hf⟩ | ⟨e, ⟨heS, -⟩, ⟨heF, -⟩, h⟩
    · exact .inl ⟨h.mono deleteDangling_le, fun hfS ↦ hf ⟨hfS, h.edge_mem⟩⟩
    · exact .inr ⟨e, heS, heF, h⟩
  · obtain ⟨x, hx⟩ := (connected_deleteDangling hG hg).nonempty
    exact ⟨x, .inl hx⟩
  · rintro x (hx | ⟨e, ⟨he, -⟩, rfl⟩)
    · rw [D'.degree_graph hF' hS' hx]
      exact two_le_degree_deleteDangling hG hx
    · rw [D'.degree_graph_cV hF' hS' he]
  · rw [D'.genus_graph hF' hS', genus_deleteDangling hG hg, D.genus_graph hF hS]

variable [Finite V(G)] [Finite E(G)] (hF : F.Finite) (hG : G.Connected) (hg : 1 ≤ G.genus)

include hF hG hg

/-- An old vertex is in the core of the subdivision exactly when it is in `G̃`. -/
theorem mem_vertexSet_deleteDangling_graph_iff {S : Set β} (hS : S ⊆ F) {a : α}
    (ha : a ∈ V(G)) : a ∈ V((D.graph S).deleteDangling) ↔ a ∈ V(G.deleteDangling) := by
  rw [D.deleteDangling_graph hF hG hg hS, vertexSet_graph]
  refine ⟨fun h ↦ h.resolve_right ?_, .inl⟩
  rintro ⟨e, ⟨-, he, -⟩, rfl⟩
  exact Set.disjoint_left.mp D.disjoint_cV ⟨e, he, rfl⟩ ha

/-- The new vertex of `e ∈ S` is in the core of the subdivision exactly when `e` is in `G̃`. -/
theorem cV_mem_vertexSet_deleteDangling_graph_iff {S : Set β} (hS : S ⊆ F) {e : β}
    (he : e ∈ S) : D.cV e ∈ V((D.graph S).deleteDangling) ↔ e ∈ E(G.deleteDangling) := by
  rw [D.deleteDangling_graph hF hG hg hS, vertexSet_graph]
  constructor
  · rintro (h | ⟨e', ⟨⟨-, he'K⟩, he'F, -⟩, h⟩)
    · exact absurd (vertexSet_deleteDangling_subset h)
        (Set.disjoint_left.mp D.disjoint_cV ⟨e, hS he, rfl⟩)
    · rw [← D.injOn_cV he'F (hS he) h]
      exact he'K
  · intro h
    exact .inr ⟨e, ⟨⟨he, h⟩, ⟨hS he, h⟩⟩, rfl⟩

/-- An old edge outside `S` is in the core of the subdivision exactly when it is in `G̃`. -/
theorem mem_edgeSet_deleteDangling_graph_iff {S : Set β} (hS : S ⊆ F) {f : β} (hf : f ∈ E(G))
    (hfS : f ∉ S) : f ∈ E((D.graph S).deleteDangling) ↔ f ∈ E(G.deleteDangling) := by
  rw [D.deleteDangling_graph hF hG hg hS]
  constructor
  · intro h
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet h
    rcases hab with ⟨h, -⟩ | ⟨e, ⟨heS, -⟩, ⟨heF, -⟩, h'⟩
    · exact h.edge_mem
    · exact absurd hf (NewLink.notMem (D := D) (S := S) ⟨e, heS, heF, h'⟩)
  · intro h
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet h
    exact (D.restrict (deleteDangling_le (G := G))).graph _ |>.edge_mem_iff_exists_isLink f |>.mpr
      ⟨a, b, .inl ⟨hab, fun h' ↦ hfS h'.1⟩⟩

/-- The first half of `e ∈ S` is in the core of the subdivision exactly when `e` is in `G̃`. -/
theorem e₁_mem_edgeSet_deleteDangling_graph_iff {S : Set β} (hS : S ⊆ F) {e : β} (he : e ∈ S) :
    D.e₁ e ∈ E((D.graph S).deleteDangling) ↔ e ∈ E(G.deleteDangling) := by
  rw [D.deleteDangling_graph hF hG hg hS]
  constructor
  · intro h
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet h
    rcases hab with ⟨h, -⟩ | ⟨e', ⟨-, he'K⟩, ⟨he'F, -⟩, (⟨h', -⟩ | ⟨h', -⟩)⟩
    · exact absurd (edgeSet_deleteDangling_subset h.edge_mem)
        (Set.disjoint_left.mp D.disjoint_e₁ ⟨e, hS he, rfl⟩)
    · rw [D.injOn_e₁ (hS he) he'F h']
      exact he'K
    · exact absurd ⟨e', he'F, h'.symm⟩ (Set.disjoint_left.mp D.disjoint_e₁₂ ⟨e, hS he, rfl⟩)
  · intro h
    exact (D.restrict (deleteDangling_le (G := G))).graph _ |>.edge_mem_iff_exists_isLink _ |>.mpr
      ⟨D.xE e, D.cV e, .inr ⟨e, ⟨he, h⟩, ⟨hS he, h⟩, .inl ⟨rfl, rfl⟩⟩⟩

/-- The second half of `e ∈ S` is in the core of the subdivision exactly when `e` is in `G̃`. -/
theorem e₂_mem_edgeSet_deleteDangling_graph_iff {S : Set β} (hS : S ⊆ F) {e : β} (he : e ∈ S) :
    D.e₂ e ∈ E((D.graph S).deleteDangling) ↔ e ∈ E(G.deleteDangling) := by
  rw [D.deleteDangling_graph hF hG hg hS]
  constructor
  · intro h
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet h
    rcases hab with ⟨h, -⟩ | ⟨e', ⟨-, he'K⟩, ⟨he'F, -⟩, (⟨h', -⟩ | ⟨h', -⟩)⟩
    · exact absurd (edgeSet_deleteDangling_subset h.edge_mem)
        (Set.disjoint_left.mp D.disjoint_e₂ ⟨e, hS he, rfl⟩)
    · exact absurd ⟨e, hS he, rfl⟩ (Set.disjoint_left.mp D.disjoint_e₁₂ ⟨e', he'F, h'.symm⟩)
    · rw [D.injOn_e₂ (hS he) he'F h']
      exact he'K
  · intro h
    exact (D.restrict (deleteDangling_le (G := G))).graph _ |>.edge_mem_iff_exists_isLink _ |>.mpr
      ⟨D.cV e, D.yE e, .inr ⟨e, ⟨he, h⟩, ⟨hS he, h⟩, .inr ⟨rfl, rfl⟩⟩⟩

/-- DV19, §1.2: a certificate (`DV19.IsChainLabel`) passes through the subdivision of the edges
of `S ⊆ F`, with the same `K` and `σ`: in the core, each half of an edge `e ∈ S` is labelled as
`e`, and the old edges keep their labels (`DV19.IsChainLabel.subdivide_of_witnesses`, one edge
at a time). -/
theorem exists_isChainLabel_graph {α₀ β₀ : Type*} {K : Graph α₀ β₀} {σ : α₀ → α}
    {lab : β → β₀} (hc : IsChainLabel G K σ lab) {S : Set β} (hS : S ⊆ F) :
    ∃ lab' : β → β₀, IsChainLabel (D.graph S) K σ lab' ∧
      (∀ f ∈ E((D.graph S).deleteDangling), f ∈ E(G) → lab' f = lab f) ∧
      ∀ e ∈ S, ∀ f ∈ E((D.graph S).deleteDangling), (f = D.e₁ e ∨ f = D.e₂ e) →
        lab' f = lab e := by
  refine Set.Finite.induction_on_subset (motive := fun S _ ↦ S ⊆ F → ∃ lab' : β → β₀,
    IsChainLabel (D.graph S) K σ lab' ∧
      (∀ f ∈ E((D.graph S).deleteDangling), f ∈ E(G) → lab' f = lab f) ∧
      ∀ e ∈ S, ∀ f ∈ E((D.graph S).deleteDangling), (f = D.e₁ e ∨ f = D.e₂ e) →
        lab' f = lab e) S (hF.subset hS)
    (fun _ ↦ ⟨lab, by rw [D.graph_empty]; exact hc, fun _ _ _ ↦ rfl, fun _ h ↦ h.elim⟩) ?_ hS
  intro a t ha htS hat ih hatF
  have htF : t ⊆ F := (Set.subset_insert a t).trans hatF
  have haF : a ∈ F := hatF (Set.mem_insert a t)
  obtain ⟨lab₁, hc₁, hold, hnew⟩ := ih htF
  have : Finite V(D.graph t) := (D.finite_vertexSet_graph (Set.toFinite _) hF t).to_subtype
  have : Finite E(D.graph t) := (D.finite_edgeSet_graph (Set.toFinite _) hF t).to_subtype
  obtain ⟨hl, hcV, he₁, he₂, h12, hV, hL⟩ := D.isSubdivision_insert_spec haF hat
  obtain ⟨lab₂, hc₂, hnew₂, hold₂, -⟩ := hc₁.subdivide_of_witnesses hl hcV he₁ he₂ h12 hV hL
    ((D.connected_graph_iff hF htF).mpr hG) (by rw [D.genus_graph hF htF]; exact hg)
  have haG : a ∈ E(G) := (D.isLink a haF).edge_mem
  -- the old edges of the core of `D.graph (insert a t)` are in the core of `D.graph t`
  have hcore_old : ∀ f ∈ E((D.graph (insert a t)).deleteDangling), f ∈ E(G) →
      f ∈ E((D.graph t).deleteDangling) := fun f hf hfG ↦ by
    have hft : f ∉ insert a t := fun h ↦
      D.notMem_edgeSet_graph h hfG (edgeSet_deleteDangling_subset hf)
    exact (D.mem_edgeSet_deleteDangling_graph_iff hF hG hg htF hfG
      fun h ↦ hft (Set.mem_insert_of_mem _ h)).mpr
      ((D.mem_edgeSet_deleteDangling_graph_iff hF hG hg hatF hfG hft).mp hf)
  -- a half of `e ∈ insert a t` in the core of `D.graph (insert a t)` has `e` in `G̃`
  have hcore_new : ∀ e ∈ insert a t, ∀ f ∈ E((D.graph (insert a t)).deleteDangling),
      (f = D.e₁ e ∨ f = D.e₂ e) → e ∈ E(G.deleteDangling) := by
    rintro e he f hf (rfl | rfl)
    exacts [(D.e₁_mem_edgeSet_deleteDangling_graph_iff hF hG hg hatF he).mp hf,
      (D.e₂_mem_edgeSet_deleteDangling_graph_iff hF hG hg hatF he).mp hf]
  refine ⟨lab₂, hc₂, fun f hf hfG ↦ ?_, fun e he f hf hfe ↦ ?_⟩
  · have hf1 : f ≠ D.e₁ a := fun h ↦ Set.disjoint_left.mp D.disjoint_e₁ ⟨a, haF, h.symm⟩ hfG
    have hf2 : f ≠ D.e₂ a := fun h ↦ Set.disjoint_left.mp D.disjoint_e₂ ⟨a, haF, h.symm⟩ hfG
    rw [hold₂ f hf hf1 hf2, hold f (hcore_old f hf hfG) hfG]
  · have heK := hcore_new e he f hf hfe
    rcases Set.mem_insert_iff.mp he with hea | het
    · -- the halves of `a` are labelled as `a`, which keeps its label in `D.graph t`
      subst hea
      rw [hnew₂ f hf hfe]
      exact hold e ((D.mem_edgeSet_deleteDangling_graph_iff hF hG hg htF haG hat).mpr heK) haG
    · -- the halves of an earlier edge keep their labels
      have hea : e ≠ a := fun h ↦ hat (h ▸ het)
      have heF : e ∈ F := htF het
      have hf1 : f ≠ D.e₁ a := by
        rintro rfl
        rcases hfe with h | h
        · exact hea (D.injOn_e₁ heF haF h.symm)
        · exact Set.disjoint_left.mp D.disjoint_e₁₂ ⟨a, haF, rfl⟩ ⟨e, heF, h.symm⟩
      have hf2 : f ≠ D.e₂ a := by
        rintro rfl
        rcases hfe with h | h
        · exact Set.disjoint_left.mp D.disjoint_e₁₂ ⟨e, heF, h.symm⟩ ⟨a, haF, rfl⟩
        · exact hea (D.injOn_e₂ heF haF h.symm)
      have hft : f ∈ E((D.graph t).deleteDangling) := by
        rcases hfe with rfl | rfl
        exacts [(D.e₁_mem_edgeSet_deleteDangling_graph_iff hF hG hg htF het).mpr heK,
          (D.e₂_mem_edgeSet_deleteDangling_graph_iff hF hG hg htF het).mpr heK]
      rw [hold₂ f hf hf1 hf2, hnew e het f hft hfe]

end SubdivisionData

namespace Realization

open SubdivisionData in
/-- DV19, §2.2: subdividing every edge of a finite set `F` at once, with the lengths of the two
halves adding up to the old length, gives an isometric realization: one subdivision per edge. -/
theorem isometric_of_subdivisionData {α β : Type} {G G' : Graph α β} {F : Set β}
    (D : SubdivisionData G F) (hF : F.Finite) (hG' : G' = D.graph F) {ℓ ℓ' : β → ℝ}
    (hV : V(G).Finite) (hE : E(G).Finite) (hℓ : ∀ e ∈ E(G), 0 < ℓ e)
    (hV' : V(G').Finite) (hE' : E(G').Finite) (hℓ' : ∀ e ∈ E(G'), 0 < ℓ' e)
    (hold : ∀ f ∈ E(G), f ∉ F → ℓ' f = ℓ f) (hsum : ∀ e ∈ F, ℓ' (D.e₁ e) + ℓ' (D.e₂ e) = ℓ e) :
    Isometric ⟨α, β, G, ℓ, hV, hE, hℓ⟩ ⟨α, β, G', ℓ', hV', hE', hℓ'⟩ := by
  classical
  subst hG'
  -- old edges keep `ℓ`, new edges get `ℓ'`
  set ℓm : β → ℝ := fun f ↦ if f ∈ E(G) then ℓ f else ℓ' f with hℓm
  have hpos : ∀ S, ∀ f ∈ E(D.graph S), 0 < ℓm f := by
    intro S f hf
    by_cases hfG : f ∈ E(G)
    · simp only [hℓm, hfG, ↓reduceIte]
      exact hℓ f hfG
    · simp only [hℓm, hfG, ↓reduceIte]
      obtain ⟨a, b, h⟩ := (D.graph S).exists_isLink_of_mem_edgeSet hf
      rcases h with ⟨h, -⟩ | h
      · exact absurd h.edge_mem hfG
      · exact hℓ' f (D.mem_edgeSet_graph_of_newLink h)
  let R : Set β → Realization := fun S ↦ ⟨α, β, D.graph S, ℓm,
    D.finite_vertexSet_graph hV hF S, D.finite_edgeSet_graph hE hF S, hpos S⟩
  have key : Isometric (R ∅) (R F) := by
    refine Set.Finite.induction_on_subset (motive := fun t _ ↦ Isometric (R ∅) (R t)) F hF
      (Relation.EqvGen.refl _) ?_
    intro a t ha _ hat ih
    have hsum' : ℓm (D.e₁ a) + ℓm (D.e₂ a) = ℓm a := by
      simp only [hℓm, Set.disjoint_left.mp D.disjoint_e₁ ⟨a, ha, rfl⟩,
        Set.disjoint_left.mp D.disjoint_e₂ ⟨a, ha, rfl⟩, (D.isLink a ha).edge_mem, ↓reduceIte]
      exact hsum a ha
    exact ih.trans _ _ _ (Relation.EqvGen.rel _ _ (.subdivide (D.graph (insert a t)) ℓm
      (D.isSubdivision_insert ha hat ℓm hsum') (IsLengthIso.refl _ _)))
  have h0 : IsLengthIso G ℓ (D.graph ∅) ℓm := by
    rw [D.graph_empty]
    refine ⟨Iso.refl G, fun e ↦ ?_⟩
    simp [Iso.refl_edgeEquiv, hℓm, e.prop]
  have h1 : IsLengthIso (D.graph F) ℓm (D.graph F) ℓ' := by
    refine ⟨Iso.refl _, fun e ↦ ?_⟩
    simp only [Iso.refl_edgeEquiv, Equiv.refl_apply, hℓm]
    split_ifs with heG
    · obtain ⟨a, b, h⟩ := (D.graph F).exists_isLink_of_mem_edgeSet e.prop
      rcases h with ⟨-, heF⟩ | h
      · exact hold _ heG heF
      · exact absurd heG h.notMem
    · rfl
  exact (Relation.EqvGen.rel _ _ (.iso h0)).trans _ _ _
    (key.trans _ _ _ (Relation.EqvGen.rel _ _ (.iso h1)))

/-- The realization on a subgraph `K` of the model, with the same lengths. -/
def ofLE (Γ : Realization) (K : Graph Γ.V Γ.E) (hK : K ≤ Γ.graph) : Realization where
  V := Γ.V
  E := Γ.E
  graph := K
  length := Γ.length
  finite_vertexSet := Γ.finite_vertexSet.subset hK.vertexSet_mono
  finite_edgeSet := Γ.finite_edgeSet.subset hK.edgeSet_mono
  length_pos e he := Γ.length_pos e (hK.edgeSet_mono he)

/-- DV19, §1.3: deleting the dangling trees. A connected realization of genus at least 1 is
equivalent under tropical modification to its core `(G̃, ℓ)`: delete leaves one at a time; with
no leaf left, `G̃ = G`. -/
theorem tropEquiv_ofLE_deleteDangling (Γ : Realization) (hΓ : Γ.graph.Connected)
    (hg : 1 ≤ Γ.genus) : (Γ.ofLE Γ.graph.deleteDangling deleteDangling_le).TropEquiv Γ := by
  suffices h : ∀ n, ∀ Γ : Realization, V(Γ.graph).ncard = n → Γ.graph.Connected →
      1 ≤ Γ.genus → (Γ.ofLE Γ.graph.deleteDangling deleteDangling_le).TropEquiv Γ from
    h _ Γ rfl hΓ hg
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Γ hn hΓ hg
  have : Finite V(Γ.graph) := Γ.finite_vertexSet.to_subtype
  have : Finite E(Γ.graph) := Γ.finite_edgeSet.to_subtype
  have hg' : 1 ≤ Γ.graph.genus := hg
  by_cases h2 : ∀ x ∈ V(Γ.graph), 2 ≤ Γ.graph.degree x
  · -- no leaf: `G̃ = G`
    have hD : Γ.graph.deleteDangling = Γ.graph :=
      deleteDangling_eq_of_le' hΓ hg' le_rfl hΓ.nonempty h2 rfl
    refine .rel _ _ (.isometry (.iso ?_))
    change IsLengthIso Γ.graph.deleteDangling Γ.length Γ.graph Γ.length
    rw [hD]
    exact IsLengthIso.refl _ _
  push Not at h2
  obtain ⟨v, hv, hv2⟩ := h2
  -- `v` is a leaf: no loop, one edge
  have hsub : Γ.graph.loopSet v ⊆ Γ.graph.incidenceSet v := fun e he ↦ IsLink.inc_left he
  rw [degree_def, incidenceCount_def] at hv2
  have hl0 : Γ.graph.loopSet v = ∅ := by
    by_contra hne
    obtain ⟨e, he⟩ := Set.ne_empty_iff_nonempty.mp hne
    have h1 := (Set.ncard_pos (Γ.graph.finite_loopSet v)).mpr ⟨e, he⟩
    have h2 := Set.ncard_le_ncard hsub (Γ.graph.finite_incidenceSet v)
    omega
  rw [hl0, Set.ncard_empty] at hv2
  have hinc1 : (Γ.graph.incidenceSet v).ncard = 1 := by
    rcases (by omega : (Γ.graph.incidenceSet v).ncard = 0 ∨
      (Γ.graph.incidenceSet v).ncard = 1) with h0 | h1
    · -- an isolated vertex: `G` is one vertex, of genus 0
      exfalso
      have h0' : Γ.graph.incidenceSet v = ∅ :=
        (Set.ncard_eq_zero (Γ.graph.finite_incidenceSet v)).mp h0
      have hV : V(Γ.graph) = {v} := by
        refine Set.eq_singleton_iff_unique_mem.mpr ⟨hv, fun w hw ↦ ?_⟩
        by_contra hwv
        obtain ⟨e, u, he, -⟩ := (hΓ.reachable hv hw).exists_isLink_ne (Ne.symm hwv)
        have : e ∈ Γ.graph.incidenceSet v := ⟨u, he⟩
        rw [h0'] at this
        exact this
      have hE : E(Γ.graph) = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun e he ↦ ?_
        obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet he
        have ha : a = v := hV.subset hab.left_mem
        have : e ∈ Γ.graph.incidenceSet v := ⟨b, ha ▸ hab⟩
        rw [h0'] at this
        exact this
      rw [genus_def, hV, hE, Set.ncard_singleton, Set.ncard_empty] at hg'
      omega
    · exact h1
  obtain ⟨f, hf⟩ := Set.ncard_eq_one.mp hinc1
  obtain ⟨z, hz⟩ : Γ.graph.Inc f v := by
    have : f ∈ Γ.graph.incidenceSet v := by
      rw [hf]
      exact Set.mem_singleton f
    exact this
  have hzv : z ≠ v := by
    rintro rfl
    have : f ∈ Γ.graph.loopSet z := hz
    rw [hl0] at this
    exact this
  have hatt := isLeafAttachment_deleteVerts Γ.length hf hz hzv
  set Γ₁ := Γ.ofLE (Γ.graph.deleteVerts {v}) deleteVerts_le with hΓ₁
  have hm : TropMove Γ₁ Γ := .attachLeaf Γ.graph Γ.length hatt (IsLengthIso.refl _ _)
  have hc := hm.connected_iff_and_genus_eq
  have hΓ₁c : Γ₁.graph.Connected := hc.1.mpr hΓ
  have hg₁ : 1 ≤ Γ₁.genus := by
    rw [← hc.2]
    exact hg
  have hlt : V(Γ₁.graph).ncard < n := by
    rw [← hn]
    change V(Γ.graph.deleteVerts {v}).ncard < _
    rw [vertexSet_deleteVerts]
    exact Set.ncard_sdiff_singleton_lt_of_mem hv Γ.finite_vertexSet
  have : Finite V(Γ.graph.deleteVerts {v}) := Γ₁.finite_vertexSet.to_subtype
  have : Finite E(Γ.graph.deleteVerts {v}) := Γ₁.finite_edgeSet.to_subtype
  have hD : Γ.graph.deleteDangling = (Γ.graph.deleteVerts {v}).deleteDangling :=
    hatt.deleteDangling_eq hΓ₁c hg₁
  have hiso : IsLengthIso Γ.graph.deleteDangling Γ.length Γ₁.graph.deleteDangling Γ₁.length := by
    change IsLengthIso Γ.graph.deleteDangling Γ.length (Γ.graph.deleteVerts {v}).deleteDangling
      Γ.length
    rw [← hD]
    exact IsLengthIso.refl _ _
  exact (Relation.EqvGen.rel _ _ (.isometry (.iso hiso))).trans _ _ _
    ((ih _ hlt Γ₁ rfl hΓ₁c hg₁).trans _ _ _ (.rel _ _ hm))

end Realization

end DV19
