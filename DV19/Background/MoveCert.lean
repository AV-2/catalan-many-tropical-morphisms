/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Background.MetricGraph
public import DV19.Background.ChainSubdivide
public import DV19.Background.ChainIso
public import DV19.ForMathlib.Graph.DeleteVertex

/-!
# Certificates through the moves of metric graphs

DV19, §1.2–§1.3. The moves that generate `DV19.Realization.Isometric` and
`DV19.Realization.TropEquiv` (Background/MetricGraph): the subdivision of one edge
(`DV19.IsSubdivision`) and the attachment of a leaf edge (`DV19.IsLeafAttachment`). They keep a
connected graph connected and its genus, both ways, and keep the combinatorial type with its
lengths: a certificate `DV19.IsChainLabel G K σ lab` passes to the new graph with the same `K` and
the same total length of each label class.

Graphs here may have loops (realizations do), while `DV19.deleteDangling_eq_of_le` needs
`G.Loopless`; `DV19.deleteDangling_eq_of_le'` removes that hypothesis by passing to the
subdivision of `G`, which is loopless (`DV19.deleteDangling_subdivide_eq`).

For the subdivision of an edge `e` of `G̃` into `e₁`, `e₂`, the core `G̃'` is `G̃` with `e`
subdivided in the same way (`DV19.deleteDangling_eq_of_le'`); the facts about one subdivided
edge (`DV19.IsSubdivision.degree_eq_of_ne`, `DV19.IsSubdivision.degree_c`, …) are stated with
the witnesses of `DV19.IsSubdivision` as hypotheses, so that they apply to `G'` over `G` and to
`G̃'` over `G̃`. The certificate is pulled back (`DV19.IsChainLabel.pullback`) along the map
`e₁, e₂ ↦ e`, other edges fixed. If `e` is not in `G̃`, then `G̃' = G̃`.

## Main statements

* `Graph.Connected.of_retract`, `Graph.Connected.of_forall_isLink_reachable`.
* `DV19.deleteDangling_eq_of_le'`.
* `DV19.IsSubdivision.connected_iff`, `DV19.IsSubdivision.genus_eq`,
  `DV19.IsLeafAttachment.connected_iff`, `DV19.IsLeafAttachment.genus_eq`,
  `DV19.IsLeafAttachment.deleteDangling_eq`.
* `DV19.IsChainLabel.subdivide_of_witnesses` (with the new labels and any lengths),
  `DV19.IsChainLabel.isSubdivision`.
-/

@[expose] public section

open Graph

namespace Graph

variable {α β β' : Type*}

/-- A nonempty graph `G` is connected if its vertices are vertices of a connected graph `G'` and
a map `π` that fixes the vertices of `G` sends the ends of every edge of `G'` to vertices
reachable from each other in `G`. -/
theorem Connected.of_retract {G : Graph α β} {G' : Graph α β'} (hG' : G'.Connected)
    (hne : V(G).Nonempty) (hV : V(G) ⊆ V(G')) (π : α → α) (hπ : ∀ u ∈ V(G), π u = u)
    (hf : ∀ f a b, G'.IsLink f a b → G.Reachable (π a) (π b)) : G.Connected := by
  refine connected_iff_forall_reachable.mpr ⟨hne, fun u v hu hv ↦ ?_⟩
  have h := (hG'.reachable (hV hu) (hV hv)).of_forall_isLink π hf (by rw [hπ u hu]; exact hu)
  rwa [hπ u hu, hπ v hv] at h

/-- `G'` is connected if the vertices of a connected graph `G` are vertices of `G'`, the ends of
every edge of `G` are reachable from each other in `G'`, and every vertex of `G'` is reachable
from a vertex of `G`. -/
theorem Connected.of_forall_isLink_reachable {G : Graph α β} {G' : Graph α β'}
    (hG : G.Connected) (hV : V(G) ⊆ V(G')) (hf : ∀ f a b, G.IsLink f a b → G'.Reachable a b)
    (hnew : ∀ w ∈ V(G'), ∃ u ∈ V(G), G'.Reachable u w) : G'.Connected := by
  obtain ⟨u₀, hu₀⟩ := hG.nonempty
  refine connected_iff_forall_reachable.mpr ⟨⟨u₀, hV hu₀⟩, fun a b ha hb ↦ ?_⟩
  obtain ⟨u, hu, hua⟩ := hnew a ha
  obtain ⟨v, hv, hvb⟩ := hnew b hb
  exact hua.symm.trans (((hG.reachable hu hv).of_forall_isLink id hf (hV hu)).trans hvb)

end Graph

namespace DV19

variable {α β α₀ β₀ : Type*}

/-- Summing over the `f ∈ E₂` whose image under `φ` has label `k` is summing, over the `g ∈ E₁`
with label `k`, the sums over the fibres of `φ`. -/
theorem finsum_mem_comp_eq_finsum_mem_fiber {ι₁ ι₂ κ M : Type*} [AddCommMonoid M]
    {E₁ : Set ι₁} {E₂ : Set ι₂} (hE₁ : E₁.Finite) (hE₂ : E₂.Finite) {φ : ι₂ → ι₁}
    (hφ : ∀ f ∈ E₂, φ f ∈ E₁) (lab : ι₁ → κ) (w : ι₂ → M) (k : κ) :
    ∑ᶠ f ∈ {f | f ∈ E₂ ∧ lab (φ f) = k}, w f =
      ∑ᶠ g ∈ {g | g ∈ E₁ ∧ lab g = k}, ∑ᶠ f ∈ {f | f ∈ E₂ ∧ φ f = g}, w f := by
  have hset : {f | f ∈ E₂ ∧ lab (φ f) = k} =
      ⋃ g ∈ {g | g ∈ E₁ ∧ lab g = k}, {f | f ∈ E₂ ∧ φ f = g} := by
    ext f
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨hf, hl⟩
      exact ⟨φ f, ⟨hφ f hf, hl⟩, hf, rfl⟩
    · rintro ⟨g, ⟨-, hl⟩, hf, rfl⟩
      exact ⟨hf, hl⟩
  have hdisj : ({g | g ∈ E₁ ∧ lab g = k} : Set ι₁).PairwiseDisjoint
      fun g ↦ {f | f ∈ E₂ ∧ φ f = g} := fun g _ g' _ hne ↦
    Set.disjoint_left.mpr fun f hf hf' ↦ hne (hf.2.symm.trans hf'.2)
  rw [hset, finsum_mem_biUnion hdisj (hE₁.subset fun g hg ↦ hg.1)
    fun g _ ↦ hE₂.subset fun f hf ↦ hf.1]

/-- A certificate depends only on the core: the fields of `DV19.IsChainLabel` see `G` through `G̃`
alone. -/
theorem IsChainLabel.congr_deleteDangling {G₁ G₂ : Graph α β} {K : Graph α₀ β₀} {σ : α₀ → α}
    {lab : β → β₀} (h : G₁.deleteDangling = G₂.deleteDangling) (hc : IsChainLabel G₁ K σ lab) :
    IsChainLabel G₂ K σ lab := by
  have hs : ChainStep G₁ = ChainStep G₂ := by
    unfold ChainStep
    rw [h]
  have he : essentialVertices G₁ = essentialVertices G₂ := by
    unfold essentialVertices
    rw [h]
  obtain ⟨hmem, hstep, hconn, hbij, hmult⟩ := hc
  rw [h] at hmem hconn hmult
  rw [hs] at hstep hconn
  rw [he] at hbij
  exact ⟨hmem, hstep, hconn, hbij, hmult⟩

/-- `G̃` by counting, for a graph that may have loops: a nonempty subgraph `K` of a finite
connected `G` of genus at least 1, with all valencies at least 2 and the genus of `G`, is `G̃`. -/
theorem deleteDangling_eq_of_le' {G K : Graph α β} [Finite V(G)] [Finite E(G)]
    (hG : G.Connected) (hg : 1 ≤ G.genus) (hKG : K ≤ G) (hK : V(K).Nonempty)
    (h2 : ∀ x ∈ V(K), 2 ≤ K.degree x) (hgK : K.genus = G.genus) : G.deleteDangling = K := by
  have : Finite V(K) := Finite.Set.subset V(G) (IsSubgraph.vertexSet_mono hKG)
  have : Finite E(K) := Finite.Set.subset E(G) (IsSubgraph.edgeSet_mono hKG)
  obtain ⟨x₀, hx₀⟩ := hK
  have : Nonempty α := ⟨x₀⟩
  obtain ⟨s, t, hst⟩ := exists_ends G
  have hstK := isLink_ends_of_le hKG hst
  have hstD := isLink_ends_of_le (deleteDangling_le (G := G)) hst
  -- the cores of the (loopless) subdivisions agree
  have hsub : (G.subdivide s t).deleteDangling = K.subdivide s t := by
    refine deleteDangling_eq_of_le (hG.subdivide hst) (by rwa [genus_subdivide hst])
      (subdivide_mono hKG) ⟨Sum.inl x₀, by simpa using hx₀⟩ ?_
      (by rw [genus_subdivide hstK, genus_subdivide hst, hgK])
    rintro a (⟨x, hx, rfl⟩ | ⟨f, hf, rfl⟩)
    · rw [degree_subdivide_inl hstK]
      exact h2 x hx
    · rw [degree_subdivide_inr hstK hf]
  rw [deleteDangling_subdivide_eq hG hg hst] at hsub
  -- two subgraphs of `G` with the same vertices and edges
  refine (Compatible.of_le_le deleteDangling_le hKG).ext ?_ ?_
  · ext x
    have h := congrArg (fun H : Graph (α ⊕ β) (β × Bool) ↦ Sum.inl x ∈ V(H)) hsub
    simpa only [inl_mem_vertexSet_subdivide, eq_iff_iff] using h
  · ext f
    have h := congrArg (fun H : Graph (α ⊕ β) (β × Bool) ↦ (f, false) ∈ E(H)) hsub
    simpa only [edgeSet_subdivide hstD, edgeSet_subdivide hstK, Set.mem_preimage,
      eq_iff_iff] using h

variable {G G' : Graph α β} {ℓ ℓ' : β → ℝ}

namespace IsSubdivision

/-! ### One subdivided edge, with explicit witnesses

The hypotheses are those of `DV19.IsSubdivision`, without the lengths: `G'` is `G` with the
edge `e` (ends `x`, `y`) subdivided at a new vertex `c` into the new edges `e₁` (`x`–`c`) and
`e₂` (`c`–`y`). -/

section Witnesses

variable {e e₁ e₂ f : β} {x y c : α}
  (hl : G.IsLink e x y) (hc : c ∉ V(G)) (he₁ : e₁ ∉ E(G)) (he₂ : e₂ ∉ E(G)) (h12 : e₁ ≠ e₂)
  (hV : V(G') = insert c V(G))
  (hL : ∀ f u v, G'.IsLink f u v ↔
    (G.IsLink f u v ∧ f ≠ e) ∨ (f = e₁ ∧ s(u, v) = s(x, c)) ∨ (f = e₂ ∧ s(u, v) = s(c, y)))

include hL in
/-- The first new edge joins `x` and `c`. -/
theorem isLink_e₁ : G'.IsLink e₁ x c :=
  (hL e₁ x c).mpr (.inr (.inl ⟨rfl, rfl⟩))

include hL in
/-- The second new edge joins `c` and `y`. -/
theorem isLink_e₂ : G'.IsLink e₂ c y :=
  (hL e₂ c y).mpr (.inr (.inr ⟨rfl, rfl⟩))

include he₁ he₂ hL in
/-- An old edge other than `e` keeps its ends. -/
theorem isLink_iff_of_mem (hf : f ∈ E(G)) (hfe : f ≠ e) {u w : α} :
    G'.IsLink f u w ↔ G.IsLink f u w := by
  have h1 : f ≠ e₁ := fun h ↦ he₁ (h ▸ hf)
  have h2 : f ≠ e₂ := fun h ↦ he₂ (h ▸ hf)
  rw [hL]
  simp [h1, h2, hfe]

include hL in
/-- The edges of `G'`: those of `G` other than `e`, and `e₁`, `e₂`. -/
theorem edgeSet_eq_insert : E(G') = insert e₁ (insert e₂ (E(G) \ {e})) := by
  ext f
  simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun hf ↦ ?_, ?_⟩
  · obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet hf
    rcases (hL f u v).mp huv with ⟨h, hfe⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [.inr (.inr ⟨h.edge_mem, hfe⟩), .inl rfl, .inr (.inl rfl)]
  · rintro (rfl | rfl | ⟨hf, hfe⟩)
    · exact (isLink_e₁ hL).edge_mem
    · exact (isLink_e₂ hL).edge_mem
    · obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet hf
      exact ((hL f u v).mpr (.inl ⟨huv, hfe⟩)).edge_mem

include he₁ he₂ hL in
/-- An old edge other than `e` meets the same vertices. -/
theorem inc_iff_of_mem (hf : f ∈ E(G)) (hfe : f ≠ e) {v : α} : G'.Inc f v ↔ G.Inc f v :=
  ⟨fun ⟨w, hw⟩ ↦ ⟨w, (isLink_iff_of_mem he₁ he₂ hL hf hfe).mp hw⟩,
    fun ⟨w, hw⟩ ↦ ⟨w, (isLink_iff_of_mem he₁ he₂ hL hf hfe).mpr hw⟩⟩

include hL in
/-- The first new edge meets `x` and `c`. -/
theorem inc_e₁_iff {v : α} : G'.Inc e₁ v ↔ v = x ∨ v = c := by
  refine ⟨fun h ↦ h.eq_or_eq_of_isLink (isLink_e₁ hL), ?_⟩
  rintro (rfl | rfl)
  exacts [(isLink_e₁ hL).inc_left, (isLink_e₁ hL).inc_right]

include hL in
/-- The second new edge meets `c` and `y`. -/
theorem inc_e₂_iff {v : α} : G'.Inc e₂ v ↔ v = c ∨ v = y := by
  refine ⟨fun h ↦ h.eq_or_eq_of_isLink (isLink_e₂ hL), ?_⟩
  rintro (rfl | rfl)
  exacts [(isLink_e₂ hL).inc_left, (isLink_e₂ hL).inc_right]

include hc hL in
/-- The edges at the new vertex are the two new edges. -/
theorem eq_of_inc_c (h : G'.Inc f c) : f = e₁ ∨ f = e₂ := by
  obtain ⟨w, hw⟩ := h
  rcases (hL f c w).mp hw with ⟨h, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  exacts [absurd h.left_mem hc, .inl rfl, .inr rfl]

include he₁ he₂ hL in
/-- An old edge other than `e` meets each vertex as often as before. -/
theorem incMult_eq_of_mem (hf : f ∈ E(G)) (hfe : f ≠ e) (v : α) :
    G'.incMult f v = G.incMult f v := by
  classical
  obtain ⟨u, w, huw⟩ := exists_isLink_of_mem_edgeSet hf
  rw [((isLink_iff_of_mem he₁ he₂ hL hf hfe).mpr huw).incMult_eq_count, huw.incMult_eq_count]

include hl hL in
/-- Away from `c`, the two new edges meet a vertex as often as `e` does. -/
theorem incMult_e₁_add_e₂ {v : α} (hv : v ≠ c) :
    G'.incMult e₁ v + G'.incMult e₂ v = G.incMult e v := by
  classical
  rw [(isLink_e₁ hL).incMult_eq_count, (isLink_e₂ hL).incMult_eq_count, hl.incMult_eq_count]
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  split_ifs <;> simp_all

include he₁ he₂ h12 hL in
open scoped Classical in
/-- The valency in `G'` as a sum: the two new edges and the old edges other than `e`. -/
theorem degree_eq_add [Finite E(G)] (v : α) :
    G'.degree v = G'.incMult e₁ v + G'.incMult e₂ v +
      ∑ f ∈ (Set.toFinite E(G)).toFinset.erase e, G.incMult f v := by
  classical
  have hE := edgeSet_eq_insert hL
  have : Finite E(G') := by
    rw [hE]
    infer_instance
  have hT : (Set.toFinite E(G')).toFinset =
      insert e₁ (insert e₂ ((Set.toFinite E(G)).toFinset.erase e)) := by
    ext f
    simp only [Set.Finite.mem_toFinset, Finset.mem_insert, Finset.mem_erase, hE,
      Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    tauto
  have h1 : e₁ ∉ insert e₂ ((Set.toFinite E(G)).toFinset.erase e) := by
    simp [h12, he₁]
  have h2 : e₂ ∉ (Set.toFinite E(G)).toFinset.erase e := by
    simp [he₂]
  rw [degree_eq_sum_toFinset_incMult, hT, Finset.sum_insert h1, Finset.sum_insert h2, ← add_assoc]
  congr 1
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  obtain ⟨hfe, hf⟩ := Finset.mem_erase.mp hf
  exact incMult_eq_of_mem he₁ he₂ hL ((Set.toFinite _).mem_toFinset.mp hf) hfe v

include hl he₁ he₂ h12 hL in
/-- An old vertex keeps its valency. -/
theorem degree_eq_of_ne [Finite E(G)] {v : α} (hv : v ≠ c) : G'.degree v = G.degree v := by
  classical
  rw [degree_eq_add he₁ he₂ h12 hL, incMult_e₁_add_e₂ hl hL hv, degree_eq_sum_toFinset_incMult,
    ← Finset.add_sum_erase _ _ ((Set.toFinite E(G)).mem_toFinset.mpr hl.edge_mem)]

include hl hc he₁ he₂ h12 hL in
/-- The new vertex is divalent. -/
theorem degree_c [Finite E(G)] : G'.degree c = 2 := by
  classical
  have hxc : x ≠ c := fun h ↦ hc (h ▸ hl.left_mem)
  have hyc : y ≠ c := fun h ↦ hc (h ▸ hl.right_mem)
  rw [degree_eq_add he₁ he₂ h12 hL, Finset.sum_eq_zero fun f _ ↦
      G.incMult_eq_zero fun h ↦ hc h.vertex_mem, (isLink_e₁ hL).incMult_eq_count,
    (isLink_e₂ hL).incMult_eq_count]
  simp [hxc, hxc.symm, hyc.symm]

include hl hc he₁ he₂ h12 hV hL in
/-- One more vertex and one more edge: the genus is unchanged. -/
theorem genus_eq_of_isLink_iff [Finite V(G)] [Finite E(G)] : G'.genus = G.genus := by
  have h1 : e₁ ∉ insert e₂ (E(G) \ {e}) := by simp [h12, he₁]
  have h2 : e₂ ∉ E(G) \ {e} := by simp [he₂]
  have h3 := Set.ncard_sdiff_singleton_add_one hl.edge_mem
  rw [genus_def, genus_def, edgeSet_eq_insert hL, hV, Set.ncard_insert_of_notMem hc,
    Set.ncard_insert_of_notMem h1, Set.ncard_insert_of_notMem h2]
  omega

end Witnesses

/-- A subdivision of one edge of a finite graph is finite. -/
theorem finite_vertexSet (h : IsSubdivision G' ℓ' G ℓ) (hV : V(G).Finite) : V(G').Finite := by
  obtain ⟨e, x, y, c, e₁, e₂, -, -, -, -, -, hV', -⟩ := h
  rw [hV']
  exact hV.insert c

/-- A subdivision of one edge of a finite graph is finite. -/
theorem finite_edgeSet (h : IsSubdivision G' ℓ' G ℓ) (hE : E(G).Finite) : E(G').Finite := by
  obtain ⟨e, x, y, c, e₁, e₂, -, -, -, -, -, -, hL, -⟩ := h
  rw [edgeSet_eq_insert hL]
  exact ((hE.subset Set.sdiff_subset).insert e₂).insert e₁

/-- Subdividing an edge keeps connectivity, both ways. -/
theorem connected_iff (h : IsSubdivision G' ℓ' G ℓ) : G'.Connected ↔ G.Connected := by
  classical
  obtain ⟨e, x, y, c, e₁, e₂, hl, hc, -, -, -, hV, hL, -⟩ := h
  have h₁ := isLink_e₁ hL
  have h₂ := isLink_e₂ hL
  have hVG : V(G) ⊆ V(G') := hV ▸ Set.subset_insert c V(G)
  have hne : ∀ {w}, w ∈ V(G) → w ≠ c := fun hw h ↦ hc (h ▸ hw)
  have hmem : ∀ {a b p q : α}, s(a, b) = s(p, q) → (a = p ∨ a = q) ∧ (b = p ∨ b = q) :=
    fun hs ↦ ⟨Sym2.mem_iff.mp (hs ▸ Sym2.mem_mk_left _ _),
      Sym2.mem_iff.mp (hs ▸ Sym2.mem_mk_right _ _)⟩
  refine ⟨fun hG' ↦ hG'.of_retract ⟨x, hl.left_mem⟩ hVG (fun w ↦ if w = c then x else w)
    (fun w hw ↦ by simp [hne hw]) fun f a b hab ↦ ?_,
    fun hG ↦ hG.of_forall_isLink_reachable hVG (fun f a b hab ↦ ?_) fun w hw ↦ ?_⟩
  · -- the retraction `c ↦ x` sends the ends of an edge of `G'` to reachable vertices of `G`
    have hxy : ∀ p q, (p = x ∨ p = y) → (q = x ∨ q = y) → G.Reachable p q := by
      rintro p q (rfl | rfl) (rfl | rfl)
      exacts [.refl hl.left_mem, hl.reachable, hl.reachable.symm, .refl hl.right_mem]
    have hπ : ∀ w, (w = x ∨ w = c ∨ w = y) →
        (if w = c then x else w) = x ∨ (if w = c then x else w) = y := by
      rintro w (rfl | rfl | rfl)
      · exact .inl (by simp [hne hl.left_mem])
      · exact .inl (by simp)
      · exact .inr (by simp [hne hl.right_mem])
    rcases (hL f a b).mp hab with ⟨hab, -⟩ | ⟨-, hs⟩ | ⟨-, hs⟩
    · simp only [hne hab.left_mem, hne hab.right_mem, ↓reduceIte]
      exact hab.reachable
    · obtain ⟨ha, hb⟩ := hmem hs
      exact hxy _ _ (hπ a (ha.elim .inl (.inr ∘ .inl))) (hπ b (hb.elim .inl (.inr ∘ .inl)))
    · obtain ⟨ha, hb⟩ := hmem hs
      exact hxy _ _ (hπ a (ha.elim (.inr ∘ .inl) (.inr ∘ .inr)))
        (hπ b (hb.elim (.inr ∘ .inl) (.inr ∘ .inr)))
  · -- an edge of `G` joins reachable vertices of `G'`: `e` through `c`
    by_cases hfe : f = e
    · subst hfe
      rcases hl.eq_and_eq_or_eq_and_eq hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h₁.reachable.trans h₂.reachable, (h₁.reachable.trans h₂.reachable).symm]
    · exact ((hL f a b).mpr (.inl ⟨hab, hfe⟩)).reachable
  · rw [hV] at hw
    rcases hw with rfl | hw
    · exact ⟨x, hl.left_mem, h₁.reachable⟩
    · exact ⟨w, hw, .refl (hVG hw)⟩

/-- Subdividing an edge keeps the genus: one more vertex, one more edge. -/
theorem genus_eq [Finite V(G)] [Finite E(G)] (h : IsSubdivision G' ℓ' G ℓ) :
    G'.genus = G.genus := by
  obtain ⟨e, x, y, c, e₁, e₂, hl, hc, he₁, he₂, h12, hV, hL, -⟩ := h
  exact genus_eq_of_isLink_iff hl hc he₁ he₂ h12 hV hL

end IsSubdivision

namespace IsLeafAttachment

/-! ### One attached leaf edge, with explicit witnesses -/

section Witnesses

variable {f : β} {x c : α} (hV : V(G') = insert c V(G))
  (hL : ∀ f' u v, G'.IsLink f' u v ↔ G.IsLink f' u v ∨ (f' = f ∧ s(u, v) = s(x, c)))

include hL in
/-- The edges of `G'`: those of `G` and the leaf edge. -/
theorem edgeSet_eq_insert : E(G') = insert f E(G) := by
  ext f'
  refine ⟨fun hf ↦ ?_, ?_⟩
  · obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet hf
    rcases (hL f' u v).mp huv with h | ⟨rfl, -⟩
    exacts [Set.mem_insert_of_mem _ h.edge_mem, Set.mem_insert _ _]
  · rintro (rfl | hf)
    · exact ((hL f' x c).mpr (.inr ⟨rfl, rfl⟩)).edge_mem
    · obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet hf
      exact ((hL f' u v).mpr (.inl huv)).edge_mem

include hV hL in
/-- `G` is a subgraph of `G'`. -/
theorem le_of_isLink_iff : G ≤ G' :=
  ⟨hV ▸ Set.subset_insert c V(G), fun f' u v h ↦ (hL f' u v).mpr (.inl h)⟩

end Witnesses

/-- Attaching a leaf edge to a finite graph gives a finite graph. -/
theorem finite_vertexSet (h : IsLeafAttachment G' ℓ' G ℓ) (hV : V(G).Finite) :
    V(G').Finite := by
  obtain ⟨x, c, f, -, -, -, hV', -⟩ := h
  rw [hV']
  exact hV.insert c

/-- Attaching a leaf edge to a finite graph gives a finite graph. -/
theorem finite_edgeSet (h : IsLeafAttachment G' ℓ' G ℓ) (hE : E(G).Finite) : E(G').Finite := by
  obtain ⟨x, c, f, -, -, -, -, hL, -⟩ := h
  rw [edgeSet_eq_insert hL]
  exact hE.insert f

/-- Attaching a leaf edge keeps connectivity, both ways. -/
theorem connected_iff (h : IsLeafAttachment G' ℓ' G ℓ) : G'.Connected ↔ G.Connected := by
  classical
  obtain ⟨x, c, f, hx, hc, -, hV, hL, -⟩ := h
  have hf : G'.IsLink f x c := (hL f x c).mpr (.inr ⟨rfl, rfl⟩)
  have hVG : V(G) ⊆ V(G') := hV ▸ Set.subset_insert c V(G)
  have hne : ∀ {w}, w ∈ V(G) → w ≠ c := fun hw h ↦ hc (h ▸ hw)
  refine ⟨fun hG' ↦ hG'.of_retract ⟨x, hx⟩ hVG (fun w ↦ if w = c then x else w)
    (fun w hw ↦ by simp [hne hw]) fun f' a b hab ↦ ?_,
    fun hG ↦ hG.of_forall_isLink_reachable hVG
      (fun f' a b hab ↦ ((hL f' a b).mpr (.inl hab)).reachable) fun w hw ↦ ?_⟩
  · -- the retraction `c ↦ x` sends the ends of an edge of `G'` to reachable vertices of `G`
    rcases (hL f' a b).mp hab with hab | ⟨-, hs⟩
    · simp only [hne hab.left_mem, hne hab.right_mem, ↓reduceIte]
      exact hab.reachable
    · have hπ : ∀ w, w = x ∨ w = c → (if w = c then x else w) = x := by
        rintro w (rfl | rfl)
        · simp [hne hx]
        · simp
      rw [hπ a (Sym2.mem_iff.mp (hs ▸ Sym2.mem_mk_left _ _)),
        hπ b (Sym2.mem_iff.mp (hs ▸ Sym2.mem_mk_right _ _))]
      exact .refl hx
  · rw [hV] at hw
    rcases hw with rfl | hw
    · exact ⟨x, hx, hf.reachable⟩
    · exact ⟨w, hw, .refl (hVG hw)⟩

/-- Attaching a leaf edge keeps the genus. -/
theorem genus_eq [Finite V(G)] [Finite E(G)] (h : IsLeafAttachment G' ℓ' G ℓ) :
    G'.genus = G.genus := by
  obtain ⟨x, c, f, -, hc, hf, hV, hL, -⟩ := h
  rw [genus_def, genus_def, edgeSet_eq_insert hL, hV, Set.ncard_insert_of_notMem hc,
    Set.ncard_insert_of_notMem hf]
  omega

/-- Attaching a leaf edge keeps `G̃`. -/
theorem deleteDangling_eq [Finite V(G)] [Finite E(G)] (h : IsLeafAttachment G' ℓ' G ℓ)
    (hG : G.Connected) (hg : 1 ≤ G.genus) : G'.deleteDangling = G.deleteDangling := by
  have : Finite V(G') := (h.finite_vertexSet (Set.toFinite _)).to_subtype
  have : Finite E(G') := (h.finite_edgeSet (Set.toFinite _)).to_subtype
  have hG' := h.connected_iff.mpr hG
  have hgg := h.genus_eq
  obtain ⟨x, c, f, -, -, -, hV, hL, -⟩ := h
  exact deleteDangling_eq_of_le' hG' (by rwa [hgg]) (deleteDangling_le.trans
    (le_of_isLink_iff hV hL)) (connected_deleteDangling hG hg).nonempty
    (fun v hv ↦ two_le_degree_deleteDangling hG hv) (by rw [genus_deleteDangling hG hg, hgg])

end IsLeafAttachment

/-- DV19, §1.2, with the witnesses of the subdivision: a certificate passes through the
subdivision of one edge `e` into `e₁`, `e₂`, with the same `K` and `σ`. The new edges are
labelled as `e` and the other edges of `G̃'` keep their labels, so each label class keeps its
total length for any lengths with `ℓ'(e₁) + ℓ'(e₂) = ℓ(e)`. -/
theorem IsChainLabel.subdivide_of_witnesses [Finite V(G)] [Finite E(G)] {e e₁ e₂ : β}
    {x y c : α} (hl : G.IsLink e x y) (hcV : c ∉ V(G)) (he₁ : e₁ ∉ E(G)) (he₂ : e₂ ∉ E(G))
    (h12 : e₁ ≠ e₂) (hV : V(G') = insert c V(G))
    (hL : ∀ f u v, G'.IsLink f u v ↔
      (G.IsLink f u v ∧ f ≠ e) ∨ (f = e₁ ∧ s(u, v) = s(x, c)) ∨ (f = e₂ ∧ s(u, v) = s(c, y)))
    (hG : G.Connected) (hg : 1 ≤ G.genus) {K : Graph α₀ β₀} {σ : α₀ → α} {lab : β → β₀}
    (hc : IsChainLabel G K σ lab) :
    ∃ lab' : β → β₀, IsChainLabel G' K σ lab' ∧
      (∀ f ∈ E(G'.deleteDangling), (f = e₁ ∨ f = e₂) → lab' f = lab e) ∧
      (∀ f ∈ E(G'.deleteDangling), f ≠ e₁ → f ≠ e₂ → lab' f = lab f) ∧
      ∀ ℓ ℓ' : β → ℝ, (∀ f ∈ E(G), f ≠ e → ℓ' f = ℓ f) → ℓ' e₁ + ℓ' e₂ = ℓ e → ∀ k,
        (∑ᶠ f ∈ {f | f ∈ E(G'.deleteDangling) ∧ lab' f = k}, ℓ' f) =
          ∑ᶠ f ∈ {f | f ∈ E(G.deleteDangling) ∧ lab f = k}, ℓ f := by
  classical
  have h : IsSubdivision G' (fun _ ↦ (0 : ℝ)) G (fun _ ↦ 0) :=
    ⟨e, x, y, c, e₁, e₂, hl, hcV, he₁, he₂, h12, hV, hL, fun _ _ _ ↦ rfl, by simp⟩
  have : Finite V(G') := (h.finite_vertexSet (Set.toFinite _)).to_subtype
  have : Finite E(G') := (h.finite_edgeSet (Set.toFinite _)).to_subtype
  have hG' : G'.Connected := h.connected_iff.mpr hG
  have hgg : G'.genus = G.genus := h.genus_eq
  have hg' : 1 ≤ G'.genus := by rwa [hgg]
  set D := G.deleteDangling with hD
  have hDG : D ≤ G := deleteDangling_le
  have : Finite E(D) := Finite.Set.subset E(G) edgeSet_deleteDangling_subset
  have hcD : c ∉ V(D) := fun h ↦ hcV (vertexSet_deleteDangling_subset h)
  have he₁D : e₁ ∉ E(D) := fun h ↦ he₁ (edgeSet_deleteDangling_subset h)
  have he₂D : e₂ ∉ E(D) := fun h ↦ he₂ (edgeSet_deleteDangling_subset h)
  by_cases heD : e ∉ E(D)
  · -- `e` is not an edge of `G̃`: `G̃' = G̃`
    have hle : D ≤ G' := ⟨fun v hv ↦ hV ▸ Set.mem_insert_of_mem _
      (vertexSet_deleteDangling_subset hv), fun f u v huv ↦ (hL f u v).mpr
        (.inl ⟨huv.mono hDG, fun hfe ↦ heD (hfe ▸ huv.edge_mem)⟩)⟩
    have hDD : G'.deleteDangling = D := deleteDangling_eq_of_le' hG' hg' hle
      (connected_deleteDangling hG hg).nonempty (fun v hv ↦ two_le_degree_deleteDangling hG hv)
      (by rw [genus_deleteDangling hG hg, hgg])
    refine ⟨lab, hc.congr_deleteDangling hDD.symm, fun f hf h ↦ ?_, fun _ _ _ _ ↦ rfl,
      fun ℓ ℓ' hℓ hsum k ↦ ?_⟩
    · rw [hDD] at hf
      rcases h with rfl | rfl
      exacts [absurd hf he₁D, absurd hf he₂D]
    rw [hDD]
    exact finsum_mem_congr rfl fun f hf ↦
      hℓ f (edgeSet_deleteDangling_subset hf.1) fun hfe ↦ heD (hfe ▸ hf.1)
  -- `e` is an edge of `G̃`: `G̃'` is `G̃` with `e` subdivided
  push Not at heD
  have hlD : D.IsLink e x y := (IsSubgraph.isLink_iff hDG heD).mpr hl
  obtain ⟨D', hD'def⟩ : ∃ D', D' =
      (G'.induce (insert c V(D))).restrict (insert e₁ (insert e₂ (E(D) \ {e}))) := ⟨_, rfl⟩
  have hVD' : V(D') = insert c V(D) := by rw [hD'def]; rfl
  have hD'G' : D' ≤ G' := by
    rw [hD'def]
    refine restrict_le.trans (induce_le ?_)
    rw [hV]
    exact Set.insert_subset_insert vertexSet_deleteDangling_subset
  have : Finite E(D') := Finite.Set.subset E(G') (IsSubgraph.edgeSet_mono hD'G')
  have hxX : x ∈ insert c V(D) := Set.mem_insert_of_mem _ hlD.left_mem
  have hyX : y ∈ insert c V(D) := Set.mem_insert_of_mem _ hlD.right_mem
  have hcX : c ∈ insert c V(D) := Set.mem_insert _ _
  have hmem : ∀ {a b p q : α}, s(a, b) = s(p, q) → (a = p ∨ a = q) ∧ (b = p ∨ b = q) :=
    fun hs ↦ ⟨Sym2.mem_iff.mp (hs ▸ Sym2.mem_mk_left _ _),
      Sym2.mem_iff.mp (hs ▸ Sym2.mem_mk_right _ _)⟩
  have hLD' : ∀ f u v, D'.IsLink f u v ↔ (D.IsLink f u v ∧ f ≠ e) ∨
      (f = e₁ ∧ s(u, v) = s(x, c)) ∨ (f = e₂ ∧ s(u, v) = s(c, y)) := by
    intro f u v
    rw [hD'def, restrict_isLink, induce_isLink, hL]
    constructor
    · rintro ⟨hf, ⟨hfG, hfe⟩ | h₁ | h₂, -, -⟩
      · refine .inl ⟨(IsSubgraph.isLink_iff hDG ?_).mpr hfG, hfe⟩
        rcases hf with rfl | rfl | ⟨hf, -⟩
        exacts [absurd hfG.edge_mem he₁, absurd hfG.edge_mem he₂, hf]
      · exact .inr (.inl h₁)
      · exact .inr (.inr h₂)
    · rintro (⟨hfD, hfe⟩ | ⟨rfl, hs⟩ | ⟨rfl, hs⟩)
      · exact ⟨.inr (.inr ⟨hfD.edge_mem, hfe⟩), .inl ⟨hfD.mono hDG, hfe⟩,
          Set.mem_insert_of_mem _ hfD.left_mem, Set.mem_insert_of_mem _ hfD.right_mem⟩
      · obtain ⟨hu, hv⟩ := hmem hs
        exact ⟨.inl rfl, .inr (.inl ⟨rfl, hs⟩), hu.elim (· ▸ hxX) (· ▸ hcX),
          hv.elim (· ▸ hxX) (· ▸ hcX)⟩
      · obtain ⟨hu, hv⟩ := hmem hs
        exact ⟨.inr (.inl rfl), .inr (.inr ⟨rfl, hs⟩), hu.elim (· ▸ hcX) (· ▸ hyX),
          hv.elim (· ▸ hcX) (· ▸ hyX)⟩
  -- valencies and genus of `D'`, and `G̃' = D'`
  have hdeg : ∀ v, v ≠ c → D'.degree v = D.degree v := fun v hv ↦
    IsSubdivision.degree_eq_of_ne hlD he₁D he₂D h12 hLD' hv
  have hdegc : D'.degree c = 2 := IsSubdivision.degree_c hlD hcD he₁D he₂D h12 hLD'
  have hDD : G'.deleteDangling = D' := by
    refine deleteDangling_eq_of_le' hG' hg' hD'G' ⟨c, hVD' ▸ hcX⟩ (fun v hv ↦ ?_) ?_
    · rw [hVD'] at hv
      rcases hv with rfl | hv
      · rw [hdegc]
      · rw [hdeg v fun h ↦ hcD (h ▸ hv)]
        exact two_le_degree_deleteDangling hG hv
    · have : Finite V(D) := Finite.Set.subset V(G) vertexSet_deleteDangling_subset
      rw [IsSubdivision.genus_eq_of_isLink_iff hlD hcD he₁D he₂D h12 hVD' hLD',
        genus_deleteDangling hG hg, hgg]
  have hED' := IsSubdivision.edgeSet_eq_insert hLD'
  -- the map of edges `e₁, e₂ ↦ e`
  obtain ⟨φ, hφ₁, hφ₂, hφ⟩ : ∃ φ : β → β, φ e₁ = e ∧ φ e₂ = e ∧
      ∀ f, f ≠ e₁ → f ≠ e₂ → φ f = f :=
    ⟨fun f ↦ if f = e₁ ∨ f = e₂ then e else f, by simp, by simp, fun f h1 h2 ↦ by simp [h1, h2]⟩
  have hne₁ : ∀ {f}, f ∈ E(D) → f ≠ e₁ := fun hf h ↦ he₁D (h ▸ hf)
  have hne₂ : ∀ {f}, f ∈ E(D) → f ≠ e₂ := fun hf h ↦ he₂D (h ▸ hf)
  have hEmem : ∀ f ∈ E(D'), φ f ∈ E(D) := by
    intro f hf
    rw [hED'] at hf
    rcases hf with rfl | rfl | ⟨hf, -⟩
    · rwa [hφ₁]
    · rwa [hφ₂]
    · rwa [hφ f (hne₁ hf) (hne₂ hf)]
  have hφe : ∀ f ∈ E(D'), φ f = e ↔ f = e₁ ∨ f = e₂ := by
    intro f hf
    rw [hED'] at hf
    rcases hf with rfl | rfl | ⟨hf, hfe⟩
    · simp [hφ₁]
    · simp [hφ₂]
    · rw [hφ f (hne₁ hf) (hne₂ hf)]
      exact iff_of_false hfe (by simp [hne₁ hf, hne₂ hf])
  have hfibe : {f | f ∈ E(D') ∧ φ f = e} = {e₁, e₂} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hf, hfe⟩ ↦ (hφe f hf).mp hfe, fun hf ↦ ?_⟩
    have hf' : f ∈ E(D') := by
      rcases hf with rfl | rfl
      exacts [(IsSubdivision.isLink_e₁ hLD').edge_mem, (IsSubdivision.isLink_e₂ hLD').edge_mem]
    exact ⟨hf', (hφe f hf').mpr hf⟩
  have hfibg : ∀ g ∈ E(D), g ≠ e → {f | f ∈ E(D') ∧ φ f = g} = {g} := by
    intro g hg hge
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hf, rfl⟩
      by_cases hf12 : f = e₁ ∨ f = e₂
      · exact absurd ((hφe f hf).mpr hf12) hge
      · push Not at hf12
        exact (hφ f hf12.1 hf12.2).symm
    · rintro rfl
      refine ⟨?_, hφ f (hne₁ hg) (hne₂ hg)⟩
      rw [hED']
      exact .inr (.inr ⟨hg, hge⟩)
  -- incidences of `D'`
  have hinc_map : ∀ f v, v ≠ c → D'.Inc f v → D.Inc (φ f) v := by
    intro f v hv hf
    by_cases h1 : f = e₁
    · subst h1
      rcases (IsSubdivision.inc_e₁_iff hLD').mp hf with rfl | rfl
      · rw [hφ₁]
        exact hlD.inc_left
      · exact absurd rfl hv
    by_cases h2 : f = e₂
    · subst h2
      rcases (IsSubdivision.inc_e₂_iff hLD').mp hf with rfl | rfl
      · exact absurd rfl hv
      · rw [hφ₂]
        exact hlD.inc_right
    have hfD := hEmem f hf.edge_mem
    rw [hφ f h1 h2] at hfD ⊢
    have hfe : f ≠ e := fun hfe ↦ by
      rcases (hφe f hf.edge_mem).mp (by rw [hφ f h1 h2, hfe]) with h | h
      exacts [h1 h, h2 h]
    exact (IsSubdivision.inc_iff_of_mem he₁D he₂D hLD' hfD hfe).mp hf
  have hinc_lift : ∀ a v, D.Inc a v → ∃ f, φ f = a ∧ D'.Inc f v := by
    intro a v ha
    by_cases hae : a = e
    · subst hae
      rcases ha.eq_or_eq_of_isLink hlD with rfl | rfl
      · exact ⟨e₁, hφ₁, (IsSubdivision.inc_e₁_iff hLD').mpr (.inl rfl)⟩
      · exact ⟨e₂, hφ₂, (IsSubdivision.inc_e₂_iff hLD').mpr (.inr rfl)⟩
    · exact ⟨a, hφ a (hne₁ ha.edge_mem) (hne₂ ha.edge_mem),
        (IsSubdivision.inc_iff_of_mem he₁D he₂D hLD' ha.edge_mem hae).mpr ha⟩
  have hstep_c : ChainStep G' e₁ e₂ := ⟨c, by rw [hDD, hdegc],
    by rw [hDD]; exact (IsSubdivision.inc_e₁_iff hLD').mpr (.inr rfl),
    by rw [hDD]; exact (IsSubdivision.inc_e₂_iff hLD').mpr (.inl rfl)⟩
  refine ⟨fun f ↦ lab (φ f), hc.pullback φ id ?_ ?_ ?_ ?_ ?_ ?_ (Set.injOn_id _) ?_,
    fun f _ h ↦ ?_, fun f _ h1 h2 ↦ congrArg lab (hφ f h1 h2), fun ℓ ℓ' hℓ hsum k ↦ ?_⟩
  · -- edges of `G̃'` go to edges of `G̃`
    rw [hDD]
    exact hEmem
  · -- every edge of `G̃` is hit
    intro g hg
    rw [hDD]
    by_cases hge : g = e
    · exact ⟨e₁, (IsSubdivision.isLink_e₁ hLD').edge_mem, hge ▸ hφ₁⟩
    · exact ⟨g, by rw [hED']; exact .inr (.inr ⟨hg, hge⟩), hφ g (hne₁ hg) (hne₂ hg)⟩
  · -- a step of `G'` at `c` is between `e₁` and `e₂`; elsewhere it is a step of `G`
    rintro f g ⟨v, hv, hfv, hgv⟩
    rw [hDD] at hv hfv hgv
    by_cases hvc : v = c
    · subst hvc
      left
      rw [(hφe f hfv.edge_mem).mpr (IsSubdivision.eq_of_inc_c hcD hLD' hfv),
        (hφe g hgv.edge_mem).mpr (IsSubdivision.eq_of_inc_c hcD hLD' hgv)]
    · exact .inr ⟨v, by rw [← hdeg v hvc]; exact hv, hinc_map f v hvc hfv,
        hinc_map g v hvc hgv⟩
  · -- a step of `G` lifts
    rintro a b ⟨v, hv, hav, hbv⟩
    have hvc : v ≠ c := fun h ↦ hcD (h ▸ hav.vertex_mem)
    obtain ⟨f, hfa, hfv⟩ := hinc_lift a v hav
    obtain ⟨g, hgb, hgv⟩ := hinc_lift b v hbv
    exact ⟨f, g, hfa, hgb, v, by rw [hDD, hdeg v hvc]; exact hv, by rw [hDD]; exact hfv,
      by rw [hDD]; exact hgv⟩
  · -- the fibres are chains: `{e₁, e₂}` meet at `c`
    intro f hf g hg hfg
    rw [hDD] at hf hg
    by_cases hfe : φ f = e
    · rcases (hφe f hf).mp hfe with rfl | rfl <;>
        rcases (hφe g hg).mp (hfg ▸ hfe) with rfl | rfl
      exacts [.refl _, .rel _ _ hstep_c, .symm _ _ (.rel _ _ hstep_c), .refl _]
    · have hf12 : ¬ (f = e₁ ∨ f = e₂) := fun h ↦ hfe ((hφe f hf).mpr h)
      have hg12 : ¬ (g = e₁ ∨ g = e₂) := fun h ↦ hfe (hfg ▸ (hφe g hg).mpr h)
      push Not at hf12 hg12
      rw [hφ f hf12.1 hf12.2, hφ g hg12.1 hg12.2] at hfg
      exact hfg ▸ .refl _
  · -- the essential vertices are the same: `c` is divalent
    rw [Set.image_id]
    ext v
    change v ∈ V(G'.deleteDangling) ∧ G'.deleteDangling.degree v ≠ 2 ↔
      v ∈ V(D) ∧ D.degree v ≠ 2
    rw [hDD, hVD']
    by_cases hvc : v = c
    · subst hvc
      simp [hcD, hdegc]
    · rw [hdeg v hvc]
      simp [hvc]
  · -- multiplicities: the fibre of `e` is `{e₁, e₂}`
    intro g hg v hv
    have hvc : v ≠ c := fun h ↦ hcD (h ▸ hv.1)
    rw [hDD]
    by_cases hge : g = e
    · subst hge
      rw [hfibe, finsum_mem_pair h12]
      exact IsSubdivision.incMult_e₁_add_e₂ hlD hLD' hvc
    · rw [hfibg g hg hge, finsum_mem_singleton]
      exact IsSubdivision.incMult_eq_of_mem he₁D he₂D hLD' hg hge v
  · -- the new edges are labelled as `e`
    rcases h with rfl | rfl
    · exact congrArg lab hφ₁
    · exact congrArg lab hφ₂
  · -- lengths: `ℓ'(e₁) + ℓ'(e₂) = ℓ(e)`
    beta_reduce
    rw [hDD, finsum_mem_comp_eq_finsum_mem_fiber (Set.toFinite _) (Set.toFinite _) hEmem lab ℓ' k]
    refine finsum_mem_congr rfl fun g hg ↦ ?_
    by_cases hge : g = e
    · subst hge
      rw [hfibe, finsum_mem_pair h12, hsum]
    · rw [hfibg g hg.1 hge, finsum_mem_singleton,
        hℓ g (edgeSet_deleteDangling_subset hg.1) hge]

/-- DV19, §1.2: a certificate passes through the subdivision of one edge `e` into `e₁`, `e₂`,
with the same `K` and `σ`; the new edges are labelled as `e`, so each label class keeps its total
length (`ℓ'(e₁) + ℓ'(e₂) = ℓ(e)`). -/
theorem IsChainLabel.isSubdivision [Finite V(G)] [Finite E(G)] (h : IsSubdivision G' ℓ' G ℓ)
    (hG : G.Connected) (hg : 1 ≤ G.genus) {K : Graph α₀ β₀} {σ : α₀ → α} {lab : β → β₀}
    (hc : IsChainLabel G K σ lab) :
    ∃ lab' : β → β₀, IsChainLabel G' K σ lab' ∧ ∀ k,
      (∑ᶠ f ∈ {f | f ∈ E(G'.deleteDangling) ∧ lab' f = k}, ℓ' f) =
        ∑ᶠ f ∈ {f | f ∈ E(G.deleteDangling) ∧ lab f = k}, ℓ f := by
  obtain ⟨e, x, y, c, e₁, e₂, hl, hcV, he₁, he₂, h12, hV, hL, hℓ, hsum⟩ := h
  obtain ⟨lab', hc', -, -, hlen⟩ := hc.subdivide_of_witnesses hl hcV he₁ he₂ h12 hV hL hG hg
  exact ⟨lab', hc', hlen ℓ ℓ' hℓ hsum⟩

end DV19
