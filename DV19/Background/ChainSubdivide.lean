/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Background.ChainCert
public import DV19.Background.DanglingDigons
public import DV19.Background.Subdivide

/-!
# Certificates through a subdivision

DV19, §1.3. Subdividing every edge once keeps the combinatorial type, for any finite connected
graph `G` of genus at least 1 (Background/Subdivide treats the case where all valencies are at
least 3): `G̃` of the subdivision is the subdivision of `G̃` (`DV19.deleteDangling_subdivide_eq`),
its essential vertices are the old ones (`DV19.essentialVertices_subdivide_eq`), and a certificate
`DV19.IsChainLabel G K σ lab` gives one for the subdivision with the same `K`, each half labelled
as its edge (`DV19.IsChainLabel.subdivide`). The same holds with digons attached at old vertices
(`DV19.IsChainLabel.subdivide_addDigons`), as in the rounds of [CD18]'s construction. Without
digons `G` need not be loopless (its subdivision always is); with digons, `G.Loopless` enters
through `DV19.deleteDangling_addDigons`.

Both transports are cases of `DV19.IsChainLabel.pullback`: labels pulled back along a map `φ` of
edges of the cores whose fibres are joined by chain steps, and under which chain steps match,
with a map `ψ` onto the essential vertices that keeps the multiplicities of the fibres.

## Main statements

* `Graph.subdivide_mono`: subdividing is monotone; `Graph.isLink_ends_of_le`,
  `Graph.IsLink.inc_cond`, `Graph.exists_subdivide_inc_inl`, `Graph.incMult_subdivide_inl_add`.
* `DV19.deleteDangling_subdivide_eq`, `DV19.essentialVertices_subdivide_eq`.
* `DV19.IsChainLabel.pullback`, `DV19.IsChainLabel.subdivide`.
* `DV19.deleteDangling_subdivide_addDigons`, `DV19.essentialVertices_subdivide_addDigons`,
  `DV19.IsChainLabel.subdivide_addDigons`.
-/

@[expose] public section

open Graph

namespace Graph

variable {α β : Type*} {G H : Graph α β} {s t : β → α}

/-- Subdividing is monotone: for the same choice of ends, a subgraph subdivides to a subgraph. -/
@[gcongr]
theorem subdivide_mono (h : H ≤ G) : H.subdivide s t ≤ G.subdivide s t := by
  refine ⟨?_, fun f x y hl ↦ ⟨hl.1.mono h, hl.2⟩⟩
  rw [vertexSet_subdivide, vertexSet_subdivide]
  exact Set.union_subset_union (Set.image_mono (IsSubgraph.vertexSet_mono h))
    (Set.image_mono (IsSubgraph.edgeSet_mono h))

/-- Ends chosen for the edges of `G` are ends of the edges of a subgraph. -/
theorem isLink_ends_of_le (h : H ≤ G) (hst : ∀ e ∈ E(G), G.IsLink e (s e) (t e)) :
    ∀ e ∈ E(H), H.IsLink e (s e) (t e) := fun e he ↦
  (IsSubgraph.isLink_iff h he).mpr (hst e (IsSubgraph.edgeSet_mono h he))

/-- An edge from `x` to `y` meets `cond b y x`: `x` for `false`, `y` for `true`. -/
theorem IsLink.inc_cond {e : β} {x y : α} (h : G.IsLink e x y) (b : Bool) :
    G.Inc e (cond b y x) := by
  cases b
  exacts [h.inc_left, h.inc_right]

/-- An edge `e` of `G` at `x` has a half at `inl x` in the subdivision. -/
theorem exists_subdivide_inc_inl (hst : ∀ e ∈ E(G), G.IsLink e (s e) (t e)) {e : β} {x : α}
    (h : G.Inc e x) : ∃ b, (G.subdivide s t).Inc (e, b) (Sum.inl x) := by
  rcases h.eq_or_eq_of_isLink (hst e h.edge_mem) with rfl | rfl
  · exact ⟨false, (subdivide_inc_inl hst).mpr ⟨h.edge_mem, rfl⟩⟩
  · exact ⟨true, (subdivide_inc_inl hst).mpr ⟨h.edge_mem, rfl⟩⟩

/-- The two halves of an edge `e` meet `inl x` as often as `e` meets `x`. -/
theorem incMult_subdivide_inl_add (hst : ∀ e ∈ E(G), G.IsLink e (s e) (t e)) {e : β}
    (he : e ∈ E(G)) (x : α) :
    (G.subdivide s t).incMult (e, false) (Sum.inl x) +
      (G.subdivide s t).incMult (e, true) (Sum.inl x) = G.incMult e x := by
  classical
  rw [DV19.incMult_subdivide_inl hst, DV19.incMult_subdivide_inl hst,
    (hst e he).incMult_eq_count]
  simp only [he, true_and, Bool.cond_false, Bool.cond_true, Multiset.insert_eq_cons,
    Multiset.count_cons, Multiset.count_singleton]
  rw [add_comm]
  congr 1 <;> exact if_congr eq_comm rfl rfl

end Graph

namespace DV19

variable {α β α₁ β₁ α₂ β₂ α₀ β₀ : Type*}

/-! ### Pulling a certificate back along a map of edges -/

namespace IsChainLabel

variable {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} {K : Graph α₀ β₀} {σ : α₀ → α₁}
  {lab : β₁ → β₀}

/-- A certificate for `G₁` gives one for `G₂`, with the same `K`, when the edges of `G̃₂` map onto
those of `G̃₁` by `φ` so that: chain steps of `G₂` map to equal edges or chain steps of `G₁`;
chain steps of `G₁` lift; two edges of `G̃₂` with the same image are in one chain; and `ψ` maps
the essential vertices of `G₁` bijectively onto those of `G₂`, the fibre of `g` meeting `ψ x` as
often as `g` meets `x`. The labels are `lab ∘ φ` and the vertex map is `ψ ∘ σ`. -/
theorem pullback [Finite E(G₂)] (φ : β₂ → β₁) (ψ : α₁ → α₂)
    (hE : ∀ f ∈ E(G₂.deleteDangling), φ f ∈ E(G₁.deleteDangling))
    (hsurj : ∀ g ∈ E(G₁.deleteDangling), ∃ f ∈ E(G₂.deleteDangling), φ f = g)
    (hstep : ∀ f g, ChainStep G₂ f g → φ f = φ g ∨ ChainStep G₁ (φ f) (φ g))
    (hlift : ∀ a b, ChainStep G₁ a b → ∃ f g, φ f = a ∧ φ g = b ∧ ChainStep G₂ f g)
    (hfib : ∀ f ∈ E(G₂.deleteDangling), ∀ g ∈ E(G₂.deleteDangling), φ f = φ g →
      Relation.EqvGen (ChainStep G₂) f g)
    (hess : essentialVertices G₂ = ψ '' essentialVertices G₁)
    (hψ : Set.InjOn ψ (essentialVertices G₁))
    (hmult : ∀ g ∈ E(G₁.deleteDangling), ∀ x ∈ essentialVertices G₁,
      ∑ᶠ f ∈ {f | f ∈ E(G₂.deleteDangling) ∧ φ f = g}, G₂.deleteDangling.incMult f (ψ x) =
        G₁.deleteDangling.incMult g x)
    (hc : IsChainLabel G₁ K σ lab) :
    IsChainLabel G₂ K (fun a ↦ ψ (σ a)) (fun f ↦ lab (φ f)) := by
  -- an equivalence of `G₁` between edges of `G̃₁` lifts to every pair of preimages
  have key : ∀ a b, Relation.EqvGen (ChainStep G₁) a b →
      (a ∈ E(G₁.deleteDangling) ↔ b ∈ E(G₁.deleteDangling)) ∧
      (a ∈ E(G₁.deleteDangling) → ∀ f ∈ E(G₂.deleteDangling), ∀ g ∈ E(G₂.deleteDangling),
        φ f = a → φ g = b → Relation.EqvGen (ChainStep G₂) f g) := by
    intro a b h
    induction h with
    | rel a b h =>
      obtain ⟨f₀, g₀, rfl, rfl, h₀⟩ := hlift a b h
      obtain ⟨x, -, hf₀, hg₀⟩ := id h₀
      refine ⟨iff_of_true (hE _ hf₀.edge_mem) (hE _ hg₀.edge_mem),
        fun _ f hf g hg hff hgg ↦ ?_⟩
      exact ((hfib f hf f₀ hf₀.edge_mem hff).trans _ _ _ (.rel _ _ h₀)).trans _ _ _
        (hfib g₀ hg₀.edge_mem g hg hgg.symm)
    | refl a => exact ⟨Iff.rfl, fun _ f hf g hg hfa hga ↦ hfib f hf g hg (hfa.trans hga.symm)⟩
    | symm a b _ ih =>
      exact ⟨ih.1.symm, fun hb f hf g hg hfb hga ↦ (ih.2 (ih.1.mpr hb) g hg f hf hga hfb).symm⟩
    | trans a b c _ _ ih₁ ih₂ =>
      refine ⟨ih₁.1.trans ih₂.1, fun ha f hf g hg hfa hgc ↦ ?_⟩
      obtain ⟨m, hm, hmb⟩ := hsurj b (ih₁.1.mp ha)
      exact (ih₁.2 ha f hf m hm hfa hmb).trans _ _ _ (ih₂.2 (ih₁.1.mp ha) m hm g hg hmb hgc)
  refine ⟨fun f hf ↦ hc.mem _ (hE f hf), fun f g h ↦ ?_, fun f hf g hg h ↦ ?_, ?_, ?_⟩
  · rcases hstep f g h with h' | h'
    · exact congrArg lab h'
    · exact hc.step _ _ h'
  · exact (key _ _ (hc.conn _ (hE f hf) _ (hE g hg) h)).2 (hE f hf) f hf g hg rfl rfl
  · rw [hess]
    exact hψ.bijOn_image.comp hc.bijOn
  · intro e he a ha
    have hset : {f | f ∈ E(G₂.deleteDangling) ∧ lab (φ f) = e} =
        ⋃ g ∈ {g | g ∈ E(G₁.deleteDangling) ∧ lab g = e},
          {f | f ∈ E(G₂.deleteDangling) ∧ φ f = g} := by
      ext f
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      constructor
      · rintro ⟨hf, hl⟩
        exact ⟨φ f, ⟨hE f hf, hl⟩, hf, rfl⟩
      · rintro ⟨g, ⟨-, hl⟩, hf, rfl⟩
        exact ⟨hf, hl⟩
    have hdisj : ({g | g ∈ E(G₁.deleteDangling) ∧ lab g = e} : Set β₁).PairwiseDisjoint
        fun g ↦ {f | f ∈ E(G₂.deleteDangling) ∧ φ f = g} := fun g _ g' _ hne ↦
      Set.disjoint_left.mpr fun f hf hf' ↦ hne (hf.2.symm.trans hf'.2)
    have hI : ({g | g ∈ E(G₁.deleteDangling) ∧ lab g = e} : Set β₁).Finite :=
      ((Set.toFinite E(G₂.deleteDangling)).image φ).subset fun g hg ↦ hsurj g hg.1
    change ∑ᶠ f ∈ {f | f ∈ E(G₂.deleteDangling) ∧ lab (φ f) = e},
      G₂.deleteDangling.incMult f (ψ (σ a)) = K.incMult e a
    rw [← hc.mult e he a ha, hset, finsum_mem_biUnion hdisj hI
      fun g _ ↦ (Set.toFinite E(G₂.deleteDangling)).subset fun f hf ↦ hf.1]
    exact finsum_mem_congr rfl fun g hg ↦ hmult g hg.1 (σ a) (hc.bijOn.mapsTo ha)

end IsChainLabel

/-! ### Subdividing -/

variable {G : Graph α β} {s t : β → α} [Finite V(G)] [Finite E(G)] (hG : G.Connected)
  (hg : 1 ≤ G.genus) (hst : ∀ e ∈ E(G), G.IsLink e (s e) (t e))

include hG hg hst in
/-- DV19, §1.3, for a subdivision: `G̃` of the subdivision of `G` is the subdivision of `G̃`
(`DV19.deleteDangling_eq_of_le`: the subdivision of `G̃` has all valencies at least 2 and the
genus of `G`). -/
theorem deleteDangling_subdivide_eq :
    (G.subdivide s t).deleteDangling = G.deleteDangling.subdivide s t := by
  have hstD := isLink_ends_of_le deleteDangling_le hst
  obtain ⟨x₀, hx₀⟩ := (connected_deleteDangling hG hg).nonempty
  refine deleteDangling_eq_of_le (hG.subdivide hst) (by rwa [genus_subdivide hst])
    (subdivide_mono deleteDangling_le) ⟨Sum.inl x₀, by simpa using hx₀⟩ ?_ ?_
  · rintro a (⟨x, hx, rfl⟩ | ⟨e, he, rfl⟩)
    · rw [degree_subdivide_inl hstD]
      exact two_le_degree_deleteDangling hG hx
    · rw [degree_subdivide_inr hstD he]
  · rw [genus_subdivide hstD, genus_subdivide hst, genus_deleteDangling hG hg]

include hG hg hst in
/-- The essential vertices of the subdivision are the old essential vertices: the midpoints are
divalent and the old vertices keep their valencies in `G̃`. -/
theorem essentialVertices_subdivide_eq :
    essentialVertices (G.subdivide s t) = Sum.inl '' essentialVertices G := by
  have hstD := isLink_ends_of_le deleteDangling_le hst
  ext a
  simp only [essentialVertices, deleteDangling_subdivide_eq hG hg hst, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩ | ⟨e, he, rfl⟩, h⟩
    · rw [degree_subdivide_inl hstD] at h
      exact ⟨x, ⟨hx, h⟩, rfl⟩
    · exact (h (degree_subdivide_inr hstD he)).elim
  · rintro ⟨x, ⟨hx, h⟩, rfl⟩
    exact ⟨Or.inl ⟨x, hx, rfl⟩, by rwa [degree_subdivide_inl hstD]⟩

namespace IsChainLabel

variable {K : Graph α₀ β₀} {σ : α₀ → α} {lab : β → β₀}

include hG hg hst in
/-- DV19, §1.3: subdividing keeps the combinatorial type. A certificate `K ≅ H(G)` gives one for
the subdivision: each half `(e, b)` is labelled as `e`, and `σ a` becomes `inl (σ a)`. -/
theorem subdivide (hc : IsChainLabel G K σ lab) :
    IsChainLabel (G.subdivide s t) K (fun a ↦ .inl (σ a)) (fun f ↦ lab f.1) := by
  have hstD := isLink_ends_of_le deleteDangling_le hst
  have hD := deleteDangling_subdivide_eq hG hg hst
  have hE : E((G.subdivide s t).deleteDangling) = Prod.fst ⁻¹' E(G.deleteDangling) := by
    rw [hD, edgeSet_subdivide hstD]
  -- the two halves of an edge of `G̃` meet at its midpoint, which is divalent
  have hhalf : ∀ e ∈ E(G.deleteDangling), ∀ b b',
      ChainStep (G.subdivide s t) (e, b) (e, b') := by
    intro e he b b'
    refine ⟨Sum.inr e, ?_, ?_, ?_⟩
    · rw [hD, degree_subdivide_inr hstD he]
    all_goals
      rw [hD, subdivide_inc_inr hstD]
      exact ⟨rfl, he⟩
  refine hc.pullback Prod.fst Sum.inl (fun f hf ↦ by rwa [hE] at hf)
    (fun g hg ↦ ⟨(g, false), by rwa [hE], rfl⟩) ?_ ?_ ?_ (essentialVertices_subdivide_eq hG hg hst)
    Sum.inl_injective.injOn ?_
  · -- a step at an old vertex is a step of `G`; at a midpoint both edges are halves of one edge
    rintro f g ⟨a, ha, hfa, hga⟩
    rw [hD] at ha hfa hga
    rcases a with x | e
    · rw [degree_subdivide_inl hstD] at ha
      obtain ⟨hf, rfl⟩ := (subdivide_inc_inl hstD).mp hfa
      obtain ⟨hg, hgx⟩ := (subdivide_inc_inl hstD).mp hga
      exact .inr ⟨_, ha, (hstD _ hf).inc_cond _, hgx ▸ (hstD _ hg).inc_cond _⟩
    · exact .inl (((subdivide_inc_inr hstD).mp hfa).1.trans
        ((subdivide_inc_inr hstD).mp hga).1.symm)
  · -- a step of `G` at `x` is a step between the halves at `inl x`
    rintro e f ⟨x, hx, he, hf⟩
    obtain ⟨b, hb⟩ := exists_subdivide_inc_inl hstD he
    obtain ⟨b', hb'⟩ := exists_subdivide_inc_inl hstD hf
    refine ⟨(e, b), (f, b'), rfl, rfl, Sum.inl x, ?_, ?_, ?_⟩
    · rw [hD, degree_subdivide_inl hstD, hx]
    · rwa [hD]
    · rwa [hD]
  · rintro ⟨e, b⟩ hf ⟨e', b'⟩ - (rfl : e = e')
    rw [hE] at hf
    exact .rel _ _ (hhalf e hf b b')
  · rintro e he x -
    have hfib : {f | f ∈ E((G.subdivide s t).deleteDangling) ∧ f.1 = e} =
        {(e, false), (e, true)} := by
      ext ⟨f, b⟩
      rw [hE]
      cases b <;> simp +contextual [he]
    rw [hfib, finsum_mem_pair (by simp), hD]
    exact incMult_subdivide_inl_add hstD he x

end IsChainLabel

/-! ### Subdividing a graph with digons -/

include hG hg hst in
/-- Old vertices of `G̃` are vertices of `G̃` of the subdivision. -/
theorem image_inl_subset_vertexSet_deleteDangling_subdivide {B : Set α}
    (hB : B ⊆ V(G.deleteDangling)) : Sum.inl '' B ⊆ V((G.subdivide s t).deleteDangling) := by
  rw [deleteDangling_subdivide_eq hG hg hst]
  rintro _ ⟨x, hx, rfl⟩
  exact Or.inl ⟨x, hB hx, rfl⟩

include hG hg hst in
/-- With digons at old vertices `inl '' B`, `B ⊆ V(G̃)`: `G̃` of the subdivision with digons is
the subdivision of `G̃` with the same digons. -/
theorem deleteDangling_subdivide_addDigons {B : Set α} (hB : B ⊆ V(G.deleteDangling)) :
    ((G.subdivide s t).addDigons (Sum.inl '' B)).deleteDangling =
      (G.deleteDangling.subdivide s t).addDigons (Sum.inl '' B) := by
  rw [deleteDangling_addDigons (hG.subdivide hst) (by rwa [genus_subdivide hst])
    (image_inl_subset_vertexSet_deleteDangling_subdivide hG hg hst hB),
    deleteDangling_subdivide_eq hG hg hst]

include hG hg hst in
/-- With digons at old vertices `inl '' B`, `B ⊆ V(G̃)`, the essential vertices of the subdivision
are those of `G` with digons at `B`, renamed: `inl v ↦ inl (inl v)`, `inr c ↦ inr (inl c)`. -/
theorem essentialVertices_subdivide_addDigons [G.Loopless] {B : Set α}
    (hB : B ⊆ V(G.deleteDangling)) :
    essentialVertices ((G.subdivide s t).addDigons (Sum.inl '' B)) =
      Sum.map Sum.inl Sum.inl '' essentialVertices (G.addDigons B) := by
  rw [essentialVertices_addDigons (hG.subdivide hst) (by rwa [genus_subdivide hst])
    (image_inl_subset_vertexSet_deleteDangling_subdivide hG hg hst hB),
    essentialVertices_subdivide_eq hG hg hst, essentialVertices_addDigons hG hg hB,
    ← Set.image_union, Set.image_image, Set.image_image]
  rfl

namespace IsChainLabel

variable {K : Graph α₀ β₀}

include hG hg hst in
/-- DV19, §1.3, with digons: subdividing the edges of `G` keeps the combinatorial type of `G` with
digons at `B ⊆ V(G̃)`. A certificate for `G.addDigons B` gives one for
`(G.subdivide s t).addDigons (inl '' B)`: the half `inl (f, b)` is labelled as `inl f`, the digon
edge `inr (inl c, b)` as `inr (c, b)` (the edges `inr (inr e, b)` do not exist; they get the label
of `inl e`), and `σ a` is renamed by `inl v ↦ inl (inl v)`, `inr c ↦ inr (inl c)`. -/
theorem subdivide_addDigons [G.Loopless] {B : Set α} (hB : B ⊆ V(G.deleteDangling))
    {σ : α₀ → α ⊕ α} {lab : β ⊕ α × Bool → β₀} (hc : IsChainLabel (G.addDigons B) K σ lab) :
    IsChainLabel ((G.subdivide s t).addDigons (Sum.inl '' B)) K
      (fun a ↦ Sum.map Sum.inl Sum.inl (σ a))
      (fun f ↦ lab (f.elim (fun h ↦ .inl h.1) fun p ↦ p.1.elim (fun c ↦ .inr (c, p.2)) .inl)) := by
  classical
  have hstD := isLink_ends_of_le deleteDangling_le hst
  have hD₁ := deleteDangling_addDigons hG hg hB
  have hD₂ := deleteDangling_subdivide_addDigons hG hg hst hB
  have hBV : ∀ x ∈ B, Sum.inl x ∈ V(G.deleteDangling.subdivide s t) := fun x hx ↦ by
    simpa using hB hx
  -- the edges of the two cores
  have hE₁l : ∀ e, Sum.inl e ∈ E(G.deleteDangling.addDigons B) ↔ e ∈ E(G.deleteDangling) :=
    fun e ↦ by simp [edgeSet_addDigons]
  have hE₁r : ∀ x b, Sum.inr (x, b) ∈ E(G.deleteDangling.addDigons B) ↔ x ∈ B := fun x b ↦ by
    simpa [edgeSet_addDigons] using fun hx ↦ hB hx
  have hE₂ : ∀ f ∈ E((G.deleteDangling.subdivide s t).addDigons (Sum.inl '' B)),
      (∃ e b, f = .inl (e, b) ∧ e ∈ E(G.deleteDangling)) ∨
        ∃ x b, f = .inr (.inl x, b) ∧ x ∈ B := by
    rintro f hf
    rw [edgeSet_addDigons, edgeSet_subdivide hstD] at hf
    rcases hf with ⟨⟨e, b⟩, he, rfl⟩ | ⟨⟨c, b⟩, ⟨⟨⟨x, hx, hxc⟩, -⟩, -⟩, rfl⟩
    · exact .inl ⟨e, b, rfl, he⟩
    · obtain rfl : Sum.inl x = c := hxc
      exact .inr ⟨x, b, rfl, hx⟩
  have hE₂l : ∀ e b, e ∈ E(G.deleteDangling) →
      Sum.inl (e, b) ∈ E((G.deleteDangling.subdivide s t).addDigons (Sum.inl '' B)) :=
    fun e b he ↦ by
      rw [edgeSet_addDigons, edgeSet_subdivide hstD]
      exact .inl ⟨(e, b), he, rfl⟩
  have hE₂r : ∀ x b, x ∈ B →
      Sum.inr (Sum.inl x, b) ∈ E((G.deleteDangling.subdivide s t).addDigons (Sum.inl '' B)) :=
    fun x b hx ↦ by
      rw [edgeSet_addDigons]
      exact .inr ⟨(.inl x, b), ⟨⟨⟨x, hx, rfl⟩, hBV x hx⟩, trivial⟩, rfl⟩
  -- the edges of the cores at a vertex
  have hinc₂ll : ∀ f x, x ∉ B →
      ((G.deleteDangling.subdivide s t).addDigons (Sum.inl '' B)).Inc f (.inl (.inl x)) →
      ∃ e b, f = .inl (e, b) ∧ e ∈ E(G.deleteDangling) ∧ cond b (t e) (s e) = x := by
    rintro (⟨e, b⟩ | ⟨c, b⟩) x hx h
    · obtain ⟨he, hb⟩ := (subdivide_inc_inl hstD).mp (addDigons_inc_inl_inl.mp h)
      exact ⟨e, b, rfl, he, hb⟩
    · obtain ⟨⟨y, hy, rfl⟩, -, h'⟩ := addDigons_inc_inr_inl.mp h
      obtain rfl := Sum.inl_injective h'
      exact absurd hy hx
  have hinc₂lr : ∀ f e,
      ((G.deleteDangling.subdivide s t).addDigons (Sum.inl '' B)).Inc f (.inl (.inr e)) →
      ∃ b, f = .inl (e, b) := by
    rintro (⟨e', b⟩ | ⟨c, b⟩) e h
    · obtain ⟨rfl, -⟩ := (subdivide_inc_inr hstD).mp (addDigons_inc_inl_inl.mp h)
      exact ⟨b, rfl⟩
    · obtain ⟨⟨y, -, rfl⟩, -, h'⟩ := addDigons_inc_inr_inl.mp h
      exact absurd h' Sum.inr_ne_inl
  have hinc₂r : ∀ f c,
      ((G.deleteDangling.subdivide s t).addDigons (Sum.inl '' B)).Inc f (.inr c) →
      ∃ x b, c = .inl x ∧ x ∈ B ∧ f = .inr (.inl x, b) := by
    rintro (f | ⟨c', b⟩) c h
    · exact absurd h addDigons_inc_inl_inr
    · obtain ⟨⟨x, hx, rfl⟩, -, rfl⟩ := addDigons_inc_inr_inr.mp h
      exact ⟨x, b, rfl, hx, rfl⟩
  have hinc₁l : ∀ a x, x ∉ B → (G.deleteDangling.addDigons B).Inc a (.inl x) →
      ∃ a₀, a = .inl a₀ ∧ G.deleteDangling.Inc a₀ x := by
    rintro (a₀ | ⟨c, b⟩) x hx h
    · exact ⟨a₀, rfl, addDigons_inc_inl_inl.mp h⟩
    · obtain ⟨hc, -, rfl⟩ := addDigons_inc_inr_inl.mp h
      exact absurd hc hx
  have hinc₁r : ∀ a x, (G.deleteDangling.addDigons B).Inc a (.inr x) →
      ∃ b, a = .inr (x, b) ∧ x ∈ B := by
    rintro (a₀ | ⟨c, b⟩) x h
    · exact absurd h addDigons_inc_inl_inr
    · obtain ⟨hc, -, rfl⟩ := addDigons_inc_inr_inr.mp h
      exact ⟨b, rfl, hc⟩
  -- valencies
  have hdeg₁ : ∀ x, (G.deleteDangling.addDigons B).degree (.inl x) =
      G.deleteDangling.degree x + if x ∈ B then 2 else 0 := fun x ↦ by
    rw [degree_addDigons_inl]
    by_cases hx : x ∈ B
    · simp only [hx, hB hx, and_self, ↓reduceIte]
    · simp only [hx, false_and, ↓reduceIte]
  have hdeg₂ : ∀ x, ((G.deleteDangling.subdivide s t).addDigons (Sum.inl '' B)).degree
      (.inl (.inl x)) = G.deleteDangling.degree x + if x ∈ B then 2 else 0 := fun x ↦ by
    rw [degree_addDigons_inl, degree_subdivide_inl hstD]
    by_cases hx : x ∈ B
    · simp only [Sum.inl_injective.mem_set_image, inl_mem_vertexSet_subdivide, hx, hB hx,
        and_self, ↓reduceIte]
    · simp only [Sum.inl_injective.mem_set_image, hx, false_and, ↓reduceIte]
  have hdeg₂' : ∀ e ∈ E(G.deleteDangling),
      ((G.deleteDangling.subdivide s t).addDigons (Sum.inl '' B)).degree (.inl (.inr e)) = 2 :=
    fun e he ↦ by
      rw [degree_addDigons_inl, degree_subdivide_inr hstD he]
      simp
  have hnotB : ∀ x, G.deleteDangling.degree x + (if x ∈ B then 2 else 0) = 2 →
      x ∉ B ∧ G.deleteDangling.degree x = 2 := fun x h ↦ by
    by_cases hx : x ∈ B
    · have := two_le_degree_deleteDangling hG (hB hx)
      simp only [hx, ↓reduceIte] at h
      omega
    · simp only [hx, ↓reduceIte, add_zero] at h
      exact ⟨hx, h⟩
  let φ : (β × Bool) ⊕ (α ⊕ β) × Bool → β ⊕ α × Bool :=
    fun f ↦ f.elim (fun h ↦ .inl h.1) fun p ↦ p.1.elim (fun c ↦ .inr (c, p.2)) .inl
  have hφl : ∀ e b, φ (.inl (e, b)) = .inl e := fun _ _ ↦ rfl
  have hφr : ∀ x b, φ (.inr (.inl x, b)) = .inr (x, b) := fun _ _ ↦ rfl
  refine hc.pullback φ (Sum.map Sum.inl Sum.inl) ?_ ?_ ?_ ?_ ?_
    (essentialVertices_subdivide_addDigons hG hg hst hB)
    (Sum.map_injective.mpr ⟨Sum.inl_injective, Sum.inl_injective⟩).injOn ?_
  · -- edges go to edges
    intro f hf
    rw [hD₂] at hf
    rw [hD₁]
    rcases hE₂ f hf with ⟨e, b, rfl, he⟩ | ⟨x, b, rfl, hx⟩
    · rw [hφl]
      exact (hE₁l e).mpr he
    · rw [hφr]
      exact (hE₁r x b).mpr hx
  · -- onto
    rintro (e | ⟨x, b⟩) hg'
    · rw [hD₁, hE₁l] at hg'
      exact ⟨.inl (e, false), by rw [hD₂]; exact hE₂l e false hg', rfl⟩
    · rw [hD₁, hE₁r] at hg'
      exact ⟨.inr (.inl x, b), by rw [hD₂]; exact hE₂r x b hg', rfl⟩
  · -- steps go to equal edges or steps
    rintro f g ⟨v, hv, hfv, hgv⟩
    rw [hD₂] at hv hfv hgv
    rcases v with (x | e) | c
    · -- `Case {old vertex}`: a step of `G`
      rw [hdeg₂] at hv
      obtain ⟨hxB, hx2⟩ := hnotB x hv
      obtain ⟨e, b, rfl, he, hb⟩ := hinc₂ll f x hxB hfv
      obtain ⟨e', b', rfl, he', hb'⟩ := hinc₂ll g x hxB hgv
      refine .inr ⟨.inl x, ?_, ?_, ?_⟩
      · rw [hD₁, hdeg₁]
        simp [hxB, hx2]
      · rw [hD₁, hφl]
        exact addDigons_inc_inl_inl.mpr (hb ▸ (hstD e he).inc_cond b)
      · rw [hD₁, hφl]
        exact addDigons_inc_inl_inl.mpr (hb' ▸ (hstD e' he').inc_cond b')
    · -- `Case {midpoint}`: two halves of one edge
      obtain ⟨b, rfl⟩ := hinc₂lr f e hfv
      obtain ⟨b', rfl⟩ := hinc₂lr g e hgv
      exact .inl rfl
    · -- `Case {digon vertex}`: the two edges of a digon
      obtain ⟨x, b, rfl, hx, rfl⟩ := hinc₂r f c hfv
      obtain ⟨x', b', hxx, -, rfl⟩ := hinc₂r g _ hgv
      obtain rfl := Sum.inl_injective hxx
      refine .inr ⟨.inr x, ?_, ?_, ?_⟩
      · rw [hD₁, degree_addDigons_inr hx (hB hx)]
      · rw [hD₁, hφr]
        exact addDigons_inc_inr_inr.mpr ⟨hx, hB hx, rfl⟩
      · rw [hD₁, hφr]
        exact addDigons_inc_inr_inr.mpr ⟨hx, hB hx, rfl⟩
  · -- steps lift
    rintro a b ⟨w, hw, haw, hbw⟩
    rw [hD₁] at hw haw hbw
    rcases w with x | x
    · -- `Case {old vertex}`: the halves at `inl x`
      rw [hdeg₁] at hw
      obtain ⟨hxB, hx2⟩ := hnotB x hw
      obtain ⟨a₀, rfl, ha₀⟩ := hinc₁l a x hxB haw
      obtain ⟨b₀, rfl, hb₀⟩ := hinc₁l b x hxB hbw
      obtain ⟨c, hc⟩ := exists_subdivide_inc_inl hstD ha₀
      obtain ⟨c', hc'⟩ := exists_subdivide_inc_inl hstD hb₀
      refine ⟨.inl (a₀, c), .inl (b₀, c'), rfl, rfl, ?_⟩
      refine ⟨.inl (.inl x), ?_, ?_, ?_⟩
      · rw [hD₂, hdeg₂]
        simp [hxB, hx2]
      · rw [hD₂]
        exact addDigons_inc_inl_inl.mpr hc
      · rw [hD₂]
        exact addDigons_inc_inl_inl.mpr hc'
    · -- `Case {digon vertex}`
      obtain ⟨c, rfl, hx⟩ := hinc₁r a x haw
      obtain ⟨c', rfl, -⟩ := hinc₁r b x hbw
      refine ⟨.inr (.inl x, c), .inr (.inl x, c'), rfl, rfl, ?_⟩
      refine ⟨.inr (.inl x), ?_, ?_, ?_⟩
      · rw [hD₂, degree_addDigons_inr (Set.mem_image_of_mem Sum.inl hx) (hBV x hx)]
      · rw [hD₂]
        exact addDigons_inc_inr_inr.mpr ⟨⟨x, hx, rfl⟩, hBV x hx, rfl⟩
      · rw [hD₂]
        exact addDigons_inc_inr_inr.mpr ⟨⟨x, hx, rfl⟩, hBV x hx, rfl⟩
  · -- the fibres are chains
    intro f hf g hg' h
    rw [hD₂] at hf hg'
    rcases hE₂ f hf with ⟨e, b, rfl, he⟩ | ⟨x, b, rfl, hx⟩ <;>
      rcases hE₂ g hg' with ⟨e', b', rfl, he'⟩ | ⟨x', b', rfl, hx'⟩ <;>
      simp only [hφl, hφr, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
    · subst h
      refine .rel _ _ ⟨.inl (.inr e), ?_, ?_, ?_⟩
      · rw [hD₂, hdeg₂' e he]
      · rw [hD₂]
        exact addDigons_inc_inl_inl.mpr ((subdivide_inc_inr hstD).mpr ⟨rfl, he⟩)
      · rw [hD₂]
        exact addDigons_inc_inl_inl.mpr ((subdivide_inc_inr hstD).mpr ⟨rfl, he⟩)
    · obtain ⟨rfl, rfl⟩ := h
      exact .refl _
  · -- multiplicities
    rintro (e | ⟨y, b⟩) hg' x -
    · rw [hD₁, hE₁l] at hg'
      have hfib : {f | f ∈ E(((G.subdivide s t).addDigons (Sum.inl '' B)).deleteDangling) ∧
          φ f = .inl e} = {.inl (e, false), .inl (e, true)} := by
        ext f
        constructor
        · rintro ⟨hf, hfe⟩
          rw [hD₂] at hf
          rcases hE₂ f hf with ⟨e', b, rfl, -⟩ | ⟨x, b, rfl, -⟩
          · rw [hφl, Sum.inl.injEq] at hfe
            subst hfe
            cases b <;> simp
          · rw [hφr] at hfe
            exact absurd hfe Sum.inr_ne_inl
        · rintro (rfl | rfl) <;> exact ⟨by rw [hD₂]; exact hE₂l e _ hg', rfl⟩
      rw [hfib, finsum_mem_pair (by simp), hD₂, hD₁]
      rcases x with v | c
      · simp only [Sum.map_inl, incMult_addDigons_inl_inl]
        exact incMult_subdivide_inl_add hstD hg' v
      · simp [incMult_addDigons_inl_inr]
    · rw [hD₁, hE₁r] at hg'
      have hfib : {f | f ∈ E(((G.subdivide s t).addDigons (Sum.inl '' B)).deleteDangling) ∧
          φ f = .inr (y, b)} = {.inr (.inl y, b)} := by
        ext f
        constructor
        · rintro ⟨hf, hfe⟩
          rw [hD₂] at hf
          rcases hE₂ f hf with ⟨e', b', rfl, -⟩ | ⟨x, b', rfl, -⟩
          · rw [hφl] at hfe
            exact absurd hfe Sum.inl_ne_inr
          · rw [hφr] at hfe
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr_injective hfe)
            rfl
        · rintro rfl
          exact ⟨by rw [hD₂]; exact hE₂r y b hg', rfl⟩
      rw [hfib, finsum_mem_singleton, hD₂, hD₁]
      rcases x with v | c
      · simp only [Sum.map_inl, incMult_addDigons_inr_inl]
        simp [hg']
      · simp only [Sum.map_inr, incMult_addDigons_inr_inr]
        simp [hg']

end IsChainLabel

end DV19

/-! ### Sanity examples -/

section Examples

open Graph

/-- The theta graph: vertices `0, 1` joined by the three parallel edges `0, 1, 2`; genus 2. -/
local notation "theta" => banana (0 : ℕ) 1 ({0, 1, 2} : Set ℕ)

/-- Non-vacuous: the hypotheses of `DV19.IsChainLabel.subdivide` hold together for the theta graph
with ends `0` and `1`, with the certificate of `H(θ) ≅ H(θ)`; the subdivision gets one too. -/
example : ∃ σ lab, DV19.IsChainLabel ((theta).subdivide (fun _ ↦ 0) fun _ ↦ 1)
    (DV19.combinatorialType theta) σ lab := by
  have : Finite V(theta) := by
    rw [vertexSet_banana]
    infer_instance
  have : Finite E(theta) := by
    rw [edgeSet_banana]
    infer_instance
  have hc : (theta).Connected := componentCount_eq_one_iff.mp (componentCount_banana (by simp))
  have hg : (theta).genus = 2 := by
    simp [genus_def, Set.ncard_insert_of_notMem]
  obtain ⟨σ, lab, hcert⟩ := DV19.IsChainLabel.exists_of_iso hc hg.ge (Iso.refl _)
  exact ⟨_, _, hcert.subdivide hc (by omega) fun e he ↦ ⟨he, .inl ⟨rfl, rfl⟩⟩⟩

/-- Non-vacuous, with a digon: the hypotheses of `DV19.IsChainLabel.subdivide_addDigons` hold
together for the theta graph with a digon at `0`. -/
example : ∃ σ lab, DV19.IsChainLabel
    (((theta).subdivide (fun _ ↦ 0) fun _ ↦ 1).addDigons (Sum.inl '' {0}))
    (DV19.combinatorialType ((theta).addDigons {0})) σ lab := by
  have : (theta).Loopless := ⟨fun _ _ h ↦ by simp [banana_isLoopAt] at h⟩
  have : Finite V(theta) := by
    rw [vertexSet_banana]
    infer_instance
  have : Finite E(theta) := by
    rw [edgeSet_banana]
    infer_instance
  have hc : (theta).Connected := componentCount_eq_one_iff.mp (componentCount_banana (by simp))
  have hg : (theta).genus = 2 := by
    simp [genus_def, Set.ncard_insert_of_notMem]
  have hdeg : ∀ a ∈ V(theta), (theta).degree a = 3 := by
    intro a ha
    rcases (by simpa using ha : a = 0 ∨ a = 1) with rfl | rfl
    · rw [degree_eq_incidenceCount, incidenceCount_banana_left]
      simp [Set.ncard_insert_of_notMem]
    · rw [degree_eq_incidenceCount, banana_comm, incidenceCount_banana_left]
      simp [Set.ncard_insert_of_notMem]
  have hD : (theta).deleteDangling = theta :=
    DV19.deleteDangling_eq_of_le hc (by omega) le_rfl ⟨0, by simp⟩
      (fun a ha ↦ by rw [hdeg a ha]; omega) rfl
  have hg' : 2 ≤ ((theta).addDigons {0}).genus := by
    rw [genus_addDigons]
    omega
  obtain ⟨σ, lab, hcert⟩ := DV19.IsChainLabel.exists_of_iso (hc.addDigons {0}) hg' (Iso.refl _)
  exact ⟨_, _, hcert.subdivide_addDigons hc (by omega) (fun e he ↦ ⟨he, .inl ⟨rfl, rfl⟩⟩)
    (by rw [hD]; simp)⟩

end Examples
