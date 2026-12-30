/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Background.ChainCert
public import DV19.Background.DanglingDigons
public import DV19.ForMathlib.Graph.IsoDegree

/-!
# Certificates along isomorphisms of the cores

DV19, §1.3. A certificate `DV19.IsChainLabel G K σ lab` (Background/ChainCert) sees only the
core `G̃ = G.deleteDangling`: its edges, its valencies, its incidences and their multiplicities.
So an isomorphism `ψ : G̃₁ ≅ G̃₂` carries a certificate `(σ, lab)` for `G₁` to a certificate
`(σ₂, lab₂)` for `G₂` with `σ₂ = ψ ∘ σ` on `V(K)` and `lab₂ ∘ ψ = lab` on `E(G̃₁)`
(`DV19.IsChainLabel.of_iso_deleteDangling`, `DV19.IsChainLabel.exists_of_iso_deleteDangling`).

The use: `G.addDigons ∅` has the core of `G`, by `Sum.inl` on vertices and edges
(`DV19.exists_iso_deleteDangling_addDigons_empty`), so a certificate for `G` is one for
`G.addDigons ∅` with the labels `Sum.inl ∘ σ` and `Sum.elim lab _`
(`DV19.IsChainLabel.addDigons_empty`).

The existential form needs `[Nonempty α₂] [Nonempty β₀]`: without them it fails, for instance
for the empty graphs `G₁ = K = ⊥` on `Unit` and `G₂ = ⊥` on `Empty`, where there is no map
`Unit → Empty` (the last example of the file).

## Main definitions

* `Graph.Iso.ofEq`: the isomorphism of an equality of graphs.
* `Graph.isoAddDigonsEmpty`: `G ≅ G.addDigons ∅` by `Sum.inl`.

## Main statements

* `Graph.Iso.incMult_edgeEquiv`: isomorphisms preserve incidence multiplicities.
* `Graph.Iso.chainStep_edgeEquiv_iff`, `Graph.Iso.vertexEquiv_mem_essentialVertices_iff`,
  `Graph.Iso.mapVertexSet_essentialVertices`, `Graph.Iso.eqvGen_chainStep_edgeEquiv_iff`: an
  isomorphism of the cores preserves chain steps, essential vertices and chain equivalence.
* `DV19.IsChainLabel.of_iso_deleteDangling`, `DV19.IsChainLabel.exists_of_iso_deleteDangling`.
* `DV19.exists_iso_deleteDangling_addDigons_empty`, `DV19.IsChainLabel.addDigons_empty`.
-/

@[expose] public section

namespace Graph

variable {α β α' β' : Type*}

/-! ### Isomorphisms from equalities, and no digons -/

namespace Iso

/-- The isomorphism `G ≅ H` of an equality `G = H`: the identity on vertices and edges. The graph
analogue of `Set.equivOfEq`; Tau Ceti has none. -/
def ofEq {G H : Graph α β} (h : G = H) : G.Iso H where
  vertexEquiv := Set.equivOfEq (congrArg Graph.vertexSet h)
  edgeEquiv := Set.equivOfEq (congrArg Graph.edgeSet h)
  map_isLink_iff e x y := by
    subst h
    rfl

/-- `Graph.Iso.ofEq` is the identity on vertices. -/
@[simp]
theorem coe_ofEq_vertexEquiv {G H : Graph α β} (h : G = H) (x : V(G)) :
    ((ofEq h).vertexEquiv x : α) = x :=
  rfl

/-- `Graph.Iso.ofEq` is the identity on edges. -/
@[simp]
theorem coe_ofEq_edgeEquiv {G H : Graph α β} (h : G = H) (e : E(G)) :
    ((ofEq h).edgeEquiv e : β) = e :=
  rfl

variable {G : Graph α β} {H : Graph α' β'}

open scoped Classical in
/-- An isomorphism preserves incidence multiplicities (`Graph.incMult`). -/
@[simp]
theorem incMult_edgeEquiv (f : G.Iso H) (e : E(G)) (x : V(G)) :
    H.incMult (f.edgeEquiv e) (f.vertexEquiv x) = G.incMult e x := by
  simp only [incMult, f.map_isLoopAt_iff, f.map_inc_iff]

end Iso

/-- With no marks, the vertices of `G.addDigons ∅` are the `Sum.inl x`. Not `@[simp]`: `simp`
proves it from `Graph.vertexSet_addDigons`. -/
theorem vertexSet_addDigons_empty (G : Graph α β) : V(G.addDigons ∅) = Sum.inl '' V(G) := by
  simp

/-- With no marks, the edges of `G.addDigons ∅` are the `Sum.inl e`. -/
@[simp]
theorem edgeSet_addDigons_empty (G : Graph α β) : E(G.addDigons ∅) = Sum.inl '' E(G) := by
  simp [edgeSet_addDigons]

/-- With no marks, `G.addDigons ∅` is a copy of `G`: the isomorphism `G ≅ G.addDigons ∅` acts by
`Sum.inl` on vertices and on edges. -/
noncomputable def isoAddDigonsEmpty (G : Graph α β) : G.Iso (G.addDigons ∅) where
  vertexEquiv := (Equiv.Set.image Sum.inl V(G) Sum.inl_injective).trans
    (Set.equivOfEq G.vertexSet_addDigons_empty.symm)
  edgeEquiv := (Equiv.Set.image Sum.inl E(G) Sum.inl_injective).trans
    (Set.equivOfEq G.edgeSet_addDigons_empty.symm)
  map_isLink_iff _ _ _ := addDigons_isLink_inl_inl

/-- `Graph.isoAddDigonsEmpty` sends a vertex `x` to `Sum.inl x`. -/
@[simp]
theorem coe_isoAddDigonsEmpty_vertexEquiv (G : Graph α β) (x : V(G)) :
    ((isoAddDigonsEmpty G).vertexEquiv x : α ⊕ α) = .inl x :=
  rfl

/-- `Graph.isoAddDigonsEmpty` sends an edge `e` to `Sum.inl e`. -/
@[simp]
theorem coe_isoAddDigonsEmpty_edgeEquiv (G : Graph α β) (e : E(G)) :
    ((isoAddDigonsEmpty G).edgeEquiv e : β ⊕ α × Bool) = .inl e :=
  rfl

/-! ### Chains under isomorphisms of the cores -/

namespace Iso

variable {α₁ β₁ α₂ β₂ : Type*} {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}

/-- An isomorphism of the cores `G̃₁ ≅ G̃₂` preserves chain steps (`DV19.ChainStep`).
`Graph.Iso.chainStep_iff` (Background/ChainContract) is the same for an isomorphism `G₁ ≅ G₂` of
finite connected loopless graphs. -/
theorem chainStep_edgeEquiv_iff (ψ : G₁.deleteDangling.Iso G₂.deleteDangling)
    (e f : E(G₁.deleteDangling)) :
    DV19.ChainStep G₂ (ψ.edgeEquiv e) (ψ.edgeEquiv f) ↔ DV19.ChainStep G₁ e f := by
  constructor
  · rintro ⟨X, hX, he, hf⟩
    obtain ⟨x, rfl⟩ : ∃ x, (ψ.vertexEquiv x : α₂) = X :=
      ⟨ψ.vertexEquiv.symm ⟨X, he.vertex_mem⟩, by simp⟩
    exact ⟨x, by rwa [ψ.degree_vertexEquiv] at hX, (ψ.map_inc_iff e x).mp he,
      (ψ.map_inc_iff f x).mp hf⟩
  · rintro ⟨x, hx, he, hf⟩
    exact ⟨ψ.vertexEquiv ⟨x, he.vertex_mem⟩, by rwa [ψ.degree_vertexEquiv],
      (ψ.map_inc_iff e ⟨x, he.vertex_mem⟩).mpr he, (ψ.map_inc_iff f ⟨x, he.vertex_mem⟩).mpr hf⟩

/-- An isomorphism of the cores `G̃₁ ≅ G̃₂` preserves essential vertices (`DV19.essentialVertices`,
the vertices of `G̃` of valency `≠ 2`). -/
theorem vertexEquiv_mem_essentialVertices_iff (ψ : G₁.deleteDangling.Iso G₂.deleteDangling)
    (x : V(G₁.deleteDangling)) :
    (ψ.vertexEquiv x : α₂) ∈ DV19.essentialVertices G₂ ↔ (x : α₁) ∈ DV19.essentialVertices G₁ := by
  simp only [DV19.essentialVertices, Set.mem_ofPred_eq, Subtype.coe_prop, true_and,
    ψ.degree_vertexEquiv]

/-- An isomorphism of the cores `G̃₁ ≅ G̃₂` maps the essential vertices of `G₁` onto those of
`G₂`. -/
theorem mapVertexSet_essentialVertices (ψ : G₁.deleteDangling.Iso G₂.deleteDangling) :
    ψ.mapVertexSet (DV19.essentialVertices G₁) = DV19.essentialVertices G₂ := by
  ext y
  rw [ψ.mem_mapVertexSet_iff_exists]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (ψ.vertexEquiv_mem_essentialVertices_iff x).mpr hx
  · intro h
    obtain ⟨x, rfl⟩ : ∃ x, (ψ.vertexEquiv x : α₂) = y :=
      ⟨ψ.vertexEquiv.symm ⟨y, h.1⟩, by simp⟩
    exact ⟨x, (ψ.vertexEquiv_mem_essentialVertices_iff x).mp h, rfl⟩

/-- An isomorphism of the cores `G̃₁ ≅ G̃₂` carries chain equivalence: two chain-equivalent
elements of `β₁` are equal, or edges of `G̃₁` whose images are chain-equivalent. -/
theorem eqvGen_chainStep_edgeEquiv (ψ : G₁.deleteDangling.Iso G₂.deleteDangling) {a b : β₁}
    (hab : Relation.EqvGen (DV19.ChainStep G₁) a b) :
    a = b ∨ ∃ (ha : a ∈ E(G₁.deleteDangling)) (hb : b ∈ E(G₁.deleteDangling)),
      Relation.EqvGen (DV19.ChainStep G₂) (ψ.edgeEquiv ⟨a, ha⟩) (ψ.edgeEquiv ⟨b, hb⟩) := by
  induction hab with
  | rel x y hxy =>
    obtain ⟨v, -, hxv, hyv⟩ := id hxy
    exact .inr ⟨hxv.edge_mem, hyv.edge_mem, .rel _ _
      ((ψ.chainStep_edgeEquiv_iff ⟨x, hxv.edge_mem⟩ ⟨y, hyv.edge_mem⟩).mpr hxy)⟩
  | refl => exact .inl rfl
  | symm x y _ ih =>
    rcases ih with rfl | ⟨hx, hy, h⟩
    exacts [.inl rfl, .inr ⟨hy, hx, .symm _ _ h⟩]
  | trans x y z _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | ⟨hx, hy, h₁⟩
    · exact ih₂
    rcases ih₂ with rfl | ⟨_, hz, h₂⟩
    · exact .inr ⟨hx, hy, h₁⟩
    exact .inr ⟨hx, hz, .trans _ _ _ h₁ h₂⟩

/-- An isomorphism of the cores `G̃₁ ≅ G̃₂` preserves chain equivalence of edges of `G̃₁`. -/
theorem eqvGen_chainStep_edgeEquiv_iff (ψ : G₁.deleteDangling.Iso G₂.deleteDangling)
    (e f : E(G₁.deleteDangling)) :
    Relation.EqvGen (DV19.ChainStep G₂) (ψ.edgeEquiv e) (ψ.edgeEquiv f) ↔
      Relation.EqvGen (DV19.ChainStep G₁) e f := by
  constructor
  · intro h
    rcases ψ.symm.eqvGen_chainStep_edgeEquiv h with h' | ⟨_, _, h'⟩
    · rw [ψ.edgeEquiv.injective (Subtype.ext h')]
      exact .refl _
    · simpa using h'
  · intro h
    rcases ψ.eqvGen_chainStep_edgeEquiv h with h' | ⟨_, _, h'⟩
    · rw [Subtype.ext h']
      exact .refl _
    · simpa using h'

end Iso

end Graph

namespace DV19

open Graph

/-! ### Certificates along isomorphisms of the cores -/

namespace IsChainLabel

variable {α₁ β₁ α₂ β₂ α₀ β₀ : Type*} {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} {K : Graph α₀ β₀}
  {σ : α₀ → α₁} {lab : β₁ → β₀}

/-- DV19, §1.3. A certificate sees only the core: along an isomorphism `ψ : G̃₁ ≅ G̃₂`, a
certificate `(σ, lab)` for `G₁` gives the certificate `(σ₂, lab₂)` for `G₂` as soon as
`σ₂ = ψ ∘ σ` on `V(K)` and `lab₂ ∘ ψ = lab` on `E(G̃₁)`. -/
theorem of_iso_deleteDangling (hc : IsChainLabel G₁ K σ lab)
    (ψ : G₁.deleteDangling.Iso G₂.deleteDangling) {σ₂ : α₀ → α₂} {lab₂ : β₂ → β₀}
    (hσ : ∀ a ∈ V(K), ∀ (ha : σ a ∈ V(G₁.deleteDangling)),
      σ₂ a = (ψ.vertexEquiv ⟨σ a, ha⟩).val)
    (hlab : ∀ f (hf : f ∈ E(G₁.deleteDangling)), lab₂ (ψ.edgeEquiv ⟨f, hf⟩).val = lab f) :
    IsChainLabel G₂ K σ₂ lab₂ := by
  -- every edge of `G̃₂` is the image of an edge of `G̃₁`
  have hE : ∀ f₂ ∈ E(G₂.deleteDangling), ∃ f, (ψ.edgeEquiv f : β₂) = f₂ :=
    fun f₂ hf₂ ↦ ⟨ψ.edgeEquiv.symm ⟨f₂, hf₂⟩, by simp⟩
  have hlab' : ∀ f : E(G₁.deleteDangling), lab₂ (ψ.edgeEquiv f) = lab f := fun f ↦ hlab f f.prop
  have hVσ : ∀ a ∈ V(K), σ a ∈ V(G₁.deleteDangling) := fun a ha ↦ (hc.bijOn.mapsTo ha).1
  have hσ' : ∀ a (ha : a ∈ V(K)), σ₂ a = (ψ.vertexEquiv ⟨σ a, hVσ a ha⟩).val :=
    fun a ha ↦ hσ a ha _
  refine ⟨fun f₂ hf₂ ↦ ?_, fun f₂ g₂ hfg ↦ ?_, fun f₂ hf₂ g₂ hg₂ h ↦ ?_,
    ⟨fun a ha ↦ ?_, fun a ha b hb hab ↦ ?_, fun y hy ↦ ?_⟩, fun e he a ha ↦ ?_⟩
  · obtain ⟨f, rfl⟩ := hE f₂ hf₂
    rw [hlab']
    exact hc.mem f f.prop
  · obtain ⟨x, -, hf, hg⟩ := id hfg
    obtain ⟨f, rfl⟩ := hE f₂ hf.edge_mem
    obtain ⟨g, rfl⟩ := hE g₂ hg.edge_mem
    rw [hlab', hlab']
    exact hc.step f g ((ψ.chainStep_edgeEquiv_iff f g).mp hfg)
  · obtain ⟨f, rfl⟩ := hE f₂ hf₂
    obtain ⟨g, rfl⟩ := hE g₂ hg₂
    rw [hlab', hlab'] at h
    exact (ψ.eqvGen_chainStep_edgeEquiv_iff f g).mpr (hc.conn f f.prop g g.prop h)
  · rw [hσ' a ha]
    exact (ψ.vertexEquiv_mem_essentialVertices_iff _).mpr (hc.bijOn.mapsTo ha)
  · rw [hσ' a ha, hσ' b hb] at hab
    exact hc.bijOn.injOn ha hb (congrArg Subtype.val (ψ.vertexEquiv.injective (Subtype.ext hab)))
  · obtain ⟨x, rfl⟩ : ∃ x, (ψ.vertexEquiv x : α₂) = y :=
      ⟨ψ.vertexEquiv.symm ⟨y, hy.1⟩, by simp⟩
    obtain ⟨a, ha, hax⟩ :=
      hc.bijOn.surjOn ((ψ.vertexEquiv_mem_essentialVertices_iff x).mp hy)
    refine ⟨a, ha, ?_⟩
    rw [hσ' a ha]
    congr 2
    exact Subtype.ext hax
  · -- the class of `e` in `G̃₂` is the image of its class in `G̃₁`
    rw [← hc.mult e he a ha, hσ' a ha]
    rcases isEmpty_or_nonempty β₂ with hβ | hβ
    · have h₁ : {f | f ∈ E(G₁.deleteDangling) ∧ lab f = e} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun f hf ↦ isEmptyElim (ψ.edgeEquiv ⟨f, hf.1⟩).val
      rw [h₁, Set.eq_empty_of_isEmpty {f | f ∈ E(G₂.deleteDangling) ∧ lab₂ f = e},
        finsum_mem_empty, finsum_mem_empty]
    classical
    set F : β₁ → β₂ := fun f ↦ if hf : f ∈ E(G₁.deleteDangling) then ψ.edgeEquiv ⟨f, hf⟩
      else Classical.arbitrary β₂ with hF
    have hFf : ∀ f (hf : f ∈ E(G₁.deleteDangling)), F f = ψ.edgeEquiv ⟨f, hf⟩ := fun f hf ↦ by
      simp only [hF, hf, ↓reduceDIte]
    symm
    refine finsum_mem_eq_of_bijOn F ⟨fun f hf ↦ ?_, fun f hf g hg hfg ↦ ?_, fun f₂ hf₂ ↦ ?_⟩
      fun f hf ↦ ?_
    · rw [hFf f hf.1]
      exact ⟨(ψ.edgeEquiv _).prop, (hlab f hf.1).trans hf.2⟩
    · rw [hFf f hf.1, hFf g hg.1] at hfg
      exact congrArg Subtype.val (ψ.edgeEquiv.injective (Subtype.ext hfg))
    · obtain ⟨f, rfl⟩ := hE f₂ hf₂.1
      exact ⟨f, ⟨f.prop, (hlab' f).symm.trans hf₂.2⟩, hFf f f.prop⟩
    · rw [hFf f hf.1]
      exact (ψ.incMult_edgeEquiv ⟨f, hf.1⟩ ⟨σ a, hVσ a ha⟩).symm

/-- DV19, §1.3. Along an isomorphism `ψ : G̃₁ ≅ G̃₂` of the cores, a certificate `(σ, lab)` for
`G₁` gives a certificate `(σ₂, lab₂)` for `G₂` with `σ₂ = ψ ∘ σ` and `lab₂ ∘ ψ = lab`. The types
`α₂` and `β₀` must be inhabited, for the values off `V(G̃₁)` and `E(G̃₂)`: for the empty graphs
`G₁ = K = ⊥` on `Unit` and `G₂ = ⊥` on `Empty` there is no map `Unit → Empty` (the last example
below). -/
theorem exists_of_iso_deleteDangling [Nonempty α₂] [Nonempty β₀] (hc : IsChainLabel G₁ K σ lab)
    (ψ : G₁.deleteDangling.Iso G₂.deleteDangling) :
    ∃ (σ₂ : α₀ → α₂) (lab₂ : β₂ → β₀), IsChainLabel G₂ K σ₂ lab₂ ∧
      (∀ a (ha : σ a ∈ V(G₁.deleteDangling)), σ₂ a = (ψ.vertexEquiv ⟨σ a, ha⟩).val) ∧
      (∀ f (hf : f ∈ E(G₁.deleteDangling)), lab₂ (ψ.edgeEquiv ⟨f, hf⟩).val = lab f) := by
  classical
  set σ₂ : α₀ → α₂ := fun a ↦ if ha : σ a ∈ V(G₁.deleteDangling) then
    (ψ.vertexEquiv ⟨σ a, ha⟩).val else Classical.arbitrary α₂ with hσ₂
  set lab₂ : β₂ → β₀ := fun f ↦ if hf : f ∈ E(G₂.deleteDangling) then
    lab (ψ.edgeEquiv.symm ⟨f, hf⟩).val else Classical.arbitrary β₀ with hlab₂
  have hσ : ∀ a (ha : σ a ∈ V(G₁.deleteDangling)), σ₂ a = (ψ.vertexEquiv ⟨σ a, ha⟩).val :=
    fun a ha ↦ by simp only [hσ₂, ha, ↓reduceDIte]
  have hlab : ∀ f (hf : f ∈ E(G₁.deleteDangling)), lab₂ (ψ.edgeEquiv ⟨f, hf⟩).val = lab f :=
    fun f hf ↦ by simp [hlab₂]
  exact ⟨σ₂, lab₂, hc.of_iso_deleteDangling ψ (fun a _ ha ↦ hσ a ha) hlab, hσ, hlab⟩

end IsChainLabel

/-! ### No digons -/

variable {α β α₀ β₀ : Type*} {G : Graph α β} {K : Graph α₀ β₀} {σ : α₀ → α} {lab : β → β₀}

/-- `G.addDigons ∅` has the core of `G`, by `Sum.inl` on vertices and edges: the isomorphism is
`(isoAddDigonsEmpty G̃).trans (Iso.ofEq (deleteDangling_addDigons hG hg _).symm)`. -/
theorem exists_iso_deleteDangling_addDigons_empty [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hG : G.Connected) (hg : 1 ≤ G.genus) :
    ∃ ψ : G.deleteDangling.Iso (G.addDigons ∅).deleteDangling,
      (∀ x, (ψ.vertexEquiv x : α ⊕ α) = .inl x) ∧
        ∀ e, (ψ.edgeEquiv e : β ⊕ α × Bool) = .inl e :=
  ⟨(isoAddDigonsEmpty _).trans
    (Iso.ofEq (deleteDangling_addDigons hG hg (Set.empty_subset _)).symm),
    fun _ ↦ by rw [Iso.trans_vertexEquiv, Equiv.trans_apply, Iso.coe_ofEq_vertexEquiv,
      coe_isoAddDigonsEmpty_vertexEquiv],
    fun _ ↦ by rw [Iso.trans_edgeEquiv, Equiv.trans_apply, Iso.coe_ofEq_edgeEquiv,
      coe_isoAddDigonsEmpty_edgeEquiv]⟩

/-- DV19, §1.3. A certificate `(σ, lab)` for `G` is one for `G.addDigons ∅`, with the vertices
`Sum.inl (σ a)` and the labels `lab` on the old edges; the label `c₀` of the digon edges
`Sum.inr _` is never used, since with no marks there are none. -/
theorem IsChainLabel.addDigons_empty [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hG : G.Connected) (hg : 1 ≤ G.genus) (hc : IsChainLabel G K σ lab) (c₀ : β₀) :
    IsChainLabel (G.addDigons ∅) K (fun a ↦ .inl (σ a)) (Sum.elim lab fun _ ↦ c₀) := by
  obtain ⟨ψ, hψv, hψe⟩ := exists_iso_deleteDangling_addDigons_empty hG hg
  refine hc.of_iso_deleteDangling ψ (fun a _ ha ↦ (hψv ⟨σ a, ha⟩).symm) fun f hf ↦ ?_
  rw [hψe ⟨f, hf⟩]
  rfl

end DV19

/-! ### Sanity examples -/

section Examples

open Graph

/-- Degenerate: `Graph.Iso.ofEq rfl` on one vertex with a loop fixes the vertex. -/
example : ((Iso.ofEq (rfl : bouquet (0 : ℕ) ({0} : Set ℕ) = bouquet 0 {0})).vertexEquiv
    ⟨0, by simp⟩ : ℕ) = 0 :=
  rfl

/-- `Graph.Iso.ofEq` of the equality `0 ⇉ 1 = 1 ⇉ 0` of digons fixes the edge `1`. -/
example : ((Iso.ofEq (banana_comm (0 : ℕ) 1 ({0, 1} : Set ℕ))).edgeEquiv ⟨1, by simp⟩ : ℕ) =
    1 :=
  rfl

/-- Degenerate: on one vertex and no edges, `Graph.isoAddDigonsEmpty` sends `0` to `inl 0`. -/
example : ((isoAddDigonsEmpty (noEdge ({0} : Set ℕ) ℕ)).vertexEquiv ⟨0, rfl⟩ : ℕ ⊕ ℕ) =
    .inl 0 :=
  rfl

/-- On the digon `0 ⇉ 1`, `Graph.isoAddDigonsEmpty` sends the edge `1` to `inl 1`, and the
digon-with-no-marks has no new edge `inr _`. -/
example : ((isoAddDigonsEmpty (banana (0 : ℕ) 1 ({0, 1} : Set ℕ))).edgeEquiv ⟨1, by simp⟩ :
      ℕ ⊕ ℕ × Bool) = .inl 1 ∧
    Sum.inr (0, true) ∉ E((banana (0 : ℕ) 1 ({0, 1} : Set ℕ)).addDigons ∅) :=
  ⟨rfl, by simp⟩

/-- The hypotheses `[Nonempty α₂] [Nonempty β₀]` of
`DV19.IsChainLabel.exists_of_iso_deleteDangling` are needed: for the empty graphs `G₁ = K = ⊥`
on `Unit` and `G₂ = ⊥` on `Empty`, the identity is a certificate and `G̃₁ ≅ G̃₂`, but there is
no map `σ₂ : Unit → Empty`. -/
example : DV19.IsChainLabel (⊥ : Graph Unit Empty) (⊥ : Graph Unit Empty) id Empty.elim ∧
    Nonempty ((⊥ : Graph Unit Empty).deleteDangling.Iso (⊥ : Graph Empty Empty).deleteDangling) ∧
    IsEmpty (Unit → Empty) := by
  have hV : ∀ x, x ∉ V((⊥ : Graph Unit Empty).deleteDangling) := fun x hx ↦ by
    simpa using vertexSet_deleteDangling_subset hx
  have hess : DV19.essentialVertices (⊥ : Graph Unit Empty) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hV x hx.1
  have : IsEmpty V((⊥ : Graph Unit Empty).deleteDangling) := ⟨fun x ↦ hV x.val x.property⟩
  have : IsEmpty V((⊥ : Graph Empty Empty).deleteDangling) := ⟨fun x ↦ x.val.elim⟩
  have : IsEmpty E((⊥ : Graph Unit Empty).deleteDangling) := ⟨fun e ↦ e.val.elim⟩
  have : IsEmpty E((⊥ : Graph Empty Empty).deleteDangling) := ⟨fun e ↦ e.val.elim⟩
  refine ⟨⟨fun f ↦ f.elim, fun f ↦ f.elim, fun f ↦ f.elim, ?_, fun e ↦ e.elim⟩,
    ⟨Equiv.equivOfIsEmpty _ _, Equiv.equivOfIsEmpty _ _, fun e ↦ isEmptyElim e⟩,
    ⟨fun f ↦ (f ()).elim⟩⟩
  rw [vertexSet_bot, hess]
  exact Set.bijOn_empty _

end Examples
