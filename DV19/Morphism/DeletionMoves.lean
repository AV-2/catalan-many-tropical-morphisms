/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Morphism.Refinement

/-!
# The deletion of dangling fibres along the moves (DV19, Lemma 24)

DV19, §2.3: "It is straightforward to see that if `τ₁` and `τ₂` are equivalent under tropical
modification, then `τ̂₁` and `τ̂₂` are isomorphic." Here, move by move:

* the deletion is unique up to isomorphism (`DV19.TropicalMorphism.IsDanglingDeletion.isIso`),
  and a realization without dangling fibres is its own deletion
  (`DV19.TropicalMorphism.IsDanglingDeletion.isIso_of_noDangling`);
* an isomorphism carries the deletion to the deletion
  (`DV19.TropicalMorphism.IsIso.isIso_of_isDanglingDeletion`, by `Graph.Iso.mapSubgraph`);
* for a subdivision at `t`, the deletion is that of the old realization if the fibre of `t` is
  dangling, and its subdivision at `t` otherwise
  (`DV19.TropicalMorphism.IsSubdivision.isIso_or_isSubdivision_of_isDanglingDeletion`): the
  subdivided deletion is connected, of non-zero genus and closed in the new preimage, hence the
  one component of non-zero genus;
* so the deletions of the two sides of a move are isomorphic as tropical morphisms
  (`DV19.MorphismRealization.TropMove.isometric_of_isDanglingDeletion`).

Lemma 24 follows: a tropical modification `ψ` of `τ` whose model is a combinatorial type of
DT-morphisms is its own deletion, and is essential
(`DV19.DTMorphism.IsCombinatorialType.isEssential`), so Lemma 18
(`DV19.MorphismRealization.IsEssential.isometric_iff`) identifies it with the combinatorial type
of `τ`.

## Main statements

* `DV19.MorphismRealization.isIso_of_isCombinatorialType` (Lemma 24).
-/

@[expose] public section

open Graph

namespace DV19

namespace TropicalMorphism

variable {α β α' β' : Type} {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless]

/-- Two realizations on equal graphs, with the same maps, indices and target lengths, are
isomorphic (by the identities). -/
theorem isIso_of_eq {G₁ G₂ : Graph α β} {T₁ T₂ : Graph α' β'} [G₁.Loopless] [T₁.Loopless]
    [G₂.Loopless] [T₂.Loopless] {σ₁ : TropicalMorphism G₁ T₁} {σ₂ : TropicalMorphism G₂ T₂}
    (hG : G₁ = G₂) (hT : T₁ = T₂)
    (hv : ∀ A (h₁ : A ∈ V(G₁)) (h₂ : A ∈ V(G₂)),
      (σ₁.vertexMap ⟨A, h₁⟩).val = (σ₂.vertexMap ⟨A, h₂⟩).val ∧
        σ₁.vertexIndex ⟨A, h₁⟩ = σ₂.vertexIndex ⟨A, h₂⟩)
    (he : ∀ e (h₁ : e ∈ E(G₁)) (h₂ : e ∈ E(G₂)),
      (σ₁.edgeMap ⟨e, h₁⟩).val = (σ₂.edgeMap ⟨e, h₂⟩).val ∧
        σ₁.edgeIndex ⟨e, h₁⟩ = σ₂.edgeIndex ⟨e, h₂⟩)
    (hℓ : ∀ t ∈ E(T₁), σ₁.targetLength t = σ₂.targetLength t) : σ₁.IsIso σ₂ := by
  subst hG hT
  refine ⟨⟨Iso.refl _, Iso.refl _, fun A ↦ ?_, fun e ↦ ?_, fun A ↦ ?_, fun e ↦ ?_⟩, fun t ↦ ?_⟩
  · simp only [Iso.refl_vertexEquiv, Equiv.refl_apply]
    exact Subtype.ext (hv A.val A.prop A.prop).1
  · simp only [Iso.refl_edgeEquiv, Equiv.refl_apply]
    exact Subtype.ext (he e.val e.prop e.prop).1
  · simp only [Iso.refl_vertexEquiv, Equiv.refl_apply]
    exact (hv A.val A.prop A.prop).2.symm
  · simp only [Iso.refl_edgeEquiv, Equiv.refl_apply]
    exact (he e.val e.prop e.prop).2.symm
  · simp only [Iso.refl_edgeEquiv, Equiv.refl_apply]
    exact (hℓ t.val t.prop).symm

/-- DV19, §2.3: the deletion of dangling fibres is unique, up to isomorphism (the identities):
its target is `Ĝ'`, and its source is the one component of non-zero genus of `τ⁻¹(Ĝ')`. -/
theorem IsDanglingDeletion.isIso {Ĝ₁ Ĝ₂ : Graph α β} {Ĝ₁' Ĝ₂' : Graph α' β'} [Ĝ₁.Loopless]
    [Ĝ₁'.Loopless] [Ĝ₂.Loopless] [Ĝ₂'.Loopless] {σ₁ : TropicalMorphism Ĝ₁ Ĝ₁'}
    {σ₂ : TropicalMorphism Ĝ₂ Ĝ₂'} {τ : TropicalMorphism G T} (h₁ : σ₁.IsDanglingDeletion τ)
    (h₂ : σ₂.IsDanglingDeletion τ) [Finite V(G)] [Finite E(G)] (hG : G.Connected) :
    σ₁.IsIso σ₂ := by
  have hT : Ĝ₁' = Ĝ₂' := h₁.target_eq.trans h₂.target_eq.symm
  obtain ⟨K, -, hK⟩ := τ.existsUnique_genus_ne_zero hG (h₁.one_le_genus hG)
  have hG₁ := hK Ĝ₁ ⟨h₁.target_eq ▸ h₁.isConnectedComponentOf, h₁.genus_ne_zero⟩
  have hG₂ := hK Ĝ₂ ⟨h₂.target_eq ▸ h₂.isConnectedComponentOf, h₂.genus_ne_zero⟩
  have hle : Ĝ₁ ≤ G := h₁.isConnectedComponentOf.le.trans (by
    unfold DTMorphism.preimage
    exact (induce_le fun A hA ↦ by obtain ⟨h, -⟩ := hA; exact h).trans restrict_le)
  have hle' : Ĝ₁' ≤ T := by
    rw [h₁.target_eq]
    exact DTMorphism.nonDanglingTarget_le
  refine isIso_of_eq (hG₁.trans hG₂.symm) hT (fun A hA₁ hA₂ ↦ ?_) (fun e he₁ he₂ ↦ ?_)
    (fun t ht ↦ ?_)
  · have hA := hle.vertexSet_mono hA₁
    exact ⟨(h₁.vertexMap_eq A hA₁ hA).trans (h₂.vertexMap_eq A hA₂ hA).symm,
      (h₁.vertexIndex_eq A hA₁ hA).trans (h₂.vertexIndex_eq A hA₂ hA).symm⟩
  · have he := hle.edgeSet_mono he₁
    exact ⟨(h₁.edgeMap_eq e he₁ he).trans (h₂.edgeMap_eq e he₂ he).symm,
      (h₁.edgeIndex_eq e he₁ he).trans (h₂.edgeIndex_eq e he₂ he).symm⟩
  · exact (h₁.targetLength_eq t ht).trans (h₂.targetLength_eq t (hT ▸ ht)).symm

/-- Without dangling fibres, a finite connected source of genus at least 1, every vertex of the
target is an end of an edge with a non-dangling fibre, and the target is all of `Ĝ'`. -/
theorem nonDanglingTarget_eq_of_noDangling {τ : TropicalMorphism G T} [Finite V(G)]
    [Finite E(G)] (hG : G.Connected) (hV : ∀ v, ¬ τ.IsDanglingVertexFibre v)
    (hE : ∀ s, ¬ τ.IsDanglingEdgeFibre s) : τ.nonDanglingTarget = T := by
  have hnde : ∀ s : E(T), s.val ∈ τ.nonDanglingEdges := fun s ↦ ⟨s.prop, hE s⟩
  refine le_antisymm DTMorphism.nonDanglingTarget_le ⟨fun v hv ↦ ?_, fun s x y h ↦ ?_⟩
  · obtain ⟨A, hAv, hA⟩ := (DTMorphism.not_isDanglingVertexFibre_iff _ ⟨v, hv⟩).mp (hV ⟨v, hv⟩)
    rw [vertexSet_deleteDangling] at hA
    have h2 := two_le_degree_of_not_isDanglingVertex hG hA.1 hA.2
    obtain ⟨e, he⟩ := G.exists_inc_of_degree_ne_zero (x := A.val) (by omega)
    have hinc := τ.map_inc (e := ⟨e, he.edge_mem⟩) (x := A) he
    rw [hAv] at hinc
    exact ⟨_, hnde _, hinc⟩
  · simp only [DTMorphism.nonDanglingTarget, induce_isLink, restrict_isLink, Set.mem_ofPred_eq]
    exact ⟨⟨hnde ⟨s, h.edge_mem⟩, h⟩, ⟨s, hnde ⟨s, h.edge_mem⟩, h.inc_left⟩,
      ⟨s, hnde ⟨s, h.edge_mem⟩, h.inc_right⟩⟩

/-- The preimage of the whole target is the whole source. -/
theorem preimage_eq_self (τ : TropicalMorphism G T) : τ.preimage T = G := by
  have hle : τ.preimage T ≤ G := by
    unfold DTMorphism.preimage
    exact (induce_le fun A hA ↦ by obtain ⟨h, -⟩ := hA; exact h).trans restrict_le
  refine le_antisymm hle ⟨fun A hA ↦ ⟨hA, (τ.vertexMap ⟨A, hA⟩).prop⟩, fun e x y h ↦ ?_⟩
  · simp only [DTMorphism.preimage, induce_isLink, restrict_isLink, Set.mem_ofPred_eq]
    exact ⟨⟨⟨h.edge_mem, (τ.edgeMap ⟨e, h.edge_mem⟩).prop⟩, h⟩,
      ⟨h.left_mem, (τ.vertexMap ⟨x, h.left_mem⟩).prop⟩,
      ⟨h.right_mem, (τ.vertexMap ⟨y, h.right_mem⟩).prop⟩⟩

/-- DV19, §2.3: a realization without dangling fibres, with a finite connected source of genus at
least 1, is its own deletion of dangling fibres. -/
theorem IsDanglingDeletion.isIso_of_noDangling {Ĝ : Graph α β} {Ĝ' : Graph α' β'} [Ĝ.Loopless]
    [Ĝ'.Loopless] {σ : TropicalMorphism Ĝ Ĝ'} {τ : TropicalMorphism G T}
    (h : σ.IsDanglingDeletion τ) [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    (hV : ∀ v, ¬ τ.IsDanglingVertexFibre v) (hE : ∀ s, ¬ τ.IsDanglingEdgeFibre s) :
    σ.IsIso τ := by
  have hT : Ĝ' = T := h.target_eq.trans (nonDanglingTarget_eq_of_noDangling hG hV hE)
  have hc := h.isConnectedComponentOf
  rw [hT, preimage_eq_self] at hc
  have hĜ : Ĝ = G := Connected.ext_of_isClosedSubgraph hc.isClosedSubgraph hc.nonempty hG
  refine isIso_of_eq hĜ hT (fun A h₁ h₂ ↦ ⟨h.vertexMap_eq A h₁ h₂, h.vertexIndex_eq A h₁ h₂⟩)
    (fun e h₁ h₂ ↦ ⟨h.edgeMap_eq e h₁ h₂, h.edgeIndex_eq e h₁ h₂⟩) h.targetLength_eq

/-- The links of `Ĝ'`: the links of `T` by edges with non-dangling fibres. -/
theorem nonDanglingTarget_isLink' {α₀ β₀ α₀' β₀' : Type} {G₀ : Graph α₀ β₀} {T₀ : Graph α₀' β₀'}
    [G₀.Loopless] [T₀.Loopless] (φ : TropicalMorphism G₀ T₀) {f : β₀'} {a b : α₀'} :
    φ.nonDanglingTarget.IsLink f a b ↔ f ∈ φ.nonDanglingEdges ∧ T₀.IsLink f a b := by
  simp only [DTMorphism.nonDanglingTarget, induce_isLink, restrict_isLink, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ⟨f, h.1, h.2.inc_left⟩, ⟨f, h.1, h.2.inc_right⟩⟩⟩

/-- DV19, §2.3 ("tropical modification identifies `τ` with `τd`"), for one subdivision `σ` of `τ`
at `t`: the deletion of dangling fibres of `σ` is that of `τ` (if the fibre of `t` is dangling),
or its subdivision at `t`. -/
theorem IsSubdivision.isIso_or_isSubdivision_of_isDanglingDeletion {G' : Graph α β}
    {T' : Graph α' β'} [G'.Loopless] [T'.Loopless] {σ : TropicalMorphism G' T'}
    {τ : TropicalMorphism G T} (h : σ.IsSubdivision τ) [Finite V(G)] [Finite E(G)]
    [Finite E(T)] (hG : G.Connected) (hg : 1 ≤ G.genus) {Ĝ Ĥ : Graph α β} {Ĝ' Ĥ' : Graph α' β'}
    [Ĝ.Loopless] [Ĝ'.Loopless] [Ĥ.Loopless] [Ĥ'.Loopless] {τd : TropicalMorphism Ĝ Ĝ'}
    {σd : TropicalMorphism Ĥ Ĥ'} (hτ : τd.IsDanglingDeletion τ) (hσ : σd.IsDanglingDeletion σ) :
    τd.IsIso σd ∨ σd.IsSubdivision τd := by
  classical
  obtain ⟨t, u, w, c, t₁, t₂, cV, e₁, e₂, htl, hc, ht₁, ht₂, h12, hVT, hLT, hℓ, hsum, hF⟩ := h
  set F : Set β := {e | ∃ he : e ∈ E(G), τ.edgeMap ⟨e, he⟩ = t} with hFdef
  obtain ⟨hinjc, hdc, hi1, hi2, hd1, hd2, hd12, hVG, hLG, hvm, hem, hnew⟩ := hF
  obtain ⟨D, rfl, rfl, rfl, hG'⟩ :=
    exists_subdivisionData hFdef htl hinjc hdc hi1 hi2 hd1 hd2 hd12 hVG hLG
  have hFfin : F.Finite := (Set.toFinite E(G)).subset fun e ⟨he, _⟩ ↦ he
  have : Finite V(G') := (hG' ▸ D.finite_vertexSet_graph (Set.toFinite _) hFfin F).to_subtype
  have : Finite E(G') := (hG' ▸ D.finite_edgeSet_graph (Set.toFinite _) hFfin F).to_subtype
  have hGc' : G'.Connected := hG' ▸ (D.connected_graph_iff hFfin subset_rfl).mpr hG
  have hg' : 1 ≤ G'.genus := by
    rw [hG', D.genus_graph hFfin subset_rfl]
    exact hg
  -- the core of `G'`
  have hcV : ∀ {a}, a ∈ V(G) → (a ∈ V(G'.deleteDangling) ↔ a ∈ V(G.deleteDangling)) :=
    fun ha ↦ hG' ▸ D.mem_vertexSet_deleteDangling_graph_iff hFfin hG hg subset_rfl ha
  have hcE : ∀ {f}, f ∈ E(G) → f ∉ F → (f ∈ E(G'.deleteDangling) ↔ f ∈ E(G.deleteDangling)) :=
    fun hf hfF ↦ hG' ▸ D.mem_edgeSet_deleteDangling_graph_iff hFfin hG hg subset_rfl hf hfF
  have hc₁ : ∀ {e}, e ∈ F → (D.e₁ e ∈ E(G'.deleteDangling) ↔ e ∈ E(G.deleteDangling)) :=
    fun he ↦ hG' ▸ D.e₁_mem_edgeSet_deleteDangling_graph_iff hFfin hG hg subset_rfl he
  have hc₂ : ∀ {e}, e ∈ F → (D.e₂ e ∈ E(G'.deleteDangling) ↔ e ∈ E(G.deleteDangling)) :=
    fun he ↦ hG' ▸ D.e₂_mem_edgeSet_deleteDangling_graph_iff hFfin hG hg subset_rfl he
  -- vertices and edges of `G'`
  have hmV : ∀ {a}, a ∈ V(G) → a ∈ V(G') := fun ha ↦ hVG ▸ .inl ha
  have hmC : ∀ {e}, e ∈ F → D.cV e ∈ V(G') := fun he ↦ hVG ▸ .inr ⟨_, he, rfl⟩
  have hm₁ : ∀ {e}, e ∈ F → D.e₁ e ∈ E(G') := fun he ↦ hG' ▸
    D.mem_edgeSet_graph_of_newLink (S := F) (a := D.xE _) (b := D.cV _) ⟨_, he, he, .inl ⟨rfl, rfl⟩⟩
  have hm₂ : ∀ {e}, e ∈ F → D.e₂ e ∈ E(G') := fun he ↦ hG' ▸
    D.mem_edgeSet_graph_of_newLink (S := F) (a := D.cV _) (b := D.yE _) ⟨_, he, he, .inr ⟨rfl, rfl⟩⟩
  have hmE : ∀ {f}, f ∈ E(G) → f ∉ F → f ∈ E(G') := fun hf hfF ↦ by
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet hf
    exact ((hLG _ a b).mpr (.inl ⟨hab, hfF⟩)).edge_mem
  have hnF : ∀ {f}, f ∈ F → f ∉ E(G') := fun hfF hf ↦ by
    rw [hG'] at hf
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet hf
    rcases hab with ⟨-, h⟩ | h
    · exact h hfF
    · exact h.notMem hfF.1
  have hE' : ∀ {f}, f ∈ E(G') →
      (f ∈ E(G) ∧ f ∉ F) ∨ (∃ e ∈ F, D.e₁ e = f) ∨ ∃ e ∈ F, D.e₂ e = f := fun hf ↦ by
    rcases D.edgeSet_graph_subset F (hG' ▸ hf) with (h | h) | h
    · exact .inl ⟨h, fun hF ↦ hnF hF hf⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  have hnewC : ∀ {e} (he : e ∈ F), (σ.vertexMap ⟨_, hmC he⟩).val = c := fun he ↦
    (hnew ⟨_, he.1⟩ he.2 (hmC he) (hm₁ he) (hm₂ he)).1
  have hnew₁ : ∀ {e} (he : e ∈ F), (σ.edgeMap ⟨_, hm₁ he⟩).val = t₁ := fun he ↦
    (hnew ⟨_, he.1⟩ he.2 (hmC he) (hm₁ he) (hm₂ he)).2.1
  have hnew₂ : ∀ {e} (he : e ∈ F), (σ.edgeMap ⟨_, hm₂ he⟩).val = t₂ := fun he ↦
    (hnew ⟨_, he.1⟩ he.2 (hmC he) (hm₁ he) (hm₂ he)).2.2.1
  -- the edges of `T'`
  have hET := DV19.IsSubdivision.edgeSet_eq_insert hLT
  have htT' : t.val ∉ E(T') := by
    rw [hET]
    rintro (h | h | ⟨-, h⟩)
    · exact ht₁ (h ▸ t.prop)
    · exact ht₂ (h ▸ t.prop)
    · exact h rfl
  -- an old edge of `G'` maps where it did
  have hold : ∀ (f : E(G')) (hf : f.val ∈ E(G)), (σ.edgeMap f).val = (τ.edgeMap ⟨_, hf⟩).val :=
    fun f hf ↦ (hem f.val hf f.prop).1
  -- the edges with non-dangling fibres
  have hN1 : ∀ s ∈ E(T), s ≠ t.val → (s ∈ σ.nonDanglingEdges ↔ s ∈ τ.nonDanglingEdges) := by
    intro s hs hst
    have hsT' : s ∈ E(T') := by
      rw [hET]
      exact .inr (.inr ⟨hs, hst⟩)
    constructor
    · rintro ⟨hs', hnd⟩
      obtain ⟨e, hes, heK⟩ := (DTMorphism.not_isDanglingEdgeFibre_iff _ _).mp hnd
      have hes' : (σ.edgeMap e).val = s := congrArg Subtype.val hes
      rcases hE' e.prop with ⟨heG, heF⟩ | ⟨e', he'F, he'⟩ | ⟨e', he'F, he'⟩
      · refine ⟨hs, (DTMorphism.not_isDanglingEdgeFibre_iff _ _).mpr
          ⟨⟨e.val, heG⟩, Subtype.ext ((hold e heG).symm.trans hes'), (hcE heG heF).mp heK⟩⟩
      · exfalso
        have : e = ⟨_, hm₁ he'F⟩ := Subtype.ext he'.symm
        subst this
        exact ht₁ ((hnew₁ he'F).symm.trans hes' ▸ hs)
      · exfalso
        have : e = ⟨_, hm₂ he'F⟩ := Subtype.ext he'.symm
        subst this
        exact ht₂ ((hnew₂ he'F).symm.trans hes' ▸ hs)
    · rintro ⟨hs', hnd⟩
      obtain ⟨e, hes, heK⟩ := (DTMorphism.not_isDanglingEdgeFibre_iff _ _).mp hnd
      have heF : e.val ∉ F := by
        rintro ⟨he, h⟩
        exact hst ((congrArg Subtype.val hes).symm.trans (congrArg Subtype.val h))
      refine ⟨hsT', (DTMorphism.not_isDanglingEdgeFibre_iff _ _).mpr
        ⟨⟨e.val, hmE e.prop heF⟩, Subtype.ext ((hold ⟨_, hmE e.prop heF⟩ e.prop).trans
          (congrArg Subtype.val hes)), (hcE e.prop heF).mpr heK⟩⟩
  have ht₁T' : t₁ ∈ E(T') := (DV19.IsSubdivision.isLink_e₁ hLT).edge_mem
  have ht₂T' : t₂ ∈ E(T') := (DV19.IsSubdivision.isLink_e₂ hLT).edge_mem
  -- an edge of `G'` above `t₁` (`t₂`) is the first (second) half of an edge above `t`
  have hover : ∀ (e : E(G')) (i : β'), (σ.edgeMap e).val = i → (i = t₁ ∨ i = t₂) →
      ∃ e' ∈ F, (i = t₁ ∧ e.val = D.e₁ e') ∨ (i = t₂ ∧ e.val = D.e₂ e') := by
    intro e i hei hi
    rcases hE' e.prop with ⟨heG, -⟩ | ⟨e', he'F, he'⟩ | ⟨e', he'F, he'⟩
    · exfalso
      have h1 := (hold e heG).symm.trans hei
      rcases hi with rfl | rfl
      · exact ht₁ (h1 ▸ (τ.edgeMap _).prop)
      · exact ht₂ (h1 ▸ (τ.edgeMap _).prop)
    · have : e = ⟨_, hm₁ he'F⟩ := Subtype.ext he'.symm
      subst this
      have h1 := (hnew₁ he'F).symm.trans hei
      rcases hi with rfl | rfl
      · exact ⟨e', he'F, .inl ⟨rfl, rfl⟩⟩
      · exact absurd h1 h12
    · have : e = ⟨_, hm₂ he'F⟩ := Subtype.ext he'.symm
      subst this
      have h1 := (hnew₂ he'F).symm.trans hei
      rcases hi with rfl | rfl
      · exact absurd h1.symm h12
      · exact ⟨e', he'F, .inr ⟨rfl, rfl⟩⟩
  have hN2 : ∀ i, (i = t₁ ∨ i = t₂) → (i ∈ σ.nonDanglingEdges ↔ t.val ∈ τ.nonDanglingEdges) := by
    intro i hi
    constructor
    · rintro ⟨hi', hnd⟩
      obtain ⟨e, hes, heK⟩ := (DTMorphism.not_isDanglingEdgeFibre_iff _ _).mp hnd
      obtain ⟨e', he'F, (⟨-, he⟩ | ⟨-, he⟩)⟩ := hover e i (congrArg Subtype.val hes) hi
      · rw [he] at heK
        exact ⟨t.prop, (DTMorphism.not_isDanglingEdgeFibre_iff _ _).mpr
          ⟨⟨e', he'F.1⟩, he'F.2, (hc₁ he'F).mp heK⟩⟩
      · rw [he] at heK
        exact ⟨t.prop, (DTMorphism.not_isDanglingEdgeFibre_iff _ _).mpr
          ⟨⟨e', he'F.1⟩, he'F.2, (hc₂ he'F).mp heK⟩⟩
    · rintro ⟨htE, hnd⟩
      obtain ⟨e, het, heK⟩ := (DTMorphism.not_isDanglingEdgeFibre_iff _ _).mp hnd
      have heF : e.val ∈ F := ⟨e.prop, het⟩
      rcases hi with rfl | rfl
      · exact ⟨ht₁T', (DTMorphism.not_isDanglingEdgeFibre_iff _ _).mpr
          ⟨⟨_, hm₁ heF⟩, Subtype.ext (hnew₁ heF), (hc₁ heF).mpr heK⟩⟩
      · exact ⟨ht₂T', (DTMorphism.not_isDanglingEdgeFibre_iff _ _).mpr
          ⟨⟨_, hm₂ heF⟩, Subtype.ext (hnew₂ heF), (hc₂ heF).mpr heK⟩⟩
  have hNE : ∀ s, s ∈ σ.nonDanglingEdges → s ∈ E(T') := fun s hs ↦ hs.1
  have hĜG : Ĝ ≤ G := hτ.isConnectedComponentOf.le.trans (by
    unfold DTMorphism.preimage
    exact (induce_le fun A hA ↦ by obtain ⟨h, -⟩ := hA; exact h).trans restrict_le)
  have hĤG : Ĥ ≤ G' := hσ.isConnectedComponentOf.le.trans (by
    unfold DTMorphism.preimage
    exact (induce_le fun A hA ↦ by obtain ⟨h, -⟩ := hA; exact h).trans restrict_le)
  by_cases htN : t.val ∈ τ.nonDanglingEdges
  swap
  · /- Case A: the fibre of `t` is dangling, and nothing changes. -/
    left
    have hNeq : σ.nonDanglingEdges = τ.nonDanglingEdges := by
      ext s
      constructor
      · intro hs
        have hs' : s ∈ insert t₁ (insert t₂ (E(T) \ {t.val})) := hET ▸ hNE s hs
        rcases hs' with rfl | rfl | ⟨hsT, hst⟩
        · exact absurd ((hN2 _ (.inl rfl)).mp hs) htN
        · exact absurd ((hN2 _ (.inr rfl)).mp hs) htN
        · exact (hN1 s hsT hst).mp hs
      · intro hs
        exact (hN1 s hs.1 fun h ↦ htN (h ▸ hs)).mpr hs
    have hNsub : ∀ s ∈ τ.nonDanglingEdges, s ∈ E(T) ∧ s ≠ t.val := fun s hs ↦
      ⟨hs.1, fun h ↦ htN (h ▸ hs)⟩
    have hTeq : σ.nonDanglingTarget = τ.nonDanglingTarget := by
      unfold DTMorphism.nonDanglingTarget
      rw [hNeq]
      have hX : ∀ v, (∃ s ∈ τ.nonDanglingEdges, T'.Inc s v) ↔
          ∃ s ∈ τ.nonDanglingEdges, T.Inc s v := fun v ↦ exists_congr fun s ↦
        and_congr_right fun hs ↦
          DV19.IsSubdivision.inc_iff_of_mem ht₁ ht₂ hLT (hNsub s hs).1 (hNsub s hs).2
      refine Graph.ext (Set.ext hX) fun f a b ↦ ?_
      simp only [induce_isLink, restrict_isLink, Set.mem_ofPred_eq, hX]
      constructor
      · rintro ⟨⟨hf, hl⟩, ha, hb⟩
        exact ⟨⟨hf, (DV19.IsSubdivision.isLink_iff_of_mem ht₁ ht₂ hLT (hNsub f hf).1
          (hNsub f hf).2).mp hl⟩, ha, hb⟩
      · rintro ⟨⟨hf, hl⟩, ha, hb⟩
        exact ⟨⟨hf, (DV19.IsSubdivision.isLink_iff_of_mem ht₁ ht₂ hLT (hNsub f hf).1
          (hNsub f hf).2).mpr hl⟩, ha, hb⟩
    have hPeq : σ.preimage σ.nonDanglingTarget = τ.preimage τ.nonDanglingTarget := by
      rw [hTeq]
      have hVN : V(τ.nonDanglingTarget) ⊆ V(T) := DTMorphism.nonDanglingTarget_le.vertexSet_mono
      have hEN : E(τ.nonDanglingTarget) = τ.nonDanglingEdges :=
        DTMorphism.edgeSet_nonDanglingTarget
      have hX : ∀ A, (∃ hA : A ∈ V(G'), (σ.vertexMap ⟨A, hA⟩).val ∈ V(τ.nonDanglingTarget)) ↔
          ∃ hA : A ∈ V(G), (τ.vertexMap ⟨A, hA⟩).val ∈ V(τ.nonDanglingTarget) := by
        intro A
        constructor
        · rintro ⟨hA', hN'⟩
          rcases (hVG ▸ hA' : A ∈ V(G) ∪ D.cV '' F) with hA | ⟨e, heF, rfl⟩
          · exact ⟨hA, (hvm A hA hA').1 ▸ hN'⟩
          · exact absurd (hVN ((hnewC heF) ▸ hN')) hc
        · rintro ⟨hA, hN'⟩
          exact ⟨hmV hA, (hvm A hA (hmV hA)).1.symm ▸ hN'⟩
      have hS : ∀ f a b, ((∃ hf : f ∈ E(G'), (σ.edgeMap ⟨f, hf⟩).val ∈ E(τ.nonDanglingTarget)) ∧
          G'.IsLink f a b) ↔
          ((∃ hf : f ∈ E(G), (τ.edgeMap ⟨f, hf⟩).val ∈ E(τ.nonDanglingTarget)) ∧
            G.IsLink f a b) := by
        intro f a b
        rw [hEN]
        constructor
        · rintro ⟨⟨hf', hfN⟩, hl⟩
          rcases hE' hf' with ⟨hfG, hfF⟩ | ⟨e, heF, rfl⟩ | ⟨e, heF, rfl⟩
          · refine ⟨⟨hfG, (hold ⟨f, hf'⟩ hfG) ▸ hfN⟩, ?_⟩
            rcases (hLG f a b).mp hl with ⟨hl', -⟩ | ⟨e, heF, -, -, -, -, (⟨rfl, -⟩ | ⟨rfl, -⟩)⟩
            · exact hl'
            · exact absurd hfG (Set.disjoint_left.mp D.disjoint_e₁ ⟨e, heF, rfl⟩)
            · exact absurd hfG (Set.disjoint_left.mp D.disjoint_e₂ ⟨e, heF, rfl⟩)
          · exact absurd ((hnew₁ heF) ▸ hfN.1) ht₁
          · exact absurd ((hnew₂ heF) ▸ hfN.1) ht₂
        · rintro ⟨⟨hfG, hfN⟩, hl⟩
          have hfF : f ∉ F := fun ⟨_, h⟩ ↦ htN (by rw [← congrArg Subtype.val h]; exact hfN)
          exact ⟨⟨hmE hfG hfF, (hold ⟨f, hmE hfG hfF⟩ hfG).symm ▸ hfN⟩,
            (hLG f a b).mpr (.inl ⟨hl, hfF⟩)⟩
      exact Graph.ext (Set.ext hX) fun f a b ↦ and_congr (hS f a b) (and_congr (hX a) (hX b))
    have hĜĤ : Ĝ = Ĥ := by
      obtain ⟨K, -, hK⟩ := τ.existsUnique_genus_ne_zero hG hg
      have h1 := hK Ĝ ⟨by rw [← hτ.target_eq]; exact hτ.isConnectedComponentOf,
        hτ.genus_ne_zero⟩
      have h2 := hK Ĥ ⟨by rw [← hPeq, ← hσ.target_eq]; exact hσ.isConnectedComponentOf,
        hσ.genus_ne_zero⟩
      exact h1.trans h2.symm
    have hT' : Ĝ' = Ĥ' := hτ.target_eq.trans (hTeq.symm.trans hσ.target_eq.symm)
    refine isIso_of_eq hĜĤ hT' (fun A h₁ h₂ ↦ ?_) (fun e h₁ h₂ ↦ ?_) (fun s hs ↦ ?_)
    · have hA := hĜG.vertexSet_mono h₁
      have hA' := hĤG.vertexSet_mono h₂
      exact ⟨(hτ.vertexMap_eq A h₁ hA).trans ((hvm A hA hA').1.symm.trans
          (hσ.vertexMap_eq A h₂ hA').symm),
        (hτ.vertexIndex_eq A h₁ hA).trans ((hvm A hA hA').2.symm.trans
          (hσ.vertexIndex_eq A h₂ hA').symm)⟩
    · have he := hĜG.edgeSet_mono h₁
      have he' := hĤG.edgeSet_mono h₂
      exact ⟨(hτ.edgeMap_eq e h₁ he).trans ((hem e he he').1.symm.trans
          (hσ.edgeMap_eq e h₂ he').symm),
        (hτ.edgeIndex_eq e h₁ he).trans ((hem e he he').2.symm.trans
          (hσ.edgeIndex_eq e h₂ he').symm)⟩
    · have hsN : s ∈ τ.nonDanglingEdges := by
        rw [← DTMorphism.edgeSet_nonDanglingTarget, ← hτ.target_eq]
        exact hs
      exact (hτ.targetLength_eq s hs).trans ((hℓ s (hNsub s hsN).1 (hNsub s hsN).2).symm.trans
        (hσ.targetLength_eq s (hT' ▸ hs)).symm)
  · /- Case B: the fibre of `t` is not dangling, and the deletion of `σ` is that of `τ`
    subdivided at `t`. -/
    right
    have hl₁ : T'.IsLink t₁ u c := DV19.IsSubdivision.isLink_e₁ hLT
    have hl₂ : T'.IsLink t₂ c w := DV19.IsSubdivision.isLink_e₂ hLT
    -- the edges with non-dangling fibres in `σ`
    have hNσ : ∀ s, s ∈ σ.nonDanglingEdges ↔
        (s ∈ τ.nonDanglingEdges ∧ s ≠ t.val) ∨ s = t₁ ∨ s = t₂ := by
      intro s
      constructor
      · intro hs
        have hs' : s ∈ insert t₁ (insert t₂ (E(T) \ {t.val})) := hET ▸ hNE s hs
        rcases hs' with rfl | rfl | ⟨hsT, hst⟩
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
        · exact .inl ⟨(hN1 s hsT hst).mp hs, hst⟩
      · rintro (⟨hs, hst⟩ | rfl | rfl)
        · exact (hN1 s hs.1 hst).mpr hs
        · exact (hN2 _ (.inl rfl)).mpr htN
        · exact (hN2 _ (.inr rfl)).mpr htN
    -- the vertices of the two targets
    have hVσ : ∀ v, v ∈ V(σ.nonDanglingTarget) ↔ v = c ∨ v ∈ V(τ.nonDanglingTarget) := by
      intro v
      change (∃ s ∈ σ.nonDanglingEdges, T'.Inc s v) ↔ v = c ∨ ∃ s ∈ τ.nonDanglingEdges, T.Inc s v
      constructor
      · rintro ⟨s, hs, hsv⟩
        rcases (hNσ s).mp hs with ⟨hsN, hst⟩ | rfl | rfl
        · exact .inr ⟨s, hsN, (DV19.IsSubdivision.inc_iff_of_mem ht₁ ht₂ hLT hsN.1 hst).mp hsv⟩
        · rcases (DV19.IsSubdivision.inc_e₁_iff hLT).mp hsv with rfl | rfl
          · exact .inr ⟨t.val, htN, htl.inc_left⟩
          · exact .inl rfl
        · rcases (DV19.IsSubdivision.inc_e₂_iff hLT).mp hsv with rfl | rfl
          · exact .inl rfl
          · exact .inr ⟨t.val, htN, htl.inc_right⟩
      · rintro (rfl | ⟨s, hs, hsv⟩)
        · exact ⟨t₁, (hNσ t₁).mpr (.inr (.inl rfl)), hl₁.inc_right⟩
        · by_cases hst : s = t.val
          · subst hst
            rcases hsv.eq_or_eq_of_isLink htl with rfl | rfl
            · exact ⟨t₁, (hNσ t₁).mpr (.inr (.inl rfl)), hl₁.inc_left⟩
            · exact ⟨t₂, (hNσ t₂).mpr (.inr (.inr rfl)), hl₂.inc_right⟩
          · exact ⟨s, (hNσ s).mpr (.inl ⟨hs, hst⟩),
              (DV19.IsSubdivision.inc_iff_of_mem ht₁ ht₂ hLT hs.1 hst).mpr hsv⟩
    -- the ends of an edge above `t`: `xE e` above `u`, `yE e` above `w`
    have hcVG : ∀ e ∈ F, D.cV e ∉ V(G) := fun e he h ↦
      Set.disjoint_left.mp D.disjoint_cV ⟨e, he, rfl⟩ h
    have hlink₁ : ∀ e ∈ F, G'.IsLink (D.e₁ e) (D.xE e) (D.cV e) := fun e he ↦ by
      rw [hG']
      exact D.graph_isLink.mpr (.inr ⟨e, he, he, .inl ⟨rfl, rfl⟩⟩)
    have hlink₂ : ∀ e ∈ F, G'.IsLink (D.e₂ e) (D.cV e) (D.yE e) := fun e he ↦ by
      rw [hG']
      exact D.graph_isLink.mpr (.inr ⟨e, he, he, .inr ⟨rfl, rfl⟩⟩)
    have hxu : ∀ e (he : e ∈ F), (τ.vertexMap ⟨D.xE e, (D.isLink e he).left_mem⟩).val = u ∧
        (τ.vertexMap ⟨D.yE e, (D.isLink e he).right_mem⟩).val = w := by
      intro e he
      have hx : (τ.vertexMap ⟨D.xE e, (D.isLink e he).left_mem⟩).val = u := by
        rcases (hLG _ _ _).mp (hlink₁ e he) with ⟨h, -⟩ | ⟨e', he', x, y, -, ⟨hx, hxu⟩, h⟩
        · exact absurd h.edge_mem (Set.disjoint_left.mp D.disjoint_e₁ ⟨e, he, rfl⟩)
        · rcases h with ⟨h, hs⟩ | ⟨h, -⟩
          · obtain rfl := D.injOn_e₁ he he' h
            rcases Sym2.eq_iff.mp hs with ⟨rfl, -⟩ | ⟨-, h2⟩
            · exact hxu
            · exact absurd (h2 ▸ hx) (hcVG e he)
          · exact absurd ⟨e', he', h.symm⟩ (Set.disjoint_left.mp D.disjoint_e₁₂ ⟨e, he, rfl⟩)
      refine ⟨hx, ?_⟩
      have hT := τ.map_isLink (e := ⟨e, he.1⟩) (x := ⟨_, (D.isLink e he).left_mem⟩)
        (y := ⟨_, (D.isLink e he).right_mem⟩) (D.isLink e he)
      rw [he.2] at hT
      rcases htl.eq_and_eq_or_eq_and_eq hT with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact h2.symm
      · exact absurd (h2.trans hx).symm htl.ne
    have huN : u ∈ V(τ.nonDanglingTarget) := ⟨t.val, htN, htl.inc_left⟩
    have hwN : w ∈ V(τ.nonDanglingTarget) := ⟨t.val, htN, htl.inc_right⟩
    have hĜc : Ĝ ≤c τ.preimage τ.nonDanglingTarget := by
      rw [← hτ.target_eq]
      exact hτ.isConnectedComponentOf.isClosedSubgraph
    have : Finite V(Ĝ) := Finite.Set.subset _ hĜG.vertexSet_mono
    have : Finite E(Ĝ) := Finite.Set.subset _ hĜG.edgeSet_mono
    have hEN : ∀ {f} (hf : f ∈ E(G)), (τ.edgeMap ⟨f, hf⟩).val ∈ E(τ.nonDanglingTarget) ↔
        (τ.edgeMap ⟨f, hf⟩).val ∈ τ.nonDanglingEdges := fun _ ↦ by
      rw [DTMorphism.edgeSet_nonDanglingTarget]
    -- an edge above `t` with an end in `Ĝ` is an edge of `Ĝ`
    have hFĜ : ∀ e ∈ F, D.xE e ∈ V(Ĝ) ∨ D.yE e ∈ V(Ĝ) → e ∈ E(Ĝ) := by
      intro e he hxy
      have hP : (τ.preimage τ.nonDanglingTarget).IsLink e (D.xE e) (D.yE e) :=
        ⟨⟨⟨he.1, (hEN he.1).mpr (he.2 ▸ htN)⟩, D.isLink e he⟩,
          ⟨(D.isLink e he).left_mem, (hxu e he).1 ▸ huN⟩,
          ⟨(D.isLink e he).right_mem, (hxu e he).2 ▸ hwN⟩⟩
      rcases hxy with h | h
      · exact hĜc.closed hP.inc_left h
      · exact hĜc.closed hP.inc_right h
    have hincC : ∀ e ∈ F, ∀ f, G'.Inc f (D.cV e) → f = D.e₁ e ∨ f = D.e₂ e := by
      rintro e he f ⟨b, hb⟩
      rcases (hLG f _ b).mp hb with ⟨h, -⟩ | ⟨e', he', x, y, hxy, ⟨hx, -⟩, h⟩
      · exact absurd h.left_mem (hcVG e he)
      · rcases h with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
        · rcases Sym2.eq_iff.mp hs with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact absurd (h1 ▸ hx) (hcVG e he)
          · exact .inl (by rw [D.injOn_cV he he' h1])
        · rcases Sym2.eq_iff.mp hs with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact .inr (by rw [D.injOn_cV he he' h1])
          · exact absurd (h1 ▸ hxy.right_mem) (hcVG e he)
    -- the candidate: `Ĝ` with its edges above `t` subdivided
    set S := F ∩ E(Ĝ) with hS
    set D' := D.restrict hĜG with hD'
    have hSfin : S.Finite := hFfin.subset Set.inter_subset_left
    have hKc : (D'.graph S).Connected :=
      (D'.connected_graph_iff hSfin subset_rfl).mpr hτ.isConnectedComponentOf.connected
    have hKg : (D'.graph S).genus ≠ 0 := by
      rw [D'.genus_graph hSfin subset_rfl]
      exact hτ.genus_ne_zero
    have hVK : ∀ x, x ∈ V(D'.graph S) ↔ x ∈ V(Ĝ) ∨ ∃ e ∈ S, D.cV e = x := fun x ↦ by
      change x ∈ V(Ĝ) ∪ D.cV '' (S ∩ S) ↔ _
      rw [Set.inter_self]
      rfl
    have hoS : ∀ {f}, f ∈ E(Ĝ) → f ∉ S → f ∉ F := fun hf hfS hfF ↦ hfS ⟨hfF, hf⟩
    have hoσ : ∀ {f} (hf : f ∈ E(G)), f ∉ F → (τ.edgeMap ⟨f, hf⟩).val ∈ τ.nonDanglingEdges →
        ∃ hf' : f ∈ E(G'), (σ.edgeMap ⟨f, hf'⟩).val ∈ E(σ.nonDanglingTarget) := by
      intro f hf hfF hN
      refine ⟨hmE hf hfF, ?_⟩
      rw [DTMorphism.edgeSet_nonDanglingTarget, hold ⟨f, hmE hf hfF⟩ hf]
      exact (hNσ _).mpr (.inl ⟨hN, fun h ↦ hfF ⟨hf, Subtype.ext h⟩⟩)
    have hvσ : ∀ {x} (hx : x ∈ V(G)), (τ.vertexMap ⟨x, hx⟩).val ∈ V(τ.nonDanglingTarget) →
        ∃ hx' : x ∈ V(G'), (σ.vertexMap ⟨x, hx'⟩).val ∈ V(σ.nonDanglingTarget) := by
      intro x hx hN
      refine ⟨hmV hx, ?_⟩
      rw [(hvm x hx (hmV hx)).1]
      exact (hVσ _).mpr (.inr hN)
    have hcσ : ∀ {e} (he : e ∈ F),
        ∃ hx' : D.cV e ∈ V(G'), (σ.vertexMap ⟨D.cV e, hx'⟩).val ∈ V(σ.nonDanglingTarget) :=
      fun he ↦ ⟨hmC he, (hnewC he).symm ▸ (hVσ c).mpr (.inl rfl)⟩
    have hKP : D'.graph S ≤c σ.preimage σ.nonDanglingTarget := by
      refine IsClosedSubgraph.mk' ⟨fun x hx ↦ ?_, fun f a b hab ↦ ?_⟩ fun f x hfx hx ↦ ?_
      · rcases (hVK x).mp hx with hx | ⟨e, heS, rfl⟩
        · obtain ⟨hxG, hxN⟩ := hĜc.le.vertexSet_mono hx
          exact hvσ hxG hxN
        · exact hcσ heS.1
      · rcases hab with ⟨hab, hfS⟩ | ⟨e, heS, -, (⟨rfl, hs⟩ | ⟨rfl, hs⟩)⟩
        · have hfĜ := hab.edge_mem
          have hP := hĜc.le.isLink_mono hab
          obtain ⟨⟨⟨hfG, hfN⟩, hl⟩, ⟨haG, haN⟩, ⟨hbG, hbN⟩⟩ := hP
          exact ⟨⟨hoσ hfG (hoS hfĜ hfS) ((hEN hfG).mp hfN), (hLG f a b).mpr
            (.inl ⟨hl, hoS hfĜ hfS⟩)⟩, hvσ haG haN, hvσ hbG hbN⟩
        · have hP : (σ.preimage σ.nonDanglingTarget).IsLink (D.e₁ e) (D.xE e) (D.cV e) :=
            ⟨⟨⟨hm₁ heS.1, by
              rw [DTMorphism.edgeSet_nonDanglingTarget, hnew₁ heS.1]
              exact (hNσ _).mpr (.inr (.inl rfl))⟩, hlink₁ e heS.1⟩,
              hvσ (D.isLink e heS.1).left_mem ((hxu e heS.1).1 ▸ huN), hcσ heS.1⟩
          rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hP
          · exact hP.symm
        · have hP : (σ.preimage σ.nonDanglingTarget).IsLink (D.e₂ e) (D.cV e) (D.yE e) :=
            ⟨⟨⟨hm₂ heS.1, by
              rw [DTMorphism.edgeSet_nonDanglingTarget, hnew₂ heS.1]
              exact (hNσ _).mpr (.inr (.inr rfl))⟩, hlink₂ e heS.1⟩,
              hcσ heS.1, hvσ (D.isLink e heS.1).right_mem ((hxu e heS.1).2 ▸ hwN)⟩
          rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hP
          · exact hP.symm
      · obtain ⟨y, ⟨⟨hf', hfN⟩, hl⟩, -, ⟨hyG', hyN⟩⟩ := hfx
        rcases (hVK x).mp hx with hx | ⟨e, heS, rfl⟩
        · have hxG := hĜG.vertexSet_mono hx
          rcases hE' hf' with ⟨hfG, hfF⟩ | ⟨e, heF, rfl⟩ | ⟨e, heF, rfl⟩
          · -- an old edge at an old vertex of `Ĝ`
            have hl' : G.IsLink f x y := by
              rcases (hLG f x y).mp hl with ⟨h, -⟩ | ⟨e, heF, -, -, -, -, (⟨rfl, -⟩ | ⟨rfl, -⟩)⟩
              · exact h
              · exact absurd hfG (Set.disjoint_left.mp D.disjoint_e₁ ⟨e, heF, rfl⟩)
              · exact absurd hfG (Set.disjoint_left.mp D.disjoint_e₂ ⟨e, heF, rfl⟩)
            have hfN' : (τ.edgeMap ⟨f, hfG⟩).val ∈ τ.nonDanglingEdges := by
              rw [DTMorphism.edgeSet_nonDanglingTarget, hold ⟨f, hf'⟩ hfG] at hfN
              rcases (hNσ _).mp hfN with ⟨h, -⟩ | h | h
              · exact h
              · exact absurd (h ▸ (τ.edgeMap _).prop) ht₁
              · exact absurd (h ▸ (τ.edgeMap _).prop) ht₂
            have hyN' : (τ.vertexMap ⟨y, hl'.right_mem⟩).val ∈ V(τ.nonDanglingTarget) := by
              rw [(hvm y hl'.right_mem hyG').1] at hyN
              rcases (hVσ _).mp hyN with h | h
              · exact absurd (h ▸ (τ.vertexMap _).prop) hc
              · exact h
            have hP : (τ.preimage τ.nonDanglingTarget).IsLink f x y :=
              ⟨⟨⟨hfG, (hEN hfG).mpr hfN'⟩, hl'⟩, (hĜc.le.vertexSet_mono hx), ⟨_, hyN'⟩⟩
            have hfĜ := hĜc.closed hP.inc_left hx
            have hK : (D'.graph S).IsLink f x y :=
              .inl ⟨(IsSubgraph.isLink_iff hĜG hfĜ).mpr hl', fun hfS ↦ hfF hfS.1⟩
            exact hK.edge_mem
          · -- the first half of an edge above `t`
            rcases hl.left_eq_or_eq (hlink₁ e heF) with h | h
            · have heS : e ∈ S := ⟨heF, hFĜ e heF (.inl (h ▸ hx))⟩
              exact (D'.graph_isLink.mpr (.inr ⟨e, heS, heS, .inl ⟨rfl, rfl⟩⟩) :
                (D'.graph S).IsLink (D.e₁ e) (D.xE e) (D.cV e)).edge_mem
            · exact absurd (h ▸ hxG) (hcVG e heF)
          · -- the second half of an edge above `t`
            rcases hl.left_eq_or_eq (hlink₂ e heF) with h | h
            · exact absurd (h ▸ hxG) (hcVG e heF)
            · have heS : e ∈ S := ⟨heF, hFĜ e heF (.inr (h ▸ hx))⟩
              exact (D'.graph_isLink.mpr (.inr ⟨e, heS, heS, .inr ⟨rfl, rfl⟩⟩) :
                (D'.graph S).IsLink (D.e₂ e) (D.cV e) (D.yE e)).edge_mem
        · -- an edge at a new vertex
          rcases hincC e heS.1 f hl.inc_left with rfl | rfl
          · exact (D'.graph_isLink.mpr (.inr ⟨e, heS, heS, .inl ⟨rfl, rfl⟩⟩) :
              (D'.graph S).IsLink (D.e₁ e) (D.xE e) (D.cV e)).edge_mem
          · exact (D'.graph_isLink.mpr (.inr ⟨e, heS, heS, .inr ⟨rfl, rfl⟩⟩) :
              (D'.graph S).IsLink (D.e₂ e) (D.cV e) (D.yE e)).edge_mem
    have hĤK : Ĥ = D'.graph S := by
      obtain ⟨K₀, -, hK₀⟩ := σ.existsUnique_genus_ne_zero hGc' hg'
      exact (hK₀ Ĥ ⟨by rw [← hσ.target_eq]; exact hσ.isConnectedComponentOf,
        hσ.genus_ne_zero⟩).trans (hK₀ _ ⟨hKc.isConnectedComponentOf hKP, hKg⟩).symm
    have hĤG' : D'.graph S ≤ G' := hĤK ▸ hĤG
    have hNτ : ∀ {f}, f ∈ E(τ.nonDanglingTarget) ↔ f ∈ τ.nonDanglingEdges := fun {f} ↦ by
      rw [DTMorphism.edgeSet_nonDanglingTarget]
    have hNσ' : ∀ {f}, f ∈ E(σ.nonDanglingTarget) ↔ f ∈ σ.nonDanglingEdges := fun {f} ↦ by
      rw [DTMorphism.edgeSet_nonDanglingTarget]
    obtain rfl := hτ.target_eq
    obtain rfl := hσ.target_eq
    subst hĤK
    have htĜ : t.val ∈ E(τ.nonDanglingTarget) := hNτ.mpr htN
    -- the edges of `Ĝ` above `t`
    have hFh : ∀ e, (∃ he : e ∈ E(Ĝ), τd.edgeMap ⟨e, he⟩ = ⟨t.val, htĜ⟩) ↔ e ∈ S := by
      intro e
      constructor
      · rintro ⟨he, het⟩
        have heG := hĜG.edgeSet_mono he
        refine ⟨⟨heG, Subtype.ext ?_⟩, he⟩
        rw [← hτ.edgeMap_eq e he heG, het]
      · rintro ⟨⟨heG, het⟩, he⟩
        exact ⟨he, Subtype.ext ((hτ.edgeMap_eq e he heG).trans (congrArg Subtype.val het))⟩
    have hSF : {e | ∃ he : e ∈ E(Ĝ), τd.edgeMap ⟨e, he⟩ = ⟨t.val, htĜ⟩} = S := Set.ext hFh
    refine ⟨⟨t.val, htĜ⟩, u, w, c, t₁, t₂, D.cV, D.e₁, D.e₂,
      (nonDanglingTarget_isLink' τ).mpr ⟨htN, htl⟩,
      fun h ↦ hc (DTMorphism.nonDanglingTarget_le.vertexSet_mono h),
      fun h ↦ ht₁ (DTMorphism.nonDanglingTarget_le.edgeSet_mono h),
      fun h ↦ ht₂ (DTMorphism.nonDanglingTarget_le.edgeSet_mono h), h12,
      Set.ext hVσ, fun f a b ↦ ?_, fun f hf hft ↦ ?_, ?_, ?_⟩
    · -- the links of the new target
      rw [nonDanglingTarget_isLink' σ, nonDanglingTarget_isLink' τ, hLT f a b]
      constructor
      · rintro ⟨hf, (⟨hl, hft⟩ | h | h)⟩
        · rcases (hNσ f).mp hf with ⟨hfN, -⟩ | rfl | rfl
          · exact .inl ⟨⟨hfN, hl⟩, hft⟩
          · exact absurd hl.edge_mem ht₁
          · exact absurd hl.edge_mem ht₂
        · exact .inr (.inl h)
        · exact .inr (.inr h)
      · rintro (⟨⟨hfN, hl⟩, hft⟩ | ⟨rfl, hs⟩ | ⟨rfl, hs⟩)
        · exact ⟨(hNσ f).mpr (.inl ⟨hfN, hft⟩), .inl ⟨hl, hft⟩⟩
        · exact ⟨(hNσ _).mpr (.inr (.inl rfl)), .inr (.inl ⟨rfl, hs⟩)⟩
        · exact ⟨(hNσ _).mpr (.inr (.inr rfl)), .inr (.inr ⟨rfl, hs⟩)⟩
    · -- the old target lengths
      have hfN := hNτ.mp hf
      have hfσ : f ∈ E(σ.nonDanglingTarget) := hNσ'.mpr ((hNσ f).mpr (.inl ⟨hfN, hft⟩))
      exact (hσ.targetLength_eq f hfσ).trans ((hℓ f hfN.1 hft).trans
        (hτ.targetLength_eq f hf).symm)
    · -- the two halves of `t`
      have h1 : t₁ ∈ E(σ.nonDanglingTarget) := hNσ'.mpr ((hNσ _).mpr (.inr (.inl rfl)))
      have h2 : t₂ ∈ E(σ.nonDanglingTarget) := hNσ'.mpr ((hNσ _).mpr (.inr (.inr rfl)))
      rw [hσ.targetLength_eq t₁ h1, hσ.targetLength_eq t₂ h2, hτ.targetLength_eq _ htĜ]
      exact hsum
    · intro Fh
      change {e | ∃ he : e ∈ E(Ĝ), τd.edgeMap ⟨e, he⟩ = ⟨t.val, htĜ⟩} = S at hSF
      have hFhS : Fh = S := hSF
      rw [hFhS]
      refine ⟨D'.injOn_cV, D'.disjoint_cV, D'.injOn_e₁, D'.injOn_e₂, D'.disjoint_e₁,
        D'.disjoint_e₂, D'.disjoint_e₁₂, ?_, fun f a b ↦ ?_, fun A hA hA' ↦ ?_,
        fun f hf hf' ↦ ?_, fun e het hcK h₁ h₂ ↦ ?_⟩
      · change V(Ĝ) ∪ D.cV '' (S ∩ S) = _
        rw [Set.inter_self]
      · -- the links of the new source
        rw [D'.graph_isLink]
        refine or_congr Iff.rfl ⟨?_, ?_⟩
        · rintro ⟨e, heS, -, h⟩
          have hl : Ĝ.IsLink e (D.xE e) (D.yE e) :=
            (IsSubgraph.isLink_iff hĜG heS.2).mpr (D.isLink e heS.1)
          refine ⟨e, heS, D.xE e, D.yE e, hl, ⟨hl.left_mem, ?_⟩, h⟩
          rw [hτ.vertexMap_eq _ hl.left_mem (D.isLink e heS.1).left_mem]
          exact (hxu e heS.1).1
        · rintro ⟨e, heS, x, y, hxy, ⟨hx, hxu'⟩, h⟩
          have hxyG := (IsSubgraph.isLink_iff hĜG heS.2).mp hxy
          rw [hτ.vertexMap_eq _ hx hxyG.left_mem] at hxu'
          rcases hxyG.eq_and_eq_or_eq_and_eq (D.isLink e heS.1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨e, heS, heS, h⟩
          · exact absurd (hxu'.symm.trans (hxu e heS.1).2) htl.ne
      · -- the old vertices
        have hAG := hĜG.vertexSet_mono hA
        have hAG' := hĤG'.vertexSet_mono hA'
        exact ⟨(hσ.vertexMap_eq A hA' hAG').trans ((hvm A hAG hAG').1.trans
            (hτ.vertexMap_eq A hA hAG).symm),
          (hσ.vertexIndex_eq A hA' hAG').trans ((hvm A hAG hAG').2.trans
            (hτ.vertexIndex_eq A hA hAG).symm)⟩
      · -- the old edges
        have hfG := hĜG.edgeSet_mono hf
        have hfG' := hĤG'.edgeSet_mono hf'
        exact ⟨(hσ.edgeMap_eq f hf' hfG').trans ((hem f hfG hfG').1.trans
            (hτ.edgeMap_eq f hf hfG).symm),
          (hσ.edgeIndex_eq f hf' hfG').trans ((hem f hfG hfG').2.trans
            (hτ.edgeIndex_eq f hf hfG).symm)⟩
      · -- the new vertex and edges above an edge of `Ĝ` above `t`
        have heS : e.val ∈ S := (hFh e.val).mp ⟨e.prop, het⟩
        obtain ⟨vc, v1, v2, i0, i1, i2⟩ := hnew ⟨e.val, heS.1.1⟩ heS.1.2 (hmC heS.1)
          (hm₁ heS.1) (hm₂ heS.1)
        have hie := hτ.edgeIndex_eq e.val e.prop heS.1.1
        exact ⟨(hσ.vertexMap_eq _ hcK (hmC heS.1)).trans vc,
          (hσ.edgeMap_eq _ h₁ (hm₁ heS.1)).trans v1, (hσ.edgeMap_eq _ h₂ (hm₂ heS.1)).trans v2,
          (hσ.vertexIndex_eq _ hcK (hmC heS.1)).trans (i0.trans hie.symm),
          (hσ.edgeIndex_eq _ h₁ (hm₁ heS.1)).trans (i1.trans hie.symm),
          (hσ.edgeIndex_eq _ h₂ (hm₂ heS.1)).trans (i2.trans hie.symm)⟩

/-- DV19, §2.3: an isomorphism of realizations, with a finite connected source, carries the
deletion of dangling fibres to the deletion of dangling fibres: the images of `Ĝ` and `Ĝ'` are
the deletion's graphs for the image (`Graph.Iso.mapSubgraph`). -/
theorem IsIso.isIso_of_isDanglingDeletion {α₁ β₁ α₁' β₁' α₂ β₂ α₂' β₂' : Type}
    {G₁ : Graph α₁ β₁} {T₁ : Graph α₁' β₁'} {G₂ : Graph α₂ β₂} {T₂ : Graph α₂' β₂'}
    [G₁.Loopless] [T₁.Loopless] [G₂.Loopless] [T₂.Loopless] {a : TropicalMorphism G₁ T₁}
    {b : TropicalMorphism G₂ T₂} (h : a.IsIso b) [Finite V(G₁)] [Finite E(G₁)]
    (hG : G₁.Connected) {Ĝ₁ : Graph α₁ β₁} {Ĝ₁' : Graph α₁' β₁'} {Ĝ₂ : Graph α₂ β₂}
    {Ĝ₂' : Graph α₂' β₂'} [Ĝ₁.Loopless] [Ĝ₁'.Loopless] [Ĝ₂.Loopless] [Ĝ₂'.Loopless]
    {ad : TropicalMorphism Ĝ₁ Ĝ₁'} {bd : TropicalMorphism Ĝ₂ Ĝ₂'}
    (ha : ad.IsDanglingDeletion a) (hb : bd.IsDanglingDeletion b) : ad.IsIso bd := by
  classical
  obtain ⟨⟨fs, ft, hcv, hce, hvi, hei⟩, hf⟩ := h
  have : Finite V(G₂) := Finite.of_equiv _ fs.vertexEquiv
  have : Finite E(G₂) := Finite.of_equiv _ fs.edgeEquiv
  have hG₂ : G₂.Connected := fs.connected_iff.mpr hG
  have hg₂ : 1 ≤ G₂.genus := by
    rw [fs.genus_eq]
    exact ha.one_le_genus hG
  -- the edges with non-dangling fibres correspond
  have hnde : ∀ s : E(T₁), s.val ∈ a.nonDanglingEdges ↔
      (ft.edgeEquiv s).val ∈ b.nonDanglingEdges := by
    intro s
    constructor
    · rintro ⟨hs, hnd⟩
      refine ⟨(ft.edgeEquiv s).prop, fun hd ↦ hnd fun e he ↦ ?_⟩
      have h1 := hd (fs.edgeEquiv e) (by rw [← hce, he])
      exact (fs.isDanglingEdge_edgeEquiv_iff hG e).mp h1
    · rintro ⟨hs, hnd⟩
      refine ⟨s.prop, fun hd ↦ hnd fun e he ↦ ?_⟩
      obtain ⟨e₀, rfl⟩ := fs.edgeEquiv.surjective e
      have h1 : a.edgeMap e₀ = s := ft.edgeEquiv.injective (by rw [hce]; exact he)
      exact (fs.isDanglingEdge_edgeEquiv_iff hG e₀).mpr (hd e₀ h1)
  -- the vertices of `Ĝ'` correspond
  have hvN : ∀ v : V(T₁), v.val ∈ V(a.nonDanglingTarget) ↔
      (ft.vertexEquiv v).val ∈ V(b.nonDanglingTarget) := by
    intro v
    change (∃ s ∈ a.nonDanglingEdges, T₁.Inc s v.val) ↔
      ∃ s ∈ b.nonDanglingEdges, T₂.Inc s (ft.vertexEquiv v).val
    constructor
    · rintro ⟨s, hs, hinc⟩
      exact ⟨_, (hnde ⟨s, hinc.edge_mem⟩).mp hs, (ft.map_inc_iff ⟨s, hinc.edge_mem⟩ v).mpr hinc⟩
    · rintro ⟨s', hs', hinc'⟩
      obtain ⟨s₀, hs₀⟩ : ∃ s₀ : E(T₁), (ft.edgeEquiv s₀).val = s' :=
        ⟨ft.edgeEquiv.symm ⟨s', hinc'.edge_mem⟩, by simp⟩
      rw [← hs₀] at hs' hinc'
      exact ⟨s₀.val, (hnde s₀).mpr hs', (ft.map_inc_iff s₀ v).mp hinc'⟩
  have hNaT : a.nonDanglingTarget ≤ T₁ := DTMorphism.nonDanglingTarget_le
  have hK' : ft.mapSubgraph ⟨a.nonDanglingTarget, hNaT⟩ = b.nonDanglingTarget := by
    refine Graph.ext (Set.ext fun y ↦ ?_) fun e x y ↦ ?_
    · rw [Iso.vertexSet_mapSubgraph, Iso.mem_mapVertexSet_iff_exists]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (hvN x).mp hx
      · intro hy
        have hyT : y ∈ V(T₂) := DTMorphism.nonDanglingTarget_le.vertexSet_mono hy
        refine ⟨ft.vertexEquiv.symm ⟨y, hyT⟩, (hvN _).mpr ?_, by simp⟩
        rwa [Equiv.apply_symm_apply]
    · rw [Iso.mapSubgraph_isLink, nonDanglingTarget_isLink', Iso.mem_mapEdgeSet_iff_exists]
      constructor
      · rintro ⟨hl, s, hs, rfl⟩
        rw [DTMorphism.edgeSet_nonDanglingTarget] at hs
        exact ⟨(hnde s).mp hs, hl⟩
      · rintro ⟨he, hl⟩
        obtain ⟨s₀, hs₀⟩ := ft.edgeEquiv.surjective ⟨e, hl.edge_mem⟩
        refine ⟨hl, s₀, ?_, congrArg Subtype.val hs₀⟩
        rw [DTMorphism.edgeSet_nonDanglingTarget]
        exact (hnde s₀).mpr (by rw [hs₀]; exact he)
  -- the sources
  have hPa : a.preimage a.nonDanglingTarget ≤ G₁ := by
    unfold DTMorphism.preimage
    exact (induce_le fun A hA ↦ by obtain ⟨h, -⟩ := hA; exact h).trans restrict_le
  have hĜ₁c : Ĝ₁ ≤c a.preimage a.nonDanglingTarget := by
    rw [← ha.target_eq]
    exact ha.isConnectedComponentOf.isClosedSubgraph
  have hĜ₁G : Ĝ₁ ≤ G₁ := hĜ₁c.le.trans hPa
  have hKc : (fs.mapSubgraph ⟨Ĝ₁, hĜ₁G⟩).Connected :=
    (fs.subgraphIso ⟨Ĝ₁, hĜ₁G⟩).connected_iff.mpr ha.isConnectedComponentOf.connected
  have hKg : (fs.mapSubgraph ⟨Ĝ₁, hĜ₁G⟩).genus ≠ 0 := by
    rw [(fs.subgraphIso ⟨Ĝ₁, hĜ₁G⟩).genus_eq]
    exact ha.genus_ne_zero
  have hvP : ∀ x : V(G₁), (a.vertexMap x).val ∈ V(a.nonDanglingTarget) ↔
      (b.vertexMap (fs.vertexEquiv x)).val ∈ V(b.nonDanglingTarget) := fun x ↦ by
    rw [← hcv]
    exact hvN _
  have heP : ∀ e : E(G₁), (a.edgeMap e).val ∈ E(a.nonDanglingTarget) ↔
      (b.edgeMap (fs.edgeEquiv e)).val ∈ E(b.nonDanglingTarget) := fun e ↦ by
    rw [← hce, DTMorphism.edgeSet_nonDanglingTarget, DTMorphism.edgeSet_nonDanglingTarget]
    exact hnde _
  have hVK : ∀ y, y ∈ V(fs.mapSubgraph ⟨Ĝ₁, hĜ₁G⟩) → y ∈ V(b.preimage b.nonDanglingTarget) := by
    intro y hy
    rw [Iso.vertexSet_mapSubgraph, Iso.mem_mapVertexSet_iff_exists] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨hx', hN⟩ := hĜ₁c.le.vertexSet_mono hx
    exact ⟨(fs.vertexEquiv x).prop, (hvP x).mp hN⟩
  have hKP : fs.mapSubgraph ⟨Ĝ₁, hĜ₁G⟩ ≤c b.preimage b.nonDanglingTarget := by
    refine IsClosedSubgraph.mk' ⟨hVK, fun e y z hl ↦ ?_⟩ fun e y hinc hy ↦ ?_
    · have hl' := hl
      rw [Iso.mapSubgraph_isLink, Iso.mem_mapEdgeSet_iff_exists] at hl'
      obtain ⟨hlG, e₀, he₀, rfl⟩ := hl'
      obtain ⟨p, q, hpq⟩ := exists_isLink_of_mem_edgeSet he₀
      obtain ⟨⟨⟨hfe, hN⟩, -⟩, -⟩ := hĜ₁c.le.isLink_mono hpq
      exact ⟨⟨⟨(fs.edgeEquiv e₀).prop, (heP e₀).mp hN⟩, hlG⟩, hVK _ hl.left_mem,
        hVK _ hl.right_mem⟩
    · obtain ⟨z, ⟨⟨⟨heG, heN⟩, hlG⟩, -, ⟨hzG, hzN⟩⟩⟩ := hinc
      rw [Iso.vertexSet_mapSubgraph, Iso.mem_mapVertexSet_iff_exists] at hy
      obtain ⟨x₀, hx₀, rfl⟩ := hy
      obtain ⟨e₀, he₀⟩ : ∃ e₀ : E(G₁), (fs.edgeEquiv e₀).val = e :=
        ⟨fs.edgeEquiv.symm ⟨e, heG⟩, by simp⟩
      obtain ⟨z₀, hz₀⟩ : ∃ z₀ : V(G₁), (fs.vertexEquiv z₀).val = z :=
        ⟨fs.vertexEquiv.symm ⟨z, hzG⟩, by simp⟩
      subst he₀ hz₀
      have hl₀ : G₁.IsLink e₀.val x₀.val z₀.val := (fs.map_isLink_iff e₀ x₀ z₀).mp hlG
      have hP : (a.preimage a.nonDanglingTarget).IsLink e₀.val x₀.val z₀.val :=
        ⟨⟨⟨e₀.prop, (heP e₀).mpr heN⟩, hl₀⟩, ⟨x₀.prop, (hvP x₀).mpr (by
          obtain ⟨hh, h⟩ := hVK _ (by
            rw [Iso.vertexSet_mapSubgraph, Iso.mem_mapVertexSet_iff_exists]
            exact ⟨x₀, hx₀, rfl⟩)
          exact h)⟩, ⟨z₀.prop, (hvP z₀).mpr hzN⟩⟩
      have he₀Ĝ := hĜ₁c.closed hP.inc_left hx₀
      rw [Iso.edgeSet_mapSubgraph, Iso.mem_mapEdgeSet_iff_exists]
      exact ⟨e₀, he₀Ĝ, rfl⟩
  have hĜ₂K : Ĝ₂ = fs.mapSubgraph ⟨Ĝ₁, hĜ₁G⟩ := by
    obtain ⟨K₀, -, hK₀⟩ := b.existsUnique_genus_ne_zero hG₂ hg₂
    exact (hK₀ Ĝ₂ ⟨by rw [← hb.target_eq]; exact hb.isConnectedComponentOf,
      hb.genus_ne_zero⟩).trans (hK₀ _ ⟨hKc.isConnectedComponentOf hKP, hKg⟩).symm
  have hĜ₂' : Ĝ₂' = ft.mapSubgraph ⟨a.nonDanglingTarget, hNaT⟩ := hb.target_eq.trans hK'.symm
  obtain rfl := ha.target_eq
  subst hĜ₂K hĜ₂'
  refine ⟨⟨fs.subgraphIso ⟨Ĝ₁, hĜ₁G⟩, ft.subgraphIso ⟨a.nonDanglingTarget, hNaT⟩,
    fun A ↦ ?_, fun e ↦ ?_, fun A ↦ ?_, fun e ↦ ?_⟩, fun s ↦ ?_⟩
  · have hA : A.val ∈ V(G₁) := hĜ₁G.vertexSet_mono A.prop
    have hB : ((fs.subgraphIso ⟨Ĝ₁, hĜ₁G⟩).vertexEquiv A).val ∈ V(G₂) :=
      (Iso.mapSubgraph_le fs ⟨Ĝ₁, hĜ₁G⟩).vertexSet_mono
        ((fs.subgraphIso ⟨Ĝ₁, hĜ₁G⟩).vertexEquiv A).prop
    have hBeq : (⟨_, hB⟩ : V(G₂)) = fs.vertexEquiv ⟨A.val, hA⟩ :=
      Subtype.ext (Iso.coe_subgraphIso_vertexEquiv_apply _ _ _)
    apply Subtype.ext
    rw [hb.vertexMap_eq _ _ hB, hBeq, Iso.coe_subgraphIso_vertexEquiv_apply]
    have h1 : (⟨(ad.vertexMap A).val, hNaT.vertexSet_mono (ad.vertexMap A).prop⟩ : V(T₁)) =
        a.vertexMap ⟨A.val, hA⟩ := Subtype.ext (ha.vertexMap_eq A.val A.prop hA)
    rw [h1, hcv]
  · have he : e.val ∈ E(G₁) := hĜ₁G.edgeSet_mono e.prop
    have hB : ((fs.subgraphIso ⟨Ĝ₁, hĜ₁G⟩).edgeEquiv e).val ∈ E(G₂) :=
      (Iso.mapSubgraph_le fs ⟨Ĝ₁, hĜ₁G⟩).edgeSet_mono
        ((fs.subgraphIso ⟨Ĝ₁, hĜ₁G⟩).edgeEquiv e).prop
    have hBeq : (⟨_, hB⟩ : E(G₂)) = fs.edgeEquiv ⟨e.val, he⟩ :=
      Subtype.ext (Iso.coe_subgraphIso_edgeEquiv_apply _ _ _)
    apply Subtype.ext
    rw [hb.edgeMap_eq _ _ hB, hBeq, Iso.coe_subgraphIso_edgeEquiv_apply]
    have h1 : (⟨(ad.edgeMap e).val, hNaT.edgeSet_mono (ad.edgeMap e).prop⟩ : E(T₁)) =
        a.edgeMap ⟨e.val, he⟩ := Subtype.ext (ha.edgeMap_eq e.val e.prop he)
    rw [h1, hce]
  · have hA : A.val ∈ V(G₁) := hĜ₁G.vertexSet_mono A.prop
    have hB : ((fs.subgraphIso ⟨Ĝ₁, hĜ₁G⟩).vertexEquiv A).val ∈ V(G₂) :=
      (Iso.mapSubgraph_le fs ⟨Ĝ₁, hĜ₁G⟩).vertexSet_mono
        ((fs.subgraphIso ⟨Ĝ₁, hĜ₁G⟩).vertexEquiv A).prop
    have hBeq : (⟨_, hB⟩ : V(G₂)) = fs.vertexEquiv ⟨A.val, hA⟩ :=
      Subtype.ext (Iso.coe_subgraphIso_vertexEquiv_apply _ _ _)
    rw [hb.vertexIndex_eq _ _ hB, ha.vertexIndex_eq _ _ hA, hBeq]
    exact hvi ⟨A.val, hA⟩
  · have he : e.val ∈ E(G₁) := hĜ₁G.edgeSet_mono e.prop
    have hB : ((fs.subgraphIso ⟨Ĝ₁, hĜ₁G⟩).edgeEquiv e).val ∈ E(G₂) :=
      (Iso.mapSubgraph_le fs ⟨Ĝ₁, hĜ₁G⟩).edgeSet_mono
        ((fs.subgraphIso ⟨Ĝ₁, hĜ₁G⟩).edgeEquiv e).prop
    have hBeq : (⟨_, hB⟩ : E(G₂)) = fs.edgeEquiv ⟨e.val, he⟩ :=
      Subtype.ext (Iso.coe_subgraphIso_edgeEquiv_apply _ _ _)
    rw [hb.edgeIndex_eq _ _ hB, ha.edgeIndex_eq _ _ he, hBeq]
    exact hei ⟨e.val, he⟩
  · rw [hb.targetLength_eq _ ((ft.subgraphIso _).edgeEquiv s).prop,
      ha.targetLength_eq _ s.prop, Iso.coe_subgraphIso_edgeEquiv_apply]
    exact hf ⟨s.val, hNaT.edgeSet_mono s.prop⟩

/-- A realization with a finite connected source of genus at least 1 has a deletion of dangling
fibres, with finite graphs. -/
theorem exists_isDanglingDeletion' [Finite V(G)] [Finite E(G)] [Finite V(T)] [Finite E(T)]
    (τ : TropicalMorphism G T) (hG : G.Connected) (hg : 1 ≤ G.genus) :
    ∃ (Ĝ : Graph α β) (Ĝ' : Graph α' β') (_ : Ĝ.Loopless) (_ : Ĝ'.Loopless)
      (σ : TropicalMorphism Ĝ Ĝ') (_ : V(Ĝ).Finite) (_ : E(Ĝ).Finite) (_ : V(Ĝ').Finite)
      (_ : E(Ĝ').Finite), σ.IsDanglingDeletion τ := by
  obtain ⟨Ĝ, Ĝ', _, _, σ, hσ⟩ := τ.exists_isDanglingDeletion hG hg
  have hle : Ĝ ≤ G := hσ.isConnectedComponentOf.le.trans (by
    unfold DTMorphism.preimage
    exact (induce_le fun A hA ↦ by obtain ⟨h, -⟩ := hA; exact h).trans restrict_le)
  have hle' : Ĝ' ≤ T := by
    rw [hσ.target_eq]
    exact DTMorphism.nonDanglingTarget_le
  exact ⟨Ĝ, Ĝ', inferInstance, inferInstance, σ, (Set.toFinite _).subset hle.vertexSet_mono,
    (Set.toFinite _).subset hle.edgeSet_mono, (Set.toFinite _).subset hle'.vertexSet_mono,
    (Set.toFinite _).subset hle'.edgeSet_mono, hσ⟩

end TropicalMorphism


namespace MorphismRealization

open TropicalMorphism

/-- DV19, §2.3: "if `τ₁` and `τ₂` are equivalent under tropical modification, then `τ̂₁` and
`τ̂₂` are isomorphic", for one move: the deletions of dangling fibres of the two sides of a move
are isomorphic as tropical morphisms. -/
theorem TropMove.isometric_of_isDanglingDeletion {ρ ρ' : MorphismRealization} (h : TropMove ρ ρ')
    (hG : ρ.source.Connected) (hg : 1 ≤ ρ.source.genus)
    {Ĝ₁ : Graph ρ.V ρ.E} {Ĝ₁' : Graph ρ.V' ρ.E'} [Ĝ₁.Loopless] [Ĝ₁'.Loopless]
    {σ₁ : TropicalMorphism Ĝ₁ Ĝ₁'} (hV₁ : V(Ĝ₁).Finite) (hE₁ : E(Ĝ₁).Finite)
    (hV₁' : V(Ĝ₁').Finite) (hE₁' : E(Ĝ₁').Finite) (h₁ : σ₁.IsDanglingDeletion ρ.morphism)
    {Ĝ₂ : Graph ρ'.V ρ'.E} {Ĝ₂' : Graph ρ'.V' ρ'.E'} [Ĝ₂.Loopless] [Ĝ₂'.Loopless]
    {σ₂ : TropicalMorphism Ĝ₂ Ĝ₂'} (hV₂ : V(Ĝ₂).Finite) (hE₂ : E(Ĝ₂).Finite)
    (hV₂' : V(Ĝ₂').Finite) (hE₂' : E(Ĝ₂').Finite) (h₂ : σ₂.IsDanglingDeletion ρ'.morphism) :
    (σ₁.toMorphismRealization hV₁ hE₁ hV₁' hE₁').Isometric
      (σ₂.toMorphismRealization hV₂ hE₂ hV₂' hE₂') := by
  have : Finite V(ρ.source) := ρ.finite_vertexSet_source.to_subtype
  have : Finite E(ρ.source) := ρ.finite_edgeSet_source.to_subtype
  have : Finite E(ρ.target) := ρ.finite_edgeSet_target.to_subtype
  rcases h with h | ⟨hG', Ĝ, Ĝ', σ, hσ, hi⟩
  · rcases h with h | ⟨G', T', σs, hs, hi⟩
    · exact .rel _ _ (.iso (h.isIso_of_isDanglingDeletion hG h₁ h₂ :))
    · -- a subdivision `σs` of `ρ`, isomorphic to `ρ'`
      obtain ⟨f, -⟩ := id hi
      have : Finite V(G') := Finite.of_equiv _ f.source.vertexEquiv.symm
        (h := ρ'.finite_vertexSet_source.to_subtype)
      have : Finite E(G') := Finite.of_equiv _ f.source.edgeEquiv.symm
        (h := ρ'.finite_edgeSet_source.to_subtype)
      have : Finite V(T') := Finite.of_equiv _ f.target.vertexEquiv.symm
        (h := ρ'.finite_vertexSet_target.to_subtype)
      have : Finite E(T') := Finite.of_equiv _ f.target.edgeEquiv.symm
        (h := ρ'.finite_edgeSet_target.to_subtype)
      let ρs : MorphismRealization := σs.toMorphismRealization (Set.toFinite _) (Set.toFinite _)
        (Set.toFinite _) (Set.toFinite _)
      have hGs : G'.Connected := by
        have := (TropMove.isometry (.subdivide G' T' σs hs
          (TropicalMorphism.IsIso.refl σs) : IsometryMove ρ ρs)).sourceRealization
        exact (Realization.TropEquiv.connected_iff_and_genus_eq this).1.mp hG
      have hgs : 1 ≤ G'.genus := by
        have := (TropMove.isometry (.subdivide G' T' σs hs
          (TropicalMorphism.IsIso.refl σs) : IsometryMove ρ ρs)).sourceRealization
        have h2 := (Realization.TropEquiv.connected_iff_and_genus_eq this).2
        change ρs.source.genus = ρ.source.genus at h2
        change 1 ≤ ρs.source.genus
        rw [h2]
        exact hg
      obtain ⟨Ĥ, Ĥ', iĤ, iĤ', σd, hV, hE, hV', hE', hσd⟩ := σs.exists_isDanglingDeletion' hGs hgs
      have step₁ : (σ₁.toMorphismRealization hV₁ hE₁ hV₁' hE₁').Isometric
          (σd.toMorphismRealization hV hE hV' hE') := by
        rcases hs.isIso_or_isSubdivision_of_isDanglingDeletion hG hg h₁ hσd with h | h
        · exact .rel _ _ (.iso (h :))
        · exact .rel _ _ (@IsometryMove.subdivide (σ₁.toMorphismRealization hV₁ hE₁ hV₁' hE₁')
            (σd.toMorphismRealization hV hE hV' hE') Ĥ Ĥ' iĤ iĤ' σd h
            (TropicalMorphism.IsIso.refl σd))
      exact step₁.trans _ _ _ (.rel _ _ (.iso (hi.isIso_of_isDanglingDeletion hGs hσd h₂ :)))
  · -- the deletion of dangling fibres `σ` of `ρ`, isomorphic to `ρ'`
    have hĜ : Ĝ ≤ ρ.source := hσ.isConnectedComponentOf.le.trans (by
      unfold DTMorphism.preimage
      exact (induce_le fun A hA ↦ by obtain ⟨h, -⟩ := hA; exact h).trans restrict_le)
    have hĜ' : Ĝ' ≤ ρ.target := by
      rw [hσ.target_eq]
      exact DTMorphism.nonDanglingTarget_le
    have hVĜ := ρ.finite_vertexSet_source.subset hĜ.vertexSet_mono
    have hEĜ := ρ.finite_edgeSet_source.subset hĜ.edgeSet_mono
    have : Finite V(Ĝ) := hVĜ.to_subtype
    have hσc : Ĝ.Connected := hσ.isConnectedComponentOf.connected
    have hnd := hσ.noDangling hG
    have hnd' := (hi.noDangling_iff hσc).mp hnd
    have : Finite V(ρ'.source) := ρ'.finite_vertexSet_source.to_subtype
    have : Finite E(ρ'.source) := ρ'.finite_edgeSet_source.to_subtype
    obtain ⟨f, -⟩ := id hi
    have hG'c : ρ'.source.Connected := f.source.connected_iff.mpr hσc
    let ρσ : MorphismRealization := σ.toMorphismRealization hVĜ hEĜ
      (ρ.finite_vertexSet_target.subset hĜ'.vertexSet_mono)
      (ρ.finite_edgeSet_target.subset hĜ'.edgeSet_mono)
    have e₁ : (σ₁.toMorphismRealization hV₁ hE₁ hV₁' hE₁').Isometric ρσ :=
      .rel _ _ (.iso (h₁.isIso hσ hG :))
    have e₂ : ρσ.Isometric ρ' := .rel _ _ (.iso (hi :))
    have e₃ : (σ₂.toMorphismRealization hV₂ hE₂ hV₂' hE₂').Isometric ρ' :=
      .rel _ _ (.iso (h₂.isIso_of_noDangling hG'c hnd'.1 hnd'.2 :))
    exact e₁.trans _ _ _ (e₂.trans _ _ _ (.symm _ _ e₃))

/-- DV19, proof of Lemma 24: a combinatorial type of DT-morphisms is essential. Over a divalent
target vertex `v`, `r(A) = val A − 2`, so `ch v ≥ 1` gives a vertex of valency `≠ 2` above `v`. -/
theorem _root_.DV19.DTMorphism.IsCombinatorialType.isEssential {α β α' β' : Type}
    {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless] {φ : DTMorphism G T}
    (h : φ.IsCombinatorialType) : φ.IsEssential := by
  intro v
  by_cases hv : T.degree v.val = 2
  · right
    by_contra hno
    push Not at hno
    have hch : φ.change v = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun A ↦ ?_
      by_cases hA : φ.vertexMap A = v
      · have hr : φ.r A = 0 := by
          rw [DTMorphism.r, hA, hno A hA, hv]
          ring
        simp [hA, hr]
      · simp [hA]
    have := h.2.2 v hv
    omega
  · exact .inl hv

/-- DV19, Lemma 24. Let `ψ` (the paper's `τ̄`) be a tropical modification of `τ` whose model is a
combinatorial type of DT-morphisms (Def. 22). Then `ψ` is isomorphic to the combinatorial type
`σ` of `τ`, as a realization: so `τ̄ ≅ τ̂` and `φ̄ ≅ φ̂_ess`. The paper's graphs are connected; for
a disconnected source `τ̂` could keep a component that `τ̄` does not. -/
theorem isIso_of_isCombinatorialType {τ ψ σ : MorphismRealization} (hG : τ.source.Connected)
    (h : ψ.TropEquiv τ) (hψ : ψ.morphism.IsCombinatorialType)
    (hσ : σ.IsCombinatorialTypeOf τ) : ψ.morphism.IsIso σ.morphism := by
  obtain ⟨he, Ĝ, Ĝ', _, _, ρ, hV, hE, hV', hE', hρ, hiso⟩ := hσ
  have : Finite V(τ.source) := τ.finite_vertexSet_source.to_subtype
  have : Finite E(τ.source) := τ.finite_edgeSet_source.to_subtype
  have hg : 1 ≤ τ.source.genus := hρ.one_le_genus hG
  -- the invariant: connected, genus at least 1, and the deletion isometric to `σ`
  let P : MorphismRealization → Prop := fun a ↦ a.source.Connected ∧ 1 ≤ a.source.genus ∧
    ∃ (Ĝa : Graph a.V a.E) (Ĝa' : Graph a.V' a.E') (_ : Ĝa.Loopless) (_ : Ĝa'.Loopless)
      (σa : TropicalMorphism Ĝa Ĝa') (hVa : V(Ĝa).Finite) (hEa : E(Ĝa).Finite)
      (hVa' : V(Ĝa').Finite) (hEa' : E(Ĝa').Finite), σa.IsDanglingDeletion a.morphism ∧
        (σa.toMorphismRealization hVa hEa hVa' hEa').Isometric σ
  have hfin : ∀ a : MorphismRealization, Finite V(a.source) ∧ Finite E(a.source) ∧
      Finite V(a.target) ∧ Finite E(a.target) := fun a ↦
    ⟨a.finite_vertexSet_source.to_subtype, a.finite_edgeSet_source.to_subtype,
      a.finite_vertexSet_target.to_subtype, a.finite_edgeSet_target.to_subtype⟩
  have hP : ∀ a b, TropMove a b → (P a ↔ P b) := by
    intro a b hab
    obtain ⟨hc, hgen⟩ := Realization.TropEquiv.connected_iff_and_genus_eq hab.sourceRealization
    change (a.source.Connected ↔ b.source.Connected) at hc
    change b.source.genus = a.source.genus at hgen
    obtain ⟨_, _, _, _⟩ := hfin a
    obtain ⟨_, _, _, _⟩ := hfin b
    constructor
    · rintro ⟨hac, hag, Ĝa, Ĝa', ia, ia', σa, hVa, hEa, hVa', hEa', hσa, hia⟩
      have hbc := hc.mp hac
      have hbg : 1 ≤ b.source.genus := hgen ▸ hag
      obtain ⟨Ĝb, Ĝb', ib, ib', σb, hVb, hEb, hVb', hEb', hσb⟩ :=
        b.morphism.exists_isDanglingDeletion' hbc hbg
      exact ⟨hbc, hbg, Ĝb, Ĝb', ib, ib', σb, hVb, hEb, hVb', hEb', hσb,
        (Relation.EqvGen.symm _ _ (hab.isometric_of_isDanglingDeletion hac hag hVa hEa hVa' hEa'
          hσa hVb hEb hVb' hEb' hσb)).trans _ _ _ hia⟩
    · rintro ⟨hbc, hbg, Ĝb, Ĝb', ib, ib', σb, hVb, hEb, hVb', hEb', hσb, hib⟩
      have hac := hc.mpr hbc
      have hag : 1 ≤ a.source.genus := hgen ▸ hbg
      obtain ⟨Ĝa, Ĝa', ia, ia', σa, hVa, hEa, hVa', hEa', hσa⟩ :=
        a.morphism.exists_isDanglingDeletion' hac hag
      exact ⟨hac, hag, Ĝa, Ĝa', ia, ia', σa, hVa, hEa, hVa', hEa', hσa,
        (hab.isometric_of_isDanglingDeletion hac hag hVa hEa hVa' hEa' hσa hVb hEb hVb' hEb'
          hσb).trans _ _ _ hib⟩
  have hPτ : P τ := ⟨hG, hg, Ĝ, Ĝ', inferInstance, inferInstance, ρ, hV, hE, hV', hE', hρ,
    Relation.EqvGen.symm _ _ hiso⟩
  obtain ⟨hψc, -, Ĝψ, Ĝψ', iψ, iψ', σψ, hVψ, hEψ, hVψ', hEψ', hσψ, hisoψ⟩ :=
    (h.iff_of_forall hP).mpr hPτ
  obtain ⟨_, _, _, _⟩ := hfin ψ
  -- `ψ` has no dangling fibres, so it is its own deletion
  have h1 : σψ.IsIso ψ.morphism := hσψ.isIso_of_noDangling hψc hψ.1 hψ.2.1
  have hσψ' : σ.Isometric ψ :=
    (Relation.EqvGen.symm _ _ hisoψ).trans _ _ _ (.rel _ _ (.iso (h1 :)))
  exact ((IsEssential.isometric_iff he hψ.isEssential).mp hσψ').symm

end MorphismRealization

end DV19
