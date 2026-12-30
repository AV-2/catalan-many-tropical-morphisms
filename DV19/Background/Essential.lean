/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Background.MetricGraph
public import DV19.Background.CombinatorialType
public import DV19.Background.MoveCert
public import DV19.Background.ChainIso
public import DV19.Background.DanglingIso
public import DV19.ForMathlib.Graph.MapEdge
public import DV19.Background.LeafLoops

/-!
# Essential realizations and the combinatorial type of a metric graph

DV19, §1.2, Lemma 3: "Let `𝐆` be a metric graph distinct from a metric loop, `ℰ` the essential
vertices of `𝐆`, and `S ⊂ 𝐆` a finite set of points. Then `S` is a vertex set if and only if
`ℰ ⊂ S`." Hence "the essential model `G_ℰ` is minimal in the sense that every other model arises
from a sequence of edge subdivisions of `G_ℰ`."

DV19, §1.3, Lemma 5: "Let `𝐆` be a metric graph of genus at least 2, and `𝐆'` a tropical
modification of `𝐆`, such that `𝐆'` has a model `G'` with minimum valency at least three. Then
`𝐆'` is isometric to `𝐇` and `G'` is isomorphic to `H`."

Metric graphs are represented by realizations (`DV19.Realization`), so the statements are about
realizations. The essential vertices of `𝐆` are the vertices of valency `≠ 2` of any model, and a
realization uses no other vertices exactly when it has no divalent vertex: we call it
*essential*. A metric loop is a connected realization all of whose vertices are divalent. Lemma 3
and the minimality of the essential model become:
* every connected realization that is not a metric loop is isometric to an essential one;
* every realization isometric to a connected essential one arises from it by subdivisions and
  isomorphisms (forward moves only);
* two connected essential realizations are isometric exactly when they are isomorphic with
  their lengths.

## Main definitions

* `DV19.Realization.IsEssential`: no vertex is divalent.
* `DV19.Realization.combinatorialType`: the realization `(H, ℓ_H)` of the combinatorial type,
  with `ℓ_H(h) = ∑_{e ∈ h} ℓ(e)`.

## Main statements

* `DV19.Realization.exists_isEssential_isometric` (and `.exists_isEssential_refines`, with forward
  moves), `DV19.Realization.IsEssential.refines`, `DV19.Realization.IsEssential.isometric_iff`:
  Lemma 3. Uniqueness goes through Lemma 5 after a loop of length `L` is attached at every leaf,
  which puts every vertex in the core (Background/LeafLoops).
* `DV19.Realization.tropEquiv_combinatorialType`: `𝐆` and `(H, ℓ_H)` are equivalent under
  isometry and tropical modification (§1.3, before Lemma 5): leaves deleted and divalent vertices
  smoothed one at a time (`DV19.Realization.exists_tropMove_of_degree_lt_three`).
* `Graph.Iso.deleteDangling`: an isomorphism of finite connected graphs restricts to the cores.
* `DV19.Realization.isLengthIso_combinatorialType`: Lemma 5. Each move keeps the combinatorial type
  with its lengths (`DV19.Realization.TropMove.isLengthIso`, `.TropEquiv.isLengthIso`): a
  certificate for `G` with `K = H(G)` (`DV19.IsChainLabel.exists_self`) passes along the move
  keeping the total length of each label class (Background/MoveCert, Background/ChainIso), and
  a certificate gives `K ≅ H(G)` with the lengths (`DV19.IsChainLabel.isLengthIso`). A graph
  with all valencies at least 3 is its own combinatorial type
  (`DV19.isLengthIso_combinatorialType_of_three_le`).
-/

@[expose] public section

open Graph

namespace Graph.Iso

variable {α β α' β' : Type*} {G : Graph α β} {H : Graph α' β'}

/-- An isomorphism of finite connected graphs restricts to their cores
(`DV19.Iso.isDanglingVertex_vertexEquiv_iff`, `DV19.Iso.isDanglingEdge_edgeEquiv_iff`). -/
noncomputable def deleteDangling [Finite V(G)] (f : G.Iso H) (hG : G.Connected) :
    G.deleteDangling.Iso H.deleteDangling where
  vertexEquiv :=
    { toFun := fun x ↦ ⟨(f.vertexEquiv ⟨x.val, vertexSet_deleteDangling_subset x.prop⟩).val,
        by
          have hx := (Set.ext_iff.mp vertexSet_deleteDangling _).mp x.prop
          refine (Set.ext_iff.mp vertexSet_deleteDangling _).mpr ⟨(f.vertexEquiv _).prop, ?_⟩
          exact (f.isDanglingVertex_vertexEquiv_iff hG _).not.mpr hx.2⟩
      invFun := fun y ↦
        ⟨(f.vertexEquiv.symm ⟨y.val, vertexSet_deleteDangling_subset y.prop⟩).val, by
          have hy := (Set.ext_iff.mp vertexSet_deleteDangling _).mp y.prop
          refine (Set.ext_iff.mp vertexSet_deleteDangling _).mpr
            ⟨(f.vertexEquiv.symm _).prop, fun hd ↦ hy.2 ?_⟩
          have := (f.isDanglingVertex_vertexEquiv_iff hG
            (f.vertexEquiv.symm ⟨y.val, vertexSet_deleteDangling_subset y.prop⟩)).mpr hd
          simpa using this⟩
      left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by simp }
  edgeEquiv :=
    { toFun := fun e ↦ ⟨(f.edgeEquiv ⟨e.val, DV19.edgeSet_deleteDangling_subset e.prop⟩).val, by
        have he := (Set.ext_iff.mp edgeSet_deleteDangling _).mp e.prop
        refine (Set.ext_iff.mp edgeSet_deleteDangling _).mpr ⟨(f.edgeEquiv _).prop, ?_⟩
        exact (f.isDanglingEdge_edgeEquiv_iff hG _).not.mpr he.2⟩
      invFun := fun e ↦
        ⟨(f.edgeEquiv.symm ⟨e.val, DV19.edgeSet_deleteDangling_subset e.prop⟩).val, by
          have he := (Set.ext_iff.mp edgeSet_deleteDangling _).mp e.prop
          refine (Set.ext_iff.mp edgeSet_deleteDangling _).mpr
            ⟨(f.edgeEquiv.symm _).prop, fun hd ↦ he.2 ?_⟩
          have := (f.isDanglingEdge_edgeEquiv_iff hG
            (f.edgeEquiv.symm ⟨e.val, DV19.edgeSet_deleteDangling_subset e.prop⟩)).mpr hd
          simpa using this⟩
      left_inv := fun e ↦ by simp
      right_inv := fun e ↦ by simp }
  map_isLink_iff := by
    rintro ⟨e, he⟩ ⟨x, hx⟩ ⟨y, hy⟩
    simp only [Equiv.coe_fn_mk, deleteDangling_isLink]
    rw [f.map_isLink_iff, f.isDanglingEdge_edgeEquiv_iff hG, f.isDanglingVertex_vertexEquiv_iff hG,
      f.isDanglingVertex_vertexEquiv_iff hG]

/-- `Graph.Iso.deleteDangling` acts on edges as the isomorphism. -/
@[simp] theorem deleteDangling_edgeEquiv [Finite V(G)] (f : G.Iso H) (hG : G.Connected)
    (e : E(G.deleteDangling)) : ((f.deleteDangling hG).edgeEquiv e).val =
      (f.edgeEquiv ⟨e.val, DV19.edgeSet_deleteDangling_subset e.prop⟩).val :=
  rfl

/-- `Graph.Iso.deleteDangling` acts on vertices as the isomorphism. -/
@[simp] theorem deleteDangling_vertexEquiv [Finite V(G)] (f : G.Iso H) (hG : G.Connected)
    (x : V(G.deleteDangling)) : ((f.deleteDangling hG).vertexEquiv x).val =
      (f.vertexEquiv ⟨x.val, vertexSet_deleteDangling_subset x.prop⟩).val :=
  rfl

end Graph.Iso

namespace DV19

section Invariance

variable {α β α' β' α₀ β₀ : Type*}

namespace IsChainLabel

variable {G : Graph α β} {K : Graph α₀ β₀} {σ : α₀ → α} {lab : β → β₀}

/-- A certificate whose label classes have total lengths `ℓK` identifies `(K, ℓK)` with the
combinatorial type of `G` and its chain lengths: `DV19.IsChainLabel.iso` sends the edge `k` to its
label class. -/
theorem isLengthIso [Finite V(G)] [Finite E(G)] (hc : IsChainLabel G K σ lab) {ℓ : β → ℝ}
    {ℓK : β₀ → ℝ}
    (hℓ : ∀ k ∈ E(K), ∑ᶠ f ∈ {f | f ∈ E(G.deleteDangling) ∧ lab f = k}, ℓ f = ℓK k) :
    IsLengthIso K ℓK (combinatorialType G) (chainLength ℓ) :=
  ⟨hc.iso, fun k ↦ by rw [hc.iso_edgeEquiv]; exact hℓ k.val k.prop⟩

/-- The certificate of the combinatorial type itself: its label classes are the chains. -/
theorem exists_self [Finite V(G)] [Finite E(G)] (hG : G.Connected) (hg : 2 ≤ G.genus) :
    ∃ σ lab, IsChainLabel G (combinatorialType G) σ lab ∧
      ∀ k ∈ E(combinatorialType G), {f | f ∈ E(G.deleteDangling) ∧ lab f = k} = k := by
  obtain ⟨σ, lab, hc, -, hcl⟩ := IsChainLabel.exists_of_iso_eq hG hg (Iso.refl _)
  exact ⟨σ, lab, hc, fun k hk ↦ by simpa [Iso.refl_edgeEquiv] using hcl k hk⟩

end IsChainLabel

variable {G : Graph α β}

/-- A finite connected graph with all valencies at least 3 is isomorphic to its combinatorial type,
with its lengths: no vertex of `G̃ = G` is divalent, so the chains are single edges. -/
theorem isLengthIso_combinatorialType_of_three_le [Finite V(G)] [Finite E(G)]
    (hG : G.Connected) (h3 : ∀ x ∈ V(G), 3 ≤ G.degree x) (ℓ : β → ℝ) :
    IsLengthIso G ℓ (DV19.combinatorialType G) (chainLength ℓ) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hG.nonempty
  have hsum := sum_toFinset_degree (G := G)
  have hgV : 1 ≤ G.genus := by
    rw [genus_def]
    have hV : 0 < V(G).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x₀, hx₀⟩
    have h3' : 3 * V(G).ncard ≤ 2 * E(G).ncard := by
      rw [← hsum, Set.ncard_eq_toFinset_card V(G) (Set.toFinite _)]
      calc 3 * (Set.toFinite V(G)).toFinset.card = ∑ x ∈ (Set.toFinite V(G)).toFinset, 3 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun x hx ↦ h3 x ((Set.Finite.mem_toFinset _).mp hx)
    omega
  have hcore : G.deleteDangling = G :=
    deleteDangling_eq_of_le' hG hgV le_rfl ⟨x₀, hx₀⟩ (fun x hx ↦ (h3 x hx).trans' (by norm_num))
      rfl
  have hess : essentialVertices G = V(G) := by
    ext x
    simp only [essentialVertices, hcore, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by have := h3 x h; omega⟩⟩
  have hc : IsChainLabel G G _root_.id _root_.id := by
    refine ⟨fun f hf ↦ ?_, fun f g hfg ↦ ?_, fun f _ g _ hfg ↦ ?_, ?_, fun e he a ha ↦ ?_⟩
    · rw [hcore] at hf
      exact hf
    · obtain ⟨x, hx, hf, -⟩ := hfg
      rw [hcore] at hx hf
      have := h3 x hf.vertex_mem
      omega
    · rw [show f = g from hfg]
      exact .refl _
    · rw [hess]
      exact Set.bijOn_id _
    · have hset : {f | f ∈ E(G.deleteDangling) ∧ _root_.id f = e} = {e} := by
        ext f
        simp only [hcore, id_eq, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ he, h⟩⟩
      rw [hset, finsum_mem_singleton, hcore]
      rfl
  refine hc.isLengthIso fun k hk ↦ ?_
  have hset : {f | f ∈ E(G.deleteDangling) ∧ _root_.id f = k} = {k} := by
    ext f
    simp only [hcore, id_eq, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hk, h⟩⟩
  rw [hset, finsum_mem_singleton]

/-- DV19, §1.3: an isomorphism of realizations induces one of their combinatorial types with
the chain lengths. -/
theorem IsLengthIso.combinatorialType {G₁ : Graph α β} {G₂ : Graph α' β'} [Finite V(G₁)]
    [Finite E(G₁)] [Finite V(G₂)] [Finite E(G₂)] {ℓ₁ : β → ℝ} {ℓ₂ : β' → ℝ}
    (h : IsLengthIso G₁ ℓ₁ G₂ ℓ₂) (hG : G₁.Connected) (hg : 2 ≤ G₁.genus) :
    IsLengthIso (DV19.combinatorialType G₁) (chainLength ℓ₁) (DV19.combinatorialType G₂)
      (chainLength ℓ₂) := by
  classical
  obtain ⟨f, hf⟩ := h
  obtain ⟨σ, lab, hc, hcl⟩ := IsChainLabel.exists_self hG hg
  obtain ⟨x₀, hx₀⟩ := hG.nonempty
  have : Nonempty α' := ⟨(f.vertexEquiv ⟨x₀, hx₀⟩).val⟩
  have : Nonempty (Set β) := ⟨∅⟩
  set ψ := f.deleteDangling hG
  obtain ⟨σ₂, lab₂, hc₂, -, hlab₂⟩ := hc.exists_of_iso_deleteDangling ψ
  refine hc₂.isLengthIso fun k hk ↦ ?_
  -- the class of `k` for `G₂` is the image under `f` of its class for `G₁`, the chain `k`
  obtain ⟨x₁, hx₁, -⟩ := exists_eq_chain_of_mem_edgeSet hk
  have : Nonempty β' := ⟨(f.edgeEquiv ⟨x₁, edgeSet_deleteDangling_subset hx₁⟩).val⟩
  let e : β → β' := fun x ↦ if hx : x ∈ E(G₁) then (f.edgeEquiv ⟨x, hx⟩).val else
    Classical.arbitrary β'
  have he : ∀ x (hx : x ∈ E(G₁.deleteDangling)), e x = (ψ.edgeEquiv ⟨x, hx⟩).val := fun x hx ↦ by
    simp only [e, edgeSet_deleteDangling_subset hx, ↓reduceDIte, ψ, Iso.deleteDangling_edgeEquiv]
  have hbij : Set.BijOn e {x | x ∈ E(G₁.deleteDangling) ∧ lab x = k}
      {y | y ∈ E(G₂.deleteDangling) ∧ lab₂ y = k} := by
    refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_, fun y hy ↦ ?_⟩
    · rw [he x hx.1]
      exact ⟨(ψ.edgeEquiv _).prop, by rw [hlab₂ x hx.1]; exact hx.2⟩
    · rw [he x hx.1, he y hy.1] at hxy
      exact congrArg Subtype.val (ψ.edgeEquiv.injective (Subtype.ext hxy))
    · obtain ⟨⟨x, hx⟩, hxy⟩ := ψ.edgeEquiv.surjective ⟨y, hy.1⟩
      refine ⟨x, ⟨hx, ?_⟩, ?_⟩
      · rw [← hlab₂ x hx, hxy]
        exact hy.2
      · rw [he x hx, hxy]
  change _ = ∑ᶠ x ∈ k, ℓ₁ x
  conv_rhs => rw [← hcl k hk]
  refine (finsum_mem_eq_of_bijOn e hbij fun x hx ↦ ?_).symm
  simp only [e, edgeSet_deleteDangling_subset hx.1, ↓reduceDIte]
  exact (hf ⟨x, _⟩).symm

end Invariance

namespace Realization

/-- DV19, §1.2. A realization is *essential* if it has no divalent vertex: its vertices are the
essential vertices of its metric graph. -/
def IsEssential (Γ : Realization) : Prop :=
  ∀ x ∈ V(Γ.graph), Γ.graph.degree x ≠ 2

/-- DV19, §1.3. The realization `(H, ℓ_H)` of the combinatorial type of `Γ`: the graph
`DV19.combinatorialType Γ.graph`, whose edges are chains of edges of `Γ`, and the length of a chain
is the sum of the lengths of its edges. For genus at least 2 it realizes the paper's `𝐇` in its
essential model. -/
noncomputable def combinatorialType (Γ : Realization) : Realization where
  V := Γ.V
  E := Set Γ.E
  graph := DV19.combinatorialType Γ.graph
  length := chainLength Γ.length
  finite_vertexSet := Γ.finite_vertexSet.subset fun _ hx ↦ by
    have hx' : _ ∈ V(Γ.graph.deleteDangling) := hx.1
    rw [vertexSet_deleteDangling] at hx'
    exact hx'.1
  finite_edgeSet := (Γ.finite_edgeSet.image (chain Γ.graph)).subset fun h hh ↦ by
    obtain ⟨e, he, rfl⟩ := exists_eq_chain_of_mem_edgeSet hh
    exact ⟨e, edgeSet_deleteDangling_subset he, rfl⟩
  length_pos h hh := by
    obtain ⟨e, he, rfl⟩ := exists_eq_chain_of_mem_edgeSet hh
    refine finsum_cond_pos (fun f hf ↦ (Γ.length_pos f (chain_subset_edgeSet e hf)).le)
      ⟨e, mem_chain_self he, Γ.length_pos e (edgeSet_deleteDangling_subset he)⟩ ?_
    exact (Γ.finite_edgeSet.subset (chain_subset_edgeSet e)).inter_of_right _

section Moves

variable {Γ Γ' : Realization}

/-- A move keeps connectivity, both ways, and the genus. -/
theorem TropMove.connected_iff_and_genus_eq (h : TropMove Γ Γ') :
    (Γ.graph.Connected ↔ Γ'.graph.Connected) ∧ Γ'.genus = Γ.genus := by
  have : Finite V(Γ.graph) := Γ.finite_vertexSet.to_subtype
  have : Finite E(Γ.graph) := Γ.finite_edgeSet.to_subtype
  rcases h with (⟨⟨f, -⟩⟩ | ⟨G', ℓ', hs, ⟨f, -⟩⟩) | ⟨G', ℓ', ha, ⟨f, -⟩⟩
  · exact ⟨f.connected_iff.symm, f.genus_eq⟩
  · have : Finite V(G') := (hs.finite_vertexSet Γ.finite_vertexSet).to_subtype
    have : Finite E(G') := (hs.finite_edgeSet Γ.finite_edgeSet).to_subtype
    exact ⟨hs.connected_iff.symm.trans f.connected_iff.symm,
      (f.genus_eq.trans hs.genus_eq : Γ'.graph.genus = Γ.graph.genus)⟩
  · have : Finite V(G') := (ha.finite_vertexSet Γ.finite_vertexSet).to_subtype
    have : Finite E(G') := (ha.finite_edgeSet Γ.finite_edgeSet).to_subtype
    exact ⟨ha.connected_iff.symm.trans f.connected_iff.symm,
      (f.genus_eq.trans ha.genus_eq : Γ'.graph.genus = Γ.graph.genus)⟩

/-- Equivalent realizations under isometry and tropical modification are connected together and
have the same genus. -/
theorem TropEquiv.connected_iff_and_genus_eq (h : Γ.TropEquiv Γ') :
    (Γ.graph.Connected ↔ Γ'.graph.Connected) ∧ Γ'.genus = Γ.genus := by
  induction h with
  | rel _ _ h => exact h.connected_iff_and_genus_eq
  | refl => exact ⟨Iff.rfl, rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ _ _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₂.2.trans ih₁.2⟩

/-- DV19, §1.3: a move keeps the combinatorial type `(H, ℓ_H)` up to isomorphism of realizations,
for a connected realization of genus at least 2. -/
theorem TropMove.isLengthIso (h : TropMove Γ Γ') (hΓ : Γ.graph.Connected) (hg : 2 ≤ Γ.genus) :
    IsLengthIso (DV19.combinatorialType Γ.graph) (chainLength Γ.length)
      (DV19.combinatorialType Γ'.graph) (chainLength Γ'.length) := by
  have : Finite V(Γ.graph) := Γ.finite_vertexSet.to_subtype
  have : Finite E(Γ.graph) := Γ.finite_edgeSet.to_subtype
  have : Finite V(Γ'.graph) := Γ'.finite_vertexSet.to_subtype
  have : Finite E(Γ'.graph) := Γ'.finite_edgeSet.to_subtype
  have hg' : 2 ≤ Γ.graph.genus := hg
  obtain ⟨σ, lab, hc, hcl⟩ := IsChainLabel.exists_self hΓ hg'
  rcases h with (⟨hi⟩ | ⟨G', ℓ', hs, hi⟩) | ⟨G', ℓ', ha, hi⟩
  · exact hi.combinatorialType hΓ hg'
  · have : Finite V(G') := (hs.finite_vertexSet Γ.finite_vertexSet).to_subtype
    have : Finite E(G') := (hs.finite_edgeSet Γ.finite_edgeSet).to_subtype
    obtain ⟨lab', hc', hsum⟩ := hc.isSubdivision hs hΓ (by omega)
    refine (hc'.isLengthIso fun k hk ↦ ?_).trans
      (hi.combinatorialType (hs.connected_iff.mpr hΓ) (by rw [hs.genus_eq]; exact hg'))
    rw [hsum, hcl k hk]
    rfl
  · have : Finite V(G') := (ha.finite_vertexSet Γ.finite_vertexSet).to_subtype
    have : Finite E(G') := (ha.finite_edgeSet Γ.finite_edgeSet).to_subtype
    have hcore := ha.deleteDangling_eq hΓ (by omega)
    have hℓ : ∀ f ∈ E(Γ.graph), ℓ' f = Γ.length f := by
      obtain ⟨-, -, -, -, -, -, -, -, h⟩ := ha
      exact h
    refine ((hc.congr_deleteDangling hcore.symm).isLengthIso fun k hk ↦ ?_).trans
      (hi.combinatorialType (ha.connected_iff.mpr hΓ) (by rw [ha.genus_eq]; exact hg'))
    rw [hcore, finsum_mem_congr rfl fun f (hf : f ∈ {f | f ∈ E(Γ.graph.deleteDangling) ∧
      lab f = k}) ↦ hℓ f (edgeSet_deleteDangling_subset hf.1), hcl k hk]
    rfl

/-- DV19, §1.3: equivalent realizations under isometry and tropical modification have isomorphic
combinatorial types with their lengths, for connected realizations of genus at least 2. -/
theorem TropEquiv.isLengthIso (h : Γ.TropEquiv Γ') (hΓ : Γ.graph.Connected) (hg : 2 ≤ Γ.genus) :
    IsLengthIso (DV19.combinatorialType Γ.graph) (chainLength Γ.length)
      (DV19.combinatorialType Γ'.graph) (chainLength Γ'.length) := by
  revert hΓ hg
  induction h with
  | rel _ _ h => exact h.isLengthIso
  | refl => exact fun _ _ ↦ IsLengthIso.refl _ _
  | symm x y hxy ih =>
    intro hΓ hg
    have hc := TropEquiv.connected_iff_and_genus_eq hxy
    exact (ih (hc.1.mpr hΓ) (hc.2 ▸ hg)).symm
  | trans x y z hxy hyz ih₁ ih₂ =>
    intro hΓ hg
    have hc := TropEquiv.connected_iff_and_genus_eq hxy
    exact (ih₁ hΓ hg).trans (ih₂ (hc.1.mp hΓ) (hc.2.symm ▸ hg))

end Moves

/-- DV19, Lemma 5. If `Γ` has genus at least 2 and `Γ'` is equivalent to `Γ` under isometry and
tropical modification, and the graph of `Γ'` has minimum valency at least three, then `Γ'` is
isomorphic, with its lengths, to the combinatorial type `(H, ℓ_H)` of `Γ`. -/
theorem isLengthIso_combinatorialType {Γ Γ' : Realization} (hΓ : Γ.graph.Connected)
    (hg : 2 ≤ Γ.genus) (h : Γ'.TropEquiv Γ) (h3 : ∀ x ∈ V(Γ'.graph), 3 ≤ Γ'.graph.degree x) :
    IsLengthIso Γ'.graph Γ'.length (DV19.combinatorialType Γ.graph) (chainLength Γ.length) := by
  have : Finite V(Γ'.graph) := Γ'.finite_vertexSet.to_subtype
  have : Finite E(Γ'.graph) := Γ'.finite_edgeSet.to_subtype
  have hc := TropEquiv.connected_iff_and_genus_eq h
  have hΓ' : Γ'.graph.Connected := hc.1.mpr hΓ
  exact (isLengthIso_combinatorialType_of_three_le hΓ' h3 _).trans
    (h.isLengthIso hΓ' (hc.2.symm ▸ hg))

end Realization

end DV19

namespace DV19

variable {α β β' : Type*}

/-- Relabelling the edges along an embedding is an isomorphism of realizations. -/
theorem isLengthIso_mapEdge (G : Graph α β) (f : β ↪ β') (ℓ : β' → ℝ) :
    IsLengthIso G (ℓ ∘ f) (G.mapEdge f) ℓ :=
  ⟨Iso.mapEdge f G, fun _ ↦ rfl⟩

namespace Realization

/-- DV19, §1.3: if `Γ` is equivalent to a connected realization `Γ₁` of genus at least 2 that is
equivalent to its combinatorial type, then so is `Γ`: the combinatorial types of `Γ` and `Γ₁` are
isomorphic with their lengths. -/
theorem TropEquiv.tropEquiv_combinatorialType {Γ Γ₁ : Realization} (h : Γ.TropEquiv Γ₁)
    (hΓ₁ : Γ₁.graph.Connected) (hg₁ : 2 ≤ Γ₁.genus) (h₁ : Γ₁.TropEquiv Γ₁.combinatorialType) :
    Γ.TropEquiv Γ.combinatorialType := by
  have hiso := TropEquiv.isLengthIso (TropEquiv.equivalence.symm h) hΓ₁ hg₁
  exact TropEquiv.equivalence.trans h (TropEquiv.equivalence.trans h₁
    (Relation.EqvGen.rel _ _ (.isometry (.iso hiso))))

/-- Deleting a leaf: a graph with a vertex `v` whose only edge `f` goes to `z ≠ v` arises from
`G - v` by attaching the leaf edge `f`, with any lengths. -/
theorem _root_.DV19.isLeafAttachment_deleteVerts {α β : Type*} {G : Graph α β} (ℓ : β → ℝ)
    {v z : α} {f : β} (hinc : G.incidenceSet v = {f}) (hf : G.IsLink f v z) (hzv : z ≠ v) :
    IsLeafAttachment G ℓ (G.deleteVerts {v}) ℓ := by
  have hv : v ∈ V(G) := hf.left_mem
  refine ⟨z, v, f, ?_, ?_, ?_, ?_, fun f' u w ↦ ?_, fun _ _ ↦ rfl⟩
  · rw [vertexSet_deleteVerts]
    exact ⟨hf.right_mem, hzv⟩
  · simp
  · rw [edgeSet_deleteVerts_singleton, hinc]
    simp
  · rw [vertexSet_deleteVerts, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hv]
  · rw [deleteVerts_isLink]
    constructor
    · intro h
      by_cases huw : u = v ∨ w = v
      · have hf' : f' ∈ G.incidenceSet v := by
          rcases huw with rfl | rfl
          exacts [⟨w, h⟩, ⟨u, h.symm⟩]
        rw [hinc, Set.mem_singleton_iff] at hf'
        subst hf'
        refine .inr ⟨rfl, ?_⟩
        rcases huw with rfl | rfl
        · rw [h.right_unique hf, Sym2.eq_swap]
        · rw [h.symm.right_unique hf]
      · push Not at huw
        exact .inl ⟨h, huw.1, huw.2⟩
    · rintro (h | ⟨rfl, hs⟩)
      · exact h.1
      · exact hf.symm.isLink_iff_sym2_eq.mpr hs.symm

/-- Deleting a leaf: a realization with a vertex `v` whose only edge `f` goes to `z ≠ v` arises by
attaching a leaf edge to a realization with one vertex less. -/
theorem exists_tropMove_of_incidenceSet_eq_singleton (Γ : Realization) {v z : Γ.V} {f : Γ.E}
    (hinc : Γ.graph.incidenceSet v = {f}) (hf : Γ.graph.IsLink f v z) (hzv : z ≠ v) :
    ∃ Γ₁ : Realization, TropMove Γ₁ Γ ∧ V(Γ₁.graph).ncard < V(Γ.graph).ncard := by
  have hv : v ∈ V(Γ.graph) := hf.left_mem
  have hE : E(Γ.graph.deleteVerts {v}) ⊆ E(Γ.graph) := IsSubgraph.edgeSet_mono deleteVerts_le
  let Γ₁ : Realization :=
    { V := Γ.V
      E := Γ.E
      graph := Γ.graph.deleteVerts {v}
      length := Γ.length
      finite_vertexSet := Γ.finite_vertexSet.subset (by
        rw [vertexSet_deleteVerts]
        exact Set.sdiff_subset)
      finite_edgeSet := Γ.finite_edgeSet.subset hE
      length_pos := fun e he ↦ Γ.length_pos e (hE he) }
  refine ⟨Γ₁, .attachLeaf Γ.graph Γ.length (isLeafAttachment_deleteVerts Γ.length hinc hf hzv)
    (IsLengthIso.refl _ _), ?_⟩
  have hlt := Set.ncard_sdiff_singleton_lt_of_mem hv Γ.finite_vertexSet
  rw [← vertexSet_deleteVerts] at hlt
  exact hlt

/-- Smoothing the vertex `v` of `G`: `v` and its edges are replaced by one new edge `none` from `x`
to `y`, and the other edges are relabelled by `some`. -/
def _root_.DV19.smoothAt {α β : Type*} (G : Graph α β) (v x y : α) : Graph α (Option β) :=
  ((G.deleteVerts {v}).mapEdge Function.Embedding.some).addEdge none x y

theorem _root_.DV19.smoothAt_isLink {α β : Type*} {G : Graph α β} {v x y : α} {o : Option β}
    {u w : α} : (smoothAt G v x y).IsLink o u w ↔
      (∃ e, some e = o ∧ G.IsLink e u w ∧ u ≠ v ∧ w ≠ v) ∨ (o = none ∧ s(u, w) = s(x, y)) := by
  simp only [smoothAt, addEdge_isLink, mapEdge_isLink, deleteVerts_isLink, Set.mem_singleton_iff,
    Function.Embedding.some_apply]
  constructor
  · rintro (⟨h, -⟩ | h)
    exacts [.inl h, .inr h]
  · rintro (⟨e, rfl, h⟩ | h)
    exacts [.inl ⟨⟨e, rfl, h⟩, Option.some_ne_none e⟩, .inr h]

theorem _root_.DV19.vertexSet_smoothAt {α β : Type*} {G : Graph α β} {v x y : α}
    (hx : x ∈ V(G)) (hy : y ∈ V(G)) (hxv : x ≠ v) (hyv : y ≠ v) :
    V(smoothAt G v x y) = V(G) \ {v} := by
  simp only [smoothAt, vertexSet_addEdge, vertexSet_mapEdge, vertexSet_deleteVerts]
  rw [Set.insert_eq_of_mem (show y ∈ V(G) \ {v} from ⟨hy, hyv⟩),
    Set.insert_eq_of_mem (show x ∈ V(G) \ {v} from ⟨hx, hxv⟩)]

theorem _root_.DV19.edgeSet_smoothAt_subset {α β : Type*} (G : Graph α β) (v x y : α) :
    E(smoothAt G v x y) ⊆ insert none (Function.Embedding.some '' E(G)) := by
  simp only [smoothAt, edgeSet_addEdge, edgeSet_mapEdge]
  exact Set.insert_subset_insert (Set.image_mono (IsSubgraph.edgeSet_mono deleteVerts_le))

/-- Smoothing undoes a subdivision, the facts of `DV19.IsSubdivision` with their witnesses: `G`,
relabelled by `some`, subdivides the edge `none` of `smoothAt G v x y` at `v` into `some e₁` and
`some e₂`, when the two edges at `v`, `e₁` to `x` and `e₂` to `y`, are not loops. -/
theorem _root_.DV19.mapEdge_some_subdivides_smoothAt {α β : Type*} {G : Graph α β} {v x y : α}
    {e₁ e₂ : β} (hinc : G.incidenceSet v = {e₁, e₂}) (h12 : e₁ ≠ e₂) (h₁ : G.IsLink e₁ v x)
    (h₂ : G.IsLink e₂ v y) (hxv : x ≠ v) (hyv : y ≠ v) :
    (smoothAt G v x y).IsLink none x y ∧ v ∉ V(smoothAt G v x y) ∧
      some e₁ ∉ E(smoothAt G v x y) ∧ some e₂ ∉ E(smoothAt G v x y) ∧ some e₁ ≠ some e₂ ∧
      V(G.mapEdge Function.Embedding.some) = insert v V(smoothAt G v x y) ∧
      ∀ o a b, (G.mapEdge Function.Embedding.some).IsLink o a b ↔
        ((smoothAt G v x y).IsLink o a b ∧ o ≠ none) ∨ (o = some e₁ ∧ s(a, b) = s(x, v)) ∨
          (o = some e₂ ∧ s(a, b) = s(v, y)) := by
  have hv : v ∈ V(G) := h₁.left_mem
  -- the edges at `v` are `e₁` and `e₂`
  have hat : ∀ e u w, G.IsLink e u w → (u = v ∨ w = v) → e = e₁ ∨ e = e₂ := by
    intro e u w h huw
    have he : e ∈ G.incidenceSet v := by
      rcases huw with rfl | rfl
      exacts [⟨w, h⟩, ⟨u, h.symm⟩]
    rwa [hinc, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  have hVK : V(smoothAt G v x y) = V(G) \ {v} :=
    vertexSet_smoothAt h₁.right_mem h₂.right_mem hxv hyv
  have hnot : ∀ e, e = e₁ ∨ e = e₂ → some e ∉ E(smoothAt G v x y) := by
    rintro e he hK'
    obtain ⟨u, w, huw⟩ := exists_isLink_of_mem_edgeSet hK'
    rcases smoothAt_isLink.mp huw with ⟨e', he', h, hu, hw⟩ | ⟨h, -⟩
    · rw [Option.some_inj] at he'
      subst he'
      rcases he with rfl | rfl
      · rcases h₁.eq_and_eq_or_eq_and_eq h with ⟨h', -⟩ | ⟨h', -⟩
        exacts [hu h'.symm, hw h'.symm]
      · rcases h₂.eq_and_eq_or_eq_and_eq h with ⟨h', -⟩ | ⟨h', -⟩
        exacts [hu h'.symm, hw h'.symm]
    · exact Option.some_ne_none e h
  refine ⟨smoothAt_isLink.mpr (.inr ⟨rfl, rfl⟩), ?_, hnot e₁ (.inl rfl), hnot e₂ (.inr rfl),
    by simp [h12], ?_, fun o u w ↦ ?_⟩
  · rw [hVK]
    simp
  · rw [vertexSet_mapEdge, hVK, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hv]
  · rw [smoothAt_isLink]
    rcases o with _ | e
    · simp
    · have hl : (G.mapEdge Function.Embedding.some).IsLink (some e) u w ↔ G.IsLink e u w :=
        mapEdge_isLink_apply (f := Function.Embedding.some)
      simp only [hl, Option.some_inj, exists_eq_left, ne_eq, reduceCtorEq, not_false_eq_true,
        and_true, false_and, or_false]
      by_cases he₁ : e = e₁
      · subst he₁
        rw [h₁.isLink_iff_sym2_eq, Sym2.eq_swap (a := x)]
        simp only [h12, false_and, or_false, true_and]
        constructor
        · exact fun h ↦ .inr h.symm
        · rintro (⟨h, hu, hw⟩ | h)
          · rcases Sym2.eq_iff.mp h with ⟨h', -⟩ | ⟨h', -⟩
            exacts [absurd h'.symm hu, absurd h'.symm hw]
          · exact h.symm
      · by_cases he₂ : e = e₂
        · subst he₂
          rw [h₂.isLink_iff_sym2_eq]
          simp only [he₁, false_and, false_or, true_and]
          constructor
          · exact fun h ↦ .inr h.symm
          · rintro (⟨h, hu, hw⟩ | h)
            · rcases Sym2.eq_iff.mp h with ⟨h', -⟩ | ⟨h', -⟩
              exacts [absurd h'.symm hu, absurd h'.symm hw]
            · exact h.symm
        · simp only [he₁, he₂, false_and, or_false]
          refine ⟨fun h ↦ ⟨h, fun hu ↦ ?_, fun hw ↦ ?_⟩, fun h ↦ h.1⟩
          · rcases hat e u w h (.inl hu) with h' | h'
            exacts [he₁ h', he₂ h']
          · rcases hat e u w h (.inr hw) with h' | h'
            exacts [he₁ h', he₂ h']

/-- Smoothing undoes a subdivision: `G`, relabelled by `some`, is a subdivision of
`smoothAt G v x y`, when the two edges at `v`, `e₁` to `x` and `e₂` to `y`, are not loops. -/
theorem _root_.DV19.isSubdivision_smoothAt {α β : Type*} {G : Graph α β} {v x y : α}
    {e₁ e₂ : β} (hinc : G.incidenceSet v = {e₁, e₂}) (h12 : e₁ ≠ e₂) (h₁ : G.IsLink e₁ v x)
    (h₂ : G.IsLink e₂ v y) (hxv : x ≠ v) (hyv : y ≠ v) (ℓ : Option β → ℝ)
    (hℓ : ℓ (some e₁) + ℓ (some e₂) = ℓ none) :
    IsSubdivision (G.mapEdge Function.Embedding.some) ℓ (smoothAt G v x y) ℓ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mapEdge_some_subdivides_smoothAt hinc h12 h₁ h₂ hxv hyv
  exact ⟨none, x, y, v, some e₁, some e₂, h1, h2, h3, h4, h5, h6, h7, fun _ _ _ ↦ rfl, hℓ⟩

/-- Smoothing a divalent vertex: a realization with a vertex `v` whose two edges `e₁`, `e₂` are not
loops arises, by subdividing an edge and relabelling the edges by `some`, from a realization with
one vertex less: `v`, `e₁` and `e₂` replaced by a new edge `none` of length `ℓ e₁ + ℓ e₂`. -/
theorem exists_isometryMove_of_incidenceSet_eq_pair (Γ : Realization) {v x y : Γ.V}
    {e₁ e₂ : Γ.E} (hinc : Γ.graph.incidenceSet v = {e₁, e₂}) (h12 : e₁ ≠ e₂)
    (h₁ : Γ.graph.IsLink e₁ v x) (h₂ : Γ.graph.IsLink e₂ v y) (hxv : x ≠ v) (hyv : y ≠ v) :
    ∃ Γ₁ : Realization, IsometryMove Γ₁ Γ ∧ V(Γ₁.graph).ncard < V(Γ.graph).ncard ∧
      (∀ w ∈ V(Γ.graph), w ≠ v → ∃ w' ∈ V(Γ₁.graph), Γ₁.graph.degree w' = Γ.graph.degree w) ∧
      ∃ o ∈ E(Γ₁.graph), Γ₁.length o = Γ.length e₁ + Γ.length e₂ := by
  set G := Γ.graph with hG
  have hv : v ∈ V(G) := h₁.left_mem
  let K : Graph Γ.V (Option Γ.E) := smoothAt G v x y
  let ℓ₁ : Option Γ.E → ℝ := fun o ↦ o.elim (Γ.length e₁ + Γ.length e₂) Γ.length
  have hK : ∀ o u w, K.IsLink o u w ↔
      (∃ e, some e = o ∧ G.IsLink e u w ∧ u ≠ v ∧ w ≠ v) ∨ (o = none ∧ s(u, w) = s(x, y)) :=
    fun _ _ _ ↦ smoothAt_isLink
  have hVK : V(K) = V(G) \ {v} := vertexSet_smoothAt h₁.right_mem h₂.right_mem hxv hyv
  have hEK : E(K) ⊆ insert none (Function.Embedding.some '' E(G)) :=
    edgeSet_smoothAt_subset G v x y
  let Γ₁ : Realization :=
    { V := Γ.V
      E := Option Γ.E
      graph := K
      length := ℓ₁
      finite_vertexSet := Γ.finite_vertexSet.subset (by rw [hVK]; exact Set.sdiff_subset)
      finite_edgeSet := ((Γ.finite_edgeSet.image _).insert none).subset hEK
      length_pos := by
        intro o ho
        obtain ⟨u, w, huw⟩ := exists_isLink_of_mem_edgeSet ho
        rcases (hK o u w).mp huw with ⟨e, rfl, h, -⟩ | ⟨rfl, -⟩
        · exact Γ.length_pos e h.edge_mem
        · exact add_pos (Γ.length_pos e₁ h₁.edge_mem) (Γ.length_pos e₂ h₂.edge_mem) }
  have hsub : IsSubdivision (G.mapEdge Function.Embedding.some) ℓ₁ K ℓ₁ :=
    isSubdivision_smoothAt hinc h12 h₁ h₂ hxv hyv ℓ₁ rfl
  have hiso : IsLengthIso (G.mapEdge Function.Embedding.some) ℓ₁ Γ.graph Γ.length :=
    (isLengthIso_mapEdge G Function.Embedding.some ℓ₁).symm
  refine ⟨Γ₁, .subdivide (G.mapEdge Function.Embedding.some) ℓ₁ hsub hiso, ?_, fun w hw hwv ↦ ?_,
    none, addEdge_isLink_self.edge_mem, rfl⟩
  · change V(K).ncard < _
    rw [hVK]
    exact Set.ncard_sdiff_singleton_lt_of_mem hv Γ.finite_vertexSet
  · -- the other vertices keep their valencies
    have : Finite E(K) := Γ₁.finite_edgeSet.to_subtype
    obtain ⟨e, x', y', c, f₁, f₂, hl, hc, hf₁, hf₂, hf12, hV', hL', -, -⟩ := hsub
    have hc' : c = v := by
      by_contra hcv
      have : c ∈ V(G.mapEdge Function.Embedding.some) := by rw [hV']; exact Set.mem_insert _ _
      rw [vertexSet_mapEdge] at this
      exact hc (show c ∈ V(K) by rw [hVK]; exact ⟨this, hcv⟩)
    have hwc : w ≠ c := hc' ▸ hwv
    refine ⟨w, show w ∈ V(K) by rw [hVK]; exact ⟨hw, hwv⟩, ?_⟩
    have h1 := IsSubdivision.degree_eq_of_ne hl hf₁ hf₂ hf12 hL' hwc
    have h2 := (Iso.mapEdge Function.Embedding.some G).degree_vertexEquiv ⟨w, hw⟩
    rw [Iso.mapEdge_vertexEquiv] at h2
    change K.degree w = G.degree w
    rw [← h1, h2]

/-- A vertex of valency less than 3 with an edge that is not a loop is a leaf or a divalent vertex
without loops: it is deleted (`DV19.Realization.exists_tropMove_of_incidenceSet_eq_singleton`) or
smoothed (`DV19.Realization.exists_isometryMove_of_incidenceSet_eq_pair`) by one move, to a
realization with one vertex less. -/
theorem exists_tropMove_of_degree_lt_three_of_isLink (Γ : Realization) {v x : Γ.V} {e₁ : Γ.E}
    (hv3 : Γ.graph.degree v < 3) (h₁ : Γ.graph.IsLink e₁ v x) (hxv : x ≠ v) :
    ∃ Γ₁ : Realization, TropMove Γ₁ Γ ∧ V(Γ₁.graph).ncard < V(Γ.graph).ncard := by
  have : Finite E(Γ.graph) := Γ.finite_edgeSet.to_subtype
  have hsub : Γ.graph.loopSet v ⊆ Γ.graph.incidenceSet v := fun e he ↦ IsLink.inc_left he
  rw [degree_def, incidenceCount_def] at hv3
  have hlt : (Γ.graph.loopSet v).ncard < (Γ.graph.incidenceSet v).ncard :=
    Set.ncard_lt_ncard (Set.ssubset_iff_exists.mpr ⟨hsub, e₁, ⟨x, h₁⟩,
      fun h ↦ hxv (h₁.right_unique h)⟩) (Γ.graph.finite_incidenceSet v)
  have hl0 : Γ.graph.loopSet v = ∅ :=
    (Set.ncard_eq_zero (Γ.graph.finite_loopSet v)).mp (by omega)
  have hnl : ∀ e, e ∈ Γ.graph.incidenceSet v → ∃ w, Γ.graph.IsLink e v w ∧ w ≠ v :=
    fun e ⟨w, hw⟩ ↦ ⟨w, hw, fun hwv ↦ by
      have he : e ∈ Γ.graph.loopSet v := by
        subst hwv
        exact hw
      rw [hl0] at he
      exact he⟩
  rcases (by omega : (Γ.graph.incidenceSet v).ncard = 1 ∨
      (Γ.graph.incidenceSet v).ncard = 2) with h1 | h2
  · obtain ⟨f, hf⟩ := Set.ncard_eq_one.mp h1
    have : e₁ = f := by
      have : e₁ ∈ Γ.graph.incidenceSet v := ⟨x, h₁⟩
      rwa [hf, Set.mem_singleton_iff] at this
    subst this
    exact Γ.exists_tropMove_of_incidenceSet_eq_singleton hf h₁ hxv
  · obtain ⟨a, b, hab, hinc⟩ := Set.ncard_eq_two.mp h2
    obtain ⟨xa, ha, hxa⟩ := hnl a (hinc ▸ Set.mem_insert a {b})
    obtain ⟨xb, hb, hxb⟩ := hnl b (hinc ▸ Set.mem_insert_of_mem a (Set.mem_singleton b))
    obtain ⟨Γ₁, hm, hlt, -⟩ :=
      Γ.exists_isometryMove_of_incidenceSet_eq_pair hinc hab ha hb hxa hxb
    exact ⟨Γ₁, .isometry hm, hlt⟩

/-- DV19, §1.3: a connected realization of genus at least 2 with a vertex of valency less than 3
arises by one move from a realization with one vertex less. -/
theorem exists_tropMove_of_degree_lt_three (Γ : Realization) (hΓ : Γ.graph.Connected)
    (hg : 2 ≤ Γ.genus) {v : Γ.V} (hv : v ∈ V(Γ.graph)) (hv3 : Γ.graph.degree v < 3) :
    ∃ Γ₁ : Realization, TropMove Γ₁ Γ ∧ V(Γ₁.graph).ncard < V(Γ.graph).ncard := by
  by_cases hl : ∀ e w, Γ.graph.IsLink e v w → w = v
  · -- every edge at `v` is a loop: the genus is at most 1
    exfalso
    have : Finite E(Γ.graph) := Γ.finite_edgeSet.to_subtype
    have hg' : 2 ≤ Γ.graph.genus := hg
    have hsub : Γ.graph.loopSet v ⊆ Γ.graph.incidenceSet v := fun e he ↦ IsLink.inc_left he
    rw [degree_def, incidenceCount_def] at hv3
    have hgen := hΓ.genus_eq_ncard_incidenceSet hv hl
    have hloop : Γ.graph.loopSet v = Γ.graph.incidenceSet v := by
      refine hsub.antisymm fun e ⟨w, hw⟩ ↦ ?_
      change Γ.graph.IsLink e v v
      exact hl e w hw ▸ hw
    rw [hloop] at hv3
    omega
  · push Not at hl
    obtain ⟨e₁, x, h₁, hxv⟩ := hl
    exact Γ.exists_tropMove_of_degree_lt_three_of_isLink hv3 h₁ hxv

/-- DV19, Lemma 3 (existence of the essential realization), with forward moves: a connected
realization that is not a metric loop arises from an essential one by subdivisions and
isomorphisms (the smoothings of `exists_isEssential_isometric`, read backwards). -/
theorem exists_isEssential_refines (Γ : Realization) (hΓ : Γ.graph.Connected)
    (hloop : ∃ x ∈ V(Γ.graph), Γ.graph.degree x ≠ 2) :
    ∃ Γ' : Realization, Γ'.IsEssential ∧
      Relation.ReflTransGen IsometryMove Γ' Γ := by
  suffices h : ∀ n, ∀ Γ : Realization, V(Γ.graph).ncard = n → Γ.graph.Connected →
      (∃ x ∈ V(Γ.graph), Γ.graph.degree x ≠ 2) →
        ∃ Γ' : Realization, Γ'.IsEssential ∧ Relation.ReflTransGen IsometryMove Γ' Γ from
          h _ Γ rfl hΓ hloop
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Γ hn hΓ hloop
  by_cases he : Γ.IsEssential
  · exact ⟨Γ, he, .refl⟩
  rw [IsEssential] at he
  push Not at he
  obtain ⟨v, hv, hv2⟩ := he
  have : Finite E(Γ.graph) := Γ.finite_edgeSet.to_subtype
  obtain ⟨w, hw, hw2⟩ := hloop
  have hwv : w ≠ v := fun h ↦ hw2 (h ▸ hv2)
  have hsub : Γ.graph.loopSet v ⊆ Γ.graph.incidenceSet v := fun e he ↦ IsLink.inc_left he
  -- an edge at `v` that is not a loop, towards `w`
  obtain ⟨e₁, x, h₁, hxv⟩ := (hΓ.reachable hv hw).exists_isLink_ne (Ne.symm hwv)
  rw [degree_def, incidenceCount_def] at hv2
  have hlt : (Γ.graph.loopSet v).ncard < (Γ.graph.incidenceSet v).ncard :=
    Set.ncard_lt_ncard (Set.ssubset_iff_exists.mpr ⟨hsub, e₁, ⟨x, h₁⟩,
      fun h ↦ hxv (h₁.right_unique h)⟩) (Γ.graph.finite_incidenceSet v)
  have hl0 : Γ.graph.loopSet v = ∅ :=
    (Set.ncard_eq_zero (Γ.graph.finite_loopSet v)).mp (by omega)
  have hnl : ∀ e, e ∈ Γ.graph.incidenceSet v → ∃ w, Γ.graph.IsLink e v w ∧ w ≠ v :=
    fun e ⟨w, hw⟩ ↦ ⟨w, hw, fun hwv ↦ by
      have he : e ∈ Γ.graph.loopSet v := by
        subst hwv
        exact hw
      rw [hl0] at he
      exact he⟩
  have h2 : (Γ.graph.incidenceSet v).ncard = 2 := by
    rw [hl0, Set.ncard_empty] at hv2
    omega
  obtain ⟨a, b, hab, hinc⟩ := Set.ncard_eq_two.mp h2
  obtain ⟨xa, ha, hxa⟩ := hnl a (hinc ▸ Set.mem_insert a {b})
  obtain ⟨xb, hb, hxb⟩ := hnl b (hinc ▸ Set.mem_insert_of_mem a (Set.mem_singleton b))
  obtain ⟨Γ₁, hm, hlt', hdeg, -⟩ :=
    Γ.exists_isometryMove_of_incidenceSet_eq_pair hinc hab ha hb hxa hxb
  have hΓ₁ : Γ₁.graph.Connected :=
    (TropMove.connected_iff_and_genus_eq (.isometry hm)).1.mpr hΓ
  obtain ⟨w', hw', hdw'⟩ := hdeg w hw hwv
  obtain ⟨Γ', he', hiso⟩ := ih _ (hn ▸ hlt') Γ₁ rfl hΓ₁ ⟨w', hw', hdw' ▸ hw2⟩
  exact ⟨Γ', he', hiso.tail hm⟩

/-- DV19, Lemma 3 (existence of the essential realization). A connected realization that is not
a metric loop (some vertex is not divalent) is isometric to an essential realization: smooth the
divalent vertices one at a time (`DV19.Realization.exists_isometryMove_of_incidenceSet_eq_pair`);
a divalent vertex whose edges are loops would be the only vertex. -/
theorem exists_isEssential_isometric (Γ : Realization) (hΓ : Γ.graph.Connected)
    (hloop : ∃ x ∈ V(Γ.graph), Γ.graph.degree x ≠ 2) :
    ∃ Γ' : Realization, Γ'.IsEssential ∧ Γ'.Isometric Γ := by
  obtain ⟨Γ', he', hR⟩ := exists_isEssential_refines Γ hΓ hloop
  exact ⟨Γ', he', Relation.reflTransGen_le_eqvGen _ _ _ hR⟩

/-- DV19, §1.3: "We identify `G` with `G̃` and `𝐆` with `𝐇` under tropical modification", and `𝐇`
is realized by its essential model `(H, ℓ_H)`. By strong induction on the number of vertices: a
leaf is deleted, a divalent vertex smoothed (`DV19.Realization.exists_tropMove_of_degree_lt_three`),
and with all valencies at least 3 the graph is its own combinatorial type. -/
theorem tropEquiv_combinatorialType (Γ : Realization) (hΓ : Γ.graph.Connected)
    (hg : 2 ≤ Γ.genus) : Γ.TropEquiv Γ.combinatorialType := by
  suffices h : ∀ n, ∀ Γ : Realization, V(Γ.graph).ncard = n → Γ.graph.Connected →
      2 ≤ Γ.genus → Γ.TropEquiv Γ.combinatorialType from h _ Γ rfl hΓ hg
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Γ hn hΓ hg
  have : Finite V(Γ.graph) := Γ.finite_vertexSet.to_subtype
  have : Finite E(Γ.graph) := Γ.finite_edgeSet.to_subtype
  by_cases h3 : ∀ x ∈ V(Γ.graph), 3 ≤ Γ.graph.degree x
  · -- every valency is at least 3: `Γ` is its own combinatorial type
    exact .rel _ _ (.isometry (.iso (isLengthIso_combinatorialType_of_three_le hΓ h3 Γ.length)))
  · push Not at h3
    obtain ⟨v, hv, hv3⟩ := h3
    obtain ⟨Γ₁, hm, hlt⟩ := Γ.exists_tropMove_of_degree_lt_three hΓ hg hv hv3
    have hc := hm.connected_iff_and_genus_eq
    have hΓ₁ : Γ₁.graph.Connected := hc.1.mpr hΓ
    have hg₁ : 2 ≤ Γ₁.genus := by rw [← hc.2]; exact hg
    exact TropEquiv.tropEquiv_combinatorialType (Relation.EqvGen.symm _ _ (.rel _ _ hm)) hΓ₁ hg₁
      (ih _ (hn ▸ hlt) Γ₁ rfl hΓ₁ hg₁)

/-- DV19, §1.3, in genus 1, by coarsening moves only: a connected realization of genus 1 arises
from a metric loop on one vertex by a chain of moves, each towards the finer realization. By
strong induction on the number of vertices: some vertex has valency less than 3, since otherwise
the genus is at least 2; if all its edges are loops it is the only vertex and carries the only
edge, and otherwise it is deleted or smoothed
(`DV19.Realization.exists_tropMove_of_degree_lt_three_of_isLink`). -/
theorem exists_reflTransGen_tropMove_loop_of_genus_eq_one (Γ : Realization)
    (hΓ : Γ.graph.Connected) (hg : Γ.genus = 1) :
    ∃ Γ' : Realization, Relation.ReflTransGen TropMove Γ' Γ ∧ ∃ x e, V(Γ'.graph) = {x} ∧
      E(Γ'.graph) = {e} ∧ Γ'.graph.IsLink e x x := by
  suffices h : ∀ n, ∀ Γ : Realization, V(Γ.graph).ncard = n → Γ.graph.Connected →
      Γ.genus = 1 → ∃ Γ' : Realization, Relation.ReflTransGen TropMove Γ' Γ ∧ ∃ x e,
        V(Γ'.graph) = {x} ∧ E(Γ'.graph) = {e} ∧ Γ'.graph.IsLink e x x from h _ Γ rfl hΓ hg
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Γ hn hΓ hg
  have : Finite V(Γ.graph) := Γ.finite_vertexSet.to_subtype
  have : Finite E(Γ.graph) := Γ.finite_edgeSet.to_subtype
  have hg' : Γ.graph.genus = 1 := hg
  -- some vertex has valency less than 3
  obtain ⟨v, hv, hv3⟩ : ∃ v ∈ V(Γ.graph), Γ.graph.degree v < 3 := by
    by_contra! h3
    obtain ⟨x₀, hx₀⟩ := hΓ.nonempty
    have hsum := sum_toFinset_degree (G := Γ.graph)
    have hV : 0 < V(Γ.graph).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x₀, hx₀⟩
    have h3' : 3 * V(Γ.graph).ncard ≤ 2 * E(Γ.graph).ncard := by
      rw [← hsum, Set.ncard_eq_toFinset_card V(Γ.graph) (Set.toFinite _)]
      calc 3 * (Set.toFinite V(Γ.graph)).toFinset.card
            = ∑ x ∈ (Set.toFinite V(Γ.graph)).toFinset, 3 := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun x hx ↦ h3 x ((Set.Finite.mem_toFinset _).mp hx)
    rw [genus_def] at hg'
    omega
  by_cases hl : ∀ e w, Γ.graph.IsLink e v w → w = v
  · -- every edge at `v` is a loop: `v` is the only vertex, with one loop
    have hV : V(Γ.graph) = {v} := by
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨hv, fun w hw ↦ ?_⟩
      by_contra hwv
      obtain ⟨e, u, he, huv⟩ := (hΓ.reachable hv hw).exists_isLink_ne (Ne.symm hwv)
      exact huv (hl e u he)
    have hE : E(Γ.graph) = Γ.graph.incidenceSet v := by
      refine Set.Subset.antisymm (fun e he ↦ ?_) (Γ.graph.incidenceSet_subset_edgeSet v)
      obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet he
      have ha : a = v := hV.subset hab.left_mem
      exact ⟨b, ha ▸ hab⟩
    have h1 : (Γ.graph.incidenceSet v).ncard = 1 := by
      have := hΓ.genus_eq_ncard_incidenceSet hv hl
      omega
    obtain ⟨e, he⟩ := Set.ncard_eq_one.mp h1
    obtain ⟨w, hw⟩ : Γ.graph.Inc e v := by
      have : e ∈ Γ.graph.incidenceSet v := by
        rw [he]
        exact Set.mem_singleton e
      exact this
    exact ⟨Γ, .refl, v, e, hV, hE.trans he, hl e w hw ▸ hw⟩
  · push Not at hl
    obtain ⟨e₁, x, h₁, hxv⟩ := hl
    obtain ⟨Γ₁, hm, hlt⟩ := Γ.exists_tropMove_of_degree_lt_three_of_isLink hv3 h₁ hxv
    have hc := hm.connected_iff_and_genus_eq
    obtain ⟨Γ', h', hloop⟩ := ih _ (hn ▸ hlt) Γ₁ rfl (hc.1.mpr hΓ) (hc.2.symm.trans hg)
    exact ⟨Γ', h'.tail hm, hloop⟩

/-- DV19, §1.3, in genus 1: a connected realization of genus 1 is equivalent under isometry and
tropical modification to a metric loop on one vertex
(`DV19.Realization.exists_reflTransGen_tropMove_loop_of_genus_eq_one`). -/
theorem exists_tropEquiv_loop_of_genus_eq_one (Γ : Realization) (hΓ : Γ.graph.Connected)
    (hg : Γ.genus = 1) :
    ∃ Γ' : Realization, Γ'.TropEquiv Γ ∧ ∃ x e, V(Γ'.graph) = {x} ∧ E(Γ'.graph) = {e} ∧
      Γ'.graph.IsLink e x x := by
  obtain ⟨Γ', h, hloop⟩ := Γ.exists_reflTransGen_tropMove_loop_of_genus_eq_one hΓ hg
  refine ⟨Γ', ?_, hloop⟩
  clear hΓ hg
  induction h with
  | refl => exact .refl _
  | tail _ hm ih => exact ih.trans _ _ _ (.rel _ _ hm)


/-- A connected realization without edges has genus at most `0` (it has one vertex). -/
theorem genus_nonpos_of_edgeSet_eq_empty (Δ : Realization) (hΔ : Δ.graph.Connected)
    (hE : E(Δ.graph) = ∅) : Δ.genus ≤ 0 := by
  obtain ⟨x, hx⟩ := hΔ.nonempty
  have hV : 0 < V(Δ.graph).ncard := (Set.ncard_pos Δ.finite_vertexSet).mpr ⟨x, hx⟩
  change Δ.graph.genus ≤ 0
  rw [genus_def, hE, Set.ncard_empty]
  omega

/-- A realization all of whose vertices are divalent has genus `1`: by the handshake lemma it has
as many edges as vertices. -/
theorem genus_eq_one_of_degree_eq_two (Δ : Realization)
    (h2 : ∀ x ∈ V(Δ.graph), Δ.graph.degree x = 2) : Δ.genus = 1 := by
  classical
  have : Finite V(Δ.graph) := Δ.finite_vertexSet.to_subtype
  have : Finite E(Δ.graph) := Δ.finite_edgeSet.to_subtype
  have hsum := sum_toFinset_degree (G := Δ.graph)
  rw [Finset.sum_congr rfl fun x hx ↦ h2 x ((Set.Finite.mem_toFinset _).mp hx), Finset.sum_const,
    smul_eq_mul, ← Set.ncard_eq_toFinset_card V(Δ.graph) (Set.toFinite _)] at hsum
  change Δ.graph.genus = 1
  rw [genus_def]
  omega

/-- No vertex of valency one: without edges, or with all vertices divalent. -/
theorem leaves_eq_empty (Δ : Realization)
    (h : E(Δ.graph) = ∅ ∨ ∀ x ∈ V(Δ.graph), Δ.graph.degree x = 2) : Δ.leaves = ∅ := by
  have : Finite E(Δ.graph) := Δ.finite_edgeSet.to_subtype
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  change Δ.graph.degree x = 1 at hx
  rcases h with hE | h2
  · have : Δ.graph.degree x = 0 := by
      rw [degree_eq_sum_toFinset_incMult]
      exact Finset.sum_eq_zero fun f hf ↦ ((Set.eq_empty_iff_forall_notMem.mp hE) f
        ((Set.toFinite _).mem_toFinset.mp hf)).elim
    omega
  · have := h2 x (Δ.leaves_subset hx)
    omega

/-- With the gadget of loops of length `L` at the leaves (Background/LeafLoops): genus at least
`2` for an essential connected realization with an edge, at most `0` without edges. -/
theorem genus_leafLoops_cases (Δ : Realization) (hΔ : Δ.graph.Connected) (he : Δ.IsEssential)
    (L : ℝ) (hL : 0 < L) :
    (E(Δ.graph).Nonempty → 2 ≤ (Δ.leafLoops L hL).genus) ∧
      (E(Δ.graph) = ∅ → (Δ.leafLoops L hL).genus ≤ 0) := by
  refine ⟨fun hE ↦ ?_, fun hE ↦ ?_⟩
  · have : Finite V((Δ.leafLoops L hL).graph) := (Δ.leafLoops L hL).finite_vertexSet.to_subtype
    have : Finite E((Δ.leafLoops L hL).graph) := (Δ.leafLoops L hL).finite_edgeSet.to_subtype
    exact two_le_genus_of_three_le ((connected_leafLoops_iff Δ L hL).mpr hΔ).nonempty
      (three_le_degree_leafLoops hΔ he hE L hL)
  · rw [genus_leafLoops, leaves_eq_empty Δ (.inl hE), Set.ncard_empty]
    have := genus_nonpos_of_edgeSet_eq_empty Δ hΔ hE
    push_cast
    omega

/-- A length larger than every edge of `Γ` and of `Γ'`. -/
theorem exists_length_gt (Γ Γ' : Realization) :
    ∃ L : ℝ, 0 < L ∧ (∀ e ∈ E(Γ.graph), Γ.length e < L) ∧ ∀ e ∈ E(Γ'.graph), Γ'.length e < L := by
  have hS := Finset.sum_nonneg fun e he ↦
    (Γ.length_pos e (Γ.finite_edgeSet.mem_toFinset.mp he)).le
  have hS' := Finset.sum_nonneg fun e he ↦
    (Γ'.length_pos e (Γ'.finite_edgeSet.mem_toFinset.mp he)).le
  refine ⟨1 + ∑ e ∈ Γ.finite_edgeSet.toFinset, Γ.length e +
    ∑ e ∈ Γ'.finite_edgeSet.toFinset, Γ'.length e,
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg one_pos hS) hS', fun e he ↦ ?_,
    fun e he ↦ ?_⟩
  · have := Finset.single_le_sum (fun e he ↦
      (Γ.length_pos e (Γ.finite_edgeSet.mem_toFinset.mp he)).le)
      (Γ.finite_edgeSet.mem_toFinset.mpr he)
    exact this.trans_lt ((lt_one_add _).trans_le (le_add_of_nonneg_right hS'))
  · have := Finset.single_le_sum (fun e he ↦
      (Γ'.length_pos e (Γ'.finite_edgeSet.mem_toFinset.mp he)).le)
      (Γ'.finite_edgeSet.mem_toFinset.mpr he)
    exact this.trans_lt (lt_add_of_pos_left _ (add_pos_of_pos_of_nonneg one_pos hS))

/-- DV19, Lemma 3 (uniqueness of the essential realization). Two connected essential
realizations are isometric if and only if they are isomorphic with their lengths. With loops of a
length `L` beyond every edge at the leaves, all valencies are at least `3`, so Lemma 5
(`isLengthIso_combinatorialType`) identifies both with the combinatorial type of one of them; the
loops of length `L` are the new ones, and removing them gives the isomorphism
(`isLengthIso_of_leafLoops`). Without edges both are a single vertex. -/
theorem IsEssential.isometric_iff {Γ Γ' : Realization} (hΓ : Γ.graph.Connected)
    (hΓ' : Γ'.graph.Connected) (he : Γ.IsEssential) (he' : Γ'.IsEssential) :
    Γ.Isometric Γ' ↔ IsLengthIso Γ.graph Γ.length Γ'.graph Γ'.length := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ .rel _ _ (.iso h)⟩
  obtain ⟨L, hL, hΓL, hΓL'⟩ := exists_length_gt Γ Γ'
  have hll := h.leafLoops L hL
  have hgl := (TropEquiv.connected_iff_and_genus_eq hll.tropEquiv).2
  have hgΓ := genus_leafLoops_cases Γ hΓ he L hL
  have hgΓ' := genus_leafLoops_cases Γ' hΓ' he' L hL
  rcases E(Γ.graph).eq_empty_or_nonempty with hE | hE <;>
    rcases E(Γ'.graph).eq_empty_or_nonempty with hE' | hE'
  · -- no edges: one vertex on each side
    have hsub : ∀ Δ : Realization, Δ.graph.Connected → E(Δ.graph) = ∅ →
        ∀ x ∈ V(Δ.graph), ∀ y ∈ V(Δ.graph), x = y := by
      intro Δ hΔ hE x hx y hy
      by_contra hxy
      obtain ⟨e, z, hez, -⟩ := (hΔ.reachable hx hy).exists_isLink_ne hxy
      exact (Set.eq_empty_iff_forall_notMem.mp hE) e hez.edge_mem
    obtain ⟨x, hx⟩ := hΓ.nonempty
    obtain ⟨x', hx'⟩ := hΓ'.nonempty
    have hno : ∀ e : E(Γ.graph), False := fun e ↦ (Set.eq_empty_iff_forall_notMem.mp hE) _ e.prop
    have hno' : ∀ e : E(Γ'.graph), False :=
      fun e ↦ (Set.eq_empty_iff_forall_notMem.mp hE') _ e.prop
    exact ⟨⟨⟨fun _ ↦ ⟨x', hx'⟩, fun _ ↦ ⟨x, hx⟩,
        fun v ↦ Subtype.ext (hsub Γ hΓ hE _ hx _ v.prop),
        fun v ↦ Subtype.ext (hsub Γ' hΓ' hE' _ hx' _ v.prop)⟩,
      ⟨fun e ↦ (hno e).elim, fun e ↦ (hno' e).elim, fun e ↦ (hno e).elim,
        fun e ↦ (hno' e).elim⟩, fun e ↦ (hno e).elim⟩, fun e ↦ (hno e).elim⟩
  · have := hgΓ.2 hE
    have := hgΓ'.1 hE'
    omega
  · have := hgΓ.1 hE
    have := hgΓ'.2 hE'
    omega
  · -- Lemma 5 for both against `Γ'` with loops at the leaves
    have hc' := (connected_leafLoops_iff Γ' L hL).mpr hΓ'
    have hg' := hgΓ'.1 hE'
    have i1 := isLengthIso_combinatorialType hc' hg' hll.tropEquiv
      (three_le_degree_leafLoops hΓ he hE L hL)
    have i2 := isLengthIso_combinatorialType hc' hg' (Relation.EqvGen.refl _)
      (three_le_degree_leafLoops hΓ' he' hE' L hL)
    exact isLengthIso_of_leafLoops hΓL hΓL' (i1.trans i2.symm)

/-- DV19, Lemma 3 and the minimality of the essential model: every realization isometric to a
connected essential realization `Γ` arises from `Γ` by subdivisions and isomorphisms. Its own
essential model (`exists_isEssential_refines`) is isomorphic to `Γ` (`isometric_iff`); a metric
loop (all vertices divalent, genus `1`) cannot be isometric to `Γ`, whose gadget has genus `0`
or at least `2`. -/
theorem IsEssential.refines {Γ Γ' : Realization} (hΓ : Γ.graph.Connected) (he : Γ.IsEssential)
    (h : Γ.Isometric Γ') : Relation.ReflTransGen IsometryMove Γ Γ' := by
  classical
  have hc := TropEquiv.connected_iff_and_genus_eq h.tropEquiv
  have hΓ' := hc.1.mp hΓ
  by_cases hloop : ∃ x ∈ V(Γ'.graph), Γ'.graph.degree x ≠ 2
  · obtain ⟨E', hE', hR⟩ := exists_isEssential_refines Γ' hΓ' hloop
    have hRE : E'.Isometric Γ' := Relation.reflTransGen_le_eqvGen _ _ _ hR
    have hE'c := (TropEquiv.connected_iff_and_genus_eq hRE.tropEquiv).1.mpr hΓ'
    have hiso := (IsEssential.isometric_iff hΓ hE'c he hE').mp
      (h.trans _ _ _ (Relation.EqvGen.symm _ _ hRE))
    exact .head (.iso hiso) hR
  · exfalso
    push Not at hloop
    have hg1 := genus_eq_one_of_degree_eq_two Γ' hloop
    rcases E(Γ.graph).eq_empty_or_nonempty with hE | hE
    · have := genus_nonpos_of_edgeSet_eq_empty Γ hΓ hE
      rw [hc.2] at hg1
      omega
    · obtain ⟨L, hL, -, -⟩ := exists_length_gt Γ Γ'
      have hgl := (TropEquiv.connected_iff_and_genus_eq (h.leafLoops L hL).tropEquiv).2
      rw [genus_leafLoops Γ' L hL, leaves_eq_empty Γ' (.inr hloop), Set.ncard_empty, hg1] at hgl
      have := (genus_leafLoops_cases Γ hΓ he L hL).1 hE
      push_cast at hgl
      omega

end Realization

end DV19
