/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Background.MoveCert
public import DV19.ForMathlib.Graph.AddLoops
public import DV19.ForMathlib.Graph.IsoDegree


/-!
# Loops at the leaves: a gadget for the uniqueness in Lemma 3

DV19, §1.2, Lemma 3 (the essential model is unique). Lemma 5's invariance of the combinatorial type
(Background/Essential) sees only the core, so it forgets the dangling trees. Attaching a loop of
length `L` at every vertex of valency one (`DV19.Realization.leafLoops`, on `Graph.addLoops` of
ForMathlib/Graph/AddLoops) puts every vertex in the core:
* the moves lift: an isomorphism or a subdivision of `Γ` gives one of `Γ.leafLoops L`, since
  both keep the vertices of valency one (`DV19.IsSubdivision.degree_eq_one_iff`), so isometric
  realizations stay isometric (`DV19.Realization.Isometric.leafLoops`);
* for an essential connected `Γ` with an edge every valency becomes at least `3`
  (`DV19.Realization.three_le_degree_leafLoops`), hence the genus at least `2`;
* if `L` exceeds every edge length, an isomorphism with lengths of the two gadgets maps the new
  loops to the new loops and restricts to one of `Γ` and `Γ'`
  (`DV19.Realization.isLengthIso_of_leafLoops`).

## Main definitions

* `DV19.Realization.leaves`, `DV19.Realization.leafLoops`.

## Main statements

* `DV19.IsSubdivision.degree_eq_one_iff`, `DV19.IsSubdivision.addLoops`,
  `DV19.IsLengthIso.addLoops`.
* `DV19.Realization.IsometryMove.leafLoops`, `DV19.Realization.Isometric.leafLoops`.
* `DV19.Realization.three_le_degree_leafLoops`, `DV19.Realization.genus_leafLoops`,
  `DV19.two_le_genus_of_three_le`.
* `DV19.Realization.isLengthIso_of_leafLoops`.
-/

@[expose] public section

open Graph

namespace DV19

variable {α β α' β' : Type*}

/-- A vertex with an edge has positive valency. -/
theorem degree_pos_of_inc {G : Graph α β} [Finite E(G)] {e : β} {x : α} (h : G.Inc e x) :
    0 < G.degree x := by
  rw [degree_eq_sum_toFinset_incMult]
  have h1 := G.one_le_incMult h
  have h2 := Finset.single_le_sum (f := fun f ↦ G.incMult f x) (fun f _ ↦ Nat.zero_le _)
    ((Set.toFinite E(G)).mem_toFinset.mpr h.edge_mem)
  omega

/-- A finite nonempty graph with all valencies at least `3` has genus at least `2`: by the
handshake lemma `2|E| ≥ 3|V|`. -/
theorem two_le_genus_of_three_le {G : Graph α β} [Finite V(G)] [Finite E(G)]
    (hne : V(G).Nonempty) (h3 : ∀ x ∈ V(G), 3 ≤ G.degree x) : 2 ≤ G.genus := by
  classical
  have hsum := sum_toFinset_degree (G := G)
  rw [genus_def]
  have hV : 0 < V(G).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hne
  have h3' : 3 * V(G).ncard ≤ 2 * E(G).ncard := by
    rw [← hsum, Set.ncard_eq_toFinset_card V(G) (Set.toFinite _)]
    calc 3 * (Set.toFinite V(G)).toFinset.card = ∑ x ∈ (Set.toFinite V(G)).toFinset, 3 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun x hx ↦ h3 x ((Set.Finite.mem_toFinset _).mp hx)
  omega

namespace IsSubdivision

variable {G G' : Graph α β} {ℓ ℓ' : β → ℝ}

/-- A subdivision keeps the vertices of valency one: the old vertices keep their valencies and the
new one has valency `2`. -/
theorem degree_eq_one_iff [Finite E(G)] (h : IsSubdivision G' ℓ' G ℓ) (v : α) :
    G'.degree v = 1 ↔ G.degree v = 1 := by
  obtain ⟨e, x, y, c, e₁, e₂, hl, hc, he₁, he₂, h12, hV, hL, -, -⟩ := h
  by_cases hvc : v = c
  · subst hvc
    rw [IsSubdivision.degree_c hl hc he₁ he₂ h12 hL]
    have : G.degree v = 0 := by
      rw [degree_eq_sum_toFinset_incMult]
      exact Finset.sum_eq_zero fun f _ ↦ G.incMult_eq_zero fun (hf : G.Inc f v) ↦
        hc hf.vertex_mem
    omega
  · rw [IsSubdivision.degree_eq_of_ne hl he₁ he₂ h12 hL hvc]

/-- A subdivision of `G` is one of `G` with loops at some vertices of `G`, the loops keeping
their length. -/
theorem addLoops (h : IsSubdivision G' ℓ' G ℓ) {C : Set α} (hC : C ⊆ V(G)) (L : ℝ) :
    IsSubdivision (G'.addLoops C) (Sum.elim ℓ' fun _ ↦ L) (G.addLoops C)
      (Sum.elim ℓ fun _ ↦ L) := by
  obtain ⟨e, x, y, c, e₁, e₂, hl, hc, he₁, he₂, h12, hV, hL, hℓ, hℓ12⟩ := h
  have hVsub : V(G) ⊆ V(G') := by rw [hV]; exact Set.subset_insert _ _
  refine ⟨.inl e, x, y, c, .inl e₁, .inl e₂, by simpa using hl, by simpa using hc,
    by simpa using he₁, by simpa using he₂, by simpa using h12, by simpa using hV, ?_, ?_,
    by simpa using hℓ12⟩
  · rintro (f | z) u v
    · simpa using hL f u v
    · simp only [addLoops_isLink_inr, reduceCtorEq, false_and, or_false, ne_eq,
        not_false_eq_true, and_true]
      constructor
      · rintro ⟨hz, -, rfl, rfl⟩
        exact ⟨hz, hC hz, rfl, rfl⟩
      · rintro ⟨hz, hzV, rfl, rfl⟩
        exact ⟨hz, hVsub hzV, rfl, rfl⟩
  · rintro (f | z) hf hfe
    · simp only [inl_mem_edgeSet_addLoops, ne_eq, Sum.inl.injEq, Sum.elim_inl] at hf hfe ⊢
      exact hℓ f hf hfe
    · rfl

end IsSubdivision

/-- Loops of length `L` at the vertices of valency one, on both sides of an isomorphism with
lengths. -/
theorem IsLengthIso.addLoops {G : Graph α β} {G' : Graph α' β'} {ℓ : β → ℝ} {ℓ' : β' → ℝ}
    (h : IsLengthIso G ℓ G' ℓ') (L : ℝ) :
    IsLengthIso (G.addLoops {x | G.degree x = 1}) (Sum.elim ℓ fun _ ↦ L)
      (G'.addLoops {x | G'.degree x = 1}) (Sum.elim ℓ' fun _ ↦ L) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f.addLoops fun x hx ↦ ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq, f.degree_vertexEquiv ⟨x, hx⟩]
  · rintro ⟨e | c, he⟩
    · rw [Iso.addLoops_edgeEquiv_inl]
      exact hf _
    · rw [Iso.addLoops_edgeEquiv_inr]
      rfl

namespace Realization

/-- The vertices of valency one of a realization. -/
def leaves (Γ : Realization) : Set Γ.V :=
  {x | Γ.graph.degree x = 1}

/-- The vertices of valency one are vertices. -/
theorem leaves_subset (Γ : Realization) : Γ.leaves ⊆ V(Γ.graph) := by
  have : Finite E(Γ.graph) := Γ.finite_edgeSet.to_subtype
  intro x hx
  by_contra hxV
  have : Γ.graph.degree x = 0 := by
    rw [degree_eq_sum_toFinset_incMult]
    exact Finset.sum_eq_zero fun f _ ↦ Γ.graph.incMult_eq_zero fun (hf : Γ.graph.Inc f x) ↦
      hxV hf.vertex_mem
  change Γ.graph.degree x = 1 at hx
  omega

/-- DV19, Lemma 3 (a gadget for its proof): `Γ` with a loop of length `L` at each vertex of
valency one. For an essential `Γ` every valency becomes at least `3`; isometries and
subdivisions of `Γ` give those of the new realization (`Realization.Isometric.leafLoops`). -/
noncomputable def leafLoops (Γ : Realization) (L : ℝ) (hL : 0 < L) : Realization where
  V := Γ.V
  E := Γ.E ⊕ Γ.V
  graph := Γ.graph.addLoops Γ.leaves
  length := Sum.elim Γ.length fun _ ↦ L
  finite_vertexSet := by
    rw [vertexSet_addLoops]
    exact Γ.finite_vertexSet
  finite_edgeSet := by
    rw [edgeSet_addLoops]
    exact (Γ.finite_edgeSet.image _).union
      ((Γ.finite_vertexSet.subset Set.inter_subset_right).image _)
  length_pos := by
    rintro (e | c) he
    · exact Γ.length_pos e (inl_mem_edgeSet_addLoops.mp he)
    · exact hL

/-- The moves of `Γ` are moves of `Γ` with loops at the leaves. -/
theorem IsometryMove.leafLoops {Γ Γ' : Realization} (L : ℝ) (hL : 0 < L)
    (h : IsometryMove Γ Γ') : IsometryMove (Γ.leafLoops L hL) (Γ'.leafLoops L hL) := by
  cases h with
  | iso h => exact .iso (h.addLoops L)
  | subdivide G' ℓ' hs hi =>
    have : Finite E(Γ.graph) := Γ.finite_edgeSet.to_subtype
    have hC : {x | G'.degree x = 1} = Γ.leaves := Set.ext fun x ↦ hs.degree_eq_one_iff x
    refine .subdivide (G'.addLoops Γ.leaves) (Sum.elim ℓ' fun _ ↦ L)
      (hs.addLoops Γ.leaves_subset L) ?_
    have := hi.addLoops L
    rwa [hC] at this

/-- Isometric realizations stay isometric with loops at the leaves. -/
theorem Isometric.leafLoops {Γ Γ' : Realization} (L : ℝ) (hL : 0 < L) (h : Γ.Isometric Γ') :
    (Γ.leafLoops L hL).Isometric (Γ'.leafLoops L hL) := by
  induction h with
  | rel _ _ h => exact .rel _ _ (IsometryMove.leafLoops L hL h)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- The leaf loops neither connect nor disconnect. -/
theorem connected_leafLoops_iff (Γ : Realization) (L : ℝ) (hL : 0 < L) :
    (Γ.leafLoops L hL).graph.Connected ↔ Γ.graph.Connected :=
  connected_addLoops_iff

/-- Each leaf loop adds one to the genus. -/
theorem genus_leafLoops (Γ : Realization) (L : ℝ) (hL : 0 < L) :
    (Γ.leafLoops L hL).genus = Γ.genus + Γ.leaves.ncard := by
  have : Finite V(Γ.graph) := Γ.finite_vertexSet.to_subtype
  have : Finite E(Γ.graph) := Γ.finite_edgeSet.to_subtype
  change (Γ.graph.addLoops Γ.leaves).genus = _
  rw [genus_addLoops, Set.inter_eq_left.mpr Γ.leaves_subset]
  rfl

/-- In an essential connected realization (no divalent vertex, `Realization.IsEssential`) with an
edge, every valency is at least `3` once the leaves carry loops: no vertex is divalent, none is
isolated, and a leaf gains `2`. -/
theorem three_le_degree_leafLoops {Γ : Realization} (hΓ : Γ.graph.Connected)
    (he : ∀ x ∈ V(Γ.graph), Γ.graph.degree x ≠ 2) (hE : E(Γ.graph).Nonempty) (L : ℝ)
    (hL : 0 < L) :
    ∀ x ∈ V((Γ.leafLoops L hL).graph), 3 ≤ (Γ.leafLoops L hL).graph.degree x := by
  have : Finite E(Γ.graph) := Γ.finite_edgeSet.to_subtype
  intro x hx
  have hx' : x ∈ V(Γ.graph) := hx
  have hpos : 0 < Γ.graph.degree x := by
    obtain ⟨e₀, he₀⟩ := hE
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet he₀
    by_cases hxa : x = a
    · subst hxa
      exact degree_pos_of_inc hab.inc_left
    · obtain ⟨e₁, y, h₁, -⟩ := (hΓ.reachable hx' hab.left_mem).exists_isLink_ne hxa
      exact degree_pos_of_inc h₁.inc_left
  have h2 := he x hx'
  by_cases hleaf : x ∈ Γ.leaves
  · have h := degree_addLoops_of_mem (G := Γ.graph) (C := Γ.leaves) hleaf hx'
    change Γ.graph.degree x = 1 at hleaf
    calc 3 ≤ Γ.graph.degree x + 2 := by omega
      _ = _ := h.symm
  · have h := degree_addLoops_of_notMem (G := Γ.graph) (C := Γ.leaves) (x := x) hleaf
    change ¬ Γ.graph.degree x = 1 at hleaf
    calc 3 ≤ Γ.graph.degree x := by omega
      _ = _ := h.symm

/-- DV19, Lemma 3 (the gadget, undone): if every edge of `Γ` and of `Γ'` is shorter than `L`, an
isomorphism with lengths of the two with loops of length `L` at the leaves maps old edges to old
edges, both ways, and so restricts to an isomorphism with lengths of `Γ` and `Γ'`. -/
theorem isLengthIso_of_leafLoops {Γ Γ' : Realization} {L : ℝ} {hL : 0 < L}
    (hΓL : ∀ e ∈ E(Γ.graph), Γ.length e < L) (hΓL' : ∀ e ∈ E(Γ'.graph), Γ'.length e < L)
    (h : IsLengthIso (Γ.leafLoops L hL).graph (Γ.leafLoops L hL).length
      (Γ'.leafLoops L hL).graph (Γ'.leafLoops L hL).length) :
    IsLengthIso Γ.graph Γ.length Γ'.graph Γ'.length := by
  obtain ⟨F, hF⟩ := h
  have hF' : ∀ b, (Γ.leafLoops L hL).length (F.symm.edgeEquiv b).val =
      (Γ'.leafLoops L hL).length b.val := fun b ↦ by
    have := hF (F.symm.edgeEquiv b)
    simp only [Iso.symm_edgeEquiv, Equiv.apply_symm_apply] at this ⊢
    exact this.symm
  have hl : ∀ (e : Γ.E) (he : Sum.inl e ∈ E(Γ.graph.addLoops Γ.leaves)),
      (F.edgeEquiv ⟨.inl e, he⟩).val.isLeft := by
    intro e he
    have hlen := hF ⟨.inl e, he⟩
    rcases hx : (F.edgeEquiv ⟨.inl e, he⟩).val with e' | c
    · rfl
    · exfalso
      simp only [hx] at hlen
      have := hΓL e (inl_mem_edgeSet_addLoops.mp he)
      change L = Γ.length e at hlen
      exact absurd hlen.symm (ne_of_lt this)
  have hl' : ∀ (e : Γ'.E) (he : Sum.inl e ∈ E(Γ'.graph.addLoops Γ'.leaves)),
      (F.symm.edgeEquiv ⟨.inl e, he⟩).val.isLeft := by
    intro e he
    have hlen := hF' ⟨.inl e, he⟩
    rcases hx : (F.symm.edgeEquiv ⟨.inl e, he⟩).val with e' | c
    · rfl
    · exfalso
      simp only [hx] at hlen
      have := hΓL' e (inl_mem_edgeSet_addLoops.mp he)
      change L = Γ'.length e at hlen
      exact absurd hlen.symm (ne_of_lt this)
  refine ⟨Iso.ofAddLoops (G := Γ.graph) (C := Γ.leaves) (G' := Γ'.graph) (C' := Γ'.leaves) F
    hl hl', fun ⟨e, he⟩ ↦ ?_⟩
  have h1 := Iso.ofAddLoops_edgeEquiv (G := Γ.graph) (C := Γ.leaves) (G' := Γ'.graph)
    (C' := Γ'.leaves) (F := F) hl hl' he
  have h2 := hF ⟨.inl e, inl_mem_edgeSet_addLoops.mpr he⟩
  exact (congrArg (Γ'.leafLoops L hL).length h1).trans h2

end Realization

end DV19
