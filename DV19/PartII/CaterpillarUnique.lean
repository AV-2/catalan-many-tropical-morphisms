/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.CaterpillarShape
public import DV19.Constructions.RegrowFD
public import DV19.Deformation.Labelling

/-!
# The slopes determine a full-dimensional morphism over the caterpillar of loops

Var26, Prop. 3.10(2): a full-dimensional `M` of genus `g ≥ 4` with an identification `f : H^CL_g
≅ H(M)` is determined, up to isomorphism compatible with the identifications, by its slopes
`|h_1|, …, |h_{g-1}|` (`DV19.GluingDatum.IsFD.caterpillar_unique`). With Prop. 3.10(1)
(`DV19.GluingDatum.IsFD.caterpillar_slopes`) and the existence half
(`DV19.IsSlopeSeq.exists_isFD_caterpillar`), the marked classes `(M, f)` correspond to the slope
sequences, which are counted by the Catalan number `C_{g/2}` (Var26, Thm 1 in marked form).

The proof (steps G2 and G3): pull `M` and `M'` back to `T^CL_g` along the isomorphisms of
`DV19.GluingDatum.IsFD.caterpillar_coreShape`. The two pull-backs have the same core shape, whose
sizes are functions of the slopes, so they are isomorphic over the identity of `T^CL_g`
(`DV19.GluingDatum.exists_iso_of_coreShape`). The composite isomorphism `M ≅ M'` sends the
non-dangling edges of `G` over `e(x)` to those of `G'` over `e'(x)`, so it carries the chain
`f(x)` to `f'(x)`.

The dangling trees are determined: under dangling-no-glue the dangling sheets follow their
attachments (Gluing/CoreExtension).
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

open CatVertex CatEdge

variable {α β α' β' : Type} {T : Graph α β} {T' : Graph α' β'} {d : ℕ} [T.Loopless]
  [T'.Loopless] [Fintype E(T)] [Fintype E(T')] {M : GluingDatum T d} {M' : GluingDatum T' d}
  {g : ℕ}

omit [T.Loopless] [Fintype E(T)] in
/-- Every edge of `H(G)` contains an edge of `G`. -/
theorem exists_mem_of_combinatorialType (h : E(combinatorialType M.graph)) :
    ∃ ε : E(M.graph), ε.val ∈ h.val := by
  obtain ⟨e₀, he₀, hch⟩ := exists_eq_chain_of_mem_edgeSet h.prop
  exact ⟨⟨e₀, edgeSet_deleteDangling_subset he₀⟩, hch ▸ mem_chain_self he₀⟩

/-- Var26, Prop. 3.10(2) (L846–857), uniqueness: over a caterpillar of loops of genus `g ≥ 4`, two
full-dimensional morphisms `(M, f)` and `(M', f')` with the same slopes (the indices of the
edges of `G` and `G'` in each `h_i`) are isomorphic, by an isomorphism `ψ : M ≅ M'` that carries
`f(x)` to `f'(x)` for every edge `x` of `H^CL_g`. -/
theorem IsFD.caterpillar_unique (hg : 4 ≤ g) (hM : M.IsFD g) (hM' : M'.IsFD g)
    (f : (caterpillarOfLoops g).Iso (combinatorialType M.graph))
    (f' : (caterpillarOfLoops g).Iso (combinatorialType M'.graph))
    (hs : ∀ i (hi : path i ∈ E(caterpillarOfLoops g)) (ε : E(M.graph)) (ε' : E(M'.graph)),
      ε.val ∈ (f.edgeEquiv ⟨path i, hi⟩).val → ε'.val ∈ (f'.edgeEquiv ⟨path i, hi⟩).val →
        M.toDTMorphism.edgeIndex ε = M'.toDTMorphism.edgeIndex ε') :
    ∃ ψ : M.Iso M', ∀ x, ψ.typeEdgeEquiv (f.edgeEquiv x) = f'.edgeEquiv x := by
  classical
  have hTcl : (caterpillarTree g).IsTree := isTree_caterpillarTree (by omega)
  obtain ⟨e, he, hV, huv, hw, hE, hL⟩ := hM.caterpillar_coreShape hg f
  obtain ⟨e', he', hV', huv', hw', hE', hL'⟩ := hM'.caterpillar_coreShape hg f'
  set N := M.comap e hTcl with hN
  set N' := M'.comap e' hTcl with hN'
  -- the dangling sheets of the pull-backs
  have hdv : ∀ x j, N.graph.IsDanglingVertex ⟨x, Quotient.mk _ j⟩ ↔
      M.graph.IsDanglingVertex ⟨e.vertexEquiv x, Quotient.mk _ j⟩ := fun x j ↦
    ((M.comapIso e hTcl).isDanglingVertex_mk_iff x j).symm
  have hdv' : ∀ x j, N'.graph.IsDanglingVertex ⟨x, Quotient.mk _ j⟩ ↔
      M'.graph.IsDanglingVertex ⟨e'.vertexEquiv x, Quotient.mk _ j⟩ := fun x j ↦
    ((M'.comapIso e' hTcl).isDanglingVertex_mk_iff x j).symm
  have hde : ∀ t j, N.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩ ↔
      M.graph.IsDanglingEdge ⟨e.edgeEquiv t, Quotient.mk _ j⟩ := fun t j ↦
    ((M.comapIso e hTcl).isDanglingEdge_mk_iff t j).symm
  have hde' : ∀ t j, N'.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩ ↔
      M'.graph.IsDanglingEdge ⟨e'.edgeEquiv t, Quotient.mk _ j⟩ := fun t j ↦
    ((M'.comapIso e' hTcl).isDanglingEdge_mk_iff t j).symm
  -- dangling-no-glue for the pull-backs
  have hdng : N.toDTMorphism.DanglingNoGlue := Iso.danglingNoGlue (M.isoComap e hTcl)
    (DTMorphism.IsChangeMinimal.danglingNoGlue _ M.connected_graph hM.isChangeMinimal
      hM.hasFullRank)
  have hdng' : N'.toDTMorphism.DanglingNoGlue := Iso.danglingNoGlue (M'.isoComap e' hTcl)
    (DTMorphism.IsChangeMinimal.danglingNoGlue _ M'.connected_graph hM'.isChangeMinimal
      hM'.hasFullRank)
  -- a vertex of `N` that is not dangling
  have hc : ∃ (x : V(caterpillarTree g)) (i : Fin d),
      ¬ N.graph.IsDanglingVertex ⟨x, Quotient.mk _ i⟩ := by
    have hx : (CatTVertex.u 1).IsIn g := ⟨le_rfl, by omega⟩
    have h2 := huv ⟨.u 1, hx⟩ 1 (.inl rfl)
    obtain ⟨i, hi⟩ := Set.nonempty_of_ncard_ne_zero (s := {j | ¬ M.graph.IsDanglingVertex
      ⟨e.vertexEquiv ⟨.u 1, hx⟩, Quotient.mk _ j⟩}) (by rw [h2]; omega)
    exact ⟨⟨.u 1, hx⟩, i, (hdv _ i).not.mpr hi⟩
  -- the core shapes agree
  have hVn : ∀ x : V(caterpillarTree g),
      {j | ¬ N.graph.IsDanglingVertex ⟨x, Quotient.mk _ j⟩}.ncard =
        {j | ¬ N'.graph.IsDanglingVertex ⟨x, Quotient.mk _ j⟩}.ncard := by
    intro x
    simp only [hdv, hdv']
    obtain ⟨y, hy⟩ := x
    rcases y with k | k | k
    · rw [huv ⟨_, hy⟩ k (.inl rfl), huv' ⟨_, hy⟩ k (.inl rfl)]
    · rw [huv ⟨_, hy⟩ k (.inr rfl), huv' ⟨_, hy⟩ k (.inr rfl)]
    · obtain ⟨h₁, h₂⟩ := hy
      have hp₁ : path (k - 1) ∈ E(caterpillarOfLoops g) := ⟨by omega, by omega⟩
      have hp₂ : path k ∈ E(caterpillarOfLoops g) := ⟨by omega, h₂⟩
      have hb : bridge k ∈ E(caterpillarOfLoops g) := ⟨h₁, h₂⟩
      obtain ⟨ε₁, hε₁⟩ := exists_mem_of_combinatorialType (f.edgeEquiv ⟨_, hp₁⟩)
      obtain ⟨ε₂, hε₂⟩ := exists_mem_of_combinatorialType (f.edgeEquiv ⟨_, hp₂⟩)
      obtain ⟨ε₃, hε₃⟩ := exists_mem_of_combinatorialType (f.edgeEquiv ⟨_, hb⟩)
      obtain ⟨ε₁', hε₁'⟩ := exists_mem_of_combinatorialType (f'.edgeEquiv ⟨_, hp₁⟩)
      obtain ⟨ε₂', hε₂'⟩ := exists_mem_of_combinatorialType (f'.edgeEquiv ⟨_, hp₂⟩)
      obtain ⟨ε₃', hε₃'⟩ := exists_mem_of_combinatorialType (f'.edgeEquiv ⟨_, hb⟩)
      have a := hw ⟨.w k, ⟨h₁, h₂⟩⟩ k rfl ⟨_, hp₁⟩ ⟨_, hp₂⟩ ⟨_, hb⟩ rfl rfl rfl ε₁ ε₂ ε₃ hε₁ hε₂
        hε₃
      have b := hw' ⟨.w k, ⟨h₁, h₂⟩⟩ k rfl ⟨_, hp₁⟩ ⟨_, hp₂⟩ ⟨_, hb⟩ rfl rfl rfl ε₁' ε₂' ε₃' hε₁'
        hε₂' hε₃'
      have e1 := hs (k - 1) hp₁ ε₁ ε₁' hε₁ hε₁'
      have e2 := hs k hp₂ ε₂ ε₂' hε₂ hε₂'
      have e3 := hM.caterpillar_edgeIndex_eq_two hg f ⟨_, hb⟩ (.inl ⟨k, rfl⟩) hε₃
      have e3' := hM'.caterpillar_edgeIndex_eq_two hg f' ⟨_, hb⟩ (.inl ⟨k, rfl⟩) hε₃'
      omega
  have hEn : ∀ t : E(caterpillarTree g),
      {j | ¬ N.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩}.ncard =
        {j | ¬ N'.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩}.ncard := by
    intro t
    simp only [hde, hde']
    by_cases hl : ∃ k, t.val = loop k
    · rw [(hL t hl).2, (hL' t hl).2]
    · push Not at hl
      obtain ⟨ε, hε⟩ := exists_mem_of_combinatorialType (f.edgeEquiv t)
      obtain ⟨ε', hε'⟩ := exists_mem_of_combinatorialType (f'.edgeEquiv t)
      rw [(hE t hl).2 ε hε, (hE' t hl).2 ε' hε']
      obtain ⟨t, ht⟩ := t
      rcases t with k | k | k
      · exact absurd rfl (hl k)
      · exact hs k ht ε ε' hε hε'
      · rw [hM.caterpillar_edgeIndex_eq_two hg f _ (.inl ⟨k, rfl⟩) hε,
          hM'.caterpillar_edgeIndex_eq_two hg f' _ (.inl ⟨k, rfl⟩) hε']
  have hEs : ∀ t : E(caterpillarTree g),
      ((∀ i j, ¬ N.graph.IsDanglingEdge ⟨t, Quotient.mk _ i⟩ →
          ¬ N.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩ → N.edgeRel t i j) ∧
        ∀ i j, ¬ N'.graph.IsDanglingEdge ⟨t, Quotient.mk _ i⟩ →
          ¬ N'.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩ → N'.edgeRel t i j) ∨
      ((∀ i j, ¬ N.graph.IsDanglingEdge ⟨t, Quotient.mk _ i⟩ → N.edgeRel t i j → i = j) ∧
        ∀ i j, ¬ N'.graph.IsDanglingEdge ⟨t, Quotient.mk _ i⟩ → N'.edgeRel t i j → i = j) := by
    intro t
    by_cases hl : ∃ k, t.val = loop k
    · exact .inr ⟨fun i j hi ↦ (hL t hl).1 i j ((hde t i).not.mp hi),
        fun i j hi ↦ (hL' t hl).1 i j ((hde' t i).not.mp hi)⟩
    · push Not at hl
      exact .inl ⟨fun i j hi hj ↦ (hE t hl).1 i j ((hde t i).not.mp hi) ((hde t j).not.mp hj),
        fun i j hi hj ↦ (hE' t hl).1 i j ((hde' t i).not.mp hi) ((hde' t j).not.mp hj)⟩
  obtain ⟨ψ₀, hψ₀⟩ := exists_iso_of_coreShape N N' hdng hdng' hc
    (fun x i j hi hj ↦ hV x i j ((hdv x i).not.mp hi) ((hdv x j).not.mp hj))
    (fun x i j hi hj ↦ hV' x i j ((hdv' x i).not.mp hi) ((hdv' x j).not.mp hj)) hVn hEn hEs
  set ψ := (M.isoComap e hTcl).trans (ψ₀.trans (M'.comapIso e' hTcl)) with hψ
  -- `ψ` sends the cell `e(x)` to `e'(x)`
  have hψt : ∀ y : E(caterpillarOfLoops g), ψ.tree.edgeEquiv (e.edgeEquiv y) = e'.edgeEquiv y := by
    intro y
    have htree : ψ.tree = e.symm.trans ((Graph.Iso.refl _).trans e') := by
      rw [← hψ₀]
      rfl
    rw [htree, Graph.Iso.trans_edgeEquiv, Graph.Iso.trans_edgeEquiv, Graph.Iso.refl_edgeEquiv,
      Graph.Iso.symm_edgeEquiv]
    exact congrArg e'.edgeEquiv (e.edgeEquiv.symm_apply_apply y)
  refine ⟨ψ, fun x ↦ Subtype.ext ?_⟩
  obtain ⟨ε, hε⟩ := exists_mem_of_combinatorialType (f.edgeEquiv x)
  have hε1 : ε.val.1 = e.edgeEquiv x := (he _ _).mp ⟨ε, hε, rfl⟩
  obtain ⟨⟨t, q⟩, hεE⟩ := ε
  obtain ⟨j, rfl⟩ := Quotient.exists_rep q
  dsimp only at hε1
  subst hε1
  have hnd : ¬ M'.graph.IsDanglingEdge
      ⟨ψ.tree.edgeEquiv (e.edgeEquiv x), Quotient.mk _ (ψ.edgePerm (e.edgeEquiv x) j)⟩ :=
    (ψ.isDanglingEdge_mk_iff _ j).not.mpr
      (not_isDanglingEdge_of_mem (mem_edgeSet_deleteDangling_of_mem hε))
  have himg : ψ.graphEdge ⟨e.edgeEquiv x, Quotient.mk _ j⟩ ∈ (f'.edgeEquiv x).val := by
    rw [ψ.graphEdge_mk]
    exact (hM'.caterpillar_not_isDanglingEdge_iff f' he' x ⟨_, by simp⟩ (hψt x)).mp hnd
  have h1 : ψ.graphEdge ⟨e.edgeEquiv x, Quotient.mk _ j⟩ ∈
      (ψ.typeEdgeEquiv (f.edgeEquiv x)).val := by
    rw [Iso.typeEdgeEquiv_apply]
    exact Set.mem_image_of_mem _ hε
  rw [val_eq_chain_of_mem h1, val_eq_chain_of_mem himg]

end GluingDatum

end DV19
