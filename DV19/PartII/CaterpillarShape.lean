/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.CaterpillarStructure
public import DV19.PartII.CaterpillarTree
public import DV19.ForMathlib.Graph.HomIso
public import DV19.Gluing.CoreExtension

/-!
# The core of a full-dimensional morphism over the caterpillar of loops

Var26, proof of Prop. 3.10(2), "the slopes uniquely determine the morphism". Let `M ∈ 𝔽𝔻_g` (`g ≥
4`) with `f : H^CL_g ≅ H(M)`. This file describes the non-dangling part of `M` cell by cell, in
terms of the slopes only (steps G0 and G1).

* G0, `DV19.GluingDatum.IsFD.exists_caterpillarTree_iso`: the base tree is `T^CL_g`
  (`DV19.caterpillarTree`). The isomorphism sends the edge `x` of `T^CL_g` to the edge `τ x` of
  Lemma 3.9 (`DV19.GluingDatum.IsFD.caterpillar_passesOver_iff`), `u_i` to `φ(A_i)`, `w_i` to
  `φ(B_i)` and `v_i` to the leaf of the leg at `A_i` (`DV19.GluingDatum.IsFD.caterpillar_legs`).
  It is built from a homomorphism that is bijective on edges and onto the vertices, which have
  the same number `3g - 2` on both sides (`Graph.Iso.ofHom`).
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

open CatVertex CatEdge

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {M : GluingDatum T d}
  {g : ℕ}

/-- An edge of the caterpillar of loops other than a loop joins two distinct vertices. -/
theorem _root_.DV19.caterpillarOfLoops_ne_of_isLink {x : CatEdge} (hx : ∀ i, x ≠ loop i)
    {X Y : CatVertex} (h : (caterpillarOfLoops g).IsLink x X Y) : X ≠ Y := by
  rintro rfl
  obtain ⟨i, -, -, rfl, -⟩ := caterpillarOfLoops_isLoopAt_iff.mp h
  exact hx i rfl

/-- Var26, Lemma 3.9 (L834): over a caterpillar of loops of genus `g ≥ 4`, an edge `x` of `H^CL_g`
other than a loop, from `X` to `Y`, is one edge `ε` of `G`, and `ε` joins `f(X)` and `f(Y)`. -/
theorem IsFD.caterpillar_isLink_single (hg : 4 ≤ g) (hM : M.IsFD g)
    (f : (caterpillarOfLoops g).Iso (combinatorialType M.graph)) (x : E(caterpillarOfLoops g))
    (hx : ∀ i, x.val ≠ loop i) {X Y : V(caterpillarOfLoops g)}
    (h : (caterpillarOfLoops g).IsLink x.val X.val Y.val) :
    ∃ ε : E(M.graph), (f.edgeEquiv x).val = {ε.val} ∧
      M.graph.IsLink ε.val (f.vertexEquiv X).val (f.vertexEquiv Y).val := by
  obtain ⟨-, -, -, hcard⟩ := hM.caterpillar_core hg f
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp (hcard x hx)
  have hl : (combinatorialType M.graph).IsLink (f.edgeEquiv x).val (f.vertexEquiv X).val
      (f.vertexEquiv Y).val := (f.map_isLink_iff _ _ _).mpr h
  obtain ⟨e₁, he₁, hi₁⟩ := exists_inc_of_isLink_combinatorialType hl
  obtain ⟨e₂, he₂, hi₂⟩ := exists_inc_of_isLink_combinatorialType hl.symm
  rw [ha, Set.mem_singleton_iff] at he₁ he₂
  rw [he₁] at hi₁
  rw [he₂] at hi₂
  have hXY : (f.vertexEquiv X).val ≠ (f.vertexEquiv Y).val := fun h' ↦
    caterpillarOfLoops_ne_of_isLink hx h
      (congrArg Subtype.val (f.vertexEquiv.injective (Subtype.ext h')))
  refine ⟨⟨a, by simp⟩, ha, ?_⟩
  obtain ⟨z, hz⟩ := hi₁
  rcases hi₂.eq_or_eq_of_isLink hz with h' | h'
  · exact absurd h'.symm hXY
  · rwa [← h'] at hz

/-- Var26, proof of Lemma 3.9 (L826): the vertex `f(A_i)` of `G` lies over the divalent vertex
`u` of the leg at `A_i`: it meets the loop, over the leaf edge `t` from `u` to the leaf `v`, and
the bridge at `A_i`, over the other edge `t'` at `u`; `v` meets only `t`. -/
theorem IsFD.caterpillar_vertexMap_A (hg : 4 ≤ g) (hM : M.IsFD g)
    (f : (caterpillarOfLoops g).Iso (combinatorialType M.graph)) {i : ℕ} (h₁ : 1 ≤ i)
    (h₂ : i ≤ g) {u v : V(T)} {t t' : E(T)} (htt' : t ≠ t') (hv : T.degree v.val = 1)
    (htv : T.Inc t.val v.val)
    (hPt : ∀ h, M.toDTMorphism.PassesOver h t ↔
      h = f.edgeEquiv ⟨loop i, (⟨h₁, h₂⟩ : (loop i).IsIn g)⟩)
    (hPt' : ∀ h, M.toDTMorphism.PassesOver h t' ↔
      h = f.edgeEquiv ⟨bridgeAt g i,
        (caterpillarOfLoops_isBridge_bridgeAt (by omega) h₁ h₂).mem_edgeSet⟩)
    (htu : T.Inc t.val u.val) (huv : u ≠ v) :
    (f.vertexEquiv ⟨A i, (⟨h₁, h₂⟩ : (A i).IsIn g)⟩).val.1 = u := by
  obtain ⟨τ, hτ⟩ := hM.caterpillar_passesOver_iff hg f
  set P := (f.vertexEquiv ⟨A i, (⟨h₁, h₂⟩ : (A i).IsIn g)⟩) with hP
  -- `f(A_i)` meets an edge of the loop, over `t`
  have hlA : (combinatorialType M.graph).IsLink
      (f.edgeEquiv ⟨loop i, (⟨h₁, h₂⟩ : (loop i).IsIn g)⟩).val P.val P.val :=
    (f.map_isLink_iff _ _ _).mpr ⟨h₁, h₂, rfl, rfl⟩
  obtain ⟨ε, hε, hεP⟩ := exists_inc_of_isLink_combinatorialType hlA
  have hεt : ε.val.1 = t := by
    have h1 := (hτ _ (M.toDTMorphism.edgeMap ε)).mp ⟨ε, hε, rfl⟩
    have h2 := (hτ _ t).mp ((hPt _).mpr rfl)
    exact h1.trans h2.symm
  -- and an edge of the bridge, over `t'`
  obtain ⟨y, hy⟩ := caterpillarOfLoops_isLink_bridgeAt (g := g) (by omega) h₁ h₂
  have hlB : (combinatorialType M.graph).IsLink
      (f.edgeEquiv ⟨bridgeAt g i,
        (caterpillarOfLoops_isBridge_bridgeAt (by omega) h₁ h₂).mem_edgeSet⟩).val P.val
      (f.vertexEquiv ⟨y, hy.right_mem⟩).val :=
    (f.map_isLink_iff _ _ _).mpr hy
  obtain ⟨ε', hε', hε'P⟩ := exists_inc_of_isLink_combinatorialType hlB
  have hε't : ε'.val.1 = t' := by
    have h1 := (hτ _ (M.toDTMorphism.edgeMap ε')).mp ⟨ε', hε', rfl⟩
    have h2 := (hτ _ t').mp ((hPt' _).mpr rfl)
    exact h1.trans h2.symm
  have hiT : T.Inc t.val P.val.1.val := by
    have := M.toDTMorphism.map_inc (e := ε) (x := ⟨P.val, M.mem_vertexSet_graph _⟩) hεP
    rwa [show M.toDTMorphism.edgeMap ε = t from hεt] at this
  have hiT' : T.Inc t'.val P.val.1.val := by
    have := M.toDTMorphism.map_inc (e := ε') (x := ⟨P.val, M.mem_vertexSet_graph _⟩) hε'P
    rwa [show M.toDTMorphism.edgeMap ε' = t' from hε't] at this
  -- `t` joins `u` and `v`; `P` is over one of them, and not over the leaf `v`
  obtain ⟨z, hz⟩ := htu
  have hzv : z = v.val := by
    rcases htv.eq_or_eq_of_isLink hz with h | h
    · exact absurd (Subtype.ext h).symm huv
    · exact h.symm
  rcases hiT.eq_or_eq_of_isLink hz with h | h
  · exact Subtype.ext h
  · exfalso
    rw [hzv] at h
    have := eq_of_inc_of_degree_eq_one hv (h ▸ hiT') htv
    exact htt' (Subtype.ext this).symm

/-- Var26, proof of Lemma 3.9 and Figure 280 (G0): over a caterpillar of loops of genus `g ≥ 4`,
the base tree is `T^CL_g`. There is an isomorphism `e : T^CL_g ≅ T` that sends each edge `x` to
the only edge of `T` that `f(x)` passes over, and `u_i`, `w_i` to the vertices of `T` below
`f(A_i)`, `f(B_i)`. -/
theorem IsFD.exists_caterpillarTree_iso (hg : 4 ≤ g) (hM : M.IsFD g)
    (f : (caterpillarOfLoops g).Iso (combinatorialType M.graph)) :
    ∃ e : (caterpillarTree g).Iso T,
      (∀ x t, M.toDTMorphism.PassesOver (f.edgeEquiv x) t ↔ t = e.edgeEquiv x) ∧
      ∀ X : V(caterpillarOfLoops g),
        e.vertexEquiv ⟨X.val.toTree, isIn_toTree.mpr X.prop⟩ = (f.vertexEquiv X).val.1 := by
  classical
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  obtain ⟨τ, hτ⟩ := hM.caterpillar_passesOver_iff hg f
  obtain ⟨u, v, t, t', hP, -, -, -, -, hW⟩ := hM.caterpillar_legs hg f
  have hlink : ∀ i, 1 ≤ i → i ≤ g → T.IsLink (t i).val (u i).val (v i).val := by
    intro i h₁ h₂
    obtain ⟨-, hu2, hv1, htu, -, htv, -⟩ := hP i h₁ h₂
    obtain ⟨z, hz⟩ := htu
    rcases htv.eq_or_eq_of_isLink hz with h | h
    · rw [h, hu2] at hv1
      omega
    · rwa [h]
  have hτl : ∀ i (h₁ : 1 ≤ i) (h₂ : i ≤ g), τ ⟨loop i, (⟨h₁, h₂⟩ : (loop i).IsIn g)⟩ = t i :=
    fun i h₁ h₂ ↦ ((hτ _ _).mp (((hP i h₁ h₂).2.2.2.2.2.2.1 _).mpr rfl)).symm
  have huv : ∀ i, 1 ≤ i → i ≤ g → u i ≠ v i := fun i h₁ h₂ h ↦ by
    have := (hP i h₁ h₂).2.1
    rw [h, (hP i h₁ h₂).2.2.1] at this
    omega
  have hA : ∀ i (h₁ : 1 ≤ i) (h₂ : i ≤ g),
      (f.vertexEquiv ⟨A i, (⟨h₁, h₂⟩ : (A i).IsIn g)⟩).val.1 = u i := fun i h₁ h₂ ↦
    hM.caterpillar_vertexMap_A hg f h₁ h₂ (hP i h₁ h₂).1 (hP i h₁ h₂).2.2.1
      (hP i h₁ h₂).2.2.2.2.2.1 (hP i h₁ h₂).2.2.2.2.2.2.1 (hP i h₁ h₂).2.2.2.2.2.2.2
      (hP i h₁ h₂).2.2.2.1 (huv i h₁ h₂)
  -- the vertex map
  let vmap : V(caterpillarTree g) → V(T) := fun x ↦ match x with
    | ⟨.u i, _⟩ => u i
    | ⟨.v i, _⟩ => v i
    | ⟨.w i, h⟩ => (f.vertexEquiv ⟨B i, h⟩).val.1
  have hvmap : ∀ X : V(caterpillarOfLoops g),
      vmap ⟨X.val.toTree, isIn_toTree.mpr X.prop⟩ = (f.vertexEquiv X).val.1 := by
    rintro ⟨X | X, hX⟩
    · exact (hA X hX.1 hX.2).symm
    · rfl
  -- an edge other than a loop maps along its single edge of `G`
  have hgen : ∀ (x : E(caterpillarOfLoops g)), (∀ i, x.val ≠ loop i) →
      ∀ X Y : V(caterpillarOfLoops g), (caterpillarOfLoops g).IsLink x.val X.val Y.val →
        T.IsLink (τ x).val (vmap ⟨X.val.toTree, isIn_toTree.mpr X.prop⟩).val
          (vmap ⟨Y.val.toTree, isIn_toTree.mpr Y.prop⟩).val := by
    intro x hx X Y hl
    obtain ⟨ε, hε, hεl⟩ := hM.caterpillar_isLink_single hg f x hx hl
    have h1 : M.toDTMorphism.edgeMap ε = τ x :=
      (hτ _ _).mp ⟨ε, by rw [hε]; exact Set.mem_singleton _, rfl⟩
    have := M.toDTMorphism.map_isLink (x := ⟨_, M.mem_vertexSet_graph _⟩)
      (y := ⟨_, M.mem_vertexSet_graph _⟩) hεl
    rw [h1] at this
    rw [hvmap, hvmap]
    exact this
  have hmap : ∀ ⦃x : E(caterpillarTree g)⦄ ⦃a b : V(caterpillarTree g)⦄,
      (caterpillarTree g).IsLink x a b → T.IsLink (τ x).val (vmap a).val (vmap b).val := by
    rintro ⟨x, hx⟩ ⟨a, ha⟩ ⟨b, hb⟩ ⟨-, hab⟩
    rcases x with i | i | i
    · obtain ⟨h₁, h₂⟩ := hx
      change T.IsLink (τ (⟨loop i, ⟨h₁, h₂⟩⟩ : E(caterpillarOfLoops g))).val _ _
      rw [hτl i h₁ h₂]
      simp only [treeEnds] at hab
      rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hlink i h₁ h₂
      · exact (hlink i h₁ h₂).symm
    · obtain ⟨h₁, h₂⟩ := hx
      have hl := hgen ⟨path i, ⟨h₁, h₂⟩⟩ (fun j ↦ by simp)
        ⟨spine g i, spine_isIn h₁ (by omega)⟩ ⟨spine g (i + 1), spine_isIn (by omega) h₂⟩
        ⟨h₁, h₂, rfl⟩
      simp only [treeEnds] at hab
      rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hl
      · exact hl.symm
    · obtain ⟨h₁, h₂⟩ := hx
      have hl := hgen ⟨bridge i, ⟨h₁, h₂⟩⟩ (fun j ↦ by simp)
        ⟨A i, (⟨by omega, by omega⟩ : (A i).IsIn g)⟩ ⟨B i, (⟨h₁, h₂⟩ : (B i).IsIn g)⟩
        ⟨h₁, h₂, rfl⟩
      simp only [treeEnds] at hab
      rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hl
      · exact hl.symm
  let φT : (caterpillarTree g).Hom T :=
    { vertexMap := vmap, edgeMap := fun x ↦ τ x, map_isLink := hmap }
  -- every vertex of `T` meets an edge
  have hinc : ∀ y ∈ V(T), ∃ s, T.Inc s y := by
    intro y hy
    by_cases hleg : ∃ i, 1 ≤ i ∧ i ≤ g ∧ ((⟨y, hy⟩ : V(T)) = u i ∨ (⟨y, hy⟩ : V(T)) = v i)
    · obtain ⟨i, h₁, h₂, h | h⟩ := hleg
      · exact ⟨_, (congrArg Subtype.val h) ▸ (hP i h₁ h₂).2.2.2.1⟩
      · exact ⟨_, (congrArg Subtype.val h) ▸ (hP i h₁ h₂).2.2.2.2.2.1⟩
    · push Not at hleg
      have h3 : T.degree y = 3 := (hW ⟨y, hy⟩ fun i h₁ h₂ ↦ hleg i h₁ h₂).1
      exact exists_inc_of_degree_ne_zero T (by omega)
  have hsurj : Function.Surjective φT.vertexMap :=
    φT.surjective_vertexMap (fun s ↦ ⟨τ.symm s, τ.apply_symm_apply s⟩) hinc
  -- both trees have `3g - 2` vertices
  have hcard : Nat.card V(caterpillarTree g) ≤ Nat.card V(T) := by
    have hgen0 := ((isTree_iff_connected_and_genus_eq_zero T).mp M.isTree).2
    rw [genus_def] at hgen0
    have hE : E(T).ncard = 3 * g - 3 := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_congr τ, Nat.card_coe_set_eq,
        caterpillarOfLoops_ncard_edgeSet (by omega)]
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, caterpillarTree_ncard_vertexSet (by omega)]
    omega
  refine ⟨Iso.ofHom φT (hsurj.bijective_of_nat_card_le hcard) τ.bijective, fun x s ↦ ?_,
    fun X ↦ ?_⟩
  · exact hτ x s
  · exact hvmap X

section Core

/-! ### G1: the non-dangling part, cell by cell

Fix the isomorphism `e : T^CL_g ≅ T` of `DV19.GluingDatum.IsFD.exists_caterpillarTree_iso`. -/

variable {e : (caterpillarTree g).Iso T}

/-- The non-dangling edges of `G` over the edge `e(y)` of `T` are the edges of the chain `f(y)`:
a non-dangling edge lies in a chain, which passes over `e(y)` only if it is `f(y)`. -/
theorem IsFD.caterpillar_not_isDanglingEdge_iff (hM : M.IsFD g)
    (f : (caterpillarOfLoops g).Iso (combinatorialType M.graph))
    (he : ∀ x t, M.toDTMorphism.PassesOver (f.edgeEquiv x) t ↔ t = e.edgeEquiv x)
    (y : E(caterpillarOfLoops g)) (ε : E(M.graph)) (hε : ε.val.1 = e.edgeEquiv y) :
    ¬ M.graph.IsDanglingEdge ε.val ↔ ε.val ∈ (f.edgeEquiv y).val := by
  refine ⟨fun hnd ↦ ?_, fun hmem ↦
    not_isDanglingEdge_of_mem (mem_edgeSet_deleteDangling_of_mem hmem)⟩
  have hεD : ε.val ∈ E(M.graph.deleteDangling) := by
    rw [edgeSet_deleteDangling]
    exact ⟨ε.prop, hnd⟩
  have hch := chain_mem_edgeSet_combinatorialType M.connected_graph hM.two_le_genus hεD
  obtain ⟨x, hx⟩ := f.edgeEquiv.surjective ⟨_, hch⟩
  have hεx : ε.val ∈ (f.edgeEquiv x).val := by
    rw [hx]
    exact mem_chain_self hεD
  have hP := (he x (e.edgeEquiv y)).mp ⟨ε, hεx, hε⟩
  obtain rfl : y = x := e.edgeEquiv.injective hP
  exact hεx

omit [T.Loopless] [Fintype E(T)] in
/-- A vertex of `G` that is not dangling meets a non-dangling edge. -/
theorem exists_not_isDanglingEdge_inc (Q : V(M.graph)) (hQ : ¬ M.graph.IsDanglingVertex Q.val) :
    ∃ ε : E(M.graph), M.graph.Inc ε.val Q.val ∧ ¬ M.graph.IsDanglingEdge ε.val := by
  have h2 := two_le_ndDegree_of_not_isDanglingVertex M.connected_graph Q.prop hQ
  rw [ndDegree_eq_ncard_ndEdges] at h2
  obtain ⟨ε, hε⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (M.graph.ndEdges Q.val).ncard ≠ 0)
  exact ⟨ε, hε⟩

/-- Var26, Lemma 3.8 and proof of Lemma 3.9 (L819–828): over a caterpillar of loops of genus
`g ≥ 4`, the loop at `A_i` is two edges `b₁ ≠ b₂` of `G` of index 1, both from `f(A_i)` to one
vertex `c` of index 2 over the leaf `e(v_i)`, and `|f(A_i)| = 2`.

The other end `c` of an edge of the loop at `f(A_i)` lies over the leaf `e(v_i)`, where no
essential vertex lies, so `c` has two non-dangling edges; case (r2-nd2) of DV19 Prop. 57 gives
them, of index 1, and `|c| = 2`; they lie over the leaf edge, so they are in the loop. The entry of
`A_M` at the loop is 2 (`DV19.GluingDatum.IsFD.caterpillar_entry_loop`), so the loop has no other
edge; it meets `f(A_i)` twice, so both edges join `f(A_i)` and `c`. At `f(A_i)`, `r = 1`
(`degree_eq_two_of_isLoopAt`)
with non-dangling edges `b₁`, `b₂` and the bridge, of index 2 (Lemma 54). -/
theorem IsFD.caterpillar_loop (hg : 4 ≤ g) (hM : M.IsFD g)
    (f : (caterpillarOfLoops g).Iso (combinatorialType M.graph))
    (he : ∀ x t, M.toDTMorphism.PassesOver (f.edgeEquiv x) t ↔ t = e.edgeEquiv x)
    (hv : ∀ X : V(caterpillarOfLoops g),
      e.vertexEquiv ⟨X.val.toTree, isIn_toTree.mpr X.prop⟩ = (f.vertexEquiv X).val.1)
    {i : ℕ} (h₁ : 1 ≤ i) (h₂ : i ≤ g) :
    ∃ (c : V(M.graph)) (b₁ b₂ : E(M.graph)),
      c.val.1 = e.vertexEquiv ⟨.v i, (⟨h₁, h₂⟩ : (CatTVertex.v i).IsIn g)⟩ ∧ b₁ ≠ b₂ ∧
      (f.edgeEquiv ⟨loop i, (⟨h₁, h₂⟩ : (loop i).IsIn g)⟩).val = {b₁.val, b₂.val} ∧
      M.graph.IsLink b₁.val (f.vertexEquiv ⟨A i, (⟨h₁, h₂⟩ : (A i).IsIn g)⟩).val c.val ∧
      M.graph.IsLink b₂.val (f.vertexEquiv ⟨A i, (⟨h₁, h₂⟩ : (A i).IsIn g)⟩).val c.val ∧
      M.toDTMorphism.edgeIndex b₁ = 1 ∧ M.toDTMorphism.edgeIndex b₂ = 1 ∧
      M.toDTMorphism.vertexIndex c = 2 ∧
      M.toDTMorphism.vertexIndex
        ⟨(f.vertexEquiv ⟨A i, (⟨h₁, h₂⟩ : (A i).IsIn g)⟩).val, M.mem_vertexSet_graph _⟩ = 2 := by
  classical
  have := Fintype.ofFinite E(M.graph)
  set φ := M.toDTMorphism with hφ
  have hG : M.graph.Connected := M.connected_graph
  have hcm := hM.isChangeMinimal
  have hfr := hM.hasFullRank
  have hdng : φ.DanglingNoGlue := DTMorphism.IsChangeMinimal.danglingNoGlue φ hG hcm hfr
  have hiL : (loop i).IsIn g := ⟨h₁, h₂⟩
  set L := f.edgeEquiv ⟨loop i, hiL⟩ with hL
  set Aa := f.vertexEquiv ⟨A i, (⟨h₁, h₂⟩ : (A i).IsIn g)⟩ with hAa
  set PA : V(M.graph) := ⟨Aa.val, M.mem_vertexSet_graph _⟩ with hPA
  set tL := e.edgeEquiv ⟨loop i, hiL⟩ with htL
  set zu := e.vertexEquiv ⟨.u i, (⟨h₁, h₂⟩ : (CatTVertex.u i).IsIn g)⟩ with hzu
  set zv := e.vertexEquiv ⟨.v i, (⟨h₁, h₂⟩ : (CatTVertex.v i).IsIn g)⟩ with hzv
  have hlA : (combinatorialType M.graph).IsLoopAt L.val Aa.val :=
    (f.map_isLink_iff _ _ _).mpr ⟨h₁, h₂, rfl, rfl⟩
  have hAu : Aa.val.1 = zu := (hv ⟨A i, (⟨h₁, h₂⟩ : (A i).IsIn g)⟩).symm
  have hTl : T.IsLink tL.val zu.val zv.val := (e.map_isLink_iff _ _ _).mpr ⟨hiL, rfl⟩
  have hzv1 : T.degree zv.val = 1 := by
    rw [hzv, e.degree_vertexEquiv]
    exact caterpillarTree_degree_v h₁ h₂
  have huv : zu ≠ zv := fun h ↦ by
    have := congrArg Subtype.val (e.vertexEquiv.injective h)
    simp at this
  have hover : ∀ ε : E(M.graph), ε.val ∈ L.val → ε.val.1 = tL := fun ε hε ↦
    (he _ _).mp ⟨ε, hε, rfl⟩
  -- an edge of the loop at `f(A_i)`, and its other end `c`
  obtain ⟨a₁, ha₁, ha₁A⟩ := exists_inc_of_isLink_combinatorialType hlA
  obtain ⟨c', hc'⟩ := ha₁A
  have hc'v : c'.1 = zv := by
    have hl := φ.map_isLink (x := PA) (y := ⟨c', M.mem_vertexSet_graph _⟩) hc'
    rw [show φ.edgeMap a₁ = tL from hover a₁ ha₁] at hl
    change T.IsLink tL.val Aa.val.1.val c'.1.val at hl
    rw [hAu] at hl
    exact Subtype.ext (hl.right_unique hTl)
  have hc'D : ¬ M.graph.IsDanglingVertex c' :=
    not_isDanglingVertex_of_inc (mem_edgeSet_deleteDangling_of_mem ha₁) hc'.inc_right
  set C : V(M.graph) := ⟨c', M.mem_vertexSet_graph _⟩ with hC
  -- `c` is not essential: the essential vertices lie over the `e(u_k)` and the `e(w_k)`
  have hness : c' ∉ essentialVertices M.graph := by
    intro hess
    obtain ⟨X, hX⟩ := f.vertexEquiv.surjective ⟨c', hess⟩
    have h1 := hv X
    rw [hX] at h1
    change _ = c'.1 at h1
    rw [hc'v, hzv] at h1
    exact toTree_ne_v (congrArg Subtype.val (e.vertexEquiv.injective h1))
  have hnd2 : M.graph.ndDegree c' = 2 := by
    have hVD : c' ∈ V(M.graph.deleteDangling) := by
      rw [vertexSet_deleteDangling]
      exact ⟨M.mem_vertexSet_graph _, hc'D⟩
    have : M.graph.deleteDangling.Loopless := Loopless.anti deleteDangling_le
    have h2 : M.graph.deleteDangling.degree c' = 2 := by
      by_contra h
      exact hness ⟨hVD, h⟩
    rw [ndDegree, ← degree_eq_incidenceCount]
    exact h2
  -- case (r2-nd2) of Prop. 57 at `c`
  have hCv : φ.vertexMap C = zv := hc'v
  have hval : T.degree (M.toDTMorphism.vertexMap C).val = 1 := by
    rw [hCv]
    exact hzv1
  obtain ⟨b₁, b₂, hE, hb12, hb₁, hb₂, hC2⟩ : ∃ b₁ b₂ : E(M.graph),
      M.graph.ndEdges c' = {b₁, b₂} ∧ b₁ ≠ b₂ ∧ φ.edgeIndex b₁ = 1 ∧ φ.edgeIndex b₂ = 1 ∧
        φ.vertexIndex C = 2 := by
    rcases DTMorphism.local_cases hcm hdng (A := C) (.inl hnd2) with
      ⟨-, h⟩ | ⟨hr, -⟩ | ⟨-, h⟩ | ⟨hr, -⟩ | ⟨hr, -⟩
    · change M.graph.ndDegree c' = 3 at h
      omega
    · have := (DTMorphism.local_r0_nd2 hcm hdng hr hnd2).2.1
      omega
    · change M.graph.ndDegree c' = 3 at h
      omega
    · have := (DTMorphism.local_r1_nd2 hcm hdng hr hnd2).2.1
      omega
    · obtain ⟨-, -, hC2, b₁, b₂, hE, hb12, -, hb₁, hb₂⟩ :=
        DTMorphism.local_r2 hcm hdng (.inl hnd2) hr
      exact ⟨b₁, b₂, hE, hb12, hb₁, hb₂, hC2⟩
  have hb₁c : b₁ ∈ M.graph.ndEdges c' := by
    rw [hE]
    exact Set.mem_insert _ _
  have hb₂c : b₂ ∈ M.graph.ndEdges c' := by
    rw [hE]
    exact Set.mem_insert_of_mem _ rfl
  -- `b₁`, `b₂` lie over the leaf edge, so in the loop
  have hbL : ∀ b : E(M.graph), b ∈ M.graph.ndEdges c' → b.val ∈ L.val := by
    intro b hb
    have hbt : b.val.1 = tL := by
      have hi := φ.map_inc (e := b) (x := C) hb.1
      rw [hCv] at hi
      exact Subtype.ext (eq_of_inc_of_degree_eq_one hzv1 hi hTl.inc_right)
    exact (hM.caterpillar_not_isDanglingEdge_iff f he _ b hbt).mp hb.2
  have hb₁L := hbL b₁ hb₁c
  have hb₂L := hbL b₂ hb₂c
  -- the loop has no other edge: its entry is `2`
  have hsub : ∀ ε : E(M.graph), ε.val ∈ L.val → ε = b₁ ∨ ε = b₂ := by
    intro ε hε
    by_contra! hne
    have hentry := hM.caterpillar_entry_loop hg f hiL (t := tL) ⟨b₁, hb₁L, hover b₁ hb₁L⟩
    rw [DTMorphism.edgeLengthMatrixRat, finsum_cond_eq_sum_of_cond_iff _
      (t := ({ε' : E(M.graph) | ε'.val ∈ L.val ∧ φ.edgeMap ε' = tL} : Finset _))
      (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl)]
      at hentry
    have hsubset : ({b₁, b₂, ε} : Finset E(M.graph)) ⊆
        ({ε' : E(M.graph) | ε'.val ∈ L.val ∧ φ.edgeMap ε' = tL} : Finset _) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl | rfl
      exacts [⟨hb₁L, hover _ hb₁L⟩, ⟨hb₂L, hover _ hb₂L⟩, ⟨hε, hover _ hε⟩]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ (1 : ℚ) / φ.edgeIndex x)
      hsubset (fun x _ _ ↦ by positivity)
    rw [Finset.sum_insert (by simp [hb12, Ne.symm hne.1]),
      Finset.sum_insert (by simp [Ne.symm hne.2]), Finset.sum_singleton, hb₁, hb₂, hentry] at hle
    have hpos : (0 : ℚ) < (φ.edgeIndex ε : ℚ)⁻¹ := by
      have := φ.edgeIndex_pos ε
      positivity
    norm_num at hle
    linarith
  -- both edges of the loop meet `f(A_i)`
  have hcardA := card_filter_mem_inc_eq_incMult L Aa.prop
  rw [incMult_of_isLoopAt _ hlA] at hcardA
  have hfilt : ({ε : E(M.graph) | ε.val ∈ L.val ∧ M.graph.Inc ε.val Aa.val} : Finset _) ⊆
      {b₁, b₂} := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hsub x hx.1 with rfl | rfl <;> simp
  have heq := Finset.eq_of_subset_of_card_le hfilt (by rw [hcardA, Finset.card_pair hb12])
  have hb₁A : M.graph.Inc b₁.val Aa.val := by
    have := heq ▸ Finset.mem_insert_self b₁ {b₂}
    exact (Finset.mem_filter.mp this).2.2
  have hb₂A : M.graph.Inc b₂.val Aa.val := by
    have hb : b₂ ∈ ({b₁, b₂} : Finset E(M.graph)) := by simp
    have := heq ▸ hb
    exact (Finset.mem_filter.mp this).2.2
  have hlink : ∀ b : E(M.graph), M.graph.Inc b.val Aa.val → M.graph.Inc b.val c' →
      M.graph.IsLink b.val Aa.val c' := by
    intro b hA hc
    obtain ⟨z, hz⟩ := hA
    rcases hc.eq_or_eq_of_isLink hz with h | h
    · exact absurd (hAu.symm.trans ((congrArg Sigma.fst h).symm.trans hc'v)) huv
    · rwa [← h] at hz
  -- at `f(A_i)`: `r = 1` with the non-dangling edges `b₁`, `b₂` and the bridge
  obtain ⟨hr1, hnd3A⟩ := φ.r_eq_one_of_isLoopAt (A := PA) hG M.isTree hcm hfr
    hM.ndDegree_le_three hlA
  have hbr := caterpillarOfLoops_isBridge_bridgeAt (g := g) (by omega) h₁ h₂
  obtain ⟨y, hy⟩ := caterpillarOfLoops_isLink_bridgeAt (g := g) (by omega) h₁ h₂
  obtain ⟨εb, hεb, hεbl⟩ := hM.caterpillar_isLink_single hg f ⟨bridgeAt g i, hbr.mem_edgeSet⟩
    (fun k h ↦ loop_ne_bridgeAt g k i h.symm) (X := ⟨A i, (⟨h₁, h₂⟩ : (A i).IsIn g)⟩)
    (Y := ⟨y, hy.right_mem⟩) hy
  have hεbmem : εb.val ∈ (f.edgeEquiv ⟨bridgeAt g i, hbr.mem_edgeSet⟩).val := by
    rw [hεb]
    exact Set.mem_singleton _
  have hεb2 : φ.edgeIndex εb = 2 := by
    refine hM.caterpillar_edgeIndex_eq_two hg f _ ?_ hεbmem
    change (∃ j, bridgeAt g i = bridge j) ∨ bridgeAt g i = path 1 ∨ bridgeAt g i = path (g - 1)
    unfold bridgeAt
    split_ifs
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · exact .inl ⟨i, rfl⟩
  have hεbt : φ.edgeMap εb = e.edgeEquiv ⟨bridgeAt g i, hbr.mem_edgeSet⟩ :=
    (he _ _).mp ⟨εb, hεbmem, rfl⟩
  have hneb : ∀ b : E(M.graph), b.val ∈ L.val → b ≠ εb := fun b hb h ↦ by
    have h1 := hover b hb
    rw [h] at h1
    have := e.edgeEquiv.injective (hεbt.symm.trans h1)
    exact loop_ne_bridgeAt g i i (congrArg Subtype.val this).symm
  have hεbnd : ¬ M.graph.IsDanglingEdge εb.val :=
    not_isDanglingEdge_of_mem (mem_edgeSet_deleteDangling_of_mem hεbmem)
  have hndA : M.graph.ndEdges Aa.val = {b₁, b₂, εb} := by
    symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro x (rfl | rfl | rfl)
      exacts [⟨hb₁A, hb₁c.2⟩, ⟨hb₂A, hb₂c.2⟩, ⟨hεbl.inc_left, hεbnd⟩]
    · rw [← ndDegree_eq_ncard_ndEdges, hnd3A, Set.ncard_insert_of_notMem
        (by simp [hb12, hneb b₁ hb₁L]), Set.ncard_pair (hneb b₂ hb₂L)]
  have hr := φ.r_eq_of_ndEdges_eq_triple hdng (A := PA) hb12 (hneb b₁ hb₁L) (hneb b₂ hb₂L) hndA
  rw [hr1, hb₁, hb₂, hεb2] at hr
  refine ⟨C, b₁, b₂, hc'v, hb12, ?_, hlink b₁ hb₁A hb₁c.1, hlink b₂ hb₂A hb₂c.1, hb₁, hb₂, hC2,
    by push_cast at hr; omega⟩
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases hsub ⟨x, by simp⟩ hx with h | h
    · exact .inl (congrArg Subtype.val h)
    · exact .inr (congrArg Subtype.val h)
  · rcases hx with rfl | rfl
    exacts [hb₁L, hb₂L]

/-- Var26, Prop. 3.10(2), proof (L851): over a caterpillar of loops of genus `g ≥ 4`, at the vertex
`f(B_i)` (`2 ≤ i ≤ g - 1`), with the single edges `ε₁`, `ε₂`, `ε₃` of `G` in `h_{i-1}`, `h_i` and
the bridge `b_i`, `2 |f(B_i)| + 1 = |ε₁| + |ε₂| + |ε₃|`. These are the three non-dangling edges at
`f(B_i)`, which lies over the trivalent vertex `e(w_i)`; so it is in case (r0-nd3) of DV19
Prop. 57 (case (r1-nd3) needs a divalent vertex), and Lemma 54 gives the count. -/
theorem IsFD.caterpillar_vertexIndex_B (hg : 4 ≤ g) (hM : M.IsFD g)
    (f : (caterpillarOfLoops g).Iso (combinatorialType M.graph))
    (he : ∀ x t, M.toDTMorphism.PassesOver (f.edgeEquiv x) t ↔ t = e.edgeEquiv x)
    (hv : ∀ X : V(caterpillarOfLoops g),
      e.vertexEquiv ⟨X.val.toTree, isIn_toTree.mpr X.prop⟩ = (f.vertexEquiv X).val.1)
    {i : ℕ} (h₁ : 2 ≤ i) (h₂ : i + 1 ≤ g) {y₁ y₂ y₃ : E(caterpillarOfLoops g)}
    (hy₁ : y₁.val = path (i - 1)) (hy₂ : y₂.val = path i) (hy₃ : y₃.val = bridge i)
    {ε₁ ε₂ ε₃ : E(M.graph)} (hε₁ : ε₁.val ∈ (f.edgeEquiv y₁).val)
    (hε₂ : ε₂.val ∈ (f.edgeEquiv y₂).val) (hε₃ : ε₃.val ∈ (f.edgeEquiv y₃).val) :
    2 * M.toDTMorphism.vertexIndex
        ⟨(f.vertexEquiv ⟨B i, (⟨h₁, h₂⟩ : (B i).IsIn g)⟩).val, M.mem_vertexSet_graph _⟩ + 1 =
      M.toDTMorphism.edgeIndex ε₁ + M.toDTMorphism.edgeIndex ε₂ + M.toDTMorphism.edgeIndex ε₃ := by
  classical
  have hG : M.graph.Connected := M.connected_graph
  have hcm := hM.isChangeMinimal
  have hdng : M.toDTMorphism.DanglingNoGlue :=
    DTMorphism.IsChangeMinimal.danglingNoGlue _ hG hcm hM.hasFullRank
  set Bb := f.vertexEquiv ⟨B i, (⟨h₁, h₂⟩ : (B i).IsIn g)⟩ with hBb
  set PB : V(M.graph) := ⟨Bb.val, M.mem_vertexSet_graph _⟩ with hPB
  have hsB : spine g i = B i := spine_eq_B_iff.mpr ⟨rfl, by omega, by omega⟩
  -- the three edges meet `f(B_i)`
  have hinc : ∀ (y : E(caterpillarOfLoops g)) (ε : E(M.graph)), (∀ k, y.val ≠ loop k) →
      ε.val ∈ (f.edgeEquiv y).val → ∀ Y : V(caterpillarOfLoops g),
      (caterpillarOfLoops g).IsLink y.val (B i) Y.val → M.graph.Inc ε.val Bb.val := by
    intro y ε hy hε Y hl
    obtain ⟨ε', hε', hl'⟩ := hM.caterpillar_isLink_single hg f y hy
      (X := ⟨B i, (⟨h₁, h₂⟩ : (B i).IsIn g)⟩) (Y := Y) hl
    rw [hε', Set.mem_singleton_iff] at hε
    rw [hε]
    exact hl'.inc_left
  have hi₁ : M.graph.Inc ε₁.val Bb.val := by
    refine hinc y₁ ε₁ (fun k ↦ by rw [hy₁]; simp) hε₁
      ⟨spine g (i - 1), spine_isIn (by omega) (by omega)⟩ ?_
    rw [hy₁]
    refine ⟨by omega, by omega, ?_⟩
    rw [show i - 1 + 1 = i by omega, hsB]
    exact Sym2.eq_swap
  have hi₂ : M.graph.Inc ε₂.val Bb.val := by
    refine hinc y₂ ε₂ (fun k ↦ by rw [hy₂]; simp) hε₂
      ⟨spine g (i + 1), spine_isIn (by omega) h₂⟩ ?_
    rw [hy₂]
    exact ⟨by omega, h₂, by rw [hsB]⟩
  have hi₃ : M.graph.Inc ε₃.val Bb.val := by
    refine hinc y₃ ε₃ (fun k ↦ by rw [hy₃]; simp) hε₃
      ⟨A i, (⟨by omega, by omega⟩ : (A i).IsIn g)⟩ ?_
    rw [hy₃]
    exact ⟨h₁, h₂, Sym2.eq_swap⟩
  -- they are distinct: they lie over distinct edges of `T`
  have himg : ∀ (y : E(caterpillarOfLoops g)) (ε : E(M.graph)), ε.val ∈ (f.edgeEquiv y).val →
      M.toDTMorphism.edgeMap ε = e.edgeEquiv y := fun y ε hε ↦ (he _ _).mp ⟨ε, hε, rfl⟩
  have hne : ∀ (y y' : E(caterpillarOfLoops g)) (ε ε' : E(M.graph)),
      ε.val ∈ (f.edgeEquiv y).val → ε'.val ∈ (f.edgeEquiv y').val → y.val ≠ y'.val → ε ≠ ε' := by
    rintro y y' ε ε' hε hε' hyy' rfl
    exact hyy' (congrArg Subtype.val (e.edgeEquiv.injective
      ((himg y ε hε).symm.trans (himg y' ε hε'))))
  have h12 := hne _ _ _ _ hε₁ hε₂ (by rw [hy₁, hy₂]; simp; omega)
  have h13 := hne _ _ _ _ hε₁ hε₃ (by rw [hy₁, hy₃]; simp)
  have h23 := hne _ _ _ _ hε₂ hε₃ (by rw [hy₂, hy₃]; simp)
  have hnd : ∀ (y : E(caterpillarOfLoops g)) (ε : E(M.graph)), ε.val ∈ (f.edgeEquiv y).val →
      ¬ M.graph.IsDanglingEdge ε.val := fun y ε hε ↦
    not_isDanglingEdge_of_mem (mem_edgeSet_deleteDangling_of_mem hε)
  have hndB : M.graph.ndEdges Bb.val = {ε₁, ε₂, ε₃} := by
    symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro x (rfl | rfl | rfl)
      exacts [⟨hi₁, hnd _ _ hε₁⟩, ⟨hi₂, hnd _ _ hε₂⟩, ⟨hi₃, hnd _ _ hε₃⟩]
    · rw [← ndDegree_eq_ncard_ndEdges, Set.ncard_insert_of_notMem (by simp [h12, h13]),
        Set.ncard_pair h23]
      exact hM.ndDegree_le_three _
  have hnd3 : M.graph.ndDegree Bb.val = 3 := by
    rw [ndDegree_eq_ncard_ndEdges, hndB, Set.ncard_insert_of_notMem (by simp [h12, h13]),
      Set.ncard_pair h23]
  -- `f(B_i)` lies over the trivalent `e(w_i)`, so `r = 0`
  have hw3 : T.degree (M.toDTMorphism.vertexMap PB).val = 3 := by
    change T.degree Bb.val.1.val = 3
    rw [← hv ⟨B i, (⟨h₁, h₂⟩ : (B i).IsIn g)⟩, e.degree_vertexEquiv]
    exact caterpillarTree_degree_w h₁ h₂
  have hr0 : M.toDTMorphism.r PB = 0 := by
    rcases DTMorphism.local_cases hcm hdng (A := PB) (.inr hnd3) with
      ⟨hr, -⟩ | ⟨-, h⟩ | ⟨hr, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · exact hr
    · change M.graph.ndDegree Bb.val = 2 at h
      omega
    · have := (DTMorphism.local_r1_nd3 hcm hdng hr hnd3).choose_spec.choose_spec.choose_spec
      have := this.2.2.2.2.2.2.1
      omega
    · change M.graph.ndDegree Bb.val = 2 at h
      omega
    · change M.graph.ndDegree Bb.val = 2 at h
      omega
  have hr := M.toDTMorphism.r_eq_of_ndEdges_eq_triple hdng (A := PB) h12 h13 h23 hndB
  rw [hr0] at hr
  omega

/-- Over the vertex `e(X)` of `T` below an essential vertex `X` of `H^CL_g` (`u_i` or `w_i`), the
only non-dangling vertex of `G` is `f(X)`. A non-dangling vertex meets a non-dangling edge, which
lies in the chain `f(y)` of an edge `y` at `X`; the ends of `f(y)` over `e(X)` are `f(X)`
(`DV19.GluingDatum.IsFD.caterpillar_isLink_single`, `DV19.GluingDatum.IsFD.caterpillar_loop`). -/
theorem IsFD.caterpillar_eq_of_not_isDanglingVertex (hg : 4 ≤ g) (hM : M.IsFD g)
    (f : (caterpillarOfLoops g).Iso (combinatorialType M.graph))
    (he : ∀ x t, M.toDTMorphism.PassesOver (f.edgeEquiv x) t ↔ t = e.edgeEquiv x)
    (hv : ∀ X : V(caterpillarOfLoops g),
      e.vertexEquiv ⟨X.val.toTree, isIn_toTree.mpr X.prop⟩ = (f.vertexEquiv X).val.1)
    (X : V(caterpillarOfLoops g)) (Q : Σ v : V(T), Quotient (M.vertexRel v))
    (hQ : ¬ M.graph.IsDanglingVertex Q)
    (hQX : Q.1 = e.vertexEquiv ⟨X.val.toTree, isIn_toTree.mpr X.prop⟩) :
    Q = (f.vertexEquiv X).val := by
  obtain ⟨ε, hεQ, hεnd⟩ := exists_not_isDanglingEdge_inc ⟨Q, M.mem_vertexSet_graph _⟩ hQ
  have hεQ' : M.graph.Inc ε.val Q := hεQ
  set y : E(caterpillarOfLoops g) := e.edgeEquiv.symm ε.val.1 with hy
  have hεy : ε.val.1 = e.edgeEquiv y := (e.edgeEquiv.apply_symm_apply _).symm
  have hεL := (hM.caterpillar_not_isDanglingEdge_iff f he y ε hεy).mp hεnd
  have hyX : (caterpillarOfLoops g).Inc y.val X.val := by
    have hi := M.toDTMorphism.map_inc (e := ε) (x := ⟨Q, M.mem_vertexSet_graph _⟩) hεQ
    change T.Inc ε.val.1.val Q.1.val at hi
    rw [hεy, hQX] at hi
    rw [← caterpillarTree_inc_toTree]
    exact (e.map_inc_iff y ⟨_, isIn_toTree.mpr X.prop⟩).mp hi
  by_cases hyl : ∃ k, y.val = loop k
  · obtain ⟨k, hk⟩ := hyl
    obtain ⟨Z, hZ⟩ := hyX
    rw [hk] at hZ
    obtain ⟨hk₁, hk₂, hXA, -⟩ := hZ
    obtain ⟨c, b₁, b₂, hc, -, hL, hl₁, hl₂, -⟩ := hM.caterpillar_loop hg f he hv hk₁ hk₂
    have hyk : y = ⟨loop k, (⟨hk₁, hk₂⟩ : (loop k).IsIn g)⟩ := Subtype.ext hk
    rw [hyk, hL] at hεL
    obtain rfl : X = ⟨A k, (⟨hk₁, hk₂⟩ : (A k).IsIn g)⟩ := Subtype.ext hXA
    have key : ∀ b : E(M.graph), ε.val = b.val → M.graph.IsLink b.val
        (f.vertexEquiv ⟨A k, (⟨hk₁, hk₂⟩ : (A k).IsIn g)⟩).val c.val →
        Q = (f.vertexEquiv ⟨A k, (⟨hk₁, hk₂⟩ : (A k).IsIn g)⟩).val := by
      intro b hb hl
      rw [hb] at hεQ'
      rcases hεQ'.eq_or_eq_of_isLink hl with h' | h'
      · exact h'
      · exfalso
        rw [h', hc] at hQX
        have := congrArg Subtype.val (e.vertexEquiv.injective hQX)
        simp at this
    rcases hεL with h | h
    exacts [key b₁ h hl₁, key b₂ h hl₂]
  · push Not at hyl
    obtain ⟨Z, hZ⟩ := hyX
    obtain ⟨ε', hε', hl'⟩ := hM.caterpillar_isLink_single hg f y hyl (X := X)
      (Y := ⟨Z, hZ.right_mem⟩) hZ
    rw [hε', Set.mem_singleton_iff] at hεL
    rw [hεL] at hεQ'
    rcases hεQ'.eq_or_eq_of_isLink hl' with h' | h'
    · exact h'
    · have h1 := hv ⟨Z, hZ.right_mem⟩
      rw [← h', hQX] at h1
      have hZX : (⟨Z, hZ.right_mem⟩ : V(caterpillarOfLoops g)) = X :=
        Subtype.ext (toTree_injective (congrArg Subtype.val (e.vertexEquiv.injective h1)))
      rw [h', hZX]

/-- Over the leaf `e(v_i)`, the only non-dangling vertex of `G` is the middle vertex `c` of the
loop at `A_i` (`DV19.GluingDatum.IsFD.caterpillar_loop`): a non-dangling vertex there meets a
non-dangling edge over the leaf edge, which is an edge of the loop. -/
theorem IsFD.caterpillar_eq_of_not_isDanglingVertex_v (hM : M.IsFD g)
    (f : (caterpillarOfLoops g).Iso (combinatorialType M.graph))
    (he : ∀ x t, M.toDTMorphism.PassesOver (f.edgeEquiv x) t ↔ t = e.edgeEquiv x)
    (hv : ∀ X : V(caterpillarOfLoops g),
      e.vertexEquiv ⟨X.val.toTree, isIn_toTree.mpr X.prop⟩ = (f.vertexEquiv X).val.1)
    {i : ℕ} (h₁ : 1 ≤ i) (h₂ : i ≤ g) {c : V(M.graph)} {b₁ b₂ : E(M.graph)}
    (hL : (f.edgeEquiv ⟨loop i, (⟨h₁, h₂⟩ : (loop i).IsIn g)⟩).val = {b₁.val, b₂.val})
    (hl₁ : M.graph.IsLink b₁.val (f.vertexEquiv ⟨A i, (⟨h₁, h₂⟩ : (A i).IsIn g)⟩).val c.val)
    (hl₂ : M.graph.IsLink b₂.val (f.vertexEquiv ⟨A i, (⟨h₁, h₂⟩ : (A i).IsIn g)⟩).val c.val)
    (Q : Σ v : V(T), Quotient (M.vertexRel v)) (hQ : ¬ M.graph.IsDanglingVertex Q)
    (hQv : Q.1 = e.vertexEquiv ⟨.v i, (⟨h₁, h₂⟩ : (CatTVertex.v i).IsIn g)⟩) : Q = c.val := by
  obtain ⟨ε, hεQ, hεnd⟩ := exists_not_isDanglingEdge_inc ⟨Q, M.mem_vertexSet_graph _⟩ hQ
  have hεQ' : M.graph.Inc ε.val Q := hεQ
  have hεt : ε.val.1 = e.edgeEquiv ⟨loop i, (⟨h₁, h₂⟩ : (loop i).IsIn g)⟩ := by
    have hi := M.toDTMorphism.map_inc (e := ε) (x := ⟨Q, M.mem_vertexSet_graph _⟩) hεQ
    change T.Inc ε.val.1.val Q.1.val at hi
    rw [hQv] at hi
    have hT := (e.map_isLink_iff ⟨loop i, (⟨h₁, h₂⟩ : (loop i).IsIn g)⟩
      ⟨.u i, (⟨h₁, h₂⟩ : (CatTVertex.u i).IsIn g)⟩
      ⟨.v i, (⟨h₁, h₂⟩ : (CatTVertex.v i).IsIn g)⟩).mpr ⟨⟨h₁, h₂⟩, rfl⟩
    have hdeg : T.degree (e.vertexEquiv ⟨.v i, (⟨h₁, h₂⟩ : (CatTVertex.v i).IsIn g)⟩).val = 1 := by
      rw [e.degree_vertexEquiv]
      exact caterpillarTree_degree_v h₁ h₂
    exact Subtype.ext (eq_of_inc_of_degree_eq_one hdeg hi hT.inc_right)
  have hεL := (hM.caterpillar_not_isDanglingEdge_iff f he
    ⟨loop i, (⟨h₁, h₂⟩ : (loop i).IsIn g)⟩ ε hεt).mp hεnd
  rw [hL] at hεL
  have hAu := hv ⟨A i, (⟨h₁, h₂⟩ : (A i).IsIn g)⟩
  have key : ∀ b : E(M.graph), ε.val = b.val → M.graph.IsLink b.val
      (f.vertexEquiv ⟨A i, (⟨h₁, h₂⟩ : (A i).IsIn g)⟩).val c.val → Q = c.val := by
    intro b hb hl
    rw [hb] at hεQ'
    rcases hεQ'.eq_or_eq_of_isLink hl with h' | h'
    · exfalso
      rw [h', ← hAu] at hQv
      have := congrArg Subtype.val (e.vertexEquiv.injective hQv)
      simp at this
    · exact h'
  rcases hεL with h | h
  exacts [key b₁ h hl₁, key b₂ h hl₂]

omit [T.Loopless] [Fintype E(T)] in
/-- If the non-dangling vertices `[z, j]` over `z` are all one vertex `P`, then the core sheets at
`z` are one class of `∼_z`, of size `|P|`. -/
theorem core_vertex_of_forall_eq {z : V(T)} (P : Σ v : V(T), Quotient (M.vertexRel v))
    (hz : P.1 = z)
    (h : ∀ j, ¬ M.graph.IsDanglingVertex ⟨z, Quotient.mk _ j⟩ ↔
      (⟨z, Quotient.mk _ j⟩ : Σ v : V(T), Quotient (M.vertexRel v)) = P) :
    (∀ i j, ¬ M.graph.IsDanglingVertex ⟨z, Quotient.mk _ i⟩ →
      ¬ M.graph.IsDanglingVertex ⟨z, Quotient.mk _ j⟩ → M.vertexRel z i j) ∧
      {j | ¬ M.graph.IsDanglingVertex ⟨z, Quotient.mk _ j⟩}.ncard =
        M.vertexIndex ⟨P, M.mem_vertexSet_graph _⟩ := by
  subst hz
  obtain ⟨z, p⟩ := P
  have hiff : ∀ j, ¬ M.graph.IsDanglingVertex ⟨z, Quotient.mk _ j⟩ ↔
      Quotient.mk (M.vertexRel z) j = p := fun j ↦ by
    rw [h j, Sigma.mk.inj_iff]
    exact ⟨fun h ↦ eq_of_heq h.2, fun h ↦ ⟨rfl, heq_of_eq h⟩⟩
  refine ⟨fun i j hi hj ↦ Quotient.exact (((hiff i).mp hi).trans ((hiff j).mp hj).symm), ?_⟩
  simp only [vertexIndex]
  congr 1
  ext j
  exact hiff j

omit [T.Loopless] [Fintype E(T)] in
/-- If the non-dangling edges `[t, j]` over `t` are all one edge `P`, then the core sheets at `t`
are one class of `∼_t`, of size `|P|`. -/
theorem core_edge_of_forall_eq {t : E(T)} (P : Σ s : E(T), Quotient (M.edgeRel s))
    (ht : P.1 = t)
    (h : ∀ j, ¬ M.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩ ↔
      (⟨t, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) = P) :
    (∀ i j, ¬ M.graph.IsDanglingEdge ⟨t, Quotient.mk _ i⟩ →
      ¬ M.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩ → M.edgeRel t i j) ∧
      {j | ¬ M.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩}.ncard =
        M.edgeIndex ⟨P, by simp⟩ := by
  subst ht
  obtain ⟨t, p⟩ := P
  have hiff : ∀ j, ¬ M.graph.IsDanglingEdge ⟨t, Quotient.mk _ j⟩ ↔
      Quotient.mk (M.edgeRel t) j = p := fun j ↦ by
    rw [h j, Sigma.mk.inj_iff]
    exact ⟨fun h ↦ eq_of_heq h.2, fun h ↦ ⟨rfl, heq_of_eq h⟩⟩
  refine ⟨fun i j hi hj ↦ Quotient.exact (((hiff i).mp hi).trans ((hiff j).mp hj).symm), ?_⟩
  simp only [edgeIndex]
  congr 1
  ext j
  exact hiff j

omit [T.Loopless] [Fintype E(T)] in
/-- The sheets `j` with `[t, j] = P` are the class of `P`: there are `|P|` of them. -/
theorem ncard_setOf_mk_eq_edgeIndex {t : E(T)} (P : Σ s : E(T), Quotient (M.edgeRel s))
    (hP : P.1 = t) :
    {j | (⟨t, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) = P}.ncard =
      M.edgeIndex ⟨P, by simp⟩ := by
  subst hP
  obtain ⟨t, p⟩ := P
  simp only [edgeIndex]
  congr 1
  ext j
  simp only [Set.mem_ofPred_eq, Sigma.mk.inj_iff, heq_eq_eq, true_and]

/-- Var26, Prop. 3.10(2), proof, steps G0 and G1: the core of a full-dimensional `M` over the
caterpillar of loops of genus `g ≥ 4`, cell by cell, through an isomorphism `e : T^CL_g ≅ T`
(`DV19.GluingDatum.IsFD.exists_caterpillarTree_iso`). Call `j` a core sheet at a cell `x` of `T`
when `[x, j]` is not dangling. Then:
* at every vertex the core sheets form one class: there are 2 of them at `e(u_i)` and `e(v_i)`,
  and `m` at `e(w_i)` with `2m + 1 = |ε₁| + |ε₂| + |ε₃|` for the single edges `ε₁`, `ε₂`, `ε₃` of
  `G` in `h_{i-1}`, `h_i` and the bridge `b_i`;
* at `e(x)`, for an edge `x` of `H^CL_g` other than a loop, the core sheets form one class, of
  size `|ε|` for the single edge `ε` of `G` in `f(x)`;
* at the leaf edge `e(loop i)` there are 2 core sheets, each alone in its class.
These numbers depend on the slopes only, which is how the slopes determine `M`
(`DV19.GluingDatum.exists_iso_of_coreShape`). -/
theorem IsFD.caterpillar_coreShape (hg : 4 ≤ g) (hM : M.IsFD g)
    (f : (caterpillarOfLoops g).Iso (combinatorialType M.graph)) :
    ∃ e : (caterpillarTree g).Iso T,
      (∀ x t, M.toDTMorphism.PassesOver (f.edgeEquiv x) t ↔ t = e.edgeEquiv x) ∧
      (∀ (x : V(caterpillarTree g)) (i j : Fin d),
        ¬ M.graph.IsDanglingVertex ⟨e.vertexEquiv x, Quotient.mk _ i⟩ →
        ¬ M.graph.IsDanglingVertex ⟨e.vertexEquiv x, Quotient.mk _ j⟩ →
          M.vertexRel (e.vertexEquiv x) i j) ∧
      (∀ (x : V(caterpillarTree g)) (k : ℕ), (x.val = .u k ∨ x.val = .v k) →
        {j | ¬ M.graph.IsDanglingVertex ⟨e.vertexEquiv x, Quotient.mk _ j⟩}.ncard = 2) ∧
      (∀ (x : V(caterpillarTree g)) (k : ℕ), x.val = .w k →
        ∀ y₁ y₂ y₃ : E(caterpillarOfLoops g), y₁.val = path (k - 1) → y₂.val = path k →
          y₃.val = bridge k → ∀ ε₁ ε₂ ε₃ : E(M.graph), ε₁.val ∈ (f.edgeEquiv y₁).val →
          ε₂.val ∈ (f.edgeEquiv y₂).val → ε₃.val ∈ (f.edgeEquiv y₃).val →
          2 * {j | ¬ M.graph.IsDanglingVertex ⟨e.vertexEquiv x, Quotient.mk _ j⟩}.ncard + 1 =
            M.toDTMorphism.edgeIndex ε₁ + M.toDTMorphism.edgeIndex ε₂ +
              M.toDTMorphism.edgeIndex ε₃) ∧
      (∀ x : E(caterpillarOfLoops g), (∀ k, x.val ≠ loop k) →
        (∀ i j : Fin d, ¬ M.graph.IsDanglingEdge ⟨e.edgeEquiv x, Quotient.mk _ i⟩ →
          ¬ M.graph.IsDanglingEdge ⟨e.edgeEquiv x, Quotient.mk _ j⟩ →
            M.edgeRel (e.edgeEquiv x) i j) ∧
        ∀ ε : E(M.graph), ε.val ∈ (f.edgeEquiv x).val →
          {j | ¬ M.graph.IsDanglingEdge ⟨e.edgeEquiv x, Quotient.mk _ j⟩}.ncard =
            M.toDTMorphism.edgeIndex ε) ∧
      (∀ x : E(caterpillarOfLoops g), (∃ k, x.val = loop k) →
        (∀ i j : Fin d, ¬ M.graph.IsDanglingEdge ⟨e.edgeEquiv x, Quotient.mk _ i⟩ →
          M.edgeRel (e.edgeEquiv x) i j → i = j) ∧
        {j | ¬ M.graph.IsDanglingEdge ⟨e.edgeEquiv x, Quotient.mk _ j⟩}.ncard = 2) := by
  obtain ⟨e, he, hv⟩ := hM.exists_caterpillarTree_iso hg f
  -- the vertex cells below the essential vertices `A_k`, `B_k`
  have hcellE : ∀ (X : V(caterpillarOfLoops g)) (j : Fin d),
      ¬ M.graph.IsDanglingVertex
        ⟨e.vertexEquiv ⟨X.val.toTree, isIn_toTree.mpr X.prop⟩, Quotient.mk _ j⟩ ↔
      (⟨e.vertexEquiv ⟨X.val.toTree, isIn_toTree.mpr X.prop⟩, Quotient.mk _ j⟩ :
        Σ v : V(T), Quotient (M.vertexRel v)) = (f.vertexEquiv X).val := by
    intro X j
    refine ⟨fun h ↦ hM.caterpillar_eq_of_not_isDanglingVertex hg f he hv X _ h rfl,
      fun h ↦ ?_⟩
    rw [h]
    have hX := (f.vertexEquiv X).prop.1
    rw [vertexSet_deleteDangling] at hX
    exact hX.2
  -- the vertex cells below the leaves
  have hcellV : ∀ (k : ℕ) (hk : (CatTVertex.v k).IsIn g), ∃ c : V(M.graph),
      c.val.1 = e.vertexEquiv ⟨.v k, hk⟩ ∧ M.toDTMorphism.vertexIndex c = 2 ∧
      ∀ j : Fin d, ¬ M.graph.IsDanglingVertex ⟨e.vertexEquiv ⟨.v k, hk⟩, Quotient.mk _ j⟩ ↔
        (⟨e.vertexEquiv ⟨.v k, hk⟩, Quotient.mk _ j⟩ :
          Σ v : V(T), Quotient (M.vertexRel v)) = c.val := by
    intro k hk
    obtain ⟨c, b₁, b₂, hc, -, hL, hl₁, hl₂, -, -, hc2, -⟩ :=
      hM.caterpillar_loop hg f he hv hk.1 hk.2
    refine ⟨c, hc, hc2, fun j ↦ ⟨fun h ↦ hM.caterpillar_eq_of_not_isDanglingVertex_v f he hv
      hk.1 hk.2 hL hl₁ hl₂ _ h rfl, fun h ↦ ?_⟩⟩
    rw [h]
    have hb : b₁.val ∈ (f.edgeEquiv ⟨loop k, (⟨hk.1, hk.2⟩ : (loop k).IsIn g)⟩).val := by
      rw [hL]
      exact Set.mem_insert _ _
    exact not_isDanglingVertex_of_inc (mem_edgeSet_deleteDangling_of_mem hb) hl₁.inc_right
  refine ⟨e, he, ?_, ?_, ?_, ?_, ?_⟩
  · -- one class at each vertex
    rintro ⟨x, hx⟩ i j hi hj
    rcases x with k | k | k
    · exact (core_vertex_of_forall_eq _ (hv ⟨A k, hx⟩).symm (hcellE ⟨A k, hx⟩)).1 i j hi hj
    · obtain ⟨c, hc, -, hcell⟩ := hcellV k hx
      exact (core_vertex_of_forall_eq _ hc hcell).1 i j hi hj
    · exact (core_vertex_of_forall_eq _ (hv ⟨B k, hx⟩).symm (hcellE ⟨B k, hx⟩)).1 i j hi hj
  · -- two core sheets at `e(u_k)` and `e(v_k)`
    rintro ⟨x, hx⟩ k (rfl | rfl)
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hA2⟩ := hM.caterpillar_loop hg f he hv hx.1 hx.2
      exact (core_vertex_of_forall_eq _ (hv ⟨A k, hx⟩).symm (hcellE ⟨A k, hx⟩)).2.trans hA2
    · obtain ⟨c, hc, hc2, hcell⟩ := hcellV k hx
      exact (core_vertex_of_forall_eq _ hc hcell).2.trans hc2
  · -- the count at `e(w_k)`
    rintro ⟨x, hx⟩ k rfl y₁ y₂ y₃ hy₁ hy₂ hy₃ ε₁ ε₂ ε₃ hε₁ hε₂ hε₃
    have h2 : {j | ¬ M.graph.IsDanglingVertex
        ⟨e.vertexEquiv ⟨.w k, hx⟩, Quotient.mk _ j⟩}.ncard = _ :=
      (core_vertex_of_forall_eq _ (hv ⟨B k, hx⟩).symm (hcellE ⟨B k, hx⟩)).2
    rw [h2]
    exact hM.caterpillar_vertexIndex_B hg f he hv hx.1 hx.2 hy₁ hy₂ hy₃ hε₁ hε₂ hε₃
  · -- an edge other than a loop: one class, the single edge of `G`
    intro x hx
    obtain ⟨X, Y, hXY⟩ := exists_isLink_of_mem_edgeSet x.prop
    obtain ⟨ε, hε, -⟩ := hM.caterpillar_isLink_single hg f x hx (X := ⟨X, hXY.left_mem⟩)
      (Y := ⟨Y, hXY.right_mem⟩) hXY
    have hε1 : ε.val.1 = e.edgeEquiv x :=
      (he _ _).mp ⟨ε, by rw [hε]; exact Set.mem_singleton _, rfl⟩
    have hcell : ∀ j : Fin d, ¬ M.graph.IsDanglingEdge ⟨e.edgeEquiv x, Quotient.mk _ j⟩ ↔
        (⟨e.edgeEquiv x, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) = ε.val := by
      intro j
      rw [hM.caterpillar_not_isDanglingEdge_iff f he x ⟨_, by simp⟩ rfl, hε]
      rfl
    obtain ⟨h1, h2⟩ := core_edge_of_forall_eq _ hε1 hcell
    refine ⟨h1, fun ε' hε' ↦ ?_⟩
    rw [hε, Set.mem_singleton_iff] at hε'
    rw [h2]
    exact congrArg M.toDTMorphism.edgeIndex (Subtype.ext hε'.symm)
  · -- a loop: two core sheets, each alone
    rintro x ⟨k, hk⟩
    have hx : (loop k).IsIn g := hk ▸ x.prop
    obtain rfl : x = ⟨loop k, hx⟩ := Subtype.ext hk
    obtain ⟨c, b₁, b₂, -, hb12, hL, -, -, hb₁, hb₂, -, -⟩ :=
      hM.caterpillar_loop hg f he hv hx.1 hx.2
    have hb1 : ∀ b : E(M.graph), b.val ∈
        (f.edgeEquiv (⟨loop k, hx⟩ : E(caterpillarOfLoops g))).val →
        b.val.1 = e.edgeEquiv (⟨loop k, hx⟩ : E(caterpillarOfLoops g)) := fun b hb ↦
      (he _ _).mp ⟨b, hb, rfl⟩
    have hmem₁ : b₁.val ∈ (f.edgeEquiv (⟨loop k, hx⟩ : E(caterpillarOfLoops g))).val := by
      rw [hL]
      exact Set.mem_insert _ _
    have hmem₂ : b₂.val ∈ (f.edgeEquiv (⟨loop k, hx⟩ : E(caterpillarOfLoops g))).val := by
      rw [hL]
      exact Set.mem_insert_of_mem _ rfl
    have hS₁ := ncard_setOf_mk_eq_edgeIndex _ (hb1 b₁ hmem₁)
    have hS₂ := ncard_setOf_mk_eq_edgeIndex _ (hb1 b₂ hmem₂)
    change _ = M.toDTMorphism.edgeIndex b₁ at hS₁
    change _ = M.toDTMorphism.edgeIndex b₂ at hS₂
    rw [hb₁] at hS₁
    rw [hb₂] at hS₂
    have hcore : {j : Fin d | ¬ M.graph.IsDanglingEdge
        ⟨e.edgeEquiv (⟨loop k, hx⟩ : E(caterpillarOfLoops g)), Quotient.mk _ j⟩} =
        {j | (⟨e.edgeEquiv (⟨loop k, hx⟩ : E(caterpillarOfLoops g)), Quotient.mk _ j⟩ :
          Σ s : E(T), Quotient (M.edgeRel s)) = b₁.val} ∪
        {j | (⟨e.edgeEquiv (⟨loop k, hx⟩ : E(caterpillarOfLoops g)), Quotient.mk _ j⟩ :
          Σ s : E(T), Quotient (M.edgeRel s)) = b₂.val} := by
      ext j
      rw [Set.mem_ofPred_eq, hM.caterpillar_not_isDanglingEdge_iff f he
        (⟨loop k, hx⟩ : E(caterpillarOfLoops g)) ⟨_, by simp⟩ rfl, hL]
      rfl
    have hsing : ∀ (b : E(M.graph)) (i j : Fin d),
        {j | (⟨e.edgeEquiv (⟨loop k, hx⟩ : E(caterpillarOfLoops g)), Quotient.mk _ j⟩ :
          Σ s : E(T), Quotient (M.edgeRel s)) = b.val}.ncard = 1 →
        (⟨e.edgeEquiv (⟨loop k, hx⟩ : E(caterpillarOfLoops g)), Quotient.mk _ i⟩ :
          Σ s : E(T), Quotient (M.edgeRel s)) = b.val →
        (⟨e.edgeEquiv (⟨loop k, hx⟩ : E(caterpillarOfLoops g)), Quotient.mk _ j⟩ :
          Σ s : E(T), Quotient (M.edgeRel s)) = b.val → i = j := by
      intro b i j h1 hi hj
      obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h1
      have hi' : i ∈ ({a} : Set (Fin d)) := ha ▸ hi
      have hj' : j ∈ ({a} : Set (Fin d)) := ha ▸ hj
      exact hi'.trans hj'.symm
    refine ⟨fun i j hi hij ↦ ?_, ?_⟩
    · have hj : ¬ M.graph.IsDanglingEdge
          ⟨e.edgeEquiv (⟨loop k, hx⟩ : E(caterpillarOfLoops g)), Quotient.mk _ j⟩ :=
        (M.isDanglingEdge_mk_iff_of_edgeRel hij).not.mp hi
      have hi' : i ∈ {j : Fin d | ¬ M.graph.IsDanglingEdge
          ⟨e.edgeEquiv (⟨loop k, hx⟩ : E(caterpillarOfLoops g)), Quotient.mk _ j⟩} := hi
      have hj' : j ∈ {j : Fin d | ¬ M.graph.IsDanglingEdge
          ⟨e.edgeEquiv (⟨loop k, hx⟩ : E(caterpillarOfLoops g)), Quotient.mk _ j⟩} := hj
      rw [hcore] at hi' hj'
      have hq : (⟨e.edgeEquiv (⟨loop k, hx⟩ : E(caterpillarOfLoops g)), Quotient.mk _ i⟩ :
          Σ s : E(T), Quotient (M.edgeRel s)) =
          ⟨e.edgeEquiv (⟨loop k, hx⟩ : E(caterpillarOfLoops g)), Quotient.mk _ j⟩ := by
        rw [Quotient.sound hij]
      rcases hi' with hi' | hi'
      · exact hsing b₁ i j hS₁ hi' (hq ▸ hi')
      · exact hsing b₂ i j hS₂ hi' (hq ▸ hi')
    · rw [hcore, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _), hS₁, hS₂]
      rw [Set.disjoint_left]
      intro j h₁ h₂
      exact hb12 (Subtype.ext (h₁.symm.trans h₂))

end Core

end GluingDatum

end DV19
