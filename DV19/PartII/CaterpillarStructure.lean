/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.Caterpillar
public import DV19.PartII.Mult
public import DV19.Deformation.Walk
public import DV19.Deformation.LoopBridge
public import DV19.Constructions.PossiblyFull
public import DV19.ForMathlib.Graph.IsoDegree
public import DV19.ForMathlib.Graph.LeafEdge
public import DV19.ForMathlib.Graph.CactusSplit
public import DV19.ForMathlib.Graph.Forest
public import DV19.ForMathlib.Graph.WalkEdges
public import DV19.Background.ChainPath
public import DV19.PartIII.Loops
public import DV19.ForMathlib.Matrix.Monomial

/-!
# Full-dimensional morphisms over a caterpillar of loops (Var26, Lemma 3.9, Prop. 3.10(1))

Let `M ∈ 𝔽𝔻_g` (`g ≥ 4`) with an identification `f : H^CL_g ≅ H(M)` of its combinatorial type with
the caterpillar of loops (`DV19.caterpillarOfLoops`). Var26's Lemma 3.9 (L824–834) says that the
restriction of `M` to the non-dangling part depends only on `g`; what the count uses is stated
here:

* every edge of `H(M)` passes over exactly one edge of `T`, through a bijection
  `τ : E(H^CL_g) ≃ E(T)`, so the edge-length matrix `A_M` is diagonal up to the two bijections
  (`DV19.GluingDatum.IsFD.caterpillar_passesOver_iff`);
* every edge of `H(M)` other than a loop is a single edge of `G`
  (`DV19.GluingDatum.IsFD.caterpillar_existsUnique_edge`);
* the non-zero entries are `2` on the loops and `1 / |e|` on the other edges
  (`DV19.GluingDatum.IsFD.caterpillar_entry_loop`, `DV19.GluingDatum.IsFD.caterpillar_entry`), and
  the bridges and the end edges `h_1`, `h_{g-1}` have index 2
  (`DV19.GluingDatum.IsFD.caterpillar_edgeIndex_eq_two`);
* `T` has `g` leaves (`DV19.GluingDatum.IsFD.caterpillar_ncard_leaves`);
* Prop. 3.10(1) (L853–855): the slopes `s_i = |h_i|` satisfy `s_1 = s_{g-1} = 2`, `s_i ≥ 1` and
  `s_i - s_{i-1} = ±1` (`DV19.GluingDatum.IsFD.caterpillar_slopes`);
* Var26, proof of Thm 1 (L1169): `|Mult M| = 1`
  (`DV19.GluingDatum.IsFD.caterpillar_abs_signedMult`). `A_M` diagonal makes `D_M |det A_M|` the
  product of the numerators of its entries, `2^g`.

**A lollipop bridge is a single edge of `G`** (Var26, Lemma 3.8). Over the caterpillar this follows:
the last edge of the bridge `b_i` at `B_i` lies over the edge of `T` at `φ(B_i)` that the path `P`
does not use (case (r0-nd3) of DV19 Prop. 57, since `φ(B_i)` has change 0), which is the leg edge
`t'_i` of `b_i`; pass-once then makes the first and the last edge of `b_i` one edge.

The argument (`DV19.GluingDatum.IsFD.caterpillar_core`): Lemma 3.8 (DV19 Lemma 79) at each `A_i`
gives the legs `t_i`, `t'_i` and their fibres (`DV19.GluingDatum.IsFD.caterpillar_legs`), and
Riemann–Hurwitz puts all the change on the legs. The spine `h_1, …, h_{g-1}` maps edge by edge to
one path of `T` (DV19 Cor. 58 on each `h_j`, case (r0-nd3) of Prop. 57 at each `B_i`), which
avoids `2g - 2` leg edges; counting the remaining `g - 1` edges makes every `h_j` one edge of `G`.

`g = 2` (the dumbbell, `C_1 = 1`) is excluded: there the two legs share their middle edge.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

open CatVertex CatEdge

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {M : GluingDatum T d}
  {g : ℕ}

/-- Var26, proof of Lemma 3.9 (L826), from Lemma 3.8 (DV19 Lemma 79) at the vertex `A_i`: below the
loop `loop i` and the bridge `bridgeAt g i` at `A_i` there are a divalent vertex `u`, a leaf `v`,
the edge `t` from `u` to `v` and the other edge `t'` at `u`; only the loop passes over `t` and
only the bridge over `t'`. -/
theorem IsFD.caterpillar_exists_leg (hg : 2 ≤ g) (hM : M.IsFD g)
    (f : (caterpillarOfLoops g).Iso (combinatorialType M.graph)) {i : ℕ} (h₁ : 1 ≤ i)
    (h₂ : i ≤ g) :
    ∃ (u v : V(T)) (t t' : E(T)), t ≠ t' ∧ T.degree u.val = 2 ∧ T.degree v.val = 1 ∧
      T.Inc t.val u.val ∧ T.Inc t'.val u.val ∧ T.Inc t.val v.val ∧
      (∀ h, M.toDTMorphism.PassesOver h t ↔
        h = f.edgeEquiv ⟨loop i, (⟨h₁, h₂⟩ : (loop i).IsIn g)⟩) ∧
      ∀ h, M.toDTMorphism.PassesOver h t' ↔
        h = f.edgeEquiv
          ⟨bridgeAt g i, (caterpillarOfLoops_isBridge_bridgeAt hg h₁ h₂).mem_edgeSet⟩ := by
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have hAV : A i ∈ V(caterpillarOfLoops g) := (⟨h₁, h₂⟩ : (A i).IsIn g)
  have hbr := caterpillarOfLoops_isBridge_bridgeAt hg h₁ h₂
  obtain ⟨y, hy⟩ := caterpillarOfLoops_isLink_bridgeAt hg h₁ h₂
  have hA : (combinatorialType M.graph).degree (f.vertexEquiv ⟨A i, hAV⟩).val = 3 := by
    rw [f.degree_vertexEquiv]
    exact caterpillarOfLoops_degree hg hAV
  have hbA : (combinatorialType M.graph).Inc (f.edgeEquiv ⟨_, hbr.mem_edgeSet⟩).val
      (f.vertexEquiv ⟨A i, hAV⟩).val :=
    (f.map_inc_iff _ _).mpr ⟨y, hy⟩
  have hbr' : (f.edgeEquiv ⟨_, hbr.mem_edgeSet⟩).val ∈ (combinatorialType M.graph).bridgeSet :=
    mem_bridgeSet.mpr ((f.isBridge_edgeEquiv_iff ⟨_, hbr.mem_edgeSet⟩).mpr hbr)
  have hlA : (combinatorialType M.graph).IsLoopAt
      (f.edgeEquiv ⟨loop i, (⟨h₁, h₂⟩ : (loop i).IsIn g)⟩).val (f.vertexEquiv ⟨A i, hAV⟩).val :=
    (f.map_isLink_iff _ _ _).mpr ⟨h₁, h₂, rfl, rfl⟩
  exact M.toDTMorphism.exists_passesOver_iff_of_loop_bridge M.connected_graph M.isTree
    hM.isChangeMinimal hM.hasFullRank hA hbA hbr' hlA

/-- A loop of the caterpillar is never the bridge at some `A_j`. -/
theorem _root_.DV19.CatEdge.loop_ne_bridgeAt (g i j : ℕ) : loop i ≠ bridgeAt g j := by
  unfold bridgeAt
  split_ifs <;> simp

/-- In a loopless graph with finitely many edges, an edge at a vertex of valency 2 is one of two
given distinct edges there. -/
theorem _root_.Graph.eq_or_eq_of_inc_of_degree_eq_two {α' β' : Type*} {K : Graph α' β'}
    [K.Loopless] [Finite E(K)] {x : α'} (hx : K.degree x = 2) {e e' a : β'} (he : K.Inc e x)
    (he' : K.Inc e' x) (hne : e ≠ e') (ha : K.Inc a x) : a = e ∨ a = e' := by
  rw [degree_eq_incidenceCount, incidenceCount_def] at hx
  have hpair : K.incidenceSet x = {e, e'} := by
    symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (K.finite_incidenceSet _)
    · rintro y (rfl | rfl)
      exacts [he, he']
    · rw [hx, Set.ncard_pair hne]
  have : a ∈ K.incidenceSet x := ha
  rwa [hpair] at this

/-- Var26, proof of Lemma 3.9 (L826–828), over a caterpillar of loops of genus `g ≥ 4`: the legs
of Lemma 3.8 at all the `A_i` (`DV19.GluingDatum.IsFD.caterpillar_exists_leg`), as functions of
`i`, and every other vertex of `T` is trivalent of change 0. The legs carry the whole change
`3g`: `ch u_i = 1`, `ch v_i = 2`, and the total change is `2g - 2 + 2d = 3g` (DV19 Lemma 28,
`d = g/2 + 1`). -/
theorem IsFD.caterpillar_legs (hg : 4 ≤ g) (hM : M.IsFD g)
    (f : (caterpillarOfLoops g).Iso (combinatorialType M.graph)) :
    ∃ (u v : ℕ → V(T)) (t t' : ℕ → E(T)),
      (∀ i (h₁ : 1 ≤ i) (h₂ : i ≤ g), t i ≠ t' i ∧ T.degree (u i).val = 2 ∧
        T.degree (v i).val = 1 ∧ T.Inc (t i).val (u i).val ∧ T.Inc (t' i).val (u i).val ∧
        T.Inc (t i).val (v i).val ∧
        (∀ h, M.toDTMorphism.PassesOver h (t i) ↔
          h = f.edgeEquiv ⟨loop i, (⟨h₁, h₂⟩ : (loop i).IsIn g)⟩) ∧
        ∀ h, M.toDTMorphism.PassesOver h (t' i) ↔
          h = f.edgeEquiv ⟨bridgeAt g i,
            (caterpillarOfLoops_isBridge_bridgeAt (by omega) h₁ h₂).mem_edgeSet⟩) ∧
      (∀ i j, 1 ≤ i → i ≤ g → 1 ≤ j → j ≤ g → v i = v j → i = j) ∧
      (∀ i j, 1 ≤ i → i ≤ g → 1 ≤ j → j ≤ g → t i = t j → i = j) ∧
      (∀ i j, 1 ≤ i → i ≤ g → 1 ≤ j → j ≤ g → t' i = t' j → i = j) ∧
      (∀ i j, 1 ≤ i → i ≤ g → 1 ≤ j → j ≤ g → t i ≠ t' j) ∧
      ∀ w : V(T), (∀ i, 1 ≤ i → i ≤ g → w ≠ u i ∧ w ≠ v i) →
        T.degree w.val = 3 ∧ M.toDTMorphism.change w = 0 := by
  classical
  have hg2 : 2 ≤ g := by omega
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have : Fintype V(T) := Fintype.ofFinite _
  have key : ∀ i, ∃ (u v : V(T)) (t t' : E(T)), ∀ (h₁ : 1 ≤ i) (h₂ : i ≤ g),
      t ≠ t' ∧ T.degree u.val = 2 ∧ T.degree v.val = 1 ∧ T.Inc t.val u.val ∧
        T.Inc t'.val u.val ∧ T.Inc t.val v.val ∧
        (∀ h, M.toDTMorphism.PassesOver h t ↔
          h = f.edgeEquiv ⟨loop i, (⟨h₁, h₂⟩ : (loop i).IsIn g)⟩) ∧
        ∀ h, M.toDTMorphism.PassesOver h t' ↔
          h = f.edgeEquiv ⟨bridgeAt g i,
            (caterpillarOfLoops_isBridge_bridgeAt hg2 h₁ h₂).mem_edgeSet⟩ := by
    intro i
    by_cases hi : 1 ≤ i ∧ i ≤ g
    · obtain ⟨u, v, t, t', H⟩ := hM.caterpillar_exists_leg hg2 f hi.1 hi.2
      exact ⟨u, v, t, t', fun _ _ ↦ H⟩
    · obtain ⟨u, v, t, t', -⟩ := hM.caterpillar_exists_leg hg2 f le_rfl (by omega)
      exact ⟨u, v, t, t', fun h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ hi⟩
  choose u v t t' hP using key
  have hcm := hM.isChangeMinimal
  -- the legs are distinct
  have ht_inj : ∀ i j, 1 ≤ i → i ≤ g → 1 ≤ j → j ≤ g → t i = t j → i = j := by
    intro i j hi₁ hi₂ hj₁ hj₂ hij
    have h1 := ((hP j hj₁ hj₂).2.2.2.2.2.2.1 (f.edgeEquiv ⟨loop i, ⟨hi₁, hi₂⟩⟩)).mp
      (hij ▸ ((hP i hi₁ hi₂).2.2.2.2.2.2.1 _).mpr rfl)
    simpa using congrArg Subtype.val (f.edgeEquiv.injective h1)
  have htt' : ∀ i j, 1 ≤ i → i ≤ g → 1 ≤ j → j ≤ g → t i ≠ t' j := by
    intro i j hi₁ hi₂ hj₁ hj₂ hij
    have h1 := ((hP j hj₁ hj₂).2.2.2.2.2.2.2 (f.edgeEquiv ⟨loop i, ⟨hi₁, hi₂⟩⟩)).mp
      (hij ▸ ((hP i hi₁ hi₂).2.2.2.2.2.2.1 _).mpr rfl)
    exact loop_ne_bridgeAt g i j (congrArg Subtype.val (f.edgeEquiv.injective h1))
  have ht'_inj : ∀ i j, 1 ≤ i → i ≤ g → 1 ≤ j → j ≤ g → t' i = t' j → i = j := by
    intro i j hi₁ hi₂ hj₁ hj₂ hij
    have h1 := ((hP j hj₁ hj₂).2.2.2.2.2.2.2 (f.edgeEquiv ⟨bridgeAt g i,
      (caterpillarOfLoops_isBridge_bridgeAt hg2 hi₁ hi₂).mem_edgeSet⟩)).mp
      (hij ▸ ((hP i hi₁ hi₂).2.2.2.2.2.2.2 _).mpr rfl)
    exact bridgeAt_injective (by omega) (congrArg Subtype.val (f.edgeEquiv.injective h1))
  have hv_inj : ∀ i j, 1 ≤ i → i ≤ g → 1 ≤ j → j ≤ g → v i = v j → i = j := by
    intro i j hi₁ hi₂ hj₁ hj₂ hij
    refine ht_inj i j hi₁ hi₂ hj₁ hj₂ (Subtype.ext ?_)
    have := (hP j hj₁ hj₂).2.2.2.2.2.1
    rw [← hij] at this
    exact eq_of_inc_of_degree_eq_one (hP i hi₁ hi₂).2.2.1 (hP i hi₁ hi₂).2.2.2.2.2.1 this
  have hu_inj : ∀ i j, 1 ≤ i → i ≤ g → 1 ≤ j → j ≤ g → u i = u j → i = j := by
    intro i j hi₁ hi₂ hj₁ hj₂ hij
    obtain ⟨hne, hu2, -, htu, ht'u, -⟩ := hP i hi₁ hi₂
    have htj : T.Inc (t j).val (u i).val := hij ▸ (hP j hj₁ hj₂).2.2.2.1
    rw [degree_eq_incidenceCount, incidenceCount_def] at hu2
    have hpair : T.incidenceSet (u i).val = {(t i).val, (t' i).val} := by
      symm
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ (T.finite_incidenceSet _)
      · rintro x (rfl | rfl)
        exacts [htu, ht'u]
      · rw [hu2, Set.ncard_pair (fun h ↦ hne (Subtype.ext h))]
    have : (t j).val ∈ T.incidenceSet (u i).val := htj
    rw [hpair] at this
    rcases this with h | h
    · exact (ht_inj i j hi₁ hi₂ hj₁ hj₂ (Subtype.ext h.symm))
    · exact absurd (Subtype.ext h) (htt' j i hj₁ hj₂ hi₁ hi₂)
  have huv : ∀ i j, 1 ≤ i → i ≤ g → 1 ≤ j → j ≤ g → u i ≠ v j := by
    intro i j hi₁ hi₂ hj₁ hj₂ hij
    have h2 := (hP i hi₁ hi₂).2.1
    rw [hij, (hP j hj₁ hj₂).2.2.1] at h2
    exact absurd h2 (by decide)
  -- the changes at the legs
  have hch : ∀ w : V(T), M.toDTMorphism.change w = 3 - T.degree w.val := fun w ↦ by
    have := hcm w
    unfold DTMorphism.IsChangeMinimalAt at this
    omega
  have hnonneg : ∀ w : V(T), 0 ≤ M.toDTMorphism.change w := fun w ↦
    finsum_nonneg fun A ↦ finsum_nonneg fun _ ↦ M.toDTMorphism.r_nonneg A
  -- the total change is `3g`
  have htotal : ∑ w : V(T), M.toDTMorphism.change w = 3 * g := by
    rw [← finsum_eq_sum_of_fintype, M.toDTMorphism.sum_change M.hasDegree_toDTMorphism,
      ((isTree_iff_connected_and_genus_eq_zero T).mp M.isTree).2, hM.2.2]
    have := hM.two_mul_degree_eq
    omega
  -- the legs as a family
  let F : Fin g ⊕ Fin g → V(T) := Sum.elim (fun k ↦ u (k.val + 1)) (fun k ↦ v (k.val + 1))
  have hF : Function.Injective F := by
    rintro (a | a) (b | b) hab <;> have ha := a.isLt <;> have hb := b.isLt <;>
      simp only [F, Sum.elim_inl, Sum.elim_inr] at hab
    · have := hu_inj _ _ (by omega) (by omega) (by omega) (by omega) hab
      exact congrArg Sum.inl (Fin.ext (by omega))
    · exact absurd hab (huv _ _ (by omega) (by omega) (by omega) (by omega))
    · exact absurd hab.symm (huv _ _ (by omega) (by omega) (by omega) (by omega))
    · have := hv_inj _ _ (by omega) (by omega) (by omega) (by omega) hab
      exact congrArg Sum.inr (Fin.ext (by omega))
  have hdu : ∀ k : Fin g, T.degree (u (k.val + 1)).val = 2 := fun k ↦
    (hP (k.val + 1) (by omega) (by have := k.isLt; omega)).2.1
  have hdv : ∀ k : Fin g, T.degree (v (k.val + 1)).val = 1 := fun k ↦
    (hP (k.val + 1) (by omega) (by have := k.isLt; omega)).2.2.1
  have hFsum : ∑ x, M.toDTMorphism.change (F x) = 3 * g := by
    rw [Fintype.sum_sum_type]
    simp only [F, Sum.elim_inl, Sum.elim_inr, hch, hdu, hdv]
    simp
    ring
  refine ⟨u, v, t, t', hP, hv_inj, ht_inj, ht'_inj, htt', fun w hw ↦ ?_⟩
  have hwF : w ∉ Finset.univ.image F := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    rintro (k | k) rfl <;> have := k.isLt
    · exact (hw (k.val + 1) (by omega) (by omega)).1 rfl
    · exact (hw (k.val + 1) (by omega) (by omega)).2 rfl
  have hle : ∑ x ∈ insert w (Finset.univ.image F), M.toDTMorphism.change x ≤
      ∑ x, M.toDTMorphism.change x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦ hnonneg x
  rw [Finset.sum_insert hwF, Finset.sum_image fun a _ b _ h ↦ hF h, hFsum, htotal] at hle
  have h0 : M.toDTMorphism.change w = 0 := le_antisymm (by omega) (hnonneg w)
  exact ⟨by have := hch w; omega, h0⟩

/-- An end of an edge `h` of `H(G)` is met by an edge of `G` in `h`. -/
theorem _root_.DV19.exists_inc_of_isLink_combinatorialType {α' β' : Type*} {G : Graph α' β'}
    {h : E(combinatorialType G)} {x y : α'} (hxy : (combinatorialType G).IsLink h.val x y) :
    ∃ e : E(G), e.val ∈ h.val ∧ G.Inc e.val x := by
  obtain ⟨-, -, -, hends⟩ := combinatorialType_isLink.mp hxy
  have hx : x ∈ chainEnds G h.val := by
    rw [hends]
    simp
  obtain ⟨e, he, hinc⟩ := exists_inc_of_mem_chainEnds hx
  have hinc' := (deleteDangling_inc_iff.mp hinc).1
  exact ⟨⟨e, hinc'.edge_mem⟩, he, hinc'⟩

/-- Var26, proof of Lemma 3.9 (L826–834), over a caterpillar of loops of genus `g ≥ 4`: each edge
`x` of `H^CL_g` passes over exactly one edge `τ x` of `T`, `τ` is injective, and every edge other
than a loop is a single edge of `G`.

The spine `h_1, …, h_{g-1}` of `H^CL_g` runs from `A_1` through `B_2, …, B_{g-1}` to `A_g`. Each
`h_j` is a path of `G` (`DV19.exists_isPath_of_isLink_combinatorialType`), which maps to a path of
`T` (DV19, Cor. 58). At `B_k` the vertex `φ(B_k)` is not a leg vertex, so it has change 0, and in
case (r0-nd3) of Prop. 57 consecutive images do not backtrack: the whole spine maps to one path of
`T` (`Graph.IsForest.isPath_append`). That path avoids the `2g - 2` leg edges `t_i`
(`1 ≤ i ≤ g`) and `t'_i` (`2 ≤ i ≤ g - 1`) of Lemma 3.8, so it has at most `g - 1` edges, and
every `h_j` is one edge of `G`; its vertices `φ(A_1), φ(B_2), …, φ(A_g)` are distinct. A bridge
`b_i` leaves `B_i` over the third edge at `φ(B_i)`, which is `t'_i` (the spine path does not
come back to `φ(B_i)`), and reaches `A_i` over an edge at `φ(A_i) = u_i`, again `t'_i`; by
pass-once (DV19, Lemma 60; `t'_i` is not at a leaf) these two edges agree, so `b_i` is one edge.
A loop lies over its leaf edge `t_i` only (). -/
theorem IsFD.caterpillar_core (hg : 4 ≤ g) (hM : M.IsFD g)
    (f : (caterpillarOfLoops g).Iso (combinatorialType M.graph)) :
    ∃ τ : E(caterpillarOfLoops g) → E(T), Function.Injective τ ∧
      (∀ x t, M.toDTMorphism.PassesOver (f.edgeEquiv x) t ↔ t = τ x) ∧
      ∀ x, (∀ i, x.val ≠ loop i) → (f.edgeEquiv x).val.ncard = 1 := by
  classical
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  obtain ⟨u, v, t, t', hP, -, ht_inj, ht'_inj, htt', hW⟩ := hM.caterpillar_legs hg f
  set φ := M.toDTMorphism with hφ
  have hG : M.graph.Connected := M.connected_graph
  have hT : T.IsTree := M.isTree
  have hcm : φ.IsChangeMinimal := hM.isChangeMinimal
  have hfr : φ.HasFullRank := hM.hasFullRank
  have hdng : φ.DanglingNoGlue := DTMorphism.IsChangeMinimal.danglingNoGlue φ hG hcm hfr
  have hgen : 2 ≤ M.graph.genus := hM.two_le_genus
  have hbA : ∀ a, 2 ≤ a → a + 1 ≤ g → bridgeAt g a = bridge a := fun a h₁ h₂ ↦ by
    unfold bridgeAt
    split_ifs <;> first | rfl | omega
  /- ### The legs -/
  have hPt : ∀ i, 1 ≤ i → i ≤ g → ∀ x : E(caterpillarOfLoops g),
      φ.PassesOver (f.edgeEquiv x) (t i) → x.val = loop i := fun i h₁ h₂ x hx ↦
    congrArg Subtype.val (f.edgeEquiv.injective (((hP i h₁ h₂).2.2.2.2.2.2.1 _).mp hx))
  have hPt' : ∀ i, 1 ≤ i → i ≤ g → ∀ x : E(caterpillarOfLoops g),
      φ.PassesOver (f.edgeEquiv x) (t' i) → x.val = bridgeAt g i := fun i h₁ h₂ x hx ↦
    congrArg Subtype.val (f.edgeEquiv.injective (((hP i h₁ h₂).2.2.2.2.2.2.2 _).mp hx))
  have hvE : ∀ i, 1 ≤ i → i ≤ g → ∀ s : E(T), T.Inc s.val (v i).val → s = t i :=
    fun i h₁ h₂ s hs ↦ Subtype.ext (eq_of_inc_of_degree_eq_one (hP i h₁ h₂).2.2.1 hs
      (hP i h₁ h₂).2.2.2.2.2.1)
  have huE : ∀ i, 1 ≤ i → i ≤ g → ∀ s : E(T), T.Inc s.val (u i).val → s = t i ∨ s = t' i := by
    intro i h₁ h₂ s hs
    obtain ⟨hne, hu2, -, htu, ht'u, -⟩ := hP i h₁ h₂
    rcases eq_or_eq_of_inc_of_degree_eq_two hu2 htu ht'u (fun h ↦ hne (Subtype.ext h)) hs with
      h | h
    exacts [.inl (Subtype.ext h), .inr (Subtype.ext h)]
  -- a vertex of `T` is a leg vertex, or trivalent of change 0
  have hclass : ∀ w : V(T), (∃ i, 1 ≤ i ∧ i ≤ g ∧ w = u i) ∨ (∃ i, 1 ≤ i ∧ i ≤ g ∧ w = v i) ∨
      (T.degree w.val = 3 ∧ φ.change w = 0) := by
    intro w
    by_cases hu : ∃ i, 1 ≤ i ∧ i ≤ g ∧ w = u i
    · exact .inl hu
    by_cases hv : ∃ i, 1 ≤ i ∧ i ≤ g ∧ w = v i
    · exact .inr (.inl hv)
    push Not at hu hv
    exact .inr (.inr (hW w fun i h₁ h₂ ↦ ⟨hu i h₁ h₂, hv i h₁ h₂⟩))
  -- the ends of `t' i` are not leaves
  have ht'leaf : ∀ i, 1 ≤ i → i ≤ g → ∀ w : V(T), T.Inc (t' i).val w.val →
      T.degree w.val ≠ 1 := by
    intro i h₁ h₂ w hw h1
    rcases hclass w with ⟨k, hk₁, hk₂, rfl⟩ | ⟨k, hk₁, hk₂, rfl⟩ | ⟨h3, -⟩
    · rw [(hP k hk₁ hk₂).2.1] at h1
      omega
    · exact htt' k i hk₁ hk₂ h₁ h₂ (hvE k hk₁ hk₂ _ hw).symm
    · omega
  -- `r = 0` above a vertex of change 0
  have hr0 : ∀ A : V(M.graph), φ.change (φ.vertexMap A) = 0 → φ.r A = 0 := by
    intro A hA
    have := φ.r_le_change A
    have := φ.r_nonneg A
    omega
  /- ### Edges of `H(M)` -/
  have hdisj : ∀ (h₁ h₂ : E(combinatorialType M.graph)) (e : E(M.graph)), e.val ∈ h₁.val →
      e.val ∈ h₂.val → h₁ = h₂ := fun h₁ h₂ e he₁ he₂ ↦
    Subtype.ext ((val_eq_chain_of_mem he₁).trans (val_eq_chain_of_mem he₂).symm)
  have hend : ∀ (h : E(combinatorialType M.graph)) x y,
      (combinatorialType M.graph).IsLink h.val x y →
      ∃ e : E(M.graph), e.val ∈ h.val ∧ M.graph.Inc e.val x := fun _ _ _ hxy ↦
    exists_inc_of_isLink_combinatorialType hxy
  have hnd : ∀ (h : E(combinatorialType M.graph)) (e : E(M.graph)) (z : V(M.graph)),
      e.val ∈ h.val → M.graph.Inc e.val z.val → e ∈ M.graph.ndEdges z.val := fun _ _ _ he hz ↦
    ⟨hz, not_isDanglingEdge_of_mem (mem_edgeSet_deleteDangling_of_mem he)⟩
  -- an edge of `H` that passes over no leaf edge meets `G` at vertices over non-leaves
  have hleaf : ∀ h : E(combinatorialType M.graph),
      (∀ i, 1 ≤ i → i ≤ g → ¬ φ.PassesOver h (t i)) →
      ∀ (e : E(M.graph)) (z : V(M.graph)), e.val ∈ h.val → M.graph.Inc e.val z.val →
        2 ≤ T.degree (φ.vertexMap z).val := by
    intro h hh e z he hz
    rcases hclass (φ.vertexMap z) with ⟨i, h₁, h₂, hi⟩ | ⟨i, h₁, h₂, hi⟩ | ⟨h3, -⟩
    · rw [hi, (hP i h₁ h₂).2.1]
    · have hinc : T.Inc (φ.edgeMap e).val (v i).val := by
        rw [← hi]
        exact φ.map_inc hz
      exact absurd ⟨e, he, hvE i h₁ h₂ _ hinc⟩ (hh i h₁ h₂)
    · omega
  /- ### The spine: its vertices `c k = f(spine k)` and its edges `σ j = f(path j)` -/
  have hsp : ∀ k, 1 ≤ k → k ≤ g → spine g k ∈ V(caterpillarOfLoops g) := fun _ h₁ h₂ ↦
    CatVertex.spine_isIn h₁ h₂
  have hc : ∀ k, ∃ c : V(M.graph), ∀ (h₁ : 1 ≤ k) (h₂ : k ≤ g),
      c.val = (f.vertexEquiv ⟨spine g k, hsp k h₁ h₂⟩).val := by
    intro k
    by_cases hk : 1 ≤ k ∧ k ≤ g
    · exact ⟨⟨_, M.mem_vertexSet_graph (f.vertexEquiv ⟨spine g k, hsp k hk.1 hk.2⟩).val⟩,
        fun _ _ ↦ rfl⟩
    · exact ⟨⟨_, M.mem_vertexSet_graph (f.vertexEquiv ⟨spine g 1, hsp 1 le_rfl (by omega)⟩).val⟩,
        fun h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ hk⟩
  choose c hc using hc
  have hσ : ∀ j, ∃ h : E(combinatorialType M.graph), ∀ (h₁ : 1 ≤ j) (h₂ : j + 1 ≤ g),
      h = f.edgeEquiv ⟨path j, (⟨h₁, h₂⟩ : (path j).IsIn g)⟩ := by
    intro j
    by_cases hj : 1 ≤ j ∧ j + 1 ≤ g
    · exact ⟨f.edgeEquiv ⟨path j, (⟨hj.1, hj.2⟩ : (path j).IsIn g)⟩, fun _ _ ↦ rfl⟩
    · exact ⟨f.edgeEquiv ⟨loop 1, (⟨le_rfl, by omega⟩ : (loop 1).IsIn g)⟩,
        fun h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ hj⟩
  choose σ hσ using hσ
  have hσlink : ∀ j, 1 ≤ j → j + 1 ≤ g →
      (combinatorialType M.graph).IsLink (σ j).val (c j).val (c (j + 1)).val := by
    intro j h₁ h₂
    rw [hσ j h₁ h₂, hc j h₁ (by omega), hc (j + 1) (by omega) h₂]
    exact (f.map_isLink_iff _ _ _).mpr ⟨h₁, h₂, rfl⟩
  have hc_inj : ∀ j k, 1 ≤ j → j ≤ g → 1 ≤ k → k ≤ g → (c j).val = (c k).val → j = k := by
    intro j k hj₁ hj₂ hk₁ hk₂ h
    rw [hc j hj₁ hj₂, hc k hk₁ hk₂] at h
    simpa using congrArg CatVertex.pos (congrArg Subtype.val (f.vertexEquiv.injective
      (Subtype.ext h)))
  have hσt : ∀ j, 1 ≤ j → j + 1 ≤ g → ∀ i, 1 ≤ i → i ≤ g → ¬ φ.PassesOver (σ j) (t i) := by
    intro j h₁ h₂ i hi₁ hi₂ hp
    rw [hσ j h₁ h₂] at hp
    have : path j = loop i := hPt i hi₁ hi₂ _ hp
    exact absurd this (by simp)
  have hσt' : ∀ j, 1 ≤ j → j + 1 ≤ g → ∀ i, 1 ≤ i → i ≤ g → φ.PassesOver (σ j) (t' i) →
      path j = bridgeAt g i := by
    intro j h₁ h₂ i hi₁ hi₂ hp
    rw [hσ j h₁ h₂] at hp
    exact hPt' i hi₁ hi₂ _ hp
  /- ### At `B_k`, case (r0-nd3) of Prop. 57 -/
  have hinj : ∀ k, 2 ≤ k → k + 1 ≤ g → Set.InjOn φ.edgeMap (M.graph.ndEdges (c k).val) := by
    intro k h₁ h₂
    obtain ⟨e, he, hek⟩ := hend (σ k) _ _ (hσlink k (by omega) h₂)
    obtain ⟨e', he', he'k⟩ := hend (σ (k - 1)) _ _ (by
      have := hσlink (k - 1) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at this
      exact this.symm)
    have hw : φ.change (φ.vertexMap (c k)) = 0 := by
      rcases hclass (φ.vertexMap (c k)) with ⟨i, hi₁, hi₂, hi⟩ | ⟨i, hi₁, hi₂, hi⟩ | h
      · exfalso
        have hinc : T.Inc (φ.edgeMap e).val (u i).val := by
          rw [← hi]
          exact φ.map_inc hek
        have hinc' : T.Inc (φ.edgeMap e').val (u i).val := by
          rw [← hi]
          exact φ.map_inc he'k
        rcases huE i hi₁ hi₂ _ hinc with hs | hs
        · exact hσt k (by omega) h₂ i hi₁ hi₂ ⟨e, he, hs⟩
        rcases huE i hi₁ hi₂ _ hinc' with hs' | hs'
        · exact hσt (k - 1) (by omega) (by omega) i hi₁ hi₂ ⟨e', he', hs'⟩
        have h1 := hσt' k (by omega) h₂ i hi₁ hi₂ ⟨e, he, hs⟩
        have h2 := hσt' (k - 1) (by omega) (by omega) i hi₁ hi₂ ⟨e', he', hs'⟩
        rw [← h2] at h1
        simp only [path.injEq] at h1
        omega
      · have hinc : T.Inc (φ.edgeMap e).val (v i).val := by
          rw [← hi]
          exact φ.map_inc hek
        exact absurd ⟨e, he, hvE i hi₁ hi₂ _ hinc⟩ (hσt k (by omega) h₂ i hi₁ hi₂)
      · exact h.2
    have hnd3 : M.graph.ndDegree (c k).val = 3 := by
      have hess : (c k).val ∈ essentialVertices M.graph := by
        rw [hc k (by omega) (by omega)]
        exact (f.vertexEquiv _).prop
      have hA : (combinatorialType M.graph).degree (c k).val = 3 := by
        rw [hc k (by omega) (by omega), f.degree_vertexEquiv]
        exact caterpillarOfLoops_degree (by omega) (hsp k (by omega) (by omega))
      rw [ndDegree, ← degree_eq_incidenceCount, ← degree_combinatorialType hG hgen hess, hA]
    exact (DTMorphism.local_r0_nd3 hcm hdng (hr0 _ hw) hnd3).1
  /- ### Each `h_j` maps to a path of `T` (DV19, Cor. 58) -/
  have hpiece : ∀ j, 1 ≤ j → j + 1 ≤ g →
      ∃ q : T.Walk (φ.vertexMap (c j)).val (φ.vertexMap (c (j + 1))).val, q.IsPath ∧
        q.length = (σ j).val.ncard ∧ 0 < (σ j).val.ncard ∧
        (∀ s ∈ q.edges, ∃ e : E(M.graph), e.val ∈ (σ j).val ∧ s = (φ.edgeMap e).val) ∧
        (∀ s ∈ q.edges.head?, ∃ e : E(M.graph), e.val ∈ (σ j).val ∧
          M.graph.Inc e.val (c j).val ∧ s = (φ.edgeMap e).val) ∧
        ∀ s ∈ q.edges.getLast?, ∃ e : E(M.graph), e.val ∈ (σ j).val ∧
          M.graph.Inc e.val (c (j + 1)).val ∧ s = (φ.edgeMap e).val := by
    intro j h₁ h₂
    have hne : (c j).val ≠ (c (j + 1)).val := fun h ↦ by
      have := hc_inj j (j + 1) h₁ (by omega) (by omega) h₂ h
      omega
    obtain ⟨p, hp, hpe, hpl, hpd, hpn⟩ :=
      exists_isPath_of_isLink_combinatorialType (hσlink j h₁ h₂) hne
    obtain ⟨q, hq, hqe⟩ := DTMorphism.exists_isPath_map hG hT hcm hdng (x := c j)
      (y := c (j + 1)) p hp (fun z hz hzV ↦ ⟨hpd z hz, by
        obtain ⟨a, ha, hza⟩ := p.exists_inc_of_mem_support_of_ne hne hz
        exact hleaf (σ j) (hσt j h₁ h₂) ⟨a, p.edges_subset_edgeSet ha⟩ ⟨z, hzV⟩
          ((hpe a).mp ha) hza⟩) hpn
    have hq1 : q.edges = p.edgesAttach.map fun e ↦ (φ.edgeMap e).val := by
      rw [← q.edgesAttach_unattach, hqe, List.unattach, List.map_map]
      rfl
    have hp1 : p.edges = p.edgesAttach.map Subtype.val := by
      rw [← p.edgesAttach_unattach]
      rfl
    have hpos : 0 < (σ j).val.ncard := by
      rw [← hpl]
      exact Nat.pos_of_ne_zero fun h ↦ hne (Walk.eq_of_length_eq_zero h)
    refine ⟨q, hq, ?_, hpos, fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · rw [← Walk.length_edges, hq1, List.length_map, ← hpl, ← Walk.length_edges, hp1,
        List.length_map]
    · rw [hq1, List.mem_map] at hs
      obtain ⟨e, he, rfl⟩ := hs
      refine ⟨e, (hpe _).mp ?_, rfl⟩
      rw [hp1]
      exact List.mem_map_of_mem he
    · rw [hq1, List.head?_map] at hs
      obtain ⟨e, he, rfl⟩ := Option.mem_map.mp hs
      have he' : e.val ∈ p.edges.head? := by
        rw [hp1, List.head?_map]
        exact Option.mem_map_of_mem _ he
      exact ⟨e, (hpe _).mp (List.mem_of_mem_head? he'), p.inc_of_mem_head?_edges he', rfl⟩
    · rw [hq1, List.getLast?_map] at hs
      obtain ⟨e, he, rfl⟩ := Option.mem_map.mp hs
      have he' : e.val ∈ p.edges.getLast? := by
        rw [hp1, List.getLast?_map]
        exact Option.mem_map_of_mem _ he
      exact ⟨e, (hpe _).mp (List.mem_of_mem_getLast? he'), p.inc_of_mem_getLast?_edges he', rfl⟩
  have hpos : ∀ j, 1 ≤ j → j + 1 ≤ g → 0 < (σ j).val.ncard := fun j h₁ h₂ ↦
    (hpiece j h₁ h₂).choose_spec.2.2.1
  /- ### Segments of the spine map to paths of `T` -/
  have hseg : ∀ i, 1 ≤ i → ∀ k, i ≤ k → k ≤ g →
      ∃ Q : T.Walk (φ.vertexMap (c i)).val (φ.vertexMap (c k)).val, Q.IsPath ∧
        Q.length = ∑ j ∈ Finset.Ico i k, (σ j).val.ncard ∧
        (∀ s ∈ Q.edges, ∃ j, i ≤ j ∧ j < k ∧ ∃ e : E(M.graph), e.val ∈ (σ j).val ∧
          s = (φ.edgeMap e).val) ∧
        (i < k → ∀ s ∈ Q.edges.getLast?, ∃ e : E(M.graph), e.val ∈ (σ (k - 1)).val ∧
          M.graph.Inc e.val (c k).val ∧ s = (φ.edgeMap e).val) := by
    intro i hi k hik
    induction k, hik using Nat.le_induction with
    | base =>
      intro _
      exact ⟨Walk.nil, by simp, by simp, by simp, fun h ↦ absurd h (lt_irrefl _)⟩
    | succ k hik ih =>
      intro hk
      obtain ⟨Q, hQ, hQl, hQe, hQlast⟩ := ih (by omega)
      obtain ⟨q, hq, hql, hqpos, hqe, hqh, hqlast⟩ := hpiece k (by omega) hk
      refine ⟨Q.append q, hT.2.isPath_append hQ hq fun s hs hs' ↦ ?_, ?_, ?_, ?_⟩
      · rcases eq_or_lt_of_le hik with rfl | hlt
        · have h0 : Q.edges = [] := by
            rw [← List.length_eq_zero_iff, Walk.length_edges, hQl]
            simp
          rw [h0] at hs
          simp at hs
        · obtain ⟨e, he, hek, rfl⟩ := hQlast hlt s hs
          obtain ⟨e', he', he'k, hs'⟩ := hqh _ hs'
          have hne : e ≠ e' := by
            rintro rfl
            have h := hdisj _ _ _ he he'
            rw [hσ (k - 1) (by omega) (by omega), hσ k (by omega) hk] at h
            have h' := congrArg Subtype.val (f.edgeEquiv.injective h)
            simp only [path.injEq] at h'
            omega
          exact hne (hinj k (by omega) hk (hnd _ _ _ he hek) (hnd _ _ _ he' he'k)
            (Subtype.ext hs'))
      · rw [Walk.length_append, hQl, hql, Finset.sum_Ico_succ_top hik]
      · intro s hs
        rw [Walk.edges_append, List.mem_append] at hs
        rcases hs with hs | hs
        · obtain ⟨j, hj₁, hj₂, he⟩ := hQe s hs
          exact ⟨j, hj₁, by omega, he⟩
        · exact ⟨k, hik, by omega, hqe s hs⟩
      · intro _ s hs
        have hq0 : q.edges ≠ [] := by
          rw [Ne, ← List.length_eq_zero_iff, Walk.length_edges, hql]
          omega
        have hs' : s ∈ q.edges.getLast? := by
          rw [Walk.edges_append, List.getLast?_append] at hs
          cases hl : q.edges.getLast? with
          | none => exact absurd (List.getLast?_eq_none_iff.mp hl) hq0
          | some x =>
            rw [hl] at hs
            simpa using hs
        obtain ⟨e, he, hek, rfl⟩ := hqlast s hs'
        exact ⟨e, by simpa using he, hek, rfl⟩
  /- ### Counting: every `h_j` is one edge of `G` -/
  obtain ⟨Q, hQ, hQl, hQe, -⟩ := hseg 1 le_rfl g (by omega) le_rfl
  set L : Finset E(T) := (Finset.Icc 1 g).image t ∪ (Finset.Icc 2 (g - 1)).image t' with hL
  have hLcard : L.card = g + (g - 2) := by
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injOn, Finset.card_image_of_injOn]
    · simp only [Nat.card_Icc]
      omega
    · intro a ha b hb h
      simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
      exact ht'_inj a b (by omega) (by omega) (by omega) (by omega) h
    · intro a ha b hb h
      simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
      exact ht_inj a b ha.1 ha.2 hb.1 hb.2 h
    · rw [Finset.disjoint_left]
      intro s hs hs'
      simp only [Finset.mem_image, Finset.mem_Icc] at hs hs'
      obtain ⟨a, ha, rfl⟩ := hs
      obtain ⟨b, hb, hb'⟩ := hs'
      exact htt' a b ha.1 ha.2 (by omega) (by omega) hb'.symm
  have hET : Fintype.card E(T) = 3 * g - 3 := by
    rw [hM.card_edgeSet_eq, ← Nat.card_congr f.edgeEquiv, Nat.card_coe_set_eq,
      caterpillarOfLoops_ncard_edgeSet (by omega)]
  have hQnd : Q.edgesAttach.Nodup := by
    have := Q.edges_nodup_of_support_nodup hQ.support_nodup
    rw [← Q.edgesAttach_unattach] at this
    exact this.of_map _
  have hmemQ : ∀ s : E(T), s ∈ Q.edgesAttach ↔ s.val ∈ Q.edges := fun s ↦ by
    rw [← Q.edgesAttach_unattach, List.mem_unattach]
    exact ⟨fun h ↦ ⟨s.prop, h⟩, fun ⟨_, h⟩ ↦ h⟩
  have hQL : ∀ s ∈ Q.edgesAttach, s ∉ L := by
    intro s hs hsL
    obtain ⟨j, hj₁, hj₂, e, he, hse⟩ := hQe s.val ((hmemQ s).mp hs)
    have hse' : φ.edgeMap e = s := Subtype.ext hse.symm
    rw [hL, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hsL
    rcases hsL with ⟨a, ha, hat⟩ | ⟨a, ha, hat⟩
    · rw [Finset.mem_Icc] at ha
      exact hσt j hj₁ (by omega) a ha.1 ha.2 ⟨e, he, hse'.trans hat.symm⟩
    · rw [Finset.mem_Icc] at ha
      have h := hσt' j hj₁ (by omega) a (by omega) (by omega) ⟨e, he, hse'.trans hat.symm⟩
      rw [hbA a ha.1 (by omega)] at h
      exact absurd h (by simp)
  have hsub : Q.edgesAttach.toFinset ⊆ Finset.univ \ L := fun s hs ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hQL s (List.mem_toFinset.mp hs)⟩
  have hcardS : (Finset.univ \ L).card = g - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hET, hLcard]
    omega
  have hlenQ : Q.length = Q.edgesAttach.toFinset.card := by
    rw [List.toFinset_card_of_nodup hQnd, ← Walk.length_edges, ← Q.edgesAttach_unattach,
      List.length_unattach]
  have hn1 : ∀ j, 1 ≤ j → j + 1 ≤ g → (σ j).val.ncard = 1 := by
    have hge : ∀ j ∈ Finset.Ico 1 g, 1 ≤ (σ j).val.ncard := fun j hj ↦ by
      rw [Finset.mem_Ico] at hj
      exact hpos j hj.1 (by omega)
    have hle : ∑ j ∈ Finset.Ico 1 g, (σ j).val.ncard ≤ ∑ j ∈ Finset.Ico 1 g, 1 := by
      rw [← hQl, hlenQ, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Ico]
      exact (Finset.card_le_card hsub).trans hcardS.le
    have heq := (Finset.sum_eq_sum_iff_of_le hge).mp (le_antisymm (Finset.sum_le_sum hge) hle)
    intro j h₁ h₂
    exact (heq j (Finset.mem_Ico.mpr ⟨h₁, by omega⟩)).symm
  have hcover : ∀ s : E(T), s ∉ L → s.val ∈ Q.edges := by
    have heq : Q.edgesAttach.toFinset = Finset.univ \ L := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [hcardS, ← hlenQ, hQl, Finset.sum_congr rfl fun j hj ↦
        hn1 j (Finset.mem_Ico.mp hj).1 (by have := (Finset.mem_Ico.mp hj).2; omega)]
      simp
    intro s hs
    have : s ∈ Q.edgesAttach.toFinset := by
      rw [heq]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs⟩
    exact (hmemQ s).mp (List.mem_toFinset.mp this)
  -- the single edge `ej j` of `h_j`
  have hej : ∀ j, ∃ e : E(M.graph), 1 ≤ j → j + 1 ≤ g →
      (σ j).val = {e.val} ∧ M.graph.IsLink e.val (c j).val (c (j + 1)).val := by
    intro j
    by_cases hj : 1 ≤ j ∧ j + 1 ≤ g
    · obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp (hn1 j hj.1 hj.2)
      obtain ⟨e, he, hinc⟩ := hend (σ j) _ _ (hσlink j hj.1 hj.2)
      obtain ⟨e', he', hinc'⟩ := hend (σ j) _ _ (hσlink j hj.1 hj.2).symm
      rw [ha, Set.mem_singleton_iff] at he he'
      obtain rfl : e = e' := Subtype.ext (he.trans he'.symm)
      refine ⟨e, fun _ _ ↦ ⟨by rw [ha, he], ?_⟩⟩
      obtain ⟨y, hy⟩ := hinc
      rcases hinc'.eq_or_eq_of_isLink hy with h | h
      · have := hc_inj (j + 1) j (by omega) hj.2 hj.1 (by omega) h
        omega
      · rwa [h]
    · obtain ⟨e, -, -⟩ := hend (σ 1) _ _ (hσlink 1 le_rfl (by omega))
      exact ⟨e, fun h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ hj⟩
  choose ej hej using hej
  -- the vertices `φ(c k)` are distinct
  have hφc : ∀ j k, 1 ≤ j → j ≤ g → 1 ≤ k → k ≤ g → φ.vertexMap (c j) = φ.vertexMap (c k) →
      j = k := by
    have key : ∀ j k, 1 ≤ j → j < k → k ≤ g → φ.vertexMap (c j) ≠ φ.vertexMap (c k) := by
      intro j k hj hjk hk h
      obtain ⟨Q', hQ', hQ'l, -⟩ := hseg j hj k hjk.le hk
      have h0 := hQ'.length_eq_zero_of_eq (congrArg Subtype.val h)
      rw [hQ'l, Finset.sum_eq_zero_iff] at h0
      have := h0 j (Finset.mem_Ico.mpr ⟨le_rfl, hjk⟩)
      have := hpos j hj (by omega)
      omega
    intro j k hj₁ hj₂ hk₁ hk₂ h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact key j k hj₁ hlt hk₂ h
    · exact key k j hk₁ hlt hj₂ h.symm
  /- ### Loops -/
  have hloopE : ∀ i (h₁ : 1 ≤ i) (h₂ : i ≤ g) (e : E(M.graph)),
      e.val ∈ (f.edgeEquiv ⟨loop i, (⟨h₁, h₂⟩ : (loop i).IsIn g)⟩).val → φ.edgeMap e = t i := by
    intro i h₁ h₂ e he
    have hAV : A i ∈ V(caterpillarOfLoops g) := (⟨h₁, h₂⟩ : (A i).IsIn g)
    have hlA : (combinatorialType M.graph).IsLoopAt
        (f.edgeEquiv ⟨loop i, (⟨h₁, h₂⟩ : (loop i).IsIn g)⟩).val (f.vertexEquiv ⟨A i, hAV⟩).val :=
      (f.map_isLink_iff _ _ _).mpr ⟨h₁, h₂, rfl, rfl⟩
    obtain ⟨s, -, hs⟩ := hM.exists_leafEdge_of_isLoopAt hlA
    obtain ⟨e₀, he₀, he₀t⟩ := ((hP i h₁ h₂).2.2.2.2.2.2.1 _).mpr rfl
    have h1 : φ.edgeMap e = s := hs e.val he
    have h2 : φ.edgeMap e₀ = s := hs e₀.val he₀
    rw [h1, ← h2, he₀t]
  have hloopP : ∀ i (h₁ : 1 ≤ i) (h₂ : i ≤ g) s,
      φ.PassesOver (f.edgeEquiv ⟨loop i, (⟨h₁, h₂⟩ : (loop i).IsIn g)⟩) s ↔ s = t i := by
    intro i h₁ h₂ s
    refine ⟨fun ⟨e, he, hes⟩ ↦ ?_, fun hs ↦ ?_⟩
    · rw [← hes]
      exact hloopE i h₁ h₂ e he
    · rw [hs]
      exact ((hP i h₁ h₂).2.2.2.2.2.2.1 _).mpr rfl
  have hφa : ∀ i (hAV : A i ∈ V(caterpillarOfLoops g)),
      φ.vertexMap ⟨(f.vertexEquiv ⟨A i, hAV⟩).val, M.mem_vertexSet_graph _⟩ = u i := by
    intro i hAV
    obtain ⟨h₁, h₂⟩ := hAV
    have hlA : (combinatorialType M.graph).IsLoopAt
        (f.edgeEquiv ⟨loop i, (⟨h₁, h₂⟩ : (loop i).IsIn g)⟩).val
        (f.vertexEquiv ⟨A i, (⟨h₁, h₂⟩ : (A i).IsIn g)⟩).val :=
      (f.map_isLink_iff _ _ _).mpr ⟨h₁, h₂, rfl, rfl⟩
    obtain ⟨e, he, hea⟩ := hend _ _ _ hlA
    have hinc := φ.map_inc (x := ⟨_, M.mem_vertexSet_graph _⟩) hea
    rw [hloopE i h₁ h₂ e he] at hinc
    have hdeg := hM.degree_eq_two_of_isLoopAt hlA
    obtain ⟨y, hy⟩ := (hP i h₁ h₂).2.2.2.1
    rcases hinc.eq_or_eq_of_isLink hy with h | h
    · exact Subtype.ext h
    · exfalso
      have hv1 := (hP i h₁ h₂).2.2.1
      rcases (hP i h₁ h₂).2.2.2.2.2.1.eq_or_eq_of_isLink hy with h' | h'
      · have hu2 := (hP i h₁ h₂).2.1
        rw [← h', hv1] at hu2
        omega
      · have : T.degree (v i).val = 2 := by
          rw [h', ← h]
          exact hdeg
        omega
  /- ### Bridges -/
  have hbridge : ∀ i (h₁ : 2 ≤ i) (h₂ : i + 1 ≤ g), ∃ b : E(M.graph),
      (f.edgeEquiv ⟨bridge i, (⟨h₁, h₂⟩ : (bridge i).IsIn g)⟩).val = {b.val} ∧
        φ.edgeMap b = t' i := by
    intro i h₁ h₂
    set β := f.edgeEquiv ⟨bridge i, (⟨h₁, h₂⟩ : (bridge i).IsIn g)⟩ with hβ
    have hAV : A i ∈ V(caterpillarOfLoops g) := (⟨by omega, by omega⟩ : (A i).IsIn g)
    have hspB : spine g i = B i := spine_eq_B_iff.mpr ⟨rfl, by omega, by omega⟩
    have hlink : (combinatorialType M.graph).IsLink β.val (c i).val
        (f.vertexEquiv ⟨A i, hAV⟩).val := by
      rw [hc i (by omega) (by omega)]
      refine (f.map_isLink_iff _ _ _).mpr ⟨h₁, h₂, ?_⟩
      change s(spine g i, A i) = s(A i, B i)
      rw [hspB]
      exact Sym2.eq_swap
    have hne : (c i).val ≠ (f.vertexEquiv ⟨A i, hAV⟩).val := fun h ↦ by
      rw [hc i (by omega) (by omega)] at h
      have : spine g i = A i := congrArg Subtype.val (f.vertexEquiv.injective (Subtype.ext h))
      rw [hspB] at this
      exact absurd this (by simp)
    obtain ⟨p, hp, hpe, hpl, -, -⟩ := exists_isPath_of_isLink_combinatorialType hlink hne
    have hpne : p.edges ≠ [] := fun h ↦ hne (Walk.eq_of_length_eq_zero (by
      rw [← Walk.length_edges, h]
      rfl))
    obtain ⟨b, hb⟩ : ∃ b, b ∈ p.edges.head? := by
      cases hl : p.edges.head? with
      | none => exact absurd (List.head?_eq_none_iff.mp hl) hpne
      | some b => exact ⟨b, rfl⟩
    obtain ⟨b', hb'⟩ : ∃ b', b' ∈ p.edges.getLast? := by
      cases hl : p.edges.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp hl) hpne
      | some b' => exact ⟨b', rfl⟩
    set bE : E(M.graph) := ⟨b, p.edges_subset_edgeSet (List.mem_of_mem_head? hb)⟩
    set bE' : E(M.graph) := ⟨b', p.edges_subset_edgeSet (List.mem_of_mem_getLast? hb')⟩
    have hbβ : bE.val ∈ β.val := (hpe b).mp (List.mem_of_mem_head? hb)
    have hb'β : bE'.val ∈ β.val := (hpe b').mp (List.mem_of_mem_getLast? hb')
    have hbc : M.graph.Inc bE.val (c i).val := p.inc_of_mem_head?_edges hb
    have hb'a : M.graph.Inc bE'.val (f.vertexEquiv ⟨A i, hAV⟩).val :=
      p.inc_of_mem_getLast?_edges hb'
    have hβt : ∀ k, 1 ≤ k → k ≤ g → ¬ φ.PassesOver β (t k) := fun k hk₁ hk₂ hp ↦ by
      have : bridge i = loop k := hPt k hk₁ hk₂ _ hp
      exact absurd this (by simp)
    have hβt' : ∀ k, 1 ≤ k → k ≤ g → φ.PassesOver β (t' k) → k = i := fun k hk₁ hk₂ hp ↦ by
      have : bridge i = bridgeAt g k := hPt' k hk₁ hk₂ _ hp
      rw [← hbA i h₁ h₂] at this
      exact (bridgeAt_injective (by omega) this).symm
    -- the first edge lies over `t' i`
    have hφb : φ.edgeMap bE = t' i := by
      by_cases hLb : φ.edgeMap bE ∈ L
      · rw [hL, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hLb
        rcases hLb with ⟨k, hk, hkt⟩ | ⟨k, hk, hkt⟩
        · rw [Finset.mem_Icc] at hk
          exact absurd ⟨bE, hbβ, hkt.symm⟩ (hβt k hk.1 hk.2)
        · rw [Finset.mem_Icc] at hk
          have := hβt' k (by omega) (by omega) ⟨bE, hbβ, hkt.symm⟩
          rw [← hkt, this]
      · exfalso
        obtain ⟨j, hj₁, hj₂, e, he, hse⟩ := hQe _ (hcover _ hLb)
        obtain ⟨hσj, hlj⟩ := hej j hj₁ (by omega)
        have hee : e = ej j := by
          rw [hσj, Set.mem_singleton_iff] at he
          exact Subtype.ext he
        subst hee
        have hlT := φ.map_isLink (e := ej j) (x := c j) (y := c (j + 1)) hlj
        have hincT := φ.map_inc (x := c i) hbc
        rw [Subtype.ext hse] at hincT
        have hinc : M.graph.Inc (ej j).val (c i).val := by
          rcases hincT.eq_or_eq_of_isLink hlT with h | h
          · obtain rfl := hφc i j (by omega) (by omega) hj₁ (by omega) (Subtype.ext h)
            exact hlj.inc_left
          · obtain rfl := hφc i (j + 1) (by omega) (by omega) (by omega) (by omega)
              (Subtype.ext h)
            exact hlj.inc_right
        have hbe : bE = ej j := hinj i h₁ h₂ (hnd _ _ _ hbβ hbc) (hnd (σ j) _ _ (by rw [hσj]; rfl)
          hinc) (Subtype.ext hse)
        have h := hdisj _ _ bE hbβ (show bE.val ∈ (σ j).val by rw [hbe, hσj]; rfl)
        rw [hσ j hj₁ (by omega)] at h
        have h' := congrArg Subtype.val (f.edgeEquiv.injective h)
        exact absurd h' (by simp)
    -- the last edge lies over `t' i`
    have hφb' : φ.edgeMap bE' = t' i := by
      have hinc := φ.map_inc (x := ⟨_, M.mem_vertexSet_graph _⟩) hb'a
      rw [hφa i hAV] at hinc
      rcases huE i (by omega) (by omega) _ hinc with h | h
      · exact absurd ⟨bE', hb'β, h⟩ (hβt i (by omega) (by omega))
      · exact h
    -- pass-once
    have hbb : bE = bE' := DTMorphism.IsChangeMinimal.passOnce φ hG hT hcm hfr β
      ⟨hbβ, fun w hw ↦ ht'leaf i (by omega) (by omega) w (by rwa [hφb] at hw)⟩
      ⟨hb'β, fun w hw ↦ ht'leaf i (by omega) (by omega) w (by rwa [hφb'] at hw)⟩
      (hφb.trans hφb'.symm)
    have hlen : p.length = 1 := by
      have h1 := hp.length_le_one_of_mem_head?_of_mem_getLast? hb
        (show b ∈ p.edges.getLast? by rw [show b = b' from congrArg Subtype.val hbb]; exact hb')
      have h2 : 0 < p.length := Nat.pos_of_ne_zero fun h ↦ hne (Walk.eq_of_length_eq_zero h)
      omega
    obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp (by rw [← hpl, hlen] : β.val.ncard = 1)
    refine ⟨bE, ?_, hφb⟩
    rw [hx] at hbβ ⊢
    rw [Set.mem_singleton_iff.mp hbβ]
  /- ### The map `τ` -/
  have hsingle : ∀ (h : E(combinatorialType M.graph)) (e : E(M.graph)), h.val = {e.val} →
      ∀ s, φ.PassesOver h s ↔ s = φ.edgeMap e := by
    intro h e he s
    constructor
    · rintro ⟨e', he', rfl⟩
      rw [he, Set.mem_singleton_iff] at he'
      rw [Subtype.ext he']
    · rintro rfl
      exact ⟨e, by rw [he]; rfl, rfl⟩
  have hone : ∀ x : E(caterpillarOfLoops g), ∃ s : E(T),
      ∀ s', φ.PassesOver (f.edgeEquiv x) s' ↔ s' = s := by
    rintro ⟨x, hx⟩
    cases x with
    | loop i =>
      obtain ⟨h₁, h₂⟩ := hx
      exact ⟨t i, hloopP i h₁ h₂⟩
    | path j =>
      obtain ⟨h₁, h₂⟩ := hx
      refine ⟨φ.edgeMap (ej j), ?_⟩
      rw [← hσ j h₁ h₂]
      exact hsingle _ _ (hej j h₁ h₂).1
    | bridge i =>
      obtain ⟨h₁, h₂⟩ := hx
      obtain ⟨b, hb, hbt⟩ := hbridge i h₁ h₂
      refine ⟨t' i, fun s ↦ ?_⟩
      rw [hsingle _ _ hb, hbt]
  have huniq : ∀ x y : E(caterpillarOfLoops g), ∀ s, φ.PassesOver (f.edgeEquiv x) s →
      φ.PassesOver (f.edgeEquiv y) s → x = y := by
    have key : ∀ x y : E(caterpillarOfLoops g), (∀ j, x.val ≠ path j) → ∀ s,
        φ.PassesOver (f.edgeEquiv x) s → φ.PassesOver (f.edgeEquiv y) s → x = y := by
      rintro ⟨x, hx⟩ y hxp s hxs hys
      cases x with
      | loop i =>
        obtain ⟨h₁, h₂⟩ := hx
        obtain rfl := (hloopP i h₁ h₂ s).mp hxs
        exact Subtype.ext (hPt i h₁ h₂ y hys).symm
      | path j => exact absurd rfl (hxp j)
      | bridge i =>
        obtain ⟨h₁, h₂⟩ := hx
        obtain ⟨b, hb, hbt⟩ := hbridge i h₁ h₂
        obtain rfl : s = t' i := ((hsingle _ _ hb s).mp hxs).trans hbt
        have := hPt' i (by omega) (by omega) y hys
        rw [hbA i h₁ h₂] at this
        exact Subtype.ext this.symm
    intro x y s hxs hys
    by_cases hx : ∀ j, x.val ≠ path j
    · exact key x y hx s hxs hys
    by_cases hy : ∀ j, y.val ≠ path j
    · exact (key y x hy s hys hxs).symm
    push Not at hx hy
    obtain ⟨j, hj⟩ := hx
    obtain ⟨j', hj'⟩ := hy
    obtain ⟨x, hxm⟩ := x
    obtain ⟨y, hym⟩ := y
    simp only at hj hj'
    subst hj hj'
    obtain ⟨h₁, h₂⟩ := hxm
    obtain ⟨h₁', h₂'⟩ := hym
    rw [← hσ j h₁ h₂, hsingle _ _ (hej j h₁ h₂).1] at hxs
    rw [← hσ j' h₁' h₂', hsingle _ _ (hej j' h₁' h₂').1] at hys
    have hl := φ.map_isLink (e := ej j) (x := c j) (y := c (j + 1)) (hej j h₁ h₂).2
    have hl' := φ.map_isLink (e := ej j') (x := c j') (y := c (j' + 1)) (hej j' h₁' h₂').2
    rw [← hxs, hys] at hl
    obtain rfl : j = j' := by
      rcases hl.eq_and_eq_or_eq_and_eq hl' with ⟨h, -⟩ | ⟨h, h'⟩
      · exact hφc j j' h₁ (by omega) h₁' (by omega) (Subtype.ext h)
      · have := hφc j (j' + 1) h₁ (by omega) (by omega) h₂' (Subtype.ext h)
        have := hφc (j + 1) j' (by omega) h₂ h₁' (by omega) (Subtype.ext h')
        omega
    rfl
  have hcard1 : ∀ x : E(caterpillarOfLoops g), (∀ i, x.val ≠ loop i) →
      (f.edgeEquiv x).val.ncard = 1 := by
    rintro ⟨x, hx⟩ hxl
    cases x with
    | loop i => exact absurd rfl (hxl i)
    | path j =>
      obtain ⟨h₁, h₂⟩ := hx
      rw [← hσ j h₁ h₂]
      exact hn1 j h₁ h₂
    | bridge i =>
      obtain ⟨h₁, h₂⟩ := hx
      obtain ⟨b, hb, -⟩ := hbridge i h₁ h₂
      rw [hb, Set.ncard_singleton]
  choose τ hτ using hone
  exact ⟨τ, fun x y hxy ↦ huniq x y (τ x) ((hτ x _).mpr rfl) ((hτ y _).mpr hxy), hτ, hcard1⟩

/-- Var26, Lemma 3.9 (L824–834): over a caterpillar of loops of genus `g ≥ 4`, every edge of
`H(M)` passes over exactly one edge of `T`, through a bijection `τ` of the edges of `H^CL_g` with
the edges of `T`. So `A_M` is diagonal up to the bijections `f` and `τ`. -/
theorem IsFD.caterpillar_passesOver_iff (hg : 4 ≤ g) (hM : M.IsFD g)
    (f : (caterpillarOfLoops g).Iso (combinatorialType M.graph)) :
    ∃ τ : E(caterpillarOfLoops g) ≃ E(T),
      ∀ x t, M.toDTMorphism.PassesOver (f.edgeEquiv x) t ↔ t = τ x := by
  obtain ⟨τ, hτi, hτ, -⟩ := hM.caterpillar_core hg f
  have hcard : Nat.card E(T) ≤ Nat.card E(caterpillarOfLoops g) := by
    rw [Nat.card_congr f.edgeEquiv, Nat.card_eq_fintype_card, hM.card_edgeSet_eq]
  exact ⟨Equiv.ofBijective τ (hτi.bijective_of_nat_card_le hcard), hτ⟩

/-- Var26, Lemma 3.8 and 3.9 (L819, L834): over a caterpillar of loops of genus `g ≥ 4`, every
edge of `H(M)` other than a loop is a single edge of `G`. -/
theorem IsFD.caterpillar_existsUnique_edge (hg : 4 ≤ g) (hM : M.IsFD g)
    (f : (caterpillarOfLoops g).Iso (combinatorialType M.graph)) (x : E(caterpillarOfLoops g))
    (hx : ∀ i, x.val ≠ loop i) : ∃! e : E(M.graph), e.val ∈ (f.edgeEquiv x).val := by
  obtain ⟨-, -, -, hcard⟩ := hM.caterpillar_core hg f
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp (hcard x hx)
  have haE : a ∈ E(M.graph) := edgeSet_deleteDangling_subset
    (mem_edgeSet_deleteDangling_of_mem (h := f.edgeEquiv x) (by rw [ha]; exact Set.mem_singleton a))
  refine ⟨⟨a, haE⟩, by rw [ha]; exact Set.mem_singleton a, fun e he ↦ Subtype.ext ?_⟩
  rw [ha] at he
  exact he

/-- Var26, Lemma 3.8 (L819): over a caterpillar of loops of genus `g ≥ 4`, the entry of `A_M` at
a loop and the edge of `T` it passes over is `2` (two edges of index 1 over a leaf edge). -/
theorem IsFD.caterpillar_entry_loop (hg : 4 ≤ g) (hM : M.IsFD g)
    (f : (caterpillarOfLoops g).Iso (combinatorialType M.graph)) {i : ℕ}
    (hi : loop i ∈ E(caterpillarOfLoops g)) {t : E(T)}
    (ht : M.toDTMorphism.PassesOver (f.edgeEquiv ⟨loop i, hi⟩) t) :
    M.toDTMorphism.edgeLengthMatrixRat (f.edgeEquiv ⟨loop i, hi⟩) t = 2 := by
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  obtain ⟨u, v, t₀, _t₀', hP, -⟩ := hM.caterpillar_legs hg f
  obtain ⟨h₁, h₂⟩ := hi
  obtain ⟨-, hu2, hv1, htu, -, htv, hPt, -⟩ := hP i h₁ h₂
  obtain ⟨τ, hτ⟩ := hM.caterpillar_passesOver_iff hg f
  obtain rfl : t = t₀ i := ((hτ _ t).mp ht).trans ((hτ _ (t₀ i)).mp ((hPt _).mpr rfl)).symm
  -- `t₀ i` joins `u i` and the leaf `v i`
  have hlink : T.IsLink (t₀ i).val (u i).val (v i).val := by
    obtain ⟨z, hz⟩ := htu
    rcases htv.eq_or_eq_of_isLink hz with h | h
    · rw [h, hu2] at hv1
      omega
    · rwa [h]
  -- the loop passes above the leaf `v i`
  have habove : M.toDTMorphism.PassesAbove (f.edgeEquiv ⟨loop i, (⟨h₁, h₂⟩ : (loop i).IsIn g)⟩)
      (v i) := by
    obtain ⟨e, he, het⟩ := ht
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet e.prop
    have hl := M.toDTMorphism.map_isLink (e := e) (x := ⟨a, hab.left_mem⟩)
      (y := ⟨b, hab.right_mem⟩) hab
    rw [het] at hl
    rcases hl.eq_and_eq_or_eq_and_eq hlink with ⟨-, h⟩ | ⟨h, -⟩
    · exact ⟨e, he, ⟨b, hab.right_mem⟩, Subtype.ext h, hab.inc_right⟩
    · exact ⟨e, he, ⟨a, hab.left_mem⟩, Subtype.ext h, hab.inc_left⟩
  have h61 := (M.toDTMorphism.passOnce_iff M.connected_graph fun w _ ↦ hM.isChangeMinimal w).mp
    (DTMorphism.IsChangeMinimal.passOnce _ M.connected_graph M.isTree hM.isChangeMinimal
      hM.hasFullRank)
  have hR := (h61 _ (t₀ i)).1 (v i) hv1 htv habove
  rw [DTMorphism.edgeLengthMatrix_eq_map, Matrix.map_apply] at hR
  exact_mod_cast hR

/-- Var26, Lemma 3.9 (L834): over a caterpillar of loops of genus `g ≥ 4`, the entry of `A_M` at
an edge `x` other than a loop, made of the single edge `e` of `G`, and the edge of `T` it passes
over is `1 / |e|`. -/
theorem IsFD.caterpillar_entry (hg : 4 ≤ g) (hM : M.IsFD g)
    (f : (caterpillarOfLoops g).Iso (combinatorialType M.graph)) (x : E(caterpillarOfLoops g))
    (hx : ∀ i, x.val ≠ loop i) {e : E(M.graph)} (he : e.val ∈ (f.edgeEquiv x).val) {t : E(T)}
    (ht : M.toDTMorphism.PassesOver (f.edgeEquiv x) t) :
    M.toDTMorphism.edgeLengthMatrixRat (f.edgeEquiv x) t = 1 / M.toDTMorphism.edgeIndex e := by
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  obtain ⟨u, v, t₀, _t₀', hP, -, -, -, -, hW⟩ := hM.caterpillar_legs hg f
  obtain ⟨e', he', het⟩ := ht
  obtain ⟨_e₀, -, huniq⟩ := hM.caterpillar_existsUnique_edge hg f x hx
  obtain rfl : e' = e := (huniq e' he').trans (huniq e he).symm
  -- `t` is not at a leaf: the only edge at the leaf `v k` is `t₀ k`, over which only `loop k`
  -- passes
  have hnl : ∀ w : V(T), T.Inc t.val w.val → T.degree w.val ≠ 1 := by
    intro w hw h1
    by_cases hlegs : ∃ k, 1 ≤ k ∧ k ≤ g ∧ (w = u k ∨ w = v k)
    · obtain ⟨k, hk₁, hk₂, rfl | rfl⟩ := hlegs
      · rw [(hP k hk₁ hk₂).2.1] at h1
        omega
      · obtain rfl : t = t₀ k :=
          Subtype.ext (eq_of_inc_of_degree_eq_one h1 hw (hP k hk₁ hk₂).2.2.2.2.2.1)
        exact hx k (congrArg Subtype.val (f.edgeEquiv.injective
          (((hP k hk₁ hk₂).2.2.2.2.2.2.1 _).mp ⟨e', he', het⟩)))
    · push Not at hlegs
      have := (hW w hlegs).1
      omega
  have h61 := (M.toDTMorphism.passOnce_iff M.connected_graph fun w _ ↦ hM.isChangeMinimal w).mp
    (DTMorphism.IsChangeMinimal.passOnce _ M.connected_graph M.isTree hM.isChangeMinimal
      hM.hasFullRank)
  have hR := (h61 _ t).2.1 hnl e' he' het
  rw [DTMorphism.edgeLengthMatrix_eq_map, Matrix.map_apply] at hR
  exact Rat.cast_injective (α := ℝ) (by rw [hR]; push_cast; rfl)

/-- Var26, Lemma 3.8 (L819), over a caterpillar of loops of genus `g ≥ 4`: the bridges `b_i` and
the end edges `h_1`, `h_{g-1}` (the bridges of the end loops) have index 2. -/
theorem IsFD.caterpillar_edgeIndex_eq_two (hg : 4 ≤ g) (hM : M.IsFD g)
    (f : (caterpillarOfLoops g).Iso (combinatorialType M.graph)) (x : E(caterpillarOfLoops g))
    (hx : (∃ i, x.val = bridge i) ∨ x.val = path 1 ∨ x.val = path (g - 1)) {e : E(M.graph)}
    (he : e.val ∈ (f.edgeEquiv x).val) : M.toDTMorphism.edgeIndex e = 2 := by
  -- `x` is the bridge at some `A_i`
  obtain ⟨i, h₁, h₂, hxi⟩ : ∃ i, 1 ≤ i ∧ i ≤ g ∧ x.val = bridgeAt g i := by
    rcases hx with ⟨i, hi⟩ | hi | hi
    · have hxE := x.prop
      rw [hi] at hxE
      obtain ⟨hi₁, hi₂⟩ := hxE
      refine ⟨i, by omega, by omega, ?_⟩
      rw [hi]
      unfold bridgeAt
      split_ifs <;> first | rfl | omega
    · exact ⟨1, le_rfl, by omega, by rw [hi]; simp [bridgeAt]⟩
    · exact ⟨g, by omega, le_rfl, by rw [hi]; simp [bridgeAt, show g ≠ 1 by omega]⟩
  have hAV : A i ∈ V(caterpillarOfLoops g) := (⟨h₁, h₂⟩ : (A i).IsIn g)
  obtain ⟨y, hy⟩ := caterpillarOfLoops_isLink_bridgeAt (g := g) (by omega) h₁ h₂
  have hlink : (combinatorialType M.graph).IsLink (f.edgeEquiv x).val
      (f.vertexEquiv ⟨A i, hAV⟩).val (f.vertexEquiv ⟨y, hy.right_mem⟩).val :=
    (f.map_isLink_iff _ _ _).mpr (by rw [hxi]; exact hy)
  obtain ⟨e', he', he'A⟩ := exists_inc_of_isLink_combinatorialType hlink
  obtain ⟨_e₀, -, huniq⟩ := hM.caterpillar_existsUnique_edge hg f x
    fun j hj ↦ loop_ne_bridgeAt g j i (hj.symm.trans hxi)
  obtain rfl : e = e' := (huniq e he).trans (huniq e' he').symm
  have hlA : (combinatorialType M.graph).IsLoopAt
      (f.edgeEquiv ⟨loop i, (⟨h₁, h₂⟩ : (loop i).IsIn g)⟩).val (f.vertexEquiv ⟨A i, hAV⟩).val :=
    (f.map_isLink_iff _ _ _).mpr ⟨h₁, h₂, rfl, rfl⟩
  have hne : f.edgeEquiv x ≠ f.edgeEquiv ⟨loop i, (⟨h₁, h₂⟩ : (loop i).IsIn g)⟩ := fun h ↦
    loop_ne_bridgeAt g i i ((congrArg Subtype.val (f.edgeEquiv.injective h)).symm.trans hxi)
  exact hM.edgeIndex_eq_two_of_loop_bridge hne hlA e he he'A

/-- Var26, proof of Lemma 3.9 (L826): over a caterpillar of loops of genus `g ≥ 4`, the base tree
has `g` leaves, the ends of the leaf edges below the loops. Leaves are counted among all of `α`, as
in `DV19.GluingDatum.Labelling.signedMult`. -/
theorem IsFD.caterpillar_ncard_leaves (hg : 4 ≤ g) (hM : M.IsFD g)
    (f : (caterpillarOfLoops g).Iso (combinatorialType M.graph)) :
    {x | T.degree x = 1}.ncard = g := by
  obtain ⟨u, v, t, t', hP, hv_inj, -, -, -, hW⟩ := hM.caterpillar_legs hg f
  have hset : {x | T.degree x = 1} = (fun i ↦ (v i).val) '' Set.Icc 1 g := by
    ext x
    refine ⟨fun hx ↦ ?_, ?_⟩
    · change T.degree x = 1 at hx
      have hxV : x ∈ V(T) := by
        by_contra hxV
        have h0 : T.degree x = 0 :=
          degree_eq_zero_of_forall_not_inc fun e he ↦ hxV he.vertex_mem
        omega
      by_contra hne
      have hw := hW ⟨x, hxV⟩ fun i h₁ h₂ ↦
        ⟨fun h ↦ ?_, fun h ↦ hne ⟨i, ⟨h₁, h₂⟩, (congrArg Subtype.val h).symm⟩⟩
      · have := hw.1
        simp only at this
        omega
      · have h2 := (hP i h₁ h₂).2.1
        rw [← h] at h2
        simp only at h2
        omega
    · rintro ⟨i, ⟨h₁, h₂⟩, rfl⟩
      exact (hP i h₁ h₂).2.2.1
  have hinj : Set.InjOn (fun i ↦ (v i).val) (Set.Icc 1 g) := fun i hi j hj h ↦
    hv_inj i j hi.1 hi.2 hj.1 hj.2 (Subtype.ext h)
  rw [hset, hinj.ncard_image, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
  omega

/-- Var26, Prop. 3.10(1) (L853–855): over a caterpillar of loops of genus `g ≥ 4`, the slopes
`s_i`, the index of the single edge of `G` in `h_i` (`1 ≤ i ≤ g - 1`), satisfy
`s_1 = s_{g-1} = 2`, `s_i ≥ 1`, and `s_i - s_{i-1} = ±1` for `2 ≤ i ≤ g - 1`. -/
theorem IsFD.caterpillar_slopes (hg : 4 ≤ g) (hM : M.IsFD g)
    (f : (caterpillarOfLoops g).Iso (combinatorialType M.graph)) :
    ∃ s : ℕ → ℕ,
      (∀ i (hi : path i ∈ E(caterpillarOfLoops g)) (e : E(M.graph)),
        e.val ∈ (f.edgeEquiv ⟨path i, hi⟩).val → M.toDTMorphism.edgeIndex e = s i) ∧
      s 1 = 2 ∧ s (g - 1) = 2 ∧ (∀ i, 1 ≤ i → i ≤ g - 1 → 1 ≤ s i) ∧
      ∀ i, 2 ≤ i → i ≤ g - 1 → s i = s (i - 1) + 1 ∨ s (i - 1) = s i + 1 := by
  classical
  have hsingle : ∀ x : E(caterpillarOfLoops g), (∀ i, x.val ≠ loop i) →
      ∃ e : E(M.graph), ∀ e' : E(M.graph), e'.val ∈ (f.edgeEquiv x).val ↔ e' = e := by
    intro x hx
    obtain ⟨e, he, hu⟩ := hM.caterpillar_existsUnique_edge hg f x hx
    exact ⟨e, fun e' ↦ ⟨hu e', fun h ↦ h ▸ he⟩⟩
  have hs : ∀ i, ∃ n : ℕ, ∀ (hi : path i ∈ E(caterpillarOfLoops g)) (e : E(M.graph)),
      e.val ∈ (f.edgeEquiv ⟨path i, hi⟩).val → M.toDTMorphism.edgeIndex e = n := by
    intro i
    by_cases hi : path i ∈ E(caterpillarOfLoops g)
    · obtain ⟨e, he⟩ := hsingle ⟨path i, hi⟩ fun j h ↦ by simp at h
      exact ⟨M.toDTMorphism.edgeIndex e, fun _ e' he' ↦ by rw [(he e').mp he']⟩
    · exact ⟨0, fun hi' ↦ absurd hi' hi⟩
  choose s hs using hs
  -- `s i` is the index of the edge of `h_i`, which is `2` at the two ends
  have hs2 : ∀ i (hi : path i ∈ E(caterpillarOfLoops g)), (i = 1 ∨ i = g - 1) → s i = 2 := by
    intro i hi hi'
    obtain ⟨e, he⟩ := hsingle ⟨path i, hi⟩ fun j h ↦ by simp at h
    rw [← hs i hi e ((he e).mpr rfl)]
    refine hM.caterpillar_edgeIndex_eq_two hg f _ ?_ ((he e).mpr rfl)
    rcases hi' with rfl | rfl
    exacts [.inr (.inl rfl), .inr (.inr rfl)]
  refine ⟨s, fun i hi e he ↦ hs i hi e he, hs2 1 (⟨le_rfl, by omega⟩ : (path 1).IsIn g) (.inl rfl),
    hs2 (g - 1) (⟨by omega, by omega⟩ : (path (g - 1)).IsIn g) (.inr rfl), fun i h₁ h₂ ↦ ?_,
    fun i h₁ h₂ ↦ ?_⟩
  · have hi : path i ∈ E(caterpillarOfLoops g) := (⟨h₁, by omega⟩ : (path i).IsIn g)
    obtain ⟨e, he⟩ := hsingle ⟨path i, hi⟩ fun j h ↦ by simp at h
    rw [← hs i hi e ((he e).mpr rfl)]
    exact M.toDTMorphism.edgeIndex_pos e
  -- at `B_i`: the three edges lie over three edges of `T`, so `φ(B_i)` is trivalent of change 0,
  -- `r(B_i) = 0`, and case (r0-nd3) of Prop. 57 gives `s_{i-1} + s_i + 2 = 2 |B_i| + 1`
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  obtain ⟨τ, hτ⟩ := hM.caterpillar_passesOver_iff hg f
  have hBV : B i ∈ V(caterpillarOfLoops g) := (⟨h₁, by omega⟩ : (B i).IsIn g)
  obtain ⟨b, hbv⟩ : ∃ b : V(M.graph), b.val = (f.vertexEquiv ⟨B i, hBV⟩).val :=
    ⟨⟨_, M.mem_vertexSet_graph _⟩, rfl⟩
  have hat : ∀ x : E(caterpillarOfLoops g), (caterpillarOfLoops g).Inc x.val (B i) →
      ∃ e : E(M.graph), (∀ e' : E(M.graph), e'.val ∈ (f.edgeEquiv x).val ↔ e' = e) ∧
        M.graph.Inc e.val b.val := by
    intro x hx
    have hxl : ∀ j, x.val ≠ loop j := fun j hj ↦ by
      rw [hj, caterpillarOfLoops_inc_B] at hx
      simp at hx
    obtain ⟨e, he⟩ := hsingle x hxl
    obtain ⟨y, hy⟩ := (f.map_inc_iff x ⟨B i, hBV⟩).mpr hx
    obtain ⟨e', he', he'b⟩ := exists_inc_of_isLink_combinatorialType hy
    obtain rfl := (he e').mp he'
    exact ⟨e', he, hbv ▸ he'b⟩
  have hp₁ : path (i - 1) ∈ E(caterpillarOfLoops g) :=
    (⟨by omega, by omega⟩ : (path (i - 1)).IsIn g)
  have hp₂ : path i ∈ E(caterpillarOfLoops g) := (⟨by omega, by omega⟩ : (path i).IsIn g)
  have hb₃ : bridge i ∈ E(caterpillarOfLoops g) := (⟨h₁, by omega⟩ : (bridge i).IsIn g)
  have hinc : ∀ e, (e = path (i - 1) ∨ e = path i ∨ e = bridge i) →
      (caterpillarOfLoops g).Inc e (B i) := fun e he ↦
    caterpillarOfLoops_inc_B.mpr ⟨h₁, by omega, he⟩
  obtain ⟨e₁, he₁, he₁b⟩ := hat ⟨_, hp₁⟩ (hinc _ (.inl rfl))
  obtain ⟨e₂, he₂, he₂b⟩ := hat ⟨_, hp₂⟩ (hinc _ (.inr (.inl rfl)))
  obtain ⟨e₃, he₃, he₃b⟩ := hat ⟨_, hb₃⟩ (hinc _ (.inr (.inr rfl)))
  have himg : ∀ (x : E(caterpillarOfLoops g)) (e : E(M.graph)),
      (∀ e', e'.val ∈ (f.edgeEquiv x).val ↔ e' = e) → M.toDTMorphism.edgeMap e = τ x :=
    fun x e he ↦ (hτ x _).mp ⟨e, (he e).mpr rfl, rfl⟩
  have h12 : M.toDTMorphism.edgeMap e₁ ≠ M.toDTMorphism.edgeMap e₂ := by
    rw [himg _ _ he₁, himg _ _ he₂]
    intro h
    have := congrArg Subtype.val (τ.injective h)
    simp only [path.injEq] at this
    omega
  have h13 : M.toDTMorphism.edgeMap e₁ ≠ M.toDTMorphism.edgeMap e₃ := by
    rw [himg _ _ he₁, himg _ _ he₃]
    intro h
    have := congrArg Subtype.val (τ.injective h)
    simp at this
  have h23 : M.toDTMorphism.edgeMap e₂ ≠ M.toDTMorphism.edgeMap e₃ := by
    rw [himg _ _ he₂, himg _ _ he₃]
    intro h
    have := congrArg Subtype.val (τ.injective h)
    simp at this
  have hdeg3 : 3 ≤ T.degree (M.toDTMorphism.vertexMap b).val := by
    have := Graph.card_le_degree (x := (M.toDTMorphism.vertexMap b).val)
      {M.toDTMorphism.edgeMap e₁, M.toDTMorphism.edgeMap e₂, M.toDTMorphism.edgeMap e₃}
      (by simp [M.toDTMorphism.map_inc he₁b, M.toDTMorphism.map_inc he₂b,
        M.toDTMorphism.map_inc he₃b])
    rwa [Finset.card_eq_three.mpr ⟨_, _, _, h12, h13, h23, rfl⟩] at this
  have hr : M.toDTMorphism.r b = 0 := by
    have h1 := hM.isChangeMinimal (M.toDTMorphism.vertexMap b)
    unfold DTMorphism.IsChangeMinimalAt at h1
    have h2 := M.toDTMorphism.r_le_change b
    have h3 := M.toDTMorphism.r_nonneg b
    omega
  have hnd3 : M.graph.ndDegree b.val = 3 := by
    have hess : b.val ∈ essentialVertices M.graph := by
      rw [hbv]
      exact (f.vertexEquiv _).prop
    have hA : (combinatorialType M.graph).degree b.val = 3 := by
      rw [hbv, f.degree_vertexEquiv]
      exact caterpillarOfLoops_degree (by omega) hBV
    rw [ndDegree, ← degree_eq_incidenceCount,
      ← degree_combinatorialType M.connected_graph hM.two_le_genus hess, hA]
  have hdng := DTMorphism.IsChangeMinimal.danglingNoGlue _ M.connected_graph hM.isChangeMinimal
    hM.hasFullRank
  obtain ⟨-, -, hsum⟩ := DTMorphism.local_r0_nd3 hM.isChangeMinimal hdng hr hnd3
  have hne : ∀ {a c : E(M.graph)}, M.toDTMorphism.edgeMap a ≠ M.toDTMorphism.edgeMap c →
      a ≠ c := fun h hac ↦ h (by rw [hac])
  have hnd : ∀ (x : E(caterpillarOfLoops g)) (e : E(M.graph)),
      (∀ e', e'.val ∈ (f.edgeEquiv x).val ↔ e' = e) → M.graph.Inc e.val b.val →
      e ∈ M.graph.ndEdges b.val := fun x e he hb ↦
    ⟨hb, not_isDanglingEdge_of_mem (mem_edgeSet_deleteDangling_of_mem ((he e).mpr rfl))⟩
  have hE : M.graph.ndEdges b.val = {e₁, e₂, e₃} := by
    symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro e (rfl | rfl | rfl)
      exacts [hnd _ _ he₁ he₁b, hnd _ _ he₂ he₂b, hnd _ _ he₃ he₃b]
    · rw [← ndDegree_eq_ncard_ndEdges, hnd3,
        Set.ncard_eq_three.mpr ⟨_, _, _, hne h12, hne h13, hne h23, rfl⟩]
  have hx' : e₁ ∉ ({e₂, e₃} : Set E(M.graph)) := by simp [hne h12, hne h13]
  rw [hE, finsum_mem_insert _ hx' (Set.toFinite _), finsum_mem_pair (hne h23)] at hsum
  have hi₁ := hs (i - 1) hp₁ e₁ ((he₁ e₁).mpr rfl)
  have hi₂ := hs i hp₂ e₂ ((he₂ e₂).mpr rfl)
  have hi₃ := hM.caterpillar_edgeIndex_eq_two hg f ⟨_, hb₃⟩ (.inl ⟨i, rfl⟩) ((he₃ e₃).mpr rfl)
  have hle₁ := M.toDTMorphism.edgeIndex_le_vertexIndex he₁b
  have hle₂ := M.toDTMorphism.edgeIndex_le_vertexIndex he₂b
  omega

/-- Var26, proof of Theorem 1 (L1169): every full-dimensional `M` over a caterpillar of loops of
genus `g ≥ 4` has `|Mult M| = 1`, in every labelling. Since `A_M` is diagonal up to permutations,
`D_M |det A_M|` is the product of the numerators of its non-zero entries, `2^g`, and `T` has `g`
leaves. -/
theorem IsFD.caterpillar_abs_signedMult (hg : 4 ≤ g) (hM : M.IsFD g)
    (f : (caterpillarOfLoops g).Iso (combinatorialType M.graph)) {m : ℕ}
    (L : M.Labelling m m) : |L.signedMult| = 1 := by
  classical
  obtain ⟨τ, hτ⟩ := hM.caterpillar_passesOver_iff hg f
  -- `A_M` in the labelling `L` is monomial, for the permutation `σ`
  let σ : Equiv.Perm (Fin m) := L.source.symm.trans (f.edgeEquiv.symm.trans (τ.trans L.tree))
  have hzero : ∀ h t, ¬ M.toDTMorphism.PassesOver h t →
      M.toDTMorphism.edgeLengthMatrixRat h t = 0 := fun h t hno ↦ by
    refine finsum_eq_zero_of_forall_eq_zero fun e ↦ ?_
    have hp : ¬ (e.val ∈ h.val ∧ M.toDTMorphism.edgeMap e = t) := fun hp ↦ hno ⟨e, hp.1, hp.2⟩
    rw [eq_false hp, finsum_false]
  have happ : ∀ i j, L.matrixRat i j =
      M.toDTMorphism.edgeLengthMatrixRat (L.source.symm i) (L.tree.symm j) := fun i j ↦ by
    simp [Labelling.matrixRat, Matrix.reindex_apply]
  have hmono : ∀ i j, L.matrixRat i j ≠ 0 → j = σ i := by
    intro i j hij
    rw [happ] at hij
    have hp : M.toDTMorphism.PassesOver (f.edgeEquiv (f.edgeEquiv.symm (L.source.symm i)))
        (L.tree.symm j) := by
      rw [Equiv.apply_symm_apply]
      by_contra hno
      exact hij (hzero _ _ hno)
    rw [hτ] at hp
    simp [σ, ← hp]
  -- the numerators: `2` on the loops, `1` elsewhere
  have hnum' : ∀ x : E(caterpillarOfLoops g),
      |((M.toDTMorphism.edgeLengthMatrixRat (f.edgeEquiv x) (τ x)).num : ℚ)| =
        if ∃ k, x.val = loop k then 2 else 1 := by
    rintro ⟨x, hxE⟩
    have hpass := (hτ ⟨x, hxE⟩ (τ ⟨x, hxE⟩)).mpr rfl
    split_ifs with hl
    · obtain ⟨k, rfl⟩ := hl
      rw [hM.caterpillar_entry_loop hg f hxE hpass]
      simp
    · push Not at hl
      obtain ⟨e, he, -⟩ := hM.caterpillar_existsUnique_edge hg f ⟨x, hxE⟩ hl
      rw [hM.caterpillar_entry hg f _ hl he hpass, one_div,
        Rat.inv_natCast_num_of_pos (M.toDTMorphism.edgeIndex_pos e)]
      simp
  have hnum : ∀ i, |((L.matrixRat i (σ i)).num : ℚ)| =
      if ∃ k, (f.edgeEquiv.symm (L.source.symm i)).val = loop k then 2 else 1 := by
    intro i
    have := hnum' (f.edgeEquiv.symm (L.source.symm i))
    rw [Equiv.apply_symm_apply] at this
    rw [happ, ← this]
    simp [σ]
  -- there are `g` loops
  have hloops : (Finset.univ.filter fun i : Fin m ↦
      ∃ k, (f.edgeEquiv.symm (L.source.symm i)).val = loop k).card = g := by
    have hIcc : (Finset.Icc 1 g).card = g := by simp
    refine Eq.trans ?_ hIcc
    symm
    refine Finset.card_bij (fun k hk ↦ L.source (f.edgeEquiv ⟨loop k,
      (⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2⟩ : (loop k).IsIn g)⟩)) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
      exact ⟨k, rfl⟩
    · intro k₁ hk₁ k₂ hk₂ h
      have := congrArg Subtype.val (f.edgeEquiv.injective (L.source.injective h))
      simpa using this
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨k, hk⟩ := hi
      have hmem := (f.edgeEquiv.symm (L.source.symm i)).prop
      rw [hk] at hmem
      obtain ⟨hk₁, hk₂⟩ := hmem
      refine ⟨k, Finset.mem_Icc.mpr ⟨hk₁, hk₂⟩, ?_⟩
      rw [show (⟨loop k, (⟨hk₁, hk₂⟩ : (loop k).IsIn g)⟩ : E(caterpillarOfLoops g)) =
        f.edgeEquiv.symm (L.source.symm i) from Subtype.ext hk.symm]
      simp
  -- `D_M |det A_M| = 2^g`
  have hkey : (∏ i, (L.rowDen i : ℚ)) * |L.matrixRat.det| = 2 ^ g := by
    have := Matrix.prod_lcm_den_mul_abs_det_of_monomial L.matrixRat σ hmono
    rw [Finset.prod_congr rfl fun i _ ↦ hnum i, Finset.prod_ite, Finset.prod_const,
      Finset.prod_const_one, mul_one, hloops] at this
    exact this
  have hkeyR : (∏ i, (L.rowDen i : ℝ)) * |(L.matrixRat.det : ℝ)| = 2 ^ g := by
    exact_mod_cast hkey
  have hdet : L.matrix.det = (L.matrixRat.det : ℝ) := by
    rw [L.matrix_eq_map, ← Rat.coe_castHom, RingHom.map_det, RingHom.mapMatrix_apply]
  rw [Labelling.signedMult, hM.caterpillar_ncard_leaves hg f, hdet, abs_mul,
    abs_of_nonneg (div_nonneg (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _) (by positivity)),
    div_mul_eq_mul_div, hkeyR, div_self (by positivity)]

end GluingDatum

end DV19
